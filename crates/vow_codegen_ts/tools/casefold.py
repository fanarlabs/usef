#!/usr/bin/env python3
"""Print the case-folding table that runtime.ts embeds.

Unicode full case folding (CaseFolding.txt, statuses C and F) as Python's
str.casefold implements it. The Unicode version is Python's: run this with
the Python that pinned the table (see FOLD_VERSION in runtime.ts) to
reproduce it, or with a newer one to move the pin.

Output: one TypeScript line per constant, ready to paste between the
`// casefold:begin` and `// casefold:end` markers in runtime.ts.

  FOLD_RUNS   "start,count,stride,delta;..."  single code points: for i in
              0..count, start + i*stride folds to that + delta (hex)
  FOLD_MULTI  "cp=a.b.c;..."  code points that fold to several (hex)
"""
import unicodedata

single = {}
multi = {}
for cp in range(0x110000):
    if 0xD800 <= cp <= 0xDFFF:
        continue
    f = chr(cp).casefold()
    if f == chr(cp):
        continue
    if len(f) == 1:
        single[cp] = ord(f) - cp
    else:
        multi[cp] = [ord(c) for c in f]

runs = []
cps = sorted(single)
i = 0
while i < len(cps):
    start = cps[i]
    delta = single[start]
    best = (1, 1)
    for stride in (1, 2):
        n = 1
        while start + n * stride in single and single[start + n * stride] == delta:
            n += 1
        if n > best[0]:
            best = (n, stride)
    n, stride = best
    runs.append(f"{start:x},{n:x},{stride:x},{delta:x}" if delta >= 0 else f"{start:x},{n:x},{stride:x},-{-delta:x}")
    covered = {start + k * stride for k in range(n)}
    i += 1
    while i < len(cps) and cps[i] in covered:
        i += 1

# a stride-2 run steps over code points; those start runs of their own,
# since the loop only skips the ones a run covers
seen = set()
for r in runs:
    s, n, st, d = r.split(",")
    for k in range(int(n, 16)):
        seen.add(int(s, 16) + k * int(st, 16))
missing = sorted(set(single) - seen)
assert not missing, missing

print(f'const FOLD_VERSION = "{unicodedata.unidata_version}";')
print(f'const FOLD_RUNS = "{";".join(runs)}";')
m = ";".join(f"{cp:x}=" + ".".join(f"{c:x}" for c in cs) for cp, cs in sorted(multi.items()))
print(f'const FOLD_MULTI = "{m}";')
