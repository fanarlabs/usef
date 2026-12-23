"""Differential test: mutate corpus files at random and check that the Rust
parser and the reference parser agree on every mutant (same tree, or both
reject). Build first with `cargo build -p usef_cli`, then run:

    python3 tests/reference/difffuzz.py SEED COUNT SCRATCH_DIR

Mismatching mutants are saved in SCRATCH_DIR as diffN.usef."""
import sys, os, random, subprocess, glob, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dump_tree
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 500
USEF = os.path.join(HERE, '../../target/debug/usef')
OUT = sys.argv[3]
files = sorted(glob.glob(os.path.join(HERE, '../corpus/*.usef')) + glob.glob(os.path.join(HERE, '../edge/*.usef')))
srcs = [open(f).read() for f in files]
srcs = [s for s in srcs if len(s) < 2500]
TOK = re.compile(r'"(?:\\.|[^"\\\n])*"|[A-Za-z_][A-Za-z0-9_]*|[0-9]+|\?\.|\?:|->|=>|==|!=|<=|>=|&&|\|\||!in|\n[ \t]*|[ \t]+|.', re.S)
INS = ['\n', ' ', '{', '}', '(', ')', ',', '<', '>', '?', '=', '.', 'it', 'X', 'x', '-', '[', ']', '->', 'when', 'else', ':', 'Foo<T>', '>=', '!in', 'is', '|', 'trust "r"\n']
def mutate(s):
    toks = TOK.findall(s)
    for _ in range(random.randint(1, 2)):
        i = random.randrange(len(toks))
        r = random.random()
        if r < .35: del toks[i]
        elif r < .65: toks.insert(i, random.choice(INS))
        elif r < .8: toks.insert(i, toks[random.randrange(len(toks))])
        elif i + 1 < len(toks): toks[i], toks[i+1] = toks[i+1], toks[i]
    return ''.join(toks)
bad = 0; acc = 0
for n in range(N):
    m = mutate(random.choice(srcs))
    p = os.path.join(OUT, 'm.usef'); open(p, 'w').write(m)
    ref = dump_tree.dump(p)
    r = subprocess.run([USEF, 'parse', p], capture_output=True, text=True)
    ours = r.stdout if r.returncode == 0 else 'REJECT\n'
    if ref != 'REJECT\n': acc += 1
    if ref != ours:
        bad += 1
        open(os.path.join(OUT, f'diff{bad}.usef'), 'w').write(m)
        if bad <= 5:
            print('--- MISMATCH', bad, 'ref', 'REJECT' if ref=='REJECT\n' else 'ACCEPT', 'ours', 'REJECT' if ours=='REJECT\n' else 'ACCEPT')
print('mutants', N, 'accepted by reference', acc, 'mismatches', bad)
