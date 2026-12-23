"""Dump the reference token stream (after the newline/generic post-lexer)
for each .usef file into a .tokens file next to it. Used as golden output
for the Rust lexer. Run: python3 tests/reference/dump_tokens.py tests/corpus/*.usef tests/edge/*.usef"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import usefparse

NAMED = {'_NL': 'NL', 'LANGLE': 'LANGLE', 'RANGLE': 'RANGLE', 'NAME': 'NAME',
         'UNAME': 'UNAME', 'NUMBER': 'NUMBER', 'STRING': 'STRING'}

def dump(path):
    src = open(path).read()
    lines, prev = [], None
    for t in usefparse.parser.lex(src):
        kind = NAMED.get(t.type)
        col = t.column
        if kind is None:
            # keyword or punctuation: spelled as itself
            kind = t.value
            if prev is not None and prev.type == 'RANGLE' and t.value == '=' and prev.start_pos == t.start_pos:
                col += 1  # '>=' closing a type argument list, split in two
        text = '' if kind in ('NL', 'LANGLE', 'RANGLE') or kind == t.value else ' ' + t.value
        lines.append(f'{t.line}:{col} {kind}{text}')
        prev = t
    return '\n'.join(lines) + '\n'

for p in sys.argv[1:]:
    open(os.path.splitext(p)[0] + '.tokens', 'w').write(dump(p))
