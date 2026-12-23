# Usef grammar files (v0.3, frozen)

- `usef.ebnf`: the grammar, identical to the Grammar section of the "Usef Formal Grammar" doc.
- `usef.lark`: the same grammar in Lark notation for the test parser.
- `usefparse.py`: reference test parser (Lark Earley + post-lexer for newlines and type arguments).
- `corpus/`: every complete example in the Usef Language Specification (`spec-NN.usef`, 23 files) and the Usef Standard Library doc (`stdlib-NN.usef`, 8 files). All must parse with exactly one tree.
- `edge/`: a, b, f, g, i, o, p, r must parse; c, d, e, h, j, k, l, m, n, q, s, t must be rejected.
- `archive/corpus-v0.2-drafts/`: the earlier corpus taken from the v0.1 and draft Std/Text docs, kept for reference.

Run from this folder (Python 3, `pip install lark`):

    python3 usefparse.py              # expect: failures: 0 of 31
    python3 usefparse.py edge/*.usef   # expect: failures: 12 of 20 (the 12 rejects)
