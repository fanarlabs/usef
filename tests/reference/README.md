# Vow grammar files (v0.3, frozen)

- `vow.ebnf`: the grammar, identical to the Grammar section of the "Vow Formal Grammar" doc.
- `vow.lark`: the same grammar in Lark notation for the test parser.
- `vowparse.py`: reference test parser (Lark Earley + post-lexer for newlines and type arguments).
- `corpus/`: every complete example in the Vow Language Specification (`spec-NN.vow`, 23 files) and the Vow Standard Library doc (`stdlib-NN.vow`, 8 files). All must parse with exactly one tree.
- `edge/`: a, b, f, g, i, o, p, r must parse; c, d, e, h, j, k, l, m, n, q, s, t must be rejected.
- `archive/corpus-v0.2-drafts/`: the earlier corpus taken from the v0.1 and draft Std/Text docs, kept for reference.

Run from this folder (Python 3, `pip install lark`):

    python3 vowparse.py              # expect: failures: 0 of 31
    python3 vowparse.py edge/*.vow   # expect: failures: 12 of 20 (the 12 rejects)
