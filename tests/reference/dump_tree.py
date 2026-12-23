"""Print the reference parser's tree for each .usef file as an S-expression,
in the same format as `usef_syntax::sexpr`, into a .tree file next to it.
Files the reference rejects (or finds ambiguous) get a .tree file holding
only the word REJECT.

Run: python3 tests/reference/dump_tree.py tests/corpus/*.usef tests/edge/*.usef
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lark import Tree, Token
import usefparse


def lst(head, items):
    return '(' + ' '.join([head] + list(items)) + ')'


def kids(t):
    return list(t.children)


def path(t, sep):  # path / qtype
    return sep.join(str(c) for c in t.children)


def qref(t):
    m, n = t.children
    return f'{m}.{n}'


def file(t):
    out = []
    for c in t.children:
        if isinstance(c, Tree) and c.data == 'header':
            out.append(header(c))
        elif isinstance(c, Tree):
            out.append(decl(c))
    return ''.join(line + '\n' for line in out)


def header(t):
    items = []
    for c in t.children:
        if c.data == 'module':
            items.append(f'(module {c.children[0]})')
        elif c.data == 'external_module':
            items.append(f'(external-module {c.children[0]})')
        elif c.data == 'system':
            items.append(f'(system {c.children[0]})')
        elif c.data == 'use_decl':
            p = path(c.children[0], '/')
            if len(c.children) > 1:
                items.append(f'(use {p} as {c.children[1]})')
            else:
                items.append(f'(use {p})')
    return lst('header', items)


def decl(t):
    if t.data == 'expose':
        return f'(expose {qref(t.children[0])})'
    if t.data == 'perform':
        return f'(perform {qref(t.children[0])})'
    assert t.data == 'decl', t.data
    items = []
    for c in t.children:
        if isinstance(c, Tree) and c.data == 'trust':
            items.append(f'(trust {c.children[0]})')
        elif isinstance(c, Token) and c.type == 'PUB':
            items.append('pub')
        else:
            items.append(item(c))
    return lst('decl', items)


def tparams(t):
    out = []
    for p in t.children:
        if isinstance(p, Token):
            continue  # LANGLE / RANGLE
        if len(p.children) > 1:
            out.append(f'({p.children[0]} {ty(p.children[1])})')
        else:
            out.append(f'({p.children[0]})')
    return lst('tparams', out)


def params(t):
    return lst('params', (f'(param {p.children[0]} {ty(p.children[1])})' for p in t.children))


def field(t):
    return f'(field {t.children[0]} {ty(t.children[1])})'


def fields(t):
    return lst('fields', (field(f) for f in t.children))


def item(t):
    d, c = t.data, kids(t)
    if d == 'type_decl':
        items = [str(c[0])]
        for x in c[1:]:
            if x.data == 'tparams':
                items.append(tparams(x))
            elif x.data == 'record_body':
                items.append(lst('record', (member(m) for m in x.children)))
            elif x.data == 'variant_body':
                items.append(lst('variants', (variant(v) for v in x.children)))
            else:
                items.append(f'(= {ty(x)})')
        return lst('type', items)
    if d == 'error_decl':
        return f'(error {c[0]} {fields(c[1])})'
    if d == 'state_decl':
        return f'(state {c[0]} {ty(c[1])})'
    if d == 'rule_decl':
        return f'(rule {c[0]} {expr(c[1])})'
    if d == 'fn_decl':
        items = [str(c[0])]
        rest = c[1:]
        if rest[0].data == 'tparams':
            items.append(tparams(rest[0])); rest = rest[1:]
        items.append(params(rest[0]))
        items.append(ty(rest[1]))
        if len(rest) > 2:
            items.append(expr(rest[2]))
        return lst('fn', items)
    if d == 'lemma_decl':
        items = [str(c[0])]
        rest = c[1:]
        if isinstance(rest[0], Tree) and rest[0].data == 'tparams':
            items.append(tparams(rest[0])); rest = rest[1:]
        if isinstance(rest[0], Tree) and rest[0].data == 'params':
            items.append(params(rest[0])); rest = rest[1:]
        items.append(expr(rest[0]))
        return lst('lemma', items)
    if d == 'action_decl':
        items = [str(c[0]), params(c[1])]
        for x in c[2:]:
            if x.data == 'result':
                items.append(f'(result {x.children[0]} {ty(x.children[1])})')
            elif x.data == 'errors':
                items.append(lst('errors', (path(q, '.') for q in x.children)))
            elif x.data == 'body':
                items.append(body(x))
        return lst('action', items)
    if d == 'auto_decl':
        name, ps, on, within, b = c
        return lst('auto', [str(name), params(ps), lst('facts', facts(on)),
                            expr(within.children[0]), body(b)])
    if d == 'migration_decl':
        return f'(migration {c[0]} {body(c[1])})'
    if d == 'store_decl':
        name, place, args, sb = c
        return lst('store', [str(name), qref(place), lst('args', (expr(a) for a in args.children)),
                             lst('items', (f'({i.children[0]} {expr(i.children[1])})' for i in sb.children))])
    raise ValueError(d)


def member(t):
    if t.data == 'field':
        return field(t)
    return f'(rule {t.children[0]} {expr(t.children[1])})'


def variant(t):
    if len(t.children) > 1:
        return f'(variant {t.children[0]} {fields(t.children[1])})'
    return f'(variant {t.children[0]})'


def facts(fact_block):
    """Expressions in a fact_block / refinement (which wrap a `facts`)."""
    out = []
    for f in fact_block.children:
        out.extend(expr(e) for e in f.children)
    return out


def ty(t):
    assert t.data in ('type', 'type_noref'), t.data
    a = t.children[0]
    if a.data == 'qtype':
        atom = path(a, '.')
    elif a.data == 'type_atom':
        q, targs = a.children
        atom = lst(path(q, '.'), (ty(x) for x in targs.children if isinstance(x, Tree)))
    elif a.data == 'structural':
        atom = lst('struct', (field(f) for f in a.children[0].children))
    else:
        raise ValueError(a.data)
    if len(t.children) == 1:
        return f'(ty {atom})'
    s = t.children[1]
    if isinstance(s, Token):
        return f'(ty {atom} ?)'
    return f'(ty {atom} {lst("refine", facts(s))})'


def body(t):
    out = []
    for i in t.children:
        if i.data == 'local':
            c = i.children
            if len(c) == 3:
                out.append(f'(local {c[0]} {ty(c[1])} {expr(c[2])})')
            else:
                out.append(f'(local {c[0]} {expr(c[1])})')
        elif i.data == 'changes':
            out.append(lst('changes', (expr(e) for e in i.children[0].children)))
        else:
            out.append(lst(i.data, facts(i.children[0])))
    return lst('body', out)


LEFT_FLAT = {'or_expr': '||', 'and_expr': '&&', 'elvis': '?:'}


def expr(t):
    if isinstance(t, Token):
        return str(t)
    d, c = t.data, t.children
    if d in ('true', 'false', 'null', 'it', 'before', 'after'):
        return d
    if d in LEFT_FLAT:
        acc = expr(c[0])
        for x in c[1:]:
            acc = f'({LEFT_FLAT[d]} {acc} {expr(x)})'
        return acc
    if d in ('add', 'mul'):
        acc = expr(c[0])
        for i in range(1, len(c), 2):
            acc = f'({c[i].children[0]} {acc} {expr(c[i + 1])})'
        return acc
    if d in ('eq_expr', 'rel_expr'):
        return f'({c[1].children[0]} {expr(c[0])} {expr(c[2])})'
    if d == 'is_check':
        return f'(is {expr(c[0])} {path(c[1], ".")})'
    if d == 'implies':
        return f'(=> {expr(c[0])} {expr(c[1])})'
    if d == 'when_expr':
        return f'(when {expr(c[0])} {expr(c[1])})'
    if d == 'not':
        return f'(! {expr(c[0])})'
    if d == 'neg':
        return f'(neg {expr(c[0])})'
    if d == 'if_expr':
        return f'(if {expr(c[0])} {expr(c[1])} {expr(c[2])})'
    if d == 'get':
        return f'(. {expr(c[0])} {c[1]})'
    if d == 'safe_get':
        return f'(?. {expr(c[0])} {c[1]})'
    if d == 'index':
        return f'([] {expr(c[0])} {expr(c[1])})'
    if d == 'call':
        return lst('call', [expr(c[0])] + [expr(a) for a in c[1].children])
    if d == 'trailing_lambda':
        return f'(trailing {expr(c[0])} {expr(c[1])})'
    if d == 'lambda':
        if len(c) == 2:
            return f'(lambda ({" ".join(str(n) for n in c[0].children)}) {expr(c[1])})'
        return f'(lambda {expr(c[0])})'
    raise ValueError(d)


def dump(p):
    try:
        tree, amb = usefparse.check(p)
    except Exception:
        return 'REJECT\n'
    if amb:
        return 'REJECT\n'
    return file(tree)


if __name__ == '__main__':
    for p in sys.argv[1:]:
        open(os.path.splitext(p)[0] + '.tree', 'w').write(dump(p))
