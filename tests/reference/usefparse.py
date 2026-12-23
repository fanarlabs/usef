import sys, glob
from lark import Lark, Token
from lark.lexer import Lexer

CONT_AFTER = set('&& || => == != < <= > >= + - * / ?: = , -> in !in is when ( [ { . ?. | else'.split())
# A line starting with one of these continues the line before. Binary operators
# are not here: a line that continues must end with its operator.
CONT_BEFORE = set('. ?. ) ] } -> else errors on within'.split())

class Post:
    always_accept = ('_NL', 'LT', 'GT', 'NAME', 'UNAME')
    def process(self, stream):
        toks = list(stream)
        out, stack = [], []
        def val(t): return t.value if t.type not in ('_NL',) else '\n'
        i = 0
        # first pass: brackets and generics
        res = []; tops = {}
        for idx, t in enumerate(toks):
            v = t.value
            if t.type == 'LT' or v == '<':
                prev = res[-1] if res else None
                prev2 = res[-2] if len(res) > 1 else None
                if prev is not None and ((prev.type == 'UNAME' and prev.end_pos == t.start_pos) or
                    (prev.type == 'NAME' and prev2 is not None and prev2.value in ('fn', 'lemma'))):
                    stack.append('<'); res.append(Token.new_borrow_pos('LANGLE', '<', t)); continue
            if v in ('>', '>=') and stack and stack[-1] == '<':
                stack.pop(); res.append(Token.new_borrow_pos('RANGLE', '>', t))
                if v == '>=': res.append(Token.new_borrow_pos('EQUAL', '=', t))
                continue
            if v in ('(', '[', '{'): stack.append(v)
            elif v in (')', ']', '}'):
                if stack: stack.pop()
            if t.type == '_NL':
                if res and res[-1].type == '_NL':
                    continue  # a comment line counts as a blank line
                t = Token.new_borrow_pos('_NL', '\n', t)
                tops[id(t)] = stack[-1] if stack else None
            res.append(t)
        # second pass: drop continuation newlines
        for idx, t in enumerate(res):
            if t.type == '_NL':
                prev = out[-1] if out else None
                nxt = res[idx+1] if idx+1 < len(res) else None
                if tops.get(id(t)) in ('(', '[', '<'): continue
                if prev is None or prev.type == '_NL': continue
                if prev.value in CONT_AFTER and prev.type not in ('STRING', 'RANGLE'): continue
                if nxt is None or nxt.value in CONT_BEFORE: continue
            out.append(t)
        while out and out[-1].type == '_NL': out.pop()
        return iter(out)

grammar = open(__file__.replace('usefparse.py', 'usef.lark')).read()
parser = Lark(grammar, parser='earley', lexer='basic', postlex=Post(), ambiguity='explicit', propagate_positions=True)

def check(path):
    src = open(path).read()
    tree = parser.parse(src)
    amb = list(tree.find_data('_ambig'))
    return tree, amb

if __name__ == '__main__':
    files = sys.argv[1:] or sorted(glob.glob('corpus/*.usef'))
    bad = 0
    for f in files:
        try:
            tree, amb = check(f)
            if amb:
                bad += 1
                print('AMBIGUOUS', f, len(amb))
                for a in amb[:3]:
                    print(a.pretty()[:1500])
            else:
                print('ok', f)
        except Exception as e:
            bad += 1
            print('FAIL', f, str(e)[:600])
    print('failures:', bad, 'of', len(files))
