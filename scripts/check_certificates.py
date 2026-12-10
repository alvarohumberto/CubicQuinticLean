"""Independent check of every `ring` / `linear_combination` step in CubicQuintic/*.lean with SymPy.
It parses the Lean source, unfolds the definitions of Basic.lean and Weierstrass.lean, and checks
   goal.lhs - goal.rhs - Σ cᵢ (hᵢ.lhs - hᵢ.rhs) = 0   (linear_combination)
   goal.lhs - goal.rhs = 0                            (ring)
Theorems proved by other means (calculus, inequalities, rewriting) are reported as skipped."""
import re, glob, sys, sympy as sp

root = sys.argv[1] if len(sys.argv) > 1 else '.'
def tosym(e):
    e = e.replace('^', '**').replace('₁', '1').replace('₂', '2').replace('₃', '3').replace('₀', '0')
    for g, n in [('α', 'al'), ('β', 'be'), ('γ', 'ga'), ('ρ', 'rho')]:
        e = e.replace(g, n)
    e = re.sub(r'\|([^|]*)\|', r'Abs(\1)', e).replace(' : Cubic ℝ', '')
    return e

defs = {}
for f in sorted(glob.glob(f'{root}/CubicQuintic/*.lean')):
    for m in re.finditer(r'^def (\w+) \(([^)]*)\) : ℝ :=\s*\n?\s*(.*?)(?=\n\n|\n/--|\nend)', open(f).read(), re.M | re.S):
        name, args, body = m.group(1), m.group(2).split(':')[0].split(), ' '.join(m.group(3).split())
        defs[name] = ([tosym(a) for a in args], tosym(body))

def split_top(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([⟨': depth += 1
        if ch in ')]⟩': depth -= 1
        if ch == ',' and depth == 0: out.append(cur); cur = ''
        else: cur += ch
    return out + [cur]

def cubic_discr(expr):
    # (energyCubic a b c C).discr and (⟨a, b, c, d⟩ : Cubic ℝ).discr  ->  Mathlib's Cubic.discr formula
    expr = re.sub(r'energyCubic (\w+) (\w+) (\w+) (\w+)', r'⟨-\3 / 3, -\2 / 2, -\1, 2 * \4⟩', expr)
    while '⟨' in expr:
        i = expr.index('⟨'); d = 0
        for j in range(i, len(expr)):
            d += expr[j] == '⟨'; d -= expr[j] == '⟩'
            if d == 0: break
        a, b, c, dd = ['(' + t.strip() + ')' for t in split_top(expr[i + 1:j])]
        k = expr.index('.discr', j)
        lo = expr.rindex('(', 0, i)
        formula = f'({b}**2*{c}**2 - 4*{a}*{c}**3 - 4*{b}**3*{dd} - 27*{a}**2*{dd}**2 + 18*{a}*{b}*{c}*{dd})'
        expr = expr[:lo] + formula + expr[k + len('.discr'):]
    return expr

def read_args(expr, pos, n):
    """Read n application arguments (identifiers, numerals or balanced parentheses) starting at pos."""
    toks = []
    while len(toks) < n:
        while pos < len(expr) and expr[pos] == ' ': pos += 1
        if pos >= len(expr): return None, pos
        if expr[pos] == '(':
            d = 0
            for j in range(pos, len(expr)):
                d += expr[j] == '('; d -= expr[j] == ')'
                if d == 0: break
            toks.append(expr[pos:j + 1]); pos = j + 1
        else:
            m = re.match(r'[A-Za-z_0-9][\w.]*', expr[pos:])
            if not m: return None, pos
            toks.append(m.group(0)); pos += m.end()
    return toks, pos

def unfold(expr):
    expr = cubic_discr(expr)
    changed = True
    while changed:
        changed = False
        for name, (args, body) in defs.items():
            for m in list(re.finditer(r'\b' + name + r'\b', expr))[::-1]:
                toks, end = read_args(expr, m.end(), len(args))
                if toks is None: continue
                b = body
                for a_, t in zip(args, toks):
                    b = re.sub(r'\b' + a_ + r'\b', '(' + t + ')', b)
                expr = expr[:m.start()] + '(' + b + ')' + expr[end:]
                changed = True
                break
            if changed: break
    return expr

def S_(e):
    names = set(re.findall(r'[A-Za-z_]\w*', e)) - {'Abs'}
    return sp.sympify(e, locals={n: sp.Symbol(n) for n in names})

ok = bad = skip = 0
for f in sorted(glob.glob(f'{root}/CubicQuintic/*.lean')):
    src = open(f).read()
    for m in re.finditer(r'^theorem (\w+)(.*?):= by\n(.*?)(?=\n\n|\n/--|\nend )', src, re.M | re.S):
        name, head, proof = m.group(1), m.group(2), m.group(3)
        if 'linear_combination' not in proof and not re.search(r'^\s*ring\s*$', proof, re.M) or 'rw [' in proof or 'HasDeriv' in head or '<' in head:
            print(f'skip  {name}'); skip += 1; continue
        hyps = dict((h, unfold(tosym(' '.join(e.split())))) for h, e in re.findall(r'\((h\w*) : (.*?)\)\s*(?=\(|:\s*$|:\s*\n)', head, re.S))
        goal = head[head.rfind(') :') + 3:] if ') :' in head else head.split(':', 1)[1]
        goal = unfold(tosym(' '.join(goal.split())))
        gl, gr = goal.split(' = ') if ' = ' in goal else (goal, '0')
        diff = S_(f'({gl}) - ({gr})')
        if 'linear_combination' in proof:
            cert = unfold(tosym(' '.join(proof.split('linear_combination', 1)[1].split())))
            for hname, hexpr in hyps.items():
                l, r = hexpr.split(' = ')
                cert = re.sub(r'\b' + hname + r'\b', f'(({l}) - ({r}))', cert)
            diff -= S_(cert)
        res = sp.expand(diff) == 0
        print(('OK    ' if res else 'FAIL  ') + name); ok += res; bad += (not res)
print(f'{ok} verified, {bad} failed, {skip} skipped (not ring/linear_combination)')
sys.exit(1 if bad else 0)
