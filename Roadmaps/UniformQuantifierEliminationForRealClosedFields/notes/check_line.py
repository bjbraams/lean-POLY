"""Checks for Layer 1: realizability of sign conditions on the line (BPR Lemma 2.75) and its
Tarski-query form, with exact arithmetic in sympy over the real algebraic numbers."""
import itertools
import sympy as sp

X = sp.symbols('X')

def sgn(v):
    v = sp.nsimplify(v) if not isinstance(v, sp.Basic) else v
    return int(sp.sign(sp.simplify(v)))

def real_roots(p):
    p = sp.Poly(p, X)
    if p.is_zero:
        return []
    return sorted(set(sp.real_roots(p)), key=lambda r: float(r))

def sample_product(Q):
    nz = [q for q in Q if sp.Poly(q, X).is_zero is False]
    return sp.prod(nz) if nz else sp.Integer(1)

def signs_at(Q, x):
    return tuple(sgn(sp.Poly(q, X).eval(x)) for q in Q)

def lc_signs(Q, at_minus=False):
    out = []
    for q in Q:
        p = sp.Poly(q, X)
        if p.is_zero:
            out.append(0); continue
        lc = p.LC() * ((-1) ** p.degree() if at_minus else 1)
        out.append(sgn(lc))
    return tuple(out)

def realized_bruteforce(Q):
    """All realized sign conditions: sample roots of the family and midpoints and far points."""
    pts = set()
    for q in Q:
        pts |= set(real_roots(q))
    pts = sorted(pts, key=float)
    samples = list(pts)
    if pts:
        samples += [(a + b) / 2 for a, b in zip(pts, pts[1:])]
        samples += [pts[0] - 1, pts[-1] + 1]
    else:
        samples += [sp.Integer(0)]
    return {signs_at(Q, s) for s in samples}

def realized_lemma275(Q, with_infinity=True, with_derivative=True):
    C = sample_product(Q)
    G = sp.expand(C * sp.diff(C, X)) if with_derivative else C
    out = {signs_at(Q, r) for r in real_roots(G)}
    if with_infinity:
        out.add(lc_signs(Q)); out.add(lc_signs(Q, True))
    return out

def tarski_query(P, q):
    return sum(sgn(sp.Poly(q, X).eval(r)) for r in real_roots(P))

M1 = sp.Matrix([[1, 1, 1], [0, 1, -1], [0, 1, 1]])  # rows e = 0,1,2; columns sign 0,+,-

def counts_by_queries(P, Q):
    s = len(Q)
    M = M1
    for _ in range(s - 1):
        M = sp.kronecker_product(M, M1)
    es = list(itertools.product(range(3), repeat=s))
    taq = sp.Matrix([tarski_query(P, sp.prod([Q[j] ** e[j] for j in range(s)])) for e in es])
    c = M.inv() * taq
    sig = list(itertools.product([0, 1, -1], repeat=s))
    return {sig[i]: c[i] for i in range(len(sig))}

cases = {
    'X^2-2': [X**2 - 2],
    '(X, X-1)': [X, X - 1],
    'constant 3': [sp.Integer(3)],
    '(0, X)': [sp.Integer(0), X],
    '(X^2+1, X^3-X)': [X**2 + 1, X**3 - X],
    '((X-1)^2, X-2)': [(X - 1)**2, X - 2],
}
for name, Q in cases.items():
    bf = realized_bruteforce(Q)
    lm = realized_lemma275(Q)
    print(name, 'brute force =', sorted(bf), '| Lemma 2.75 =', sorted(lm), '| equal:', bf == lm)
    no_inf = realized_lemma275(Q, with_infinity=False)
    no_der = realized_lemma275(Q, with_derivative=False)
    print('   without +-infinity clauses:', sorted(no_inf), 'misses', sorted(bf - no_inf))
    print('   roots of C only (no C\'):', sorted(no_der), 'misses', sorted(bf - no_der))
    C = sample_product(Q); G = sp.expand(C * sp.diff(C, X))
    if not sp.Poly(G, X).is_zero:
        cnt = counts_by_queries(G, Q)
        pos = {k for k, v in cnt.items() if v > 0}
        direct = {signs_at(Q, r) for r in real_roots(G)}
        print('   Tarski-query counts positive exactly at root sign conditions:', pos == direct,
              {k: v for k, v in cnt.items() if v != 0})
    else:
        print('   C*C\' = 0: root clause empty (roots of the zero polynomial)')
# empty family
print('empty family: unique sign condition () realized; +-infinity clauses hold vacuously:',
      lc_signs([]) == () and lc_signs([], True) == ())
