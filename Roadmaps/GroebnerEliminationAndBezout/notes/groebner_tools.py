"""Small helpers for the numerical checks of the GroebnerEliminationAndBezout draft (sympy)."""
from itertools import product
from sympy import groebner, Poly, expand

def lead_monomials(G, gens, order):
    return [Poly(g, *gens).monoms(order=order)[0] for g in G.exprs]

def divides(a, b):
    return all(x <= y for x, y in zip(a, b))

def standard_monomials(ideal, gens, order='grevlex', maxdeg=40):
    """Exponents of total degree <= maxdeg divisible by no leading monomial of the reduced basis."""
    G = groebner(ideal, *gens, order=order)
    if list(G.exprs) == [1]:
        return G, []
    L = lead_monomials(G, gens, order)
    out = []
    for e in product(range(maxdeg + 1), repeat=len(gens)):
        if sum(e) <= maxdeg and not any(divides(l, e) for l in L):
            out.append(e)
    return G, out

def hilbert_function(ideal, gens, smax):
    """HF(s) = number of standard monomials of degree s (homogeneous ideal, grevlex)."""
    G, std = standard_monomials(ideal, gens, 'grevlex', smax)
    return [sum(1 for e in std if sum(e) == s) for s in range(smax + 1)]

def quotient_dim(ideal, gens, maxdeg=40):
    G, std = standard_monomials(ideal, gens, 'grevlex', maxdeg)
    assert all(sum(e) < maxdeg for e in std), "quotient not finite up to maxdeg"
    return len(std)

def local_multiplicity(ideal, gens, point, N=12):
    """dim K[x]/(I + m_p^N) for large N: the multiplicity of an isolated point p."""
    shifted = [v - c for v, c in zip(gens, point)]
    mpow = [expand(_mono(shifted, e)) for e in product(range(N + 1), repeat=len(gens))
            if sum(e) == N]
    return quotient_dim(list(ideal) + mpow, gens, N + 2)

def _mono(vs, e):
    r = 1
    for v, k in zip(vs, e):
        r *= v ** k
    return r
