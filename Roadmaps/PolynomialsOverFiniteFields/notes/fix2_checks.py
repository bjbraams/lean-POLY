# Checks added in the fix after the second pre-review (3.4 controls; 6.1 route count).
import itertools

def info(f, q):
    """f: coefficients low->high, monic, over F_q (q prime). Returns (order, r, a):
    order = least e>=1 with X^e = 1 mod f (None if none), r = least r>=1 with X^r = a constant."""
    m = len(f) - 1
    def mulx(v):
        v = [0] + v; c = v[m]; v = v[:m]
        return [(v[i] - c * f[i]) % q for i in range(m)]
    one = [1] + [0] * (m - 1); v = one[:]; r = None; a = None; e = None
    for k in range(1, q ** m + 5):
        v = mulx(v)
        if r is None and all(x == 0 for x in v[1:]): r, a = k, v[0]
        if v == one: e = k; break
    return e, r, a

def ordk(a, q):
    if a % q == 0: return 0
    k = 1; x = a % q
    while x != 1: x = x * a % q; k += 1
    return k

print("X^2+X+2 over F3:", info([2, 1, 1], 3), "(primitive, order 8); 2X^2+2X+1 is twice it")
print("X^2+2 over F3:", info([2, 0, 1], 3), "ord((-1)^2 f(0)) =", ordk(2, 3))
print("X^3+X^2+2 over F3:", info([2, 0, 1, 1], 3), "ord((-1)^3 f(0)) =", ordk(-2, 3))
# Theorem 3.18 on all monic polynomials of degree m over F_q (q prime), with f(0) != 0 or not
for q, m in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (5, 1), (5, 2)):
    R = (q ** m - 1) // (q - 1); bad = 0; n = 0
    for c in itertools.product(range(q), repeat=m):
        f = list(c) + [1]
        e, r, a = info(f, q)
        A = ordk(((-1) ** m * f[0]) % q, q) == q - 1 if q > 2 else (f[0] % q == 1)
        prim = (e == q ** m - 1) and f[0] % q != 0
        if m == 1 and q == 2: prim = (f == [1, 1])
        rr = r if (r is not None and f[0] % q != 0) else None
        if f[0] % q == 0:
            # X | f: X^r = c mod f forces c = 0 = X^r mod X, then f | X^r; least r is m iff f = X^m
            rr = m if all(x == 0 for x in f[:m]) else 0   # sInf of the empty set is 0
            if m == 1: rr = 1
        if prim != (A and rr == R): bad += 1
        n += 1
    print(f"q={q} m={m}: {n} monic polynomials, Theorem 3.18 fails on {bad}")
# 6.1 route: number of k-dimensional affine subspaces through a (k-1)-dimensional one in F_q^n
for q, n, k in ((2, 3, 1), (2, 3, 2), (3, 2, 1), (3, 3, 2)):
    cnt = (q ** (n - k + 1) - 1) // (q - 1)
    print(f"q={q} n={n} k={k}: {cnt} subspaces V, >= q^(n-k) = {q ** (n - k)}")
