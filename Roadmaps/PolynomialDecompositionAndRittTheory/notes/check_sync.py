# Check of 5.1: descent at non-coprime degrees. Run: python3 -I check_sync.py
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def comp(g, h):
    r, pw = [0], [1]
    for c in g:
        t = [c * x for x in pw]
        r = [(r[i] if i < len(r) else 0) + (t[i] if i < len(t) else 0)
             for i in range(max(len(r), len(t)))]
        pw = mul(pw, h)
    return r
P = [1, 0, 1]                      # x^2 + 1
G, A, H = mul(P, P), [0, 0, 1], [0, 0, 1]
B = comp(P, [0, 0, 1])             # P(x^2) = x^4 + 1
m, n, r = 4, 2, 0
assert r + n * (len(P) - 1) == m and len(B) - 1 == m and n < m and 1 < n
assert comp(G, A) == comp(H, B) == mul(B, B)
print("G o A = H o B =", comp(G, A), "deg B =", len(B) - 1, "gcd(m, n) = 2")
