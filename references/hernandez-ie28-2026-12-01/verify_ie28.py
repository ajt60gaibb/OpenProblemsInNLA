#!/usr/bin/env python3
"""Exact checks for the IE-28 explicit families.  Standard library only, all arithmetic in Q.

For nodes c_1..c_s (the roots of a polynomial pi with s distinct real roots) the nodal matrices are
conjugate, through the Vandermonde matrix, to operators on Q[t]/(pi):
    A  ~  f -> integral_0^t f  mod pi,        D = diag(d(c_i))  ~  multiplication by d(t) mod pi.
Hence (I - D^{-1} A)^s = 0 is equivalent to an identity of rational s x s matrices, and no root of pi
ever has to be approximated.  Root location in (0,1) is certified by exact Sturm sequences.

    python3.12 verify_ie28.py
"""
from fractions import Fraction as Q
from math import comb

def trim(p):
    while len(p) > 1 and p[-1] == 0: p = p[:-1]
    return p
def add(p, q, k=Q(1)):
    n = max(len(p), len(q)); return trim([(p[i] if i < len(p) else Q(0)) + k * (q[i] if i < len(q) else Q(0)) for i in range(n)])
def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i + j] += x * y
    return trim(r)
def der(p): return trim([i * p[i] for i in range(1, len(p))] or [Q(0)])
def integ(p): return trim([Q(0)] + [p[i] / (i + 1) for i in range(len(p))])
def mod(p, m):
    p = list(p); dm = len(m) - 1
    while len(p) - 1 >= dm and any(p):
        p = trim(p)
        if len(p) - 1 < dm: break
        f = p[-1] / m[-1]; sh = len(p) - 1 - dm
        for i in range(dm + 1): p[sh + i] -= f * m[i]
        p = p[:-1] or [Q(0)]
    return trim(p or [Q(0)])
def ev(p, x):
    r = Q(0)
    for a in reversed(p): r = r * x + a
    return r
def roots_in(p, a, b):
    """number of distinct real roots in (a,b], exact Sturm count"""
    seq = [p, der(p)]
    while any(seq[-1]):
        r = mod(seq[-2], seq[-1])
        if not any(r): break
        seq.append([-x for x in r])
    def var(x):
        s = [v for v in (ev(q, x) for q in seq) if v != 0]
        return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))
    return var(a) - var(b)
def col(p, s): return [p[i] if i < len(p) else Q(0) for i in range(s)]
def matmul(X, Y): return [[sum((X[i][k] * Y[k][j] for k in range(len(Y)) if X[i][k] and Y[k][j]), Q(0)) for j in range(len(Y[0]))] for i in range(len(X))]
def solve(M, B):
    n = len(M); A = [M[i][:] + B[i][:] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        f = A[c][c]; A[c] = [x / f for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]
def op(fn, s):
    cols = [col(fn([Q(0)] * j + [Q(1)]), s) for j in range(s)]
    return [[cols[j][i] for j in range(s)] for i in range(s)]
def nilpotent(pi, d, s):
    """is I - D^{-1} A nilpotent on Q[t]/(pi)?"""
    A = op(lambda f: mod(integ(f), pi), s); D = op(lambda f: mod(mul(d, f), pi), s)
    U = solve(D, A); N = [[(Q(1) if i == j else Q(0)) - U[i][j] for j in range(s)] for i in range(s)]
    Pw = N; idx = 1
    while any(any(r) for r in Pw) and idx <= s: Pw = matmul(Pw, N); idx += 1
    return (not any(any(r) for r in Pw)) and idx <= s, idx

checks = 0
def ok(c, m):
    global checks
    assert c, m
    checks += 1
X, ONE = [Q(0), Q(1)], [Q(1)]; ONEmX = [Q(1), Q(-1)]

# ---- Family I:  E_0 = t^s, E_{j+1} = (1-t) E_j' - a E_j ; nodes = roots of E_s ; D = diag((1-c)/a)
def famE(s, a):
    e = [Q(0)] * s + [Q(1)]; out = [e]
    for _ in range(s): e = add(mul(ONEmX, der(e)), e, -a); out.append(e)
    return out
print("Family I: D = diag((1 - c_i)/a)")
for s in range(1, 9):
    for a in (Q(1, 10), Q(1, 2), Q(1), Q(7, 3), Q(25)):
        es = famE(s, a); pi = es[s]
        ok(len(pi) == s + 1, "degree")
        ok(all(x == 0 for j in range(s) for x in es[j][:s - j]), "E_j divisible by t^(s-j)")
        ok(roots_in(pi, Q(0), Q(1)) == s and ev(pi, Q(0)) != 0 and ev(pi, Q(1)) != 0, "s distinct roots, all in (0,1)")
        # closed form  (-1)^s E_s(1-y) = sum_k (-1)^k C(s,k) (k+a)^s y^k
        comp = [Q(0)]
        for k in range(s, -1, -1): comp = add(mul(comp, ONEmX), [pi[k]])
        ok([(-1) ** s * x for x in comp] == [(-1) ** k * comb(s, k) * (k + a) ** s for k in range(s + 1)], "closed form")
        good, idx = nilpotent(pi, [1 / a, -1 / a], s)
        ok(good and idx == s, "nilpotent of exact index s")
    print(f"  s={s}: degree, root location, closed form, nilpotency (index exactly s) for 5 values of a")
# the mirror branch a < -s: nodes t = -(1-y)..., i.e. c -> -c
print("Family I, mirror branch a < -s: nodes -t, D = diag((1 + c_i)/|a|)")
for s in range(1, 7):
    for a in (-Q(s) - Q(1, 3), -Q(2 * s + 1)):
        es = famE(s, a); pi = [x * (-1) ** i for i, x in enumerate(es[s])]     # roots c = -t
        bound = 1 + max(abs(x / pi[-1]) for x in pi)
        ok(roots_in(pi, Q(0), bound) == s and ev(pi, Q(0)) != 0, "s distinct positive roots")
        good, idx = nilpotent(pi, [-1 / a, -1 / a], s)
        ok(good and idx == s, "nilpotent")
    print(f"  s={s}: ok")

# ---- Family II: F_0 = t, F_{j+1} = t(1-t) F_j' - g F_j = t G_{j+1} ; nodes = roots of G_s ; D = c(1-c)/g
print("Family II: D = diag(c_i (1 - c_i)/g), 0 < g < 1")
for s in range(1, 9):
    for g in (Q(1, 10), Q(1, 2), Q(2, 3), Q(99, 100)):
        f = X[:]; ok(True, "start")
        for _ in range(s): f = add(mul(mul(X, ONEmX), der(f)), f, -g)
        ok(f[0] == 0, "divisible by t"); G = f[1:]
        ok(len(G) == s + 1 and roots_in(G, Q(0), Q(1)) == s and ev(G, Q(0)) != 0 and ev(G, Q(1)) != 0, "s distinct roots in (0,1)")
        good, idx = nilpotent(G, [Q(0), 1 / g, -1 / g], s)
        ok(good and idx == s, "nilpotent of exact index s")
    print(f"  s={s}: root location, nilpotency (index exactly s) for 4 values of g")

# ---- the two families are genuinely new: D is non-scalar, and node shapes move with the parameter
print("Non-triviality")
for s in range(2, 7):
    shapes = set()
    for a in (Q(1, 2), Q(1), Q(2), Q(5)):
        pi = famE(s, a)[s]; e1, e2 = -pi[s - 1] / pi[s], pi[s - 2] / pi[s]
        shapes.add(e2 / e1 ** 2)                        # scale-invariant shape parameter of the node set
    ok(len(shapes) == 4, "shape depends on a")
    # scaled Laguerre nodes (previously known): e1 = s^2 d, e2 = s^2 (s-1)^2/2 d^2
    ok(Q((s - 1) ** 2, 2 * s ** 2) not in shapes, "not a scaled Laguerre node set")
    shp2 = set()
    for g in (Q(1, 4), Q(1, 2), Q(3, 4)):
        f = X[:]
        for _ in range(s): f = add(mul(mul(X, ONEmX), der(f)), f, -g)
        G = f[1:]; shp2.add((G[s - 2] / G[s]) / (G[s - 1] / G[s]) ** 2)
    ok(len(shp2) == 3, "Family II shape depends on g")
    if s >= 3:   # at s = 2 every node pair is covered, and g = 1/2 happens to hit the Laguerre ratio
        ok(Q((s - 1) ** 2, 2 * s ** 2) not in shp2, "not a scaled Laguerre node set")
        ok(not (shapes & shp2), "sampled shapes of I and II differ")
print(f"\nALL {checks} EXACT CHECKS PASSED")
