#!/usr/bin/env python3
"""Exact checks for the MI-09 dimension-two theorem and the n >= 3 lower bound.

Standard library only.  Every check is an identity of polynomials with rational coefficients or an
inequality between rational numbers; no floating-point value is ever used in a decision.

    python3.12 verify_mi09.py
"""
from fractions import Fraction as Q
from math import isqrt

# ----------------------------------------------------------------- sparse polynomials over Q
class P:
    """Polynomial: dict {tuple of (var, exponent) sorted: coefficient}."""
    def __init__(self, d=None):
        self.d = {k: v for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def c(x): return P({(): Q(x)})
    @staticmethod
    def v(n): return P({((n, 1),): Q(1)})
    def __add__(s, o):
        o = o if isinstance(o, P) else P.c(o); r = dict(s.d)
        for k, v in o.d.items(): r[k] = r.get(k, 0) + v
        return P(r)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s + (-(o if isinstance(o, P) else P.c(o)))
    def __rsub__(s, o): return P.c(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, P) else P.c(o); r = {}
        for k1, v1 in s.d.items():
            for k2, v2 in o.d.items():
                m = dict(k1)
                for n, e in k2: m[n] = m.get(n, 0) + e
                k = tuple(sorted(m.items())); r[k] = r.get(k, 0) + v1 * v2
        return P(r)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = P.c(1)
        for _ in range(n): r = r * s
        return r
    def zero(s): return not s.d
    def subs_pow(s, name, power, repl):
        """replace name**power by repl (used for relations such as b^2 = 1 - h^2)"""
        cur = s
        while True:
            out, changed = P(), False
            for k, v in cur.d.items():
                m = dict(k); e = m.get(name, 0)
                if e >= power:
                    m[name] = e - power
                    if m[name] == 0: del m[name]
                    out = out + P({tuple(sorted(m.items())): v}) * repl; changed = True
                else: out = out + P({k: v})
            cur = out
            if not changed: return cur

def V(names): return [P.v(n) for n in names.split()]
checks = 0
def ok(cond, msg):
    global checks
    assert cond, msg
    checks += 1
    print("  ok  ", msg)

def mm(A, B): return [[sum((A[i][k] * B[k][j] for k in range(len(B))), P()) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def madd(A, B): return [[x + y for x, y in zip(r, s)] for r, s in zip(A, B)]
def outer(u, v): return [[x * y for y in v] for x in u]
def eq(A, B): return all((x - y).zero() for r, s in zip(A, B) for x, y in zip(r, s))
def diag(*d): return [[d[i] if i == j else P() for j in range(len(d))] for i in range(len(d))]

print("1. Key identity (Lemma 3)")
a, b, beta, de, y1, y2 = V("a b beta de y1 y2")     # a=|t11|^2, b=|t22|^2, beta=|t12|^2+|t21|^2, de=|det T|
tau2 = a + b + beta + 2 * de                         # ||T||_1^2
ts1 = a + (beta + 2 * de) * Q(1, 2)                  # ||T||_1 s_1
ts2 = b + (beta + 2 * de) * Q(1, 2)                  # ||T||_1 s_2
ok((ts1 + ts2 - tau2).zero(), "s1 + s2 = ||T||_1")
F = y1 ** 2 * a + y2 ** 2 * b + y1 * y2 * (beta + 2 * de)
ok((F - y1 * ((ts1 - ts2) * y1 + 2 * ts2 * y2) - (y1 - y2) ** 2 * b).zero(),
   "||Y^(1/2) T Y^(1/2)||_1^2 = y1((t s1 - t s2) y1 + 2 t s2 y2) + (y1-y2)^2 |t22|^2")

print("2. Two-by-two modulus and phase formulas (Lemma 1)")
r = [[P.v(f"x{i}{j}") for j in range(2)] for i in range(2)]
G = mm(tr(r), r); trG = G[0][0] + G[1][1]; detX = r[0][0] * r[1][1] - r[0][1] * r[1][0]
CH = madd(mm(G, G), [[-(trG) * G[i][j] + (detX * detX if i == j else P()) for j in range(2)] for i in range(2)])
ok(eq(CH, diag(P(), P())), "Cayley-Hamilton: G^2 = (tr G) G - (det X)^2 I")
adj = [[r[1][1], -r[0][1]], [-r[1][0], r[0][0]]]
ok(eq(madd(mm(r, tr(r)), mm(tr(adj), adj)), diag(trG, trG)), "X X^T + adj(X)^T adj(X) = ||X||_F^2 I")

print("3. Extremal pair (Section 5)")
q, h, bb = V("q h b"); s, t = q - h, q + h
u1, v1, u2, v2 = [s, bb], [-s, bb], [t, -bb], [t, bb]
T1, T2 = outer(u1, v1), outer(u2, v2)
for X, u, v in ((T1, u1, v1), (T2, u2, v2)):
    nn = u[0] * u[0] + u[1] * u[1]
    ok((nn - v[0] * v[0] - v[1] * v[1]).zero(), "balanced rank-one factor |u| = |v|")
    ok(eq(mm(tr(X), X), mm(outer(v, v), outer(v, v))), "X^T X = (v v^T)^2")
    ok(eq(mm(X, tr(X)), mm(outer(u, u), outer(u, u))), "X X^T = (u u^T)^2")
D2 = madd(madd(outer(u1, u1), outer(v1, v1)), madd(outer(u2, u2), outer(v2, v2)))   # = 2 D
ok(eq(D2, diag(4 * (q ** 2 + h ** 2), 4 * bb ** 2)), "S(A1)+S(A2) = 2 diag(q^2+h^2, b^2)")
T = madd(T1, T2)
ok(eq(T, [[4 * h * q, 2 * q * bb], [-2 * q * bb, P()]]), "A1 + A2 = [[4hq, 2qb], [-2qb, 0]]")
red = lambda p: p.subs_pow("b", 2, 1 - h * h)
dd = 4 * q ** 2 * bb ** 2                                    # |det T|
fro = sum((x * x for rr in T for x in rr), P())
ok(red(fro + 2 * dd - 16 * q ** 2).zero(), "||T||_1 = 4q   (with h^2+b^2=1)")
M = madd(madd(mm(tr(T), T), mm(T, tr(T))), diag(2 * dd, 2 * dd))     # = 2 ||T||_1 S(T) = 8 q S(T)
Mw = diag(16 * q ** 2 * (1 + h ** 2), 16 * q ** 2 * bb ** 2)
ok(all(red(x - y).zero() for rr, ss in zip(M, Mw) for x, y in zip(rr, ss)), "S(T) = 2q diag(1+h^2, b^2)")

print("4. Frobenius case p = 2")
R, S = V("R S")
N = lambda x: 1 + 2 * x - 2 * x ** 3 + x ** 4
K = lambda x: 1 + 2 * x - x ** 2
H = R ** 3 - 3 * R ** 2 - R + 1
Qc = (1 - S) * (1 - R) ** 2 + 2 * S * R ** 2 + K(R) * S * (1 - S)
ok((N(R) * K(S) - N(S) * K(R) - (S - R) ** 2 * Qc + 2 * S * (R - S) * (S - 1) * H).zero(),
   "max certificate N(r0)K(s) - N(s)K(r0) = (s-r0)^2 Q(s) mod (r0^3-3r0^2-r0+1), Q >= 0")
cof = R**9 - 3*R**8 - 12*R**7 + 54*R**6 - 52*R**5 - 30*R**4 + 46*R**3 + 8*R**2 - 7*R - 1
ok((N(R)**3 + 16*N(R)**2*K(R) - 8*N(R)*K(R)**2 - 10*K(R)**3 - cof * H).zero(),
   "c_2(m,2)^2 is the positive root of x^3 + 16 x^2 - 8 x - 10")
f = lambda x: x**3 + 16*x**2 - 8*x - 10
lo, hi = Q(1), Q(2)
for _ in range(120):
    mid = (lo + hi) / 2
    (lo, hi) = (mid, hi) if f(mid) < 0 else (lo, mid)
ok(Q(1036117, 10**6) < lo and hi < Q(1036118, 10**6), "1.036117 < c_2(m,2)^2 < 1.036118 (bisection in Q)")

print("5. Consistency with the known operator-norm value (p -> infinity)")
# v(P) = 1-2P gives  c_inf^2 = max (1+P)^2 (1-2P)/(1-P)^2 ; check the critical value in Q(sqrt 3)
class S3:
    def __init__(s, x, y=0): s.x, s.y = Q(x), Q(y)
    def __add__(s, o): o = o if isinstance(o, S3) else S3(o); return S3(s.x + o.x, s.y + o.y)
    def __sub__(s, o): o = o if isinstance(o, S3) else S3(o); return S3(s.x - o.x, s.y - o.y)
    def __mul__(s, o): o = o if isinstance(o, S3) else S3(o); return S3(s.x*o.x + 3*s.y*o.y, s.x*o.y + s.y*o.x)
    def inv(s): n = s.x**2 - 3*s.y**2; return S3(s.x/n, -s.y/n)
Pm = S3(2, -1); one = S3(1)
val = (one + Pm) * (one + Pm) * (one - Pm * S3(2)) * ((one - Pm) * (one - Pm)).inv()
ok((val.x, val.y) == (Q(-9), Q(6)), "P = 2-sqrt3 gives 6 sqrt3 - 9, Colbrook's constant squared")

print("6. n >= 3 lower bound (Section 6)")
A = P.v("A"); O = P()
u, v, w, z = [A, P.c(1), O], [O, P.c(1), A], [A, P.c(-1), O], [O, P.c(1), -A]
for x, y in ((u, v), (w, z)):
    ok((sum((i*i for i in x), P()) - sum((i*i for i in y), P())).zero(), "balanced factors")
D2 = madd(madd(outer(u, u), outer(v, v)), madd(outer(w, w), outer(z, z)))
ok(eq(D2, diag(2*A**2, P.c(4), 2*A**2)), "S(X)+S(Y) = diag(a^2, 2, a^2)")
T = madd(outer(u, v), outer(w, z))
ok(eq(T, [[O, 2*A, O], [O, O, 2*A], [O, O, O]]), "X + Y = 2a J_3")
ok(eq(mm(tr(T), T), diag(O, 4*A**2, 4*A**2)) and eq(mm(T, tr(T)), diag(4*A**2, 4*A**2, O)), "S(X+Y) = a diag(1, 2, 1)")

print("7. Rigorous rational enclosures of c_p(m,2) for integer p")
def sqrt_dn(x, d=10**12): return Q(isqrt(x.numerator * d * d // x.denominator), d)
def root_dn(x, n, d=10**12):                                # floor of x^(1/n) on the grid 1/d
    lo, hi = 0, 2 * d
    while hi - lo > 1:
        m = (lo + hi) // 2
        if Q(m, d) ** n <= x: lo = m
        else: hi = m
    return Q(lo, d)
def Phi_pow(r, p):                                          # Phi(r)^(2p), an exact rational number
    u = r ** p
    return (1 + u) ** (p - 2) * ((1 + r - u) ** p + u) ** 2 / (1 + 2 * r - u) ** p
def upper(p, n):
    """sup over [0,1] of Phi^(2p) by exact interval evaluation on n cells, p >= 2 integer"""
    best = Q(0)
    for i in range(n):
        l, hh = Q(i, n), Q(i + 1, n); ul, uh = l ** p, hh ** p
        # r - r^p over the cell: enclosure by endpoint values and the derivative bound |1 - p r^(p-1)|
        c = (l + hh) / 2; slope = max(abs(1 - p * l ** (p - 1)), abs(1 - p * hh ** (p - 1)))
        gmax = c - c ** p + slope * (hh - l) / 2; gmin = c - c ** p - slope * (hh - l) / 2
        kmin = 1 + l + gmin
        val = (1 + uh) ** (p - 2) * ((1 + gmax) ** p + uh) ** 2 / kmin ** p
        best = max(best, val)
    return best
for p, n in ((2, 4000), (3, 3000), (4, 2500)):
    grid = max((Q(i, 2000) for i in range(2001)), key=lambda r: Phi_pow(r, p))
    L, U = root_dn(Phi_pow(grid, p), 2 * p), root_dn(upper(p, n), 2 * p) + Q(1, 10**12)
    ok(L < U and U - L < Q(3, 1000), f"p={p}:  {str(L.numerator*10**6//L.denominator)}e-6 <= c_p(m,2) <= {str(U.numerator*10**6//U.denominator + 1)}e-6")

print(f"\nALL {checks} EXACT CHECKS PASSED")
