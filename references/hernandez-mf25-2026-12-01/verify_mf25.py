#!/usr/bin/env python3
"""Exact finite checks of the MF-25 asymptotic construction (standard library only).

The all-budget theorem is proved in SOLUTION.md and in Proof.lean.  This script is an independent
replay of the construction at small sizes.  It uses rational arithmetic and arithmetic modulo one
prime; no floating-point number takes part in any pass/fail decision.

For each pair (r, q), with a = q^2, K = r^2 + r + 1, D = 7*2^r - 3r - 6 and n = a(K a + D):

 1. runs the straight-line program at the base parameter over Q, counting every nonscalar product,
    and checks that the output is exactly x^n and that the count is at most cost(r, q);
 2. runs it at random rational parameters and checks that the output is monic of degree exactly n;
 3. checks that the differential of the output at the base parameter has rank n, by exhibiting n
    tangent vectors that are linearly independent modulo a prime at a rational eps whose
    denominator is prime to it (independence mod p implies independence over Q);
 4. compares the closed-form tangent vectors used in step 3 with the linear term of the program
    itself, computed with dual numbers over Q (random directions).

It also checks the closed form of D and of cost(r, q), and prints the resulting lower bounds.
"""

from fractions import Fraction
from math import isqrt
import random
import sys

P = (1 << 61) - 1
EPS = Fraction(1, 1000003)


def fail(message):
    raise SystemExit("FAILED: " + message)


def Ds(r):
    value = 1
    for s in range(r):
        value = 2 * value + 3 * (s + 1)
    return value


def cost(r, q):
    return ((r + 2) * q * q + (r + 2) * (3 * q + 3)
            + 2 * (3 * r * (r + 1) + 3 * r + 1 + r) + Ds(r))


# ---------------------------------------------------------------- sparse polynomials (dict)

def add(f, g, c=1):
    h = dict(f)
    for e, x in g.items():
        v = h.get(e, 0) + c * x
        if v:
            h[e] = v
        else:
            h.pop(e, None)
    return h


def mul(f, g):
    h = {}
    for i, x in f.items():
        for j, y in g.items():
            h[i + j] = h.get(i + j, 0) + x * y
    return {e: x for e, x in h.items() if x}


def lin(pairs):
    h = {}
    for c, f in pairs:
        if c:
            h = add(h, f, c)
    return h


def deg(f):
    return max(f) if f else -1


# ---------------------------------------------------------------- the straight-line program

class Machine:
    """Counts nonscalar products; linear combinations are free."""

    def __init__(self):
        self.count = 0

    def product(self, f, g):
        self.count += 1
        return mul(f, g)


def run(r, q, par, eps):
    """par(kind, stage, block, index) -> rational.  Returns (output, number of products)."""
    M = Machine()
    a, K, D = q * q, r * (r + 1) + 1, Ds(r)
    N = 3 * r * (r + 1) + 3 * r + 1 + r
    x, one = {1: Fraction(1)}, {0: Fraction(1)}
    xp = [one, x]
    while len(xp) <= N + a:
        xp.append(M.product(xp[-1], x))
    w = [one, xp[a]]
    while len(w) <= N:
        w.append(M.product(w[-1], xp[a]))
    B = [xp[k] for k in range(a)]
    for s in range(r):
        V = list(B)
        for i in range(a):
            left = lin([(1, w[s + 1]), (eps, V[s * a + i])]
                       + [(par(0, s, i, k), V[k]) for k in range((s + 1) * a)])
            right = lin([(1, w[2 * (s + 1)]), (1, xp[i])]
                        + [(par(1, s, i, k), V[k]) for k in range((s + 1) * a)])
            B.append(add(M.product(left, right), w[3 * (s + 1)], -1))
    z = one
    for j in reversed(range(D)):
        z = add(M.product(xp[a], z), lin([(par(3, 0, j, k), xp[k]) for k in range(a)]))
    for i in reversed(range(a)):
        block = add(B[r * a + i], lin([(par(2, 0, i, k), B[k]) for k in range((r + 1) * a)]))
        z = add(M.product(w[K], z), block)
    # subtract the fixed base value, as r+2 geometric sums with coefficients in span{w^k}
    BB = [{(0, 1): Fraction(1)}]                        # {(power of w, power of z): coefficient}
    for s in range(r):
        left = {(s + 1, 0): Fraction(1)}
        left = add(left, BB[-1], eps)
        right = {(2 * (s + 1), 0): Fraction(1), (0, 1): Fraction(1)}
        prod = {}
        for (e1, h1), c1 in left.items():
            for (e2, h2), c2 in right.items():
                key = (e1 + e2, h1 + h2)
                prod[key] = prod.get(key, 0) + c1 * c2
        BB.append(add(prod, {(3 * (s + 1), 0): Fraction(1)}, -1))
    for h in range(r + 2):
        coeff = lin([(c, w[e]) for (e, hh), c in BB[r].items() if hh == h])
        t = M.product(w[K], xp[h])
        g = {}
        for _ in range(q):
            g = add(M.product(t, g), one)
        tq = one
        for _ in range(q):
            tq = M.product(tq, t)
        g2 = {}
        for _ in range(q):
            g2 = add(M.product(tq, g2), one)
        z = add(z, M.product(coeff, M.product(g, g2)), -1)
    return z, M.count


# ---------------------------------------------------------------- closed-form tangent vectors

def base_data(r, a, eps):
    B = [{k: Fraction(1)} for k in range(a)]
    L, R = {}, {}
    for s in range(r):
        new = []
        for i in range(a):
            L[s, i] = add({a * (s + 1): Fraction(1)}, B[s * a + i], eps)
            R[s, i] = add({2 * a * (s + 1): Fraction(1)}, {i: Fraction(1)})
            new.append(add(mul(L[s, i], R[s, i]), {3 * a * (s + 1): Fraction(1)}, -1))
        B += new
    return B, L, R


def tangent_vectors(r, q, eps):
    """Yield (parameter index, scale, vector): d out / d parameter = scale * vector."""
    a, K, D = q * q, r * (r + 1) + 1, Ds(r)
    B, L, R = base_data(r, a, eps)
    for i in range(a):
        shift = {a * K * i: Fraction(1)}
        mon = shift
        for k in range((r + 1) * a):
            yield (2, 0, i, k), Fraction(1), mul(shift, B[k])
        for s in reversed(range(r)):
            scale = eps ** (r - 1 - s)
            ml, mr = mul(mon, L[s, i]), mul(mon, R[s, i])
            for k in range((s + 1) * a):
                yield (0, s, i, k), scale, mul(mr, B[k])
                yield (1, s, i, k), scale, mul(ml, B[k])
            mon = mr
    for j in range(D):
        for k in range(a):
            yield (3, 0, j, k), Fraction(1), {a * K * a + a * j + k: Fraction(1)}


def mod_p(c):
    if c.denominator % P == 0:
        fail("denominator divisible by the prime")
    return c.numerator % P * pow(c.denominator, P - 2, P) % P


def rank_mod_p(vectors, n):
    pivots = {}
    for f in vectors:
        g = [0] * n
        for e, c in f.items():
            if e >= n:
                fail("tangent vector of degree >= n")
            g[e] = mod_p(c)
        e = n - 1
        while e >= 0:
            if g[e] == 0:
                e -= 1
                continue
            row = pivots.get(e)
            if row is None:
                inv = pow(g[e], P - 2, P)
                pivots[e] = [c * inv % P for c in g[:e + 1]]
                break
            c = g[e]
            for t in range(e + 1):
                g[t] = (g[t] - c * row[t]) % P
        if len(pivots) == n:
            break
    return len(pivots)


def check(r, q, rng):
    a, K, D = q * q, r * (r + 1) + 1, Ds(r)
    n = a * (K * a + D)
    zero = lambda *_: Fraction(0)
    out, used = run(r, q, zero, EPS)
    if out != {n: Fraction(1)}:
        fail(f"base value is not x^n at r={r}, q={q}")
    if used > cost(r, q):
        fail(f"{used} products exceed cost {cost(r, q)} at r={r}, q={q}")

    if n <= 700:
        table = {}

        def rand(*key):
            return table.setdefault(key, Fraction(rng.randint(-3, 3), rng.randint(1, 3)))

        out, used2 = run(r, q, rand, EPS)
        if deg(out) != n or out[n] != 1:
            fail(f"output is not monic of degree n at r={r}, q={q}")
        if used2 != used:
            fail("the number of products depends on the parameters")

    vectors = list(tangent_vectors(r, q, EPS))
    rank = rank_mod_p((v for _, _, v in vectors), n)
    if rank != n:
        fail(f"rank {rank} < {n} at r={r}, q={q}")

    # step 4: the linear term of t -> out(t*eta) from the program itself, for random directions.
    # out(t*eta) is a polynomial in t; its linear term is recovered exactly by interpolation.
    directions = 0
    if n <= 120:
        # the t-degree doubles with each stage, so deg_t <= 2^(r+1) with the block terms included
        T = 2 ** (r + 1)
        for _ in range(3):
            eta = {}
            for key, _, _ in vectors:
                if rng.random() < 0.2:
                    eta[key] = Fraction(rng.randint(-4, 4))
            values = [run(r, q, lambda *key: t * eta.get(key, Fraction(0)), EPS)[0]
                      for t in range(T + 1)]
            # Lagrange: derivative at t=0 of the interpolating polynomial on nodes 0..T
            derivative = {}
            for t0 in range(T + 1):
                if t0 == 0:
                    c = -sum(Fraction(1, t) for t in range(1, T + 1))
                else:
                    c = Fraction(1, t0)
                    for t in range(1, T + 1):
                        if t != t0:
                            c *= Fraction(t, t - t0)
                derivative = add(derivative, values[t0], c)
            expected = lin([(eta.get(key, Fraction(0)) * scale, v) for key, scale, v in vectors])
            if derivative != expected:
                fail(f"tangent formula mismatch at r={r}, q={q}")
            directions += 1
    print(f"r={r} q={q}: degree n={n:5d}, products used={used:4d} <= cost={cost(r, q):4d}, "
          f"rank={rank} of {n}, derivative directions compared={directions}")


def main():
    for r in range(60):
        if Ds(r) != 7 * 2 ** r - 3 * r - 6:
            fail("closed form of Ds")
    rng = random.Random(20261130)
    for r, q in ((0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1), (3, 2), (0, 3)):
        check(r, q, rng)
    print("\nBest guaranteed ratio (r^2+r+1) q^4 / m^2 with cost(r,q) <= m, exact integers:")
    for exponent in range(4, 41, 4):
        m = 10 ** exponent
        best = (0, 0, 0)
        for r in range(0, 4 * exponent + 4):
            lo, hi = 0, isqrt(m) + 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if cost(r, mid) <= m:
                    lo = mid
                else:
                    hi = mid - 1
            if lo:
                best = max(best, ((r * r + r + 1) * lo ** 4, r, lo))
        ratio = best[0] * 10000 // (m * m)
        print(f"  m=10^{exponent:<2d}  r={best[1]:3d}  d(m)/m^2 >= {ratio // 10000}.{ratio % 10000:04d}")
    print("\nAll exact checks passed.")


if __name__ == "__main__":
    if sys.flags.optimize:
        fail("run without -O")
    main()
