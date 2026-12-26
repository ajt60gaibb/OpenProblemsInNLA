#!/usr/bin/env python3
"""Independent checks of the frozen TR-09 paper, using no author implementation.

Run: python3 tasks/nla-submissions/tr09-paper-review/checks.py
Requires the locally installed mpmath package. No network access or input-file access.
Exact rational checks are distinguished from approximate high-precision experiments.
The runner solves ordinary block normal equations using only T and its current factors.
The Gram matrix separates by the output coordinate; this is equivalent to the full design,
but does not exercise or count the Lean implementation's larger scalar loops.
"""

from fractions import Fraction as Q
from itertools import product
import platform
import random
import sys

import mpmath as mp


def L(d, a):
    return (1 + d * a) / (1 + a * a)


def K(d, a):
    return L(Q(0), d) * L(d, a)


def k4(b):
    return K(Q(1, 2), -b)


def alpha(b):
    return b * k4(b) / 10


def tau(b):
    return K(Q(-1), alpha(b)) * Q(1, 5) * Q(1, 2) * k4(b)


BSTAR = tau(Q(1))
SLOPES = (alpha(BSTAR), alpha(Q(1)), Q(1, 2), -BSTAR, Q(-1), Q(0))


def schedule(r):
    if r == 1:
        return [(m, [0]) for m in range(3)]
    G = list(range(r))
    U = list(range(r, 2 * r))
    H = lambda d: list(range(2 * r + 1 + d * r, 2 * r + 1 + (d + 1) * r))
    result = [(0, G + U + [2 * r]), (1, G + U)]
    for d in range(6):
        result.extend([(0, H(d)), (1, H(d))])
    result.extend([(0, H(2)), (1, H(4)), (0, H(5))])
    for j in range(3 * r - 1):
        for star in (True, False):
            # The paper's four auxiliary lists, each followed by a principal visit.
            lists = [[4, 0 if star else 1], [4, 2], [4], [2, 3 if star else 4]]
            t = 0
            for a, aux in enumerate(lists, 1):
                for d in aux + [None]:
                    m = (1 if star else 0) if t % 2 == 0 else (0 if star else 1)
                    if d is not None:
                        cols = H(d)
                    elif m == 0:
                        extra = 8 * r + 1 + j if star and a == 2 else 2 * r
                        cols = G + U + [extra]
                    elif not star and a == 2 and j >= r:
                        cols = G + list(range(r + 1, 2 * r)) + [8 * r + 1 + j]
                    else:
                        cols = G + U
                    result.append((m, cols))
                    t += 1
            assert t == 11
    result.append((2, list(range(8 * r + 1, 11 * r))))
    return result


def exact_checks():
    assert BSTAR == Q(49, 5002)
    assert k4(Q(1)) == Q(1, 5)
    assert alpha(Q(1)) == Q(1, 50)
    assert K(Q(-1), alpha(Q(1))) == Q(1225, 2501)
    assert 0 < alpha(BSTAR) < BSTAR < alpha(Q(1)) < Q(1, 2)
    prep = (Q(0),) + SLOPES + (Q(1, 2), Q(-1), Q(0))
    theta = Q(1)
    for d, a in zip(prep, prep[1:]):
        assert a != d and L(d, a) > 0
        theta *= L(d, a)
        # Check both coordinates of the plane projection identity exactly.
        inc = (a - d) / (1 + a * a)
        assert -d - inc == -a * L(d, a)
        assert 1 - a * inc == L(d, a)
    print('EXACT b_star =', BSTAR)
    print('EXACT preparation theta_1 =', theta)
    for b in (BSTAR, Q(1)):
        k1 = K(Q(-1), alpha(b))
        ds = [-alpha(b) * k1, -k1 / 10, k1 / 10, b * tau(b)]
        assert ds[0] == -b * tau(b)
        assert sum(ds) == 0 and ds[0] == -ds[3] and ds[1] == -ds[2]
        assert 0 < tau(b) < 1
        w = (ds[0] + ds[1]) / ds[0]
        assert w > 1
        print('EXACT cycle b =', b, 'w =', w, 'tau =', tau(b))
    for r in range(1, 101):
        sched = schedule(r)
        assert len(sched) == (3 if r == 1 else 66 * r - 4)
        k = 1 if r == 1 else 11 * r
        assert all(len(set(cols)) == len(cols) and 0 <= min(cols) <= max(cols) < k
                   for _, cols in sched)
        assert max(map(lambda block: len(block[1]), sched)) <= 3 * r
    print('EXACT schedule lengths, valid distinct slots, max block size: r = 1,...,100')
    for sigma, eta in product((-1, 1), repeat=2):
        # Example on paper page one, allowing every sign.
        a, b, c = (Q(1), Q(0)), (Q(1), Q(1)), (Q(1), Q(2))
        states = [((Q(0), Q(0)), (Q(sigma), Q(0)), (Q(eta), Q(0))),
                  (tuple(sigma * eta * z for z in a), (Q(sigma), Q(0)), (Q(eta), Q(0))),
                  (tuple(sigma * eta * z for z in a), tuple(z / sigma for z in b),
                   (Q(eta), Q(0))),
                  (tuple(sigma * eta * z for z in a), tuple(z / sigma for z in b),
                   tuple(z / eta for z in c))]
        losses = [sum((a[i] * b[j] * c[t] - x[i] * y[j] * z[t]) ** 2
                      for i, j, t in product(range(2), repeat=3)) for x, y, z in states]
        assert losses == [10, 9, 8, 0]
    print('EXACT rank-one example, all four used sign choices: losses = 10, 9, 8, 0')
    # Independent rational Vandermonde/product-polynomial check, including r=4.
    import sympy as sp
    t = sp.Symbol('t')
    for r in (2, 3, 4):
        lam = list(range(1, r + 1))
        ell = [sp.prod(1 + t * v for j, v in enumerate(lam) if j != i) for i in range(r)]
        nodes = list(range(1, 2 * r))
        coords = sp.Matrix([[fi.subs(t, v) * fj.subs(t, v) for v in nodes]
                            for fi in ell for fj in ell])
        assert coords.rank() == 2 * r - 1
        for i in range(r):
            at_pole = sp.Matrix([fi.subs(t, -sp.Rational(1, lam[i])) *
                                 fj.subs(t, -sp.Rational(1, lam[i]))
                                 for fi in ell for fj in ell])
            assert coords.row_join(at_pole).rank() == 2 * r - 1
            assert sum(v != 0 for v in at_pole) == 1
        print('EXACT interpolation r =', r, 'sample rank =', coords.rank(),
              'all diagonal pole values in span')
    print('EXACT checks use Fraction and SymPy; no float conversion in these comparisons.')


def num(q):
    if isinstance(q, Q):
        return mp.mpf(q.numerator) / q.denominator
    return mp.mpf(q)


def initial(n, r, signs):
    k = 1 if r == 1 else 11 * r
    p = [[[mp.mpf(0) for _ in range(k)] for _ in range(n)] for _ in range(3)]
    def axis(bit, a):
        return [mp.mpf(signs[bit] if i == a else 0) for i in range(n)]
    F = [axis(i, i) for i in range(r)]
    f, g, h, u = axis(r, r), axis(r + 1, 0), axis(r + 2, 1), axis(r + 3, 2)
    for l in range(k):
        if r == 1:
            y, z = F[0], g
        elif l < r:
            y = F[l]
            z = [g[i] + (u[i] if l == 0 else 0) for i in range(n)]
        elif l < 2 * r:
            y, z = F[l - r], u
        elif l == 2 * r:
            y, z = f, u
        elif l < 8 * r + 1:
            d, c = divmod(l - (2 * r + 1), r)
            y, z = F[c], [g[i] + num(SLOPES[d]) * h[i] for i in range(n)]
        else:
            y, z = f, u
        for i in range(n):
            p[1][i][l], p[2][i][l] = y[i], z[i]
    return p


def tensor(hidden):
    n, r = len(hidden[0]), len(hidden[0][0])
    return {(i, j, t): sum(hidden[0][i][l] * hidden[1][j][l] * hidden[2][t][l]
                           for l in range(r)) for i, j, t in product(range(n), repeat=3)}


def errors(T, p):
    k = len(p[0][0])
    return {a: T[a] - sum(p[0][a[0]][l] * p[1][a[1]][l] * p[2][a[2]][l]
                          for l in range(k)) for a in T}


def sqnorm(e):
    return sum(v * v for v in e.values())


def normvec(v):
    return mp.sqrt(sum(x * x for x in v))


def relerr(u, v):
    return normvec([a - b for a, b in zip(u, v)]) / max(mp.mpf(1), normvec(v))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def step(T, p, mode, cols):
    n = len(p[0])
    frozen = [m for m in range(3) if m != mode]
    # Slice separation of D^T D: each free output coordinate has this same Gram.
    vectors = [[[p[m][i][l] for i in range(n)] for l in cols] for m in frozen]
    gram = mp.matrix([[dot(vectors[0][a], vectors[0][b]) *
                       dot(vectors[1][a], vectors[1][b]) for b in range(len(cols))]
                      for a in range(len(cols))])
    ch = mp.cholesky(gram)  # independent injectivity check, at working precision
    minpivot = min(ch[j, j] ** 2 for j in range(len(cols)))
    old = errors(T, p)
    changes = [[mp.mpf(0)] * len(cols) for _ in range(n)]
    for i in range(n):
        rhs = mp.matrix([sum(e * p[frozen[0]][a[frozen[0]]][l] *
                             p[frozen[1]][a[frozen[1]]][l]
                             for a, e in old.items() if a[mode] == i) for l in cols])
        delta = mp.lu_solve(gram, rhs)
        for j, l in enumerate(cols):
            changes[i][j] = delta[j]
    # Simultaneous block installation; no hidden factors or recovery formulas used.
    for i in range(n):
        for j, l in enumerate(cols):
            p[mode][i][l] += changes[i][j]
    # Check normal equations against the full updated error, not just the solved RHS.
    new = errors(T, p)
    ne = max(abs(sum(e * p[frozen[0]][a[frozen[0]]][l] *
                     p[frozen[1]][a[frozen[1]]][l]
                     for a, e in new.items() if a[mode] == i))
             for i in range(n) for l in cols)
    return sqnorm(old), sqnorm(new), minpivot, ne


def experiment(n, r, seed, signs, dps, witness=False):
    mp.mp.dps = dps
    rng = random.Random(seed)
    if witness:
        exact = [[[Q(int(i == j)) for j in range(r)] for i in range(n)],
                 [[Q((signs[j] if i == j else 0) +
                      (signs[r] if i == r and j == 0 else 0))
                   for j in range(r)] for i in range(n)],
                 [[Q(signs[r + 1] if i == 0 else 0) +
                   Q(signs[r + 2] if i == 1 else 0, 1000) +
                   Q(signs[r + 3] * (2 if j == 0 else 1) if i == 2 else 0)
                   for j in range(r)] for i in range(n)]]
    else:
        exact = [[[Q(rng.randint(-17, 17), 7) for _ in range(r)]
                  for _ in range(n)] for _ in range(3)]
    print('\nAPPROX case:', dict(n=n, r=r, seed=seed, signs=signs, dps=dps, witness=witness))
    print('EXACT INPUT A,B,C rows:', [[[str(x) for x in row] for row in mat] for mat in exact])
    hidden = [[[num(x) for x in row] for row in mat] for mat in exact]
    T = tensor(hidden)
    p = initial(n, r, signs)
    scale = max(mp.mpf(1), sqnorm(T))
    theta = mp.mpf(1)
    for d, a in zip((Q(0),) + SLOPES + (Q(1, 2), Q(-1)),
                    SLOPES + (Q(1, 2), Q(-1), Q(0))):
        theta *= num(L(d, a))
    A, B, C = map(mp.matrix, hidden)
    F = mp.matrix([[signs[j] if i == j else 0 for j in range(r)] for i in range(n)])
    S = B.T * F
    D = mp.diag([signs[r + 1] * C[0, j] for j in range(r)])
    E = mp.diag([signs[r + 2] * C[1, j] for j in range(r)])
    if r >= 2:
        lam = [E[j, j] / D[j, j] for j in range(r)]
        pp = D * S[:, 0]
        qp = (S.T ** -1)[:, 0]
    smallest_decrease, minpivot, maxne = mp.inf, mp.inf, mp.mpf(0)
    recording_error = mp.mpf(0)
    completed = 0
    sched = schedule(r)
    for idx, (mode, cols) in enumerate(sched):
        if witness and idx == len(sched) - 1:
            break  # repeated lambda witness intentionally fails final-span independence
        oldcol = [p[mode][i][0] for i in range(n)]
        old, new, pivot, ne = step(T, p, mode, cols)
        assert old > 0 and old > new, (idx, old, new)
        smallest_decrease = min(smallest_decrease, (old - new) / scale)
        minpivot, maxne = min(minpivot, pivot), max(maxne, ne / scale)
        completed += 1
        if r >= 2 and idx >= 17 and idx < len(sched) - 1:
            j, visit = divmod(idx - 17, 22)
            if visit in (5, 16):
                tj = -num(BSTAR * tau(BSTAR)) * theta
                b = BSTAR if visit == 5 else Q(1)
                wminus = Q(1) / (b * k4(b))
                coeff = pp if visit == 5 else qp
                basis = A if visit == 5 else B
                expected = [num(wminus) * tj *
                            sum(coeff[s] * lam[s] / (1 + tj * lam[s]) * basis[i, s]
                                for s in range(r)) for i in range(n)]
                actual = [p[mode][i][0] - oldcol[i] for i in range(n)]
                recording_error = max(recording_error, relerr(actual, expected))
            if visit == 21:
                theta *= num(tau(BSTAR) * tau(Q(1)))
                assert relerr([p[0][i][l] for i in range(n) for l in range(r)],
                              list(A * D * S)) < mp.power(10, -dps // 3)
                assert relerr([p[1][i][l] for i in range(n) for l in range(r)],
                              list(B * (S.T ** -1))) < mp.power(10, -dps // 3)
    final = sqnorm(errors(T, p)) / scale
    threshold = mp.power(10, -dps // 4)
    assert maxne < threshold and recording_error < threshold
    if not witness:
        assert completed == len(sched) and final < threshold
    print('APPROX accepted block solves =', completed, 'of', len(sched))
    print('APPROX final relative squared residual =', mp.nstr(final, 18))
    print('APPROX min relative strict decrease =', mp.nstr(smallest_decrease, 18))
    print('APPROX min slice-Gram Cholesky pivot =', mp.nstr(minpivot, 18))
    print('APPROX max full-error normal-equation residual / max(1,||T||^2) =', mp.nstr(maxne, 18))
    print('APPROX max recording formula absolute error / max(1,||expected||) =',
          mp.nstr(recording_error, 18))
    if witness:
        print('APPROX repeated-ratio witness: final block intentionally omitted; helper blocks checked.')


def main():
    print('Python', sys.version.split()[0], 'platform', platform.platform())
    print('mpmath', mp.__version__)
    import sympy
    print('SymPy', sympy.__version__)
    exact_checks()
    experiment(2, 1, 61009, [1, 1, -1, 1, 1], 100)
    experiment(3, 2, 61020, [1] * 6, 220)
    experiment(3, 2, 61020, [-1, 1, -1, 1, -1, 1], 220)
    experiment(4, 3, 61021, [-1, 1, -1, 1, -1, 1, -1], 400)
    experiment(4, 3, 0, [-1, 1, -1, 1, -1, 1, -1], 240, witness=True)
    print('\nAll listed assertions passed. Approximate runs are numerical evidence, not proofs.')


if __name__ == '__main__':
    main()
