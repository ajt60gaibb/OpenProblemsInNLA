#!/usr/bin/env python3
"""Exact rational end-to-end block LS check at n=3, r=2.

This removes roundoff from a small recovery experiment. It does not prove genericity.
Only schedule/constants are imported from this review's independent checks.py.
Normal equations and the actual residual use Fraction throughout; no hidden factors
are consulted by a block update. Slice separation is equivalent to the full design.
"""

from fractions import Fraction as Q
from itertools import product
import sys

from checks import SLOPES, schedule


N, R, WIDTH = 3, 2, 22
OBS = list(product(range(N), repeat=3))


def initial():
    p = [[[Q(0) for _ in range(WIDTH)] for _ in range(N)] for _ in range(3)]
    for l in range(WIDTH):
        if l < R:
            p[1][l][l] = Q(1)
            p[2][0][l] = Q(1)
            p[2][2][l] = Q(l == 0)
        elif l < 2 * R:
            p[1][l - R][l] = Q(1)
            p[2][2][l] = Q(1)
        elif l == 2 * R or l >= 8 * R + 1:
            p[1][2][l] = Q(1)
            p[2][2][l] = Q(1)
        else:
            d, a = divmod(l - (2 * R + 1), R)
            p[1][a][l] = Q(1)
            p[2][0][l], p[2][1][l] = Q(1), SLOPES[d]
    return p


def errors(T, p):
    return {a: T[a] - sum((p[0][a[0]][l] * p[1][a[1]][l] * p[2][a[2]][l]
                           for l in range(WIDTH)), Q(0)) for a in OBS}


def solve(gram, rhs):
    d = len(rhs)
    rows = [list(row) + [value] for row, value in zip(gram, rhs)]
    for j in range(d):
        # A positive pivot is also an exact LDL-style injectivity check of this Gram.
        pivot = rows[j][j]
        assert pivot > 0, ('nonpositive Gram pivot', j)
        rows[j] = [v / pivot for v in rows[j]]
        for a in range(d):
            if a != j:
                c = rows[a][j]
                rows[a] = [u - c * v for u, v in zip(rows[a], rows[j])]
    return [row[-1] for row in rows]


def block(T, p, m, cols):
    frozen = [a for a in range(3) if a != m]
    old = errors(T, p)
    gram = [[Q(1) for _ in cols] for _ in cols]
    for a, l in enumerate(cols):
        for b, k in enumerate(cols):
            for mode in frozen:
                gram[a][b] *= sum(p[mode][i][l] * p[mode][i][k] for i in range(N))
    deltas = []
    for i in range(N):
        rhs = [sum(e * p[frozen[0]][a[frozen[0]]][l] *
                   p[frozen[1]][a[frozen[1]]][l]
                   for a, e in old.items() if a[m] == i) for l in cols]
        deltas.append(solve(gram, rhs))
    for i in range(N):
        for j, l in enumerate(cols):
            p[m][i][l] += deltas[i][j]
    new = errors(T, p)
    assert sum(v * v for v in old.values()) > sum(v * v for v in new.values())
    for i in range(N):
        for l in cols:
            normal = sum(e * p[frozen[0]][a[frozen[0]]][l] *
                         p[frozen[1]][a[frozen[1]]][l]
                         for a, e in new.items() if a[m] == i)
            assert normal == 0


def main():
    print('Python', sys.version.split()[0], 'Fraction exact rational arithmetic')
    A = [[Q(1), Q(0)], [Q(0), Q(1)], [Q(0), Q(0)]]
    B = [[Q(1), Q(1)], [Q(1), Q(2)], [Q(1), Q(0)]]
    C = [[Q(1), Q(1)], [Q(1, 1000), Q(1, 500)], [Q(2), Q(1)]]
    print('n=3 r=2, all six signs positive')
    print('EXACT A,B,C rows:', [[[str(v) for v in row] for row in mat] for mat in (A, B, C)])
    T = {a: sum(A[a[0]][j] * B[a[1]][j] * C[a[2]][j] for j in range(R)) for a in OBS}
    p = initial()
    sched = schedule(R)
    for j, (m, cols) in enumerate(sched, 1):
        block(T, p, m, cols)
        if j in (2, 17, 39, 61, 83, 105, 127, 128):
            maxbits = max(max(v.numerator.bit_length(), v.denominator.bit_length())
                          for mode in p for row in mode for v in row)
            print('EXACT completed', j, 'solves; all strict decreases and normal equations checked;',
                  'max factor numerator/denominator bits =', maxbits, flush=True)
    assert all(v == 0 for v in errors(T, p).values())
    print('EXACT final squared residual = 0; retained slots = 22; accepted solves = 128')
    print('All 128 block Gram matrices have positive exact pivots; all minimizers are unique.')
    print('This is a checked finite example, not a proof for arbitrary factors or ranks.')


if __name__ == '__main__':
    main()
