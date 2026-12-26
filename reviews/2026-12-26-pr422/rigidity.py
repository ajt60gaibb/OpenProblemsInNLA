"""Exact lower bounds for the prime-weighted S3 group matrix in PR 422."""

import itertools as it
from collections import Counter
from fractions import Fraction as F
from math import comb

from flint import fmpz_mat

G = list(it.permutations(range(3)))
primes = (2, 3, 5, 7, 11, 13)
M = [[primes[G.index(tuple(g.index(x) for x in h))] for h in G] for g in G]


def get_survivors(rank, edits):
    """Enumerate every support with the given size that hits every relevant minor."""
    rects = [rect for rect, det, _ in minors(M, rank) if det]
    all_minors = (1 << len(rects)) - 1
    missed = [
        sum(1 << j for j, r in enumerate(rects) if not r & (1 << i)) for i in range(36)
    ]

    def half(cells, k):
        for ids in it.combinations(cells, k):
            unseen = all_minors
            for i in ids:
                unseen &= missed[i]
            yield sum(1 << i for i in ids), unseen

    # Split into three-row halves. Reject if both halves miss the same minor.
    survivors = []
    count = 0
    for i in range(edits + 1):
        left = list(half(range(18), i))
        right = list(half(range(18, 36), edits - i))
        count += len(left) * len(right)
        survivors.extend(a | b for a, x in left for b, y in right if not x & y)
    assert count == comb(36, edits)
    print(
        "rank",
        rank,
        "edits",
        edits,
        "nonzero minors",
        len(rects),
        "checked",
        count,
        "survived",
        len(survivors),
    )
    return survivors


def minors(M, r):
    n = len(M)
    ans = []
    for rows, columns in it.product(it.combinations(range(n), r + 1), repeat=2):
        m = sum(1 << (n * i + j) for i in rows for j in columns)
        sub = [[M[i][j] for j in columns] for i in rows]
        det = int(fmpz_mat(sub).det())
        forcing = {}
        for x, i in enumerate(rows):
            for y, j in enumerate(columns):
                cf = int(
                    fmpz_mat(
                        [[M[a][b] for b in columns if b != j] for a in rows if a != i]
                    ).det()
                ) * (-1) ** (x + y)
                forcing[1 << (n * i + j)] = (
                    F(-det, cf) if cf else "impossible" if det else None
                )
        ans.append((m, det, forcing))
    return ans


def screen(M, r, supp):
    """Compare the values forced by minors with just one unknown."""
    data = minors(M, r)
    status = Counter()
    rest = []
    for mask in supp:
        ed = {}
        for rect, det, values in data:
            z = rect & mask
            if z == 0:
                if det:
                    status["intact"] += 1
                    break
            elif z & (z - 1) == 0:
                x = values[z]
                if x is None:
                    continue
                if x == "impossible" or (z in ed and ed[z] != x):
                    status["inconsistent"] += 1
                    break
                ed[z] = x
        else:
            rest.append((mask, ed))
            status["passed-singletons"] += 1
    print("support tests", status)
    return rest


def cells(mask, n):
    return [divmod(k, n) for k in range(n * n) if (mask >> k) & 1]


def linear_obstruction(X, mask):
    # For each 4-by-4 minor of X+E, collect the coefficients of the
    # squarefree monomials in the edits. Rank must force all minors to vanish.
    pos = cells(mask, 6)
    idx = {e: 1 << i for i, e in enumerate(pos)}
    A = []
    for rows, columns in it.product(it.combinations(range(6), 4), repeat=2):
        row = [0] * 64
        for cols in it.permutations(columns):
            d = (-1) ** sum(c > e for i, c in enumerate(cols) for e in cols[i + 1 :])
            terms = [(0, d)]
            for i, j in zip(rows, cols):
                new = [(a | idx[i, j], b) for a, b in terms] if (i, j) in idx else []
                terms = [(a, b * X[i][j]) for a, b in terms] + new
            for a, b in terms:
                row[a] += b
        A.append(row)
    a = fmpz_mat(A).rank()
    A.append([1] + [0] * 63)
    # A constant 1 in the row span rules out a common zero over Q.
    return fmpz_mat(A).rank() == a


def check_s3():
    assert fmpz_mat(M).rank() == 6
    print("S3 matrix", M)
    assert not get_survivors(2, 9)
    rest = screen(M, 3, get_survivors(3, 6))
    print(
        "remaining",
        len(rest),
        Counter(
            (
                len(ed),
                len({i for i, j in cells(mask, 6)}),
                len({j for i, j in cells(mask, 6)}),
            )
            for mask, ed in rest
        ),
    )
    # Simultaneous left multiplication preserves g^{-1} h.
    relabels = [[G.index(tuple(h[x] for x in g)) for g in G] for h in G]
    orbits = {
        min(sum(1 << (6 * p[i] + p[j]) for i, j in cells(mask, 6)) for p in relabels)
        for mask, ed in rest
    }
    print("orbits", len(orbits))
    unsolved = [mask for mask in sorted(orbits) if not linear_obstruction(M, mask)]
    print("unresolved", len(unsolved), [cells(mask, 6) for mask in unsolved[:4]])
    assert not unsolved


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check.")
    check_s3()
