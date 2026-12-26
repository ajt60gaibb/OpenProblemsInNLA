"""Finite tangency and exterior multiplication checks for the PR 422 audit."""

import itertools as it
from math import comb

import numpy as np
from flint import nmod_mat


def tangency(L, R, s):
    """Blocks from the two tensor factors, with the B and C inputs crossed."""
    a, b, c = L.shape
    _, e, f = R.shape
    row = {w: i for i, w in enumerate(it.combinations(range(a), s))}
    X = np.zeros((len(row), b, f, comb(a, s + 2), e, c), dtype=np.int64)
    for j, w in enumerate(it.combinations(range(a), s + 2)):
        for u, v in it.combinations(range(s + 2), 2):
            i = row[tuple(t for t in w if t not in (w[u], w[v]))]
            x, y = w[u], w[v]
            X[i, :, :, j, :, :] = (-1) ** (u + v - 1) * (
                np.einsum("bh,lf->bflh", L[x], R[y])
                - np.einsum("bh,lf->bflh", L[y], R[x])
            )
    return X.reshape(len(row) * b * f, -1)


def rk(m, p):
    return nmod_mat((m % p).tolist(), p).rank()


def check(m, p):
    r = rk(m, p)
    print(m.shape, r, p)
    assert r == min(m.shape)


def random_block(rng, a, b, c, r):
    return np.einsum(
        "ij,kj,lj->ikl",
        *(rng.integers(-2, 3, size=(n, r), dtype=np.int64) for n in (a, b, c)),
    )


def main():
    p = 10009
    for size, ds, s in [(7, [3, 4], 2), (8, [4, 5], 3)]:
        rng = np.random.default_rng(4)
        blocks = [
            rng.integers(-2, 3, size=(size, d, d), dtype=np.int64)
            if d == 3
            else random_block(rng, size, d, d, 3 * d)
            for d in ds
        ]
        for left, right in it.product(blocks, repeat=2):
            for shift in range(s + 1):
                check(tangency(left, right, shift), p)
    rng = np.random.default_rng(123)
    T = random_block(rng, 7, 8, 8, 16).transpose(1, 0, 2)
    for shift in range(4):
        check(tangency(T, T, shift), p)


def wedge(T, s):
    a, b, c = T.shape
    target = {t: i for i, t in enumerate(it.combinations(range(a), s + 1))}
    D = np.zeros((len(target), b, comb(a, s), c), dtype=np.int64)
    for k, t in enumerate(it.combinations(range(a), s)):
        for i in set(range(a)) - set(t):
            D[target[tuple(sorted((*t, i)))], :, k, :] = (-1) ** sum(
                j < i for j in t
            ) * T[i]
    return D.reshape(len(target) * b, -1)


def verify(n, b, c, r, k, seed=422, p=10009):
    T = random_block(np.random.default_rng(seed), n, b, c, r)
    W = wedge(T, k)
    v = rk(W, p)
    print(n, b, c, r, k, W.shape, v, p, flush=True)
    assert v == W.shape[1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check.")
    main()
    # first exterior multiplication in the long directions
    for d in range(8, 13):
        for k, b in [(1, 1), (2, 3), (3, 5), (4, 7)]:
            verify(d, b, d, 2 * d, k - 1)
    # second exterior multiplication in long directions for q=7
    for k in range(5):
        verify(9, 8, 7, 16, k)
    # second exterior multiplication in long directions for q<=n
    for d in (5, 6):
        for k in range(5):
            verify(9, d, d, 3 * d, k)
