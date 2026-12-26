"""Independent replay of the two unconditional ladders, using the dual seminormal basis."""

import itertools as it
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, isqrt, prod

import numpy as np
from flint import nmod_mat
from scipy.sparse import csr_matrix

P = 10009
assert all(P % i for i in range(2, isqrt(P) + 1))


def inv(x):
    return pow(int(x), -1, P)


@cache
def parts(n, m=99, limit=99):
    if not n:
        return ((),)
    if not limit:
        return ()
    return tuple(
        (a,) + rest
        for a in range(1, min(n, m) + 1)
        for rest in parts(n - a, a, limit - 1)
    )


def rows(n):
    return parts(n, n, 5)


@cache
def beta(lam):
    return tuple((lam + (0,) * 5)[i] + 4 - i for i in range(5))


@cache
def char(b, cycles):
    """Evaluate a character by moving beads in the five-row beta set."""
    if not cycles:
        return int(b == (4, 3, 2, 1, 0))
    z = 0
    for i, v in enumerate(b):
        q = v - cycles[-1]
        if q >= 0 and q not in b:
            sign = (-1) ** sum(q < a < v for a in b)
            z += sign * char(
                tuple(sorted(b[:i] + (q,) + b[i + 1 :], reverse=True)), cycles[:-1]
            )
    return z


@cache
def types(d):
    return [
        (c, factorial(d) // prod(x**a * factorial(a) for x, a in Counter(c).items()))
        for c in parts(d)
    ]


@cache
def mult(t):
    d = sum(t[0])
    g = sum(w * prod(char(beta(s), c) for s in t) for c, w in types(d))
    assert g >= 0 and not g % factorial(d)
    return g // factorial(d)


@cache
def twice_content(shape):
    return sum(x * (x - 2 * i - 1) for i, x in enumerate(shape))


def score8(t):
    d = sum(t[0])
    return d * (d - 1) + sum(map(twice_content, t))


@cache
def zeros(d):
    return {
        t: mult(t)
        for t in it.combinations_with_replacement(rows(d), 3)
        if score8(t) == 0 and mult(t)
    }


@cache
def ext(t):
    """Pieri interlacing for a horizontal two-strip."""

    def ok(shape):
        a = shape + (0,) * (6 - len(shape))
        return all(a[i] >= v >= a[i + 1] for i, v in enumerate(t + (0,) * (5 - len(t))))

    return tuple(filter(ok, rows(sum(t) + 2)))


@cache
def tabs(shape):
    # Encode standard tableaux as words of box contents, built from the empty tableau.
    out = []

    def go(row, word):
        if len(word) == sum(shape):
            out.append(word)
            return
        for i, k in enumerate(row):
            if k < shape[i] and (not i or k < row[i - 1]):
                go(row[:i] + (k + 1,) + row[i + 1 :], word + (k - i,))

    go((0,) * len(shape), ())
    assert len(out) == char(beta(shape), (1,) * sum(shape))
    return tuple(out)


@cache
def swap(shape, i):
    ids = {w: t for t, w in enumerate(tabs(shape))}
    out = []
    for w, j in ids.items():
        a = inv(w[i + 1] - w[i])
        z = w[:i] + (w[i + 1], w[i]) + w[i + 2 :]
        out.append([(j, a)] + ([(ids[z], (1 - a) % P)] if z in ids else []))
    return out


@cache
def norms(s):
    h = [None] * len(tabs(s))
    h[0] = 1
    for j in range(len(h)):
        assert h[j]
        for i in range(sum(s) - 1):
            z = swap(s, i)[j]
            if len(z) == 2:
                (_, a), (k, f) = z
                b = h[j] * (1 + a) * inv(f) % P
                assert b and h[k] in (None, b)
                h[k] = b
    return h


def matrix(entries, h, w):
    if not entries:
        return csr_matrix((h, w), dtype=np.int64)
    row, col, val = zip(*entries)
    return csr_matrix((np.array(val, dtype=np.int64), (row, col)), shape=(h, w))


@cache
def sigma(s, i):
    return matrix(
        [(k, j, x) for j, c in enumerate(swap(s, i)) for k, x in c],
        len(tabs(s)),
        len(tabs(s)),
    )


@cache
def inclusion(s, t):
    # Use the fixed vector (1+a,1-a) in the dual basis.
    idx = {w: i for i, w in enumerate(tabs(t))}
    items = [
        (j, idx[w[:-2]], (1 + inv(w[-1] - w[-2])) % P)
        for j, w in enumerate(tabs(s))
        if w[:-2] in idx
    ]
    L = matrix(items, len(tabs(s)), len(tabs(t)))
    assert L.nnz in (L.shape[1], 2 * L.shape[1])
    assert all(x % P == 0 for x in (sigma(s, sum(s) - 2) @ L - L).data)
    return L


def apply(a, ops):
    for i, B in sorted(enumerate(ops), key=lambda iv: iv[1].shape[0] / iv[1].shape[1]):
        if not B.nnz:
            return None
        view = np.moveaxis(a, i, 0)
        assert B.shape[1] * (P - 1) ** 2 < 2**63
        v = B @ view.reshape((view.shape[0], -1))
        v %= P
        a = np.moveaxis(v.reshape((B.shape[0],) + view.shape[1:]), 0, i)
    return a


def avg(t, a, start, stop, offset=0, modes=(0, 1, 2)):
    for n in range(start + 1, stop + 1):
        acc = a.copy()
        for i in range(offset + n - 2, offset - 1, -1):
            for k in modes:
                op = sigma(t[k], i)
                v = np.moveaxis(a, k, 0)
                a = np.moveaxis(
                    ((op @ v.reshape((v.shape[0], -1))) % P).reshape(v.shape), 0, k
                )
            acc += a
        a = acc * inv(n) % P
    return a


def zero_seed(t):
    assert mult(t) == 1
    v = np.zeros(tuple(len(tabs(s)) for s in t), dtype=np.int64)
    for j in reversed(range(v.size)):
        v.flat[j] = 1
        a = avg(t, v, 1, sum(t[0]))
        if np.any(a):
            return a
        v.flat[j] = 0
    raise ValueError(t)


@cache
def compressed(s, u, v, word):
    L, R = inclusion(s, u), inclusion(s, v)
    for i in word:
        R = sigma(s, i) @ R
        R.data %= P
    R = L.T @ R.multiply(np.array(norms(s), dtype=np.int64)[:, None])
    R.data %= P
    R.eliminate_zeros()
    return R.tocsr()


def gram(t, src):
    """Compress each pair orbit into three small single-mode operators."""
    d = sum(t[0])
    g = np.zeros((len(src), len(src)), dtype=np.int64)
    for coeff, word in [
        (1 - score8(t) * inv(8) % P, ()),
        (2 * (d - 2), (d - 3,)),
        (comb(d - 2, 2), (d - 3, d - 2, d - 4, d - 3)),
    ]:
        for j, (v, y) in enumerate(src):
            for i, (u, x) in enumerate(src[: j + 1]):
                ops = [compressed(s, r, q, word) for s, r, q in zip(t, u, v)]
                if any(not B.nnz for B in ops):
                    continue
                z = apply(y, ops)
                assert x.size * (P - 1) ** 2 < 2**63
                g[i, j] = (int(g[i, j]) + coeff * (int(np.sum(x * z)) % P)) % P
                g[j, i] = g[i, j]
    G = nmod_mat(g.tolist(), P)
    N, k = G.nullspace()
    assert G.rank() + k == len(src)
    return [[int(N[i, j]) for i in range(len(src))] for j in range(k)]


def combo(vs, c):
    return sum(x * y for x, y in zip(vs, c)) % P


def restrict(vs, ws, keep=False):
    """Return preimages of relations among the tests, or select a basis."""
    piv = []
    out = []
    for x, w in zip(vs, ws):
        for j, y, z in piv:
            c = int(w.flat[j])
            w = (w - c * z) % P
            x = (x - c * y) % P
        if np.any(w):
            j = int(np.argmax(w))
            c = inv(w.flat[j])
            piv.append((j, x * c % P, w * c % P))
            if keep:
                out.append(x)
        elif not keep:
            out.append(x)
    return out


def collision(t, a, lengths):
    off = 0
    for length in lengths:
        for k in range(3):
            a = avg(t, a, 1, length, off, (k,))
        off += length
    return a


def ladder(d0):
    """Even degrees start at 6, odd degrees at 5. Sort only the upper shapes."""
    result = {t: [zero_seed(t)] for t in zeros(d0)}
    for d in range(d0 + 2, 12, 2):
        candidates = defaultdict(list)
        for t, vs in result.items():
            seen = set()
            for perm in it.permutations(range(3)):
                u = tuple(t[i] for i in perm)
                if u in seen:
                    continue
                seen.add(u)
                for s in it.product(*map(ext, u)):
                    if s[0] <= s[1] <= s[2]:
                        candidates[s].extend((u, v.transpose(perm)) for v in vs)
        result = {t: [zero_seed(t)] for t in zeros(d)}
        counts = Counter()
        for t, src in candidates.items():
            if not mult(t) or not score8(t):
                continue
            if d != 10 and score8(t) > 4 * d + max(score8(u) for u, x in src):
                continue
            ker = gram(t, src)
            counts[(len(src), len(ker))] += 1
            if not ker:
                continue
            assert d < 10
            w = [apply(x, [inclusion(s, r) for s, r in zip(t, u)]) for u, x in src]
            vs = [avg(t, combo(w, c), d - 2, d) for c in ker]
            if d % 2:
                for lengths in [(2,) * ((d - 3) // 2), (3,)]:
                    vs = restrict(vs, [collision(t, x, lengths) for x in vs])
            vs = restrict(vs, vs, True)
            if vs:
                result[t] = vs
        print(
            "d",
            d,
            "tested",
            sum(counts.values()),
            "positive blocks, retained",
            len(result),
            "dimension",
            sum(map(len, result.values())),
            "histogram",
            sorted(counts.items()),
            flush=True,
        )
        expected = {7: (19, 19), 8: (4, 4), 9: (10, 13), 10: (0, 0), 11: (0, 0)}
        assert (len(result), sum(map(len, result.values()))) == expected[d]
        if d in (10, 11):
            assert sum(counts.values()) == {10: 35, 11: 38}[d]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check.")
    print("Independent dual seminormal replay at prime", P)
    for d in range(4, 17):
        z = zeros(d)
        print("d", d, "zero-score sectors", len(z), sum(z.values()))
        if d >= 8:
            assert not z
    ladder(6)
    ladder(5)
