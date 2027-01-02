"""Exact checks for the construction by magna2645 in #564 (TR-50).

Run with python3 check_rank.py. Only the finite identities are checked.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

P = 10009


def coordinates(s, t, n):
    return [1 / s + s * t**4, t, t**2, t**3] + [0] * (n - 4)


def unit(n, i):
    return [int(j == i) for j in range(n)]


def flatten(a, b, c):
    return [x * y * z for x, y, z in product(a, b, c)]


def tangent_rows(terms):
    for _, a, b, c in terms:
        for i in range(6):
            yield flatten(unit(6, i), b, c)
            yield flatten(a, unit(6, i), c)
        for i in range(4):
            yield flatten(a, b, unit(4, i))


def reduce_mod(x):
    return x.numerator * pow(x.denominator, -1, P) % P


def rank_mod(rows):
    matrix = [list(map(reduce_mod, row)) for row in rows]
    rank = 0
    for j in range(len(matrix[0])):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[pivot], matrix[rank] = matrix[rank], matrix[pivot]
        inv = pow(matrix[rank][j], -1, P)
        row = [x * inv % P for x in matrix[rank]]
        for i in range(rank + 1, len(matrix)):
            factor = matrix[i][j]
            if factor:
                matrix[i] = [(x - factor * y) % P for x, y in zip(matrix[i], row)]
        rank += 1
    return rank


def main():
    nodes = [F(i) for i in range(2, 8)]
    inverse = [1 / x for x in nodes]
    lists = []
    for sign, group in [(1, nodes), (-1, inverse)]:
        terms = []
        for t in group:
            w = sign / (t * prod(t - u for u in nodes + inverse if u != t))
            terms.append((w, coordinates(F(2), t, 6), coordinates(F(1, 2), t, 6),
                          coordinates(F(1), t, 4)))
        for j in [4, 5]:
            terms.append((1, unit(6, j), unit(6, j), [1, j, j**2, j]))
        rank = rank_mod(tangent_rows(terms))
        if rank != 112:
            raise ValueError(f"Unexpected rank {rank}")
        lists.append([[w * x for x in flatten(a, b, c)] for w, a, b, c in terms])
    left, right = lists
    if sorted(left) == sorted(right) or list(map(sum, zip(*left))) != list(map(sum, zip(*right))):
        raise ValueError("Expected distinct decompositions with equal sums")
    print(f"Distinct lists, equal rational sums, both differential ranks 112 modulo {P}")


if __name__ == "__main__":
    main()
