"""Exact comparison for the PSD deficits omitted by the finite-order checks.

In the signed-threshold family the diagonal of H is epsilon. If H is a
zero-one PSD matrix, zero diagonal entries give zero rows, and entries equal
to one identify equal vectors in a unit Gram representation. On the active
indices epsilon equals one, so the two values of the signature split the
indices into at most two cliques. This checker covers every size pair for
orders 8 through 11; the single-clique cases are already in the target family.
"""

from fractions import Fraction
from itertools import zip_longest
from math import comb


def add(*polynomials):
    return tuple(map(sum, zip_longest(*polynomials, fillvalue=0)))


def multiply(*polynomials):
    product = (1,)
    for polynomial in polynomials:
        coefficients = [0] * (len(product) + len(polynomial) - 1)
        for i, left in enumerate(product):
            for j, right in enumerate(polynomial):
                coefficients[i + j] += left * right
        product = tuple(coefficients)
    return product


def scale(polynomial, factor):
    return tuple(factor * coefficient for coefficient in polynomial)


def bernstein_coefficients(polynomial, left, right):
    degree = len(polynomial) - 1
    shifted = [
        (right - left) ** i
        * sum(polynomial[j] * comb(j, i) * left ** (j - i) for j in range(i, degree + 1))
        for i in range(degree + 1)
    ]
    return [
        sum(shifted[i] * Fraction(comb(k, i), comb(degree, i)) for i in range(k + 1))
        for k in range(degree + 1)
    ]


def certify_order(order):
    # The single-clique squared spread is concave in its size at fixed beta.
    # The maximizing integer can switch only when two adjacent sizes tie.
    breaks = {Fraction(4) - Fraction(2 * order, 2 * k + 1) for k in range(1, order - 1)}
    breaks = sorted({Fraction(0), Fraction(2)} | {b for b in breaks if 0 < b < 2})
    checks = 0
    for left, right in zip(breaks, breaks[1:]):
        midpoint = (left + right) / 2
        size = max(
            range(1, order),
            key=lambda k: (order - (2 - midpoint) * k) ** 2 + 4 * k * (order - k),
        )
        bound = (order**2, 2 * order * size - 4 * size**2, size**2)
        for first in range(1, order):
            for second in range(1, min(first, order - first) + 1):
                # The quotient is diag(-beta*first, -beta*second, 0) + zz^T,
                # with z the square roots of the three block sizes.
                trace = (order, -first - second)
                pair_sum = (0, -(first * (order - first) + second * (order - second)), first * second)
                determinant = (0, 0, first * second * (order - first - second))
                kappa = add(multiply(trace, trace), scale(pair_sum, -3))
                discriminant = add(
                    multiply(trace, trace, pair_sum, pair_sum),
                    scale(multiply(pair_sum, pair_sum, pair_sum), -4),
                    scale(multiply(trace, trace, trace, determinant), -4),
                    scale(multiply(determinant, determinant), -27),
                    scale(multiply(trace, pair_sum, determinant), 18),
                )
                # For adjacent eigenvalue gaps x,y, K=x^2+xy+y^2 and
                # Delta=x^2*y^2*(x+y)^2. The squared spread w=(x+y)^2
                # satisfies w>=K and w(w-K)^2=Delta. The left side is
                # increasing on [K,infinity), so these two checks bound w.
                gap = add(bound, scale(kappa, -1))
                resultant = add(multiply(bound, gap, gap), scale(discriminant, -1))
                for polynomial in (gap, resultant):
                    if min(bernstein_coefficients(polynomial, left, right)) < 0:
                        raise ArithmeticError((order, first, second, left, right))
                    checks += 1
    return checks


if __name__ == "__main__":
    for order in range(8, 12):
        print(f"n={order}: {certify_order(order)} exact Bernstein comparisons passed")
