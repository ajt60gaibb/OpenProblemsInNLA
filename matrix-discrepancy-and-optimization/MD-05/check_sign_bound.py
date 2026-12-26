"""Exact arithmetic for MD-05, conditional on Eriksson's row inequalities."""

from fractions import Fraction as F
from math import comb, isqrt


def positive(poly, degree):
    # Power coefficients to Bernstein coefficients on [0,1].
    for j in range(degree + 1):
        assert sum(c * F(comb(j, i), comb(degree, i))
                   for i, c in enumerate(poly)) > 0


def phi(t, order):
    # Odd Taylor truncation gives a lower bound, even an upper bound.
    z = -t**2 / 2
    s = F(1)
    for i in range(order, 0, -1):
        s = 1 + s * z / i
    w = F(91, 80) * t * s
    d = (1 - F(12, 25)*w - F(9, 50)*w**2 - F(133, 500)*w**4
         - F(63, 50)*w**9 - F(7753, 500)*w**16)
    assert w > 0 and d > 0
    return w / d


def check_initial(t, n):
    assert t >= 2
    a = phi(t, 22)
    assert 2*a - 74*a*a / (100 + 107*a*a) < r - F(1, n)


r, gamma, delta = F(11, 25), F(13801, 50000), F(29, 125)
b = [4400000, -528971, 190932, -89841, 36101, -7574]
p = [F(x-y, 10**7) for x, y in zip(b + [0], [0] + b)]
q = [-i*(2*i-1)*p[i] for i in range(1, len(p))]
budget = q + [0]*(len(p)-1)
for i, x in enumerate(p):
    for j, y in enumerate(q):
        budget[i+j] -= x*y
budget[0] -= gamma
positive(q, 5)
positive(budget, 96)

u, x, e = F(4279, 10000), F(22407, 10000), F(259, 500)
assert sum(c*u**(2*i) for i, c in enumerate(p)) > 1 + delta - 2*r
assert phi(x, 21) > delta
assert (3 - u - e)**2 < x*x*delta/gamma

# Infinite tail.
C = F(7081, 2500)
t = F(22259, 10000)
check_initial(t, 600)
assert t*t*r < gamma*(C - F(212, 10000))**2
assert e**2 < 600*F(212, 10000)**2

# Finite orders. Test the first forbidden integer of the correct parity.
for n in range(1, 600):
    k = isqrt(int(C*C*n)) + 1
    k += (n-k) % 2
    volume = sum(comb(n, j) for j in range((n-k)//2 + 1))
    if 2*n*volume < 2**n:
        continue
    assert n*r > 1 + delta
    cap = (k-e)**2 * gamma / (n*r-1)
    t = F(isqrt(int(cap*10**12)) - 1, 10**6)
    assert t*t < cap
    check_initial(t, n)
