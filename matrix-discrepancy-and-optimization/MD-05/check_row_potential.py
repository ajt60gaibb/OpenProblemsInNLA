"""Supplementary interval checks for the coupled potential in MD-05.
See Eriksson, sections 2–4 and Appendix A, for the analytic reduction:
https://github.com/lluiseriksson/spencer-c10c-coupled-pde/tree/2ca392be7447cbe9582c32e127a458e37cb6aa1c

The row function is phi, the coupled potential is H. By symmetry use x <= y,
a=phi(x), b=phi(y). Check Psi > 0 and, wherever H < 1, the scaled residual
(Psi - (1-H) H_uu)/(ab) > 0. This does not check the variational argument.
Run with Python 3, no external dependencies.

All interval endpoints are integers in units of 10^-26.
"""

from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
S = 10**26


class Interval:
    """Inclusive scaled bounds. Every division rounds outwards via floor and negated floor."""

    __slots__ = ("lo", "hi")

    def __init__(self, left, h=None):
        self.lo = left
        self.hi = left if h is None else h
        assert self.lo <= self.hi

    def __add__(a, b):
        if isinstance(b, int):
            return Interval(a.lo + S * b, a.hi + S * b)
        return Interval(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return b + (-a)

    def __mul__(a, b):
        if isinstance(b, int):
            return (
                Interval(a.lo * b, a.hi * b) if b >= 0 else Interval(a.hi * b, a.lo * b)
            )
        if a.lo >= 0 and b.lo >= 0:
            return Interval(a.lo * b.lo // S, -(-a.hi * b.hi // S))
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Interval(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def __truediv__(a, b):
        if isinstance(b, int):
            assert b > 0
            return Interval(a.lo // b, -(-a.hi // b))
        assert b.lo > 0
        return a * Interval(S * S // b.hi, -(-S * S // b.lo))

    def __pow__(a, k):
        assert k >= 1
        if k == 1:
            return a
        if k % 2:
            return a * (a ** (k - 1))
        b = a ** (k // 2)
        return b * b


one = Interval(S)
c = one * 37 / 50
r = one * 4 / 25
mu = one * 3 / 4
terms = ((1, 240), (2, 90), (4, 133), (9, 630), (16, 7753))


@lru_cache(None)
def weight(t):
    # Weight decreases for x>1, so jet uses the two endpoints in reverse.
    # Taylor bracket exp(-t^2/64), then raise to power 32.
    x = Interval(t)
    z = x * x / 64

    def partial(n):
        p = one
        for k in range(n, 0, -1):
            p = 1 - z * p / k
        return p

    bracket = Interval(partial(21).lo, partial(20).hi)
    assert bracket.lo > 0
    return x * 91 / 80 * bracket**32


def den(w):
    """Return D, -D' and the numerators of the first two w derivatives of w/D."""

    powers = [one, w]
    for i in range(2, 17):
        powers.append(powers[-1] * w)
    D = 1 - sum(d * powers[k] for k, d in terms) / 500
    d1 = sum(k * d * powers[k - 1] for k, d in terms) / 500
    d2 = sum(k * (k - 1) * d * powers[k - 2] for k, d in terms if k > 1) / 500
    N = 1 + sum((k - 1) * d * powers[k] for k, d in terms) / 500
    return D, d1, N, w * D * d2 + 2 * d1 * N


@lru_cache(None)
def jet(left, h):
    """Enclose phi, -phi'/phi, phi''/phi, psi/phi and (psi-(1-phi)phi'')/phi²."""

    assert S < left <= h <= 6 * S
    w = Interval(weight(h).lo, weight(left).hi)
    D, d, N, M = den(w)
    x = Interval(left, h)
    u = x * x
    a = w / D
    R = N / D
    f = R * (x - one / x)
    g = R * (u - 3) + w * M / (D * D) * (x - one / x) ** 2
    psi = R * (u - 1) - 2
    # epsilon/a^2 from differentiating w/D twice and cancelling the linear term.
    defect = (D * (N * (u - 3) + 2 * D * d) - (D - w) * M * (x - one / x) ** 2) / (
        D * D
    )
    return a, f, g, psi, defect


def split(left, h):
    m = (left + h) // 2
    assert left < m < h, (left, h)
    return (left, m), (m, h)


X = 139910900568712302248 * S // 10**20
Y = X + S // 10**20
assert jet(X, X)[0].lo > S and jet(Y, Y)[0].hi < S


def scan1():
    stack = [(X, 6 * S)]
    n = 0
    while stack:
        left, h = stack.pop()
        a, f, g, p, e = jet(left, h)
        if (
            p.lo > 115 * S // 1000
            and e.lo > 0
            and (a.lo > S // 2 or p.lo > 115 * S // 100)
        ):
            n += 1
        else:
            stack.extend(split(left, h))
    print("1d", n, flush=True)


# For Q = 1 + r(a²+b²) + mu*a*b, Q > c*max(a,b) since 4r > c².
# Hence H > max(a,b). Also H_a >= 1-c*b/Q >= 1-c/(2 sqrt(r))
# and likewise for H_b. These signs justify dropping defect terms in tail().
assert (4 * r - c * c).lo > 0 and (2 * r + mu).lo > S and (25 * r).lo >= 4 * S


def coupling(a, b):
    """H, H_a, H_b, H_aa/b, H_bb/a, H_ab, (H-a)/b, (H-b)/a, Euler defect/(ab)."""

    Q = 1 + r * (a * a + b * b) + mu * a * b

    def part(a, b):
        G = 2 * r * a + mu * b
        N = 1 + r * (b * b - a * a)
        return (
            1 - c * b * N / (Q**2),
            2 * c * (r * a * Q + G * N) / (Q**3),
            1 - c * a / Q,
        )

    ha, haa, ga = part(a, b)
    hb, hbb, gb = part(b, a)
    # d_ab(ab/Q) = (Q^2 - (aQ_a+bQ_b+abQ_ab)Q + 2abQ_aQ_b) / Q^3
    hab = (
        -c
        * (
            (2 - Q - mu * a * b) * Q
            + 2 * a * b * (2 * r * a + mu * b) * (2 * r * b + mu * a)
        )
        / (Q**3)
    )
    E = 2 * c * (Q - 2) / (Q**2)
    return a + b - c * a * b / Q, ha, hb, haa, hbb, hab, ga, gb, E


def core():
    # For each argument f, g, p, e are the four ratios returned by jet.
    # Expanding Psi and subtracting H_uu*(1-H) cancels the terms linear
    # in a or b. In particular (psi(x)-phi''(x)*(1-H))/(ab)
    # equals e*a/b + g*(H-a)/b. The mixed derivative has opposite sign
    # because the two row margins move in opposite directions.
    stack = [(X, 6 * S, X, 6 * S)]
    count = 0
    while stack:
        left, h, i, j = stack.pop()
        if j < left:
            continue
        a, f, g, p, e = jet(left, h)
        b, u, v, q, k = jet(i, j)
        H, A, B, C, D, E, G, J, R = coupling(a, b)
        psi = a * A * p + b * B * q + a * b * R
        if psi.lo > 0 and H.lo >= S:
            count += 1
            continue
        t = Interval(0 if H.hi > S else S - H.hi, max(0, S - H.lo))
        # Drop negative lower enclosures for the two defects by scan1.
        assert e.hi > 0 and k.hi > 0
        ea = Interval(max(e.lo, 0), e.hi)
        eb = Interval(max(k.lo, 0), k.hi)
        residual = (
            A * (ea * a / b + g * G)
            + B * (eb * b / a + v * J)
            + R
            - t * (C * a * f * f + D * b * u * u - 2 * E * f * u)
        )
        if psi.lo > 0 and residual.lo > 0:
            count += 1
            continue
        if h - left >= j - i:
            stack.extend((s, t, i, j) for s, t in split(left, h))
        else:
            stack.extend((left, h, s, t) for s, t in split(i, j))
    print("2d", count, flush=True)


def join():
    # The join is bracketed by X,Y. The cubic is 1+c1*t+c2*t²+50*t³
    # in t=x0/x-1. Its first two derivatives match at x0 by construction.
    # a >= 1 implies H > 1. Check Psi only. For a>=5/2 or b>=1,
    # Q>=2 so E>=0. Otherwise 1<=a<=5/2, 0<=b<=1.
    _, f, g, _, _ = jet(X, Y)
    x = Interval(X, Y)
    c1 = x * f
    c2 = x * x * g / 2 - c1
    low = 115 * one / 1000
    assert c1.lo > 0 and c2.hi < 0
    assert (600 * c1 - 4 * c2 * c2).lo > 0  # derivative of the cubic is positive
    assert (600 * (c1 - 2 - low) - (2 * c2 - c1) ** 2).lo > 0
    # psi = c1-2+(2*c2-c1)*t +150*t^2+50*t^3, t>=0.
    stack = [(S, 5 * S // 2, 0, S // 2), (S, 5 * S // 2, S // 2, S)]
    count = 0
    while stack:
        left, h, i, j = stack.pop()
        a, b = Interval(left, h), Interval(i, j)
        _, A, B, _, _, _, _, _, R = coupling(a, b)
        if (
            A.lo > 0
            and B.lo > 0
            and (A * low + b * (B * low * (10 if j <= S // 2 else 1) + a * R)).lo > 0
        ):
            count += 1
        elif h - left >= j - i:
            stack.extend((s, t, i, j) for s, t in split(left, h))
        else:
            stack.extend((left, h, s, t) for s, t in split(i, j))
    print("join", count)


def pos(v):
    """Enclose every value from zero to the positive part of v."""
    return Interval(0, max(0, v.hi))


def tail():
    w = Interval(0, weight(6 * S).hi)
    den6, d, N, M = den(w)
    b = w / den6
    # P(x,w)/x^2 = (D*N - (D-w)*M)*x^2 -3DN + 2D^2*d
    #                   + (D-w)*M*(2-1/x^2)
    lead = den6 * N - (den6 - w) * M
    assert lead.lo > 0 and (den6 - w).lo > 0
    assert (
        36 * lead - 3 * den6 * N + 2 * den6**2 * d + (den6 - w) * M * (2 - one / 36)
    ).lo > 0
    K = N / den6
    # Here -phi'/phi <= K*y, phi''/phi >= y²-3 and psi/phi >= 33.
    # Psi/b >= 33 H_b - 2c, since a<=1.
    assert (33 * (1 - c) - 2 * c).lo > 0
    # y>=6 and x<=6. Bound residual/(ab) by A2*y² - A1*y + A0.
    stack = [(X, 6 * S)]
    count = 0
    while stack:
        left, h = stack.pop()
        a, f, g, p, e = jet(left, h)
        _, A, B, C, D, E, G, J, R = coupling(a, b)
        # H<1 implies 0<1-H<=1-a. Use positive parts for upper bounds.
        one_minus = pos(1 - a)
        q2 = B * J - one_minus * pos(D) * b * K * K
        q1 = 2 * one_minus * pos(-E) * f * K
        q0 = A * g * G - 3 * B * J + R - one_minus * pos(C) * a * f * f
        if (
            (B * J).lo > 0
            and q2.lo > 0
            and (12 * q2 - q1).lo > 0
            and (36 * q2 - 6 * q1 + q0).lo > 0
        ):
            count += 1
        else:
            stack.extend(split(left, h))
    print("mixed tail", count)
    # Both x,y>=6. Use 2xy<=x²+y² and put both phi values in b.
    _, A, B, C, D, E, G, J, R = coupling(b, b)
    assert (A * G).lo > 0 and (B * J).lo > 0
    u = A * G - (pos(C) * b + pos(-E)) * K * K
    v = B * J - (pos(D) * b + pos(-E)) * K * K
    assert u.lo > 0 and v.lo > 0 and (36 * (u + v) - 3 * (A * G + B * J) + R).lo > 0
    print("far tail ok")


if __name__ == "__main__":
    scan1()
    core()
    join()
    tail()
