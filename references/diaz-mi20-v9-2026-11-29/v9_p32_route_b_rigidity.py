#!/usr/bin/env python3
"""
v9_p32_route_b_rigidity.py
==========================
Verification & Symbolic Certification Suite for Perspective 3 (/boost p=3/2):
Route B All-n Global & Local Rigidity, Resultant-Free GOLD-1 Similarity Theory,
Complex-to-Real Gauge Equivalence, Non-Symmetric Dual 1-Square Factorization,
5-Line All-n Complex S = S^* => S = P Theorem for Standalone (MIRACLE-3),
(H, 3K) Linearized Coercivity, and 100-dps Schoenberg Disproof of STP.

Self-contained (stdlib + numpy/scipy/mpmath/sympy only).
Zero touches to /Users/marcio/Downloads/Core Rank or any frozen V1-V8 file.
"""

import time
import numpy as np
import mpmath as mp
import sympy as sp
from scipy.linalg import expm
from scipy.optimize import brentq, least_squares


# ==============================================================================
# SHARED SELF-CONTAINED HELPERS
# ==============================================================================

def get_xpm_p32(Lam):
    """Exact real roots x_- < 1/3 < x_+ of (1 + x)^2 = Lam * sqrt(x) at p = 3/2."""
    q_m = brentq(lambda q: (1.0 + q ** 2) ** 2 - Lam * q, 1e-12, 1.0 / np.sqrt(3.0), xtol=1e-15)
    q_p = brentq(lambda q: (1.0 + q ** 2) ** 2 - Lam * q, 1.0, max(2.0, Lam ** (1.0 / 3.0) + 1.0), xtol=1e-15)
    return q_m ** 2, q_p ** 2


def solve_1x1_p32(m):
    """Exact 1x1 scalar extremizer at p = 3/2, multiplicity m >= 2."""
    def eq_a(a):
        Lam = (1.0 + a ** 2) ** 2 / a
        xm, _ = get_xpm_p32(Lam)
        qm = np.sqrt(xm)
        sig_p = a * (a ** 2 - 1.0)
        sig_m = qm * (qm ** 2 - 1.0)
        return sig_p + (m - 1.0) * sig_m

    a_sol = brentq(eq_a, 1.0 + 1e-9, max(3.0, 2.0 * (m ** (1.0 / 3.0))), xtol=1e-15)
    Lam = (1.0 + a_sol ** 2) ** 2 / a_sol
    xm, xp = get_xpm_p32(Lam)
    return Lam, xm, xp


def solve_rg_p32_Q(r_target):
    """Exact coupled rank-r symmetric RG fixed point at p = 3/2, m = 2 in Q coordinates."""
    Lam1, xm1, _ = solve_1x1_p32(2)
    Lam = Lam1 + 5e-4
    ds = np.array([1.0, 0.075])
    Q = np.array([[np.sqrt(xm1), -0.15], [-0.15, 0.50]])

    def solve_k(rk, L_in, d_in, Q_in):
        triu = np.triu_indices(rk)
        x0 = np.concatenate([[L_in], np.log(d_in[1:]), Q_in[triu]])

        def unpack(xv):
            L = xv[0]
            dd = np.concatenate([[1.0], np.exp(xv[1:rk])])
            QQ = np.zeros((rk, rk))
            QQ[triu] = xv[rk:]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            return L, dd, QQ

        def res(xv):
            L, dd, QQ = unpack(xv)
            _, xp = get_xpm_p32(L)
            av = np.sqrt(xp)
            spv = av * (av ** 2 - 1.0)
            D = np.diag(dd)
            H = QQ @ D @ QQ
            R1 = (D + H) @ (D + H) - L * D @ QQ @ D
            F = QQ @ D @ QQ @ D @ QQ - D @ QQ @ D
            R2 = F - np.diag(np.concatenate([[-spv], spv * (dd[1:] ** 2)]))
            w = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * w)[triu], (R2 * w)[triu]])

        sol = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12
        return unpack(sol.x)

    Lam, ds, Q = solve_k(2, Lam, ds, Q)
    for rk in range(3, r_target + 1):
        ratio = ds[-1] / ds[-2]
        ds_n = np.concatenate([ds, [ds[-1] * max(0.15, ratio * 0.9)]])
        Q_n = np.zeros((rk, rk))
        Q_n[:rk - 1, :rk - 1] = Q
        _, xp_c = get_xpm_p32(Lam)
        Q_n[rk - 1, rk - 1] = min(0.97 * np.sqrt(xp_c), Q[-1, -1] + 0.12)
        Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
        Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
        Lam, ds, Q = solve_k(rk, Lam, ds_n, Q_n)
    return Lam, ds, Q


def make_unitary_from_params(n, xv):
    """Map real vector xv of length n^2 onto U(n) via exp(i H)."""
    triu = np.triu_indices(n)
    striu = np.triu_indices(n, 1)
    nS = len(triu[0])
    H = np.zeros((n, n), dtype=complex)
    H[triu] = xv[:nS]
    H = H + H.T - np.diag(np.diag(H))
    Im = np.zeros((n, n))
    Im[striu] = xv[nS:]
    H = H + 1j * (Im - Im.T)
    ev, V = np.linalg.eigh(H)
    return (V * np.exp(1j * ev)) @ V.conj().T


def random_unitary(rng, n):
    """Draw a Haar-style random unitary in U(n) via complex Ginibre QR."""
    G = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(G)
    ph = np.diag(R)
    ph = ph / np.where(np.abs(ph) > 0, np.abs(ph), 1.0)
    return Q * ph[None, :]


def mat_sqrt_pd(A):
    """Hermitian positive definite principal square root."""
    Ah = 0.5 * (A + A.conj().T)
    ev, V = np.linalg.eigh(Ah)
    assert float(np.min(ev)) > 0.0
    return (V * np.sqrt(ev)) @ V.conj().T


def schatten_norm(A, q):
    """Exact Schatten-q norm ||A||_{S_q} = (sum s_i^q)^{1/q}."""
    sv = np.linalg.svd(A, compute_uv=False)
    return float(np.sum(sv ** q) ** (1.0 / q))


# ==============================================================================
# SUITE 1: THEOREM 1 — ALL-n COMPLEX D = I_n GLOBAL RIGIDITY
# ==============================================================================

def run_suite_1():
    print("=" * 84)
    print("SUITE 1 (THEOREM 1): 10-LINE ALL-n COMPLEX D = I_n GLOBAL RIGIDITY")
    print("=" * 84)

    # 1A: Exact SymPy Z-certificate of the sum-of-squares completion
    x, y, t = sp.symbols("x y t", real=True)
    quad_orig = -x ** 2 - t ** 2 * y ** 2 + t * (1 + t ** 2) * x * y
    quad_sos = -(x - t * (1 + t ** 2) * y / 2) ** 2 - t ** 2 * (1 - t ** 2) * (3 + t ** 2) * y ** 2 / 4
    diff_sos = sp.expand(quad_orig - quad_sos)
    assert diff_sos == 0
    print(f"  [SymPy Exact] SOS Identity diff = {diff_sos} (strictly < 0 for all t in (0, 1), (x, y) != (0, 0))")

    # 1B: Exact numerical check of Identities (I), (II), and (I)+(II) on irreducible U(n) sols of E(R,U)=0
    rng = np.random.default_rng(42)
    cases = [
        ("n=3 distinct", np.array([0.608, 1.251, 2.029]), 16),
        ("n=4 distinct", np.array([1.0, 2.0, 3.0, 4.0]), 16),
        ("n=4 degen r1=r2", np.array([1.0, 1.0, 2.3, 3.7]), 16),
        ("n=5 distinct", np.array([0.7, 1.3, 2.1, 3.0, 4.2]), 14),
    ]
    print("\n  Verification on irreducible complex U(n) solutions of E(R, U) = 0:")
    print(f"  {'Case':18s} | {'Found':>5s} | {'max|Id(I)|':>10s} | {'max|Id(II)|':>11s} | {'max|Sum|':>10s} | {'max u_ii':>9s} | {'max H_ii':>9s}")
    print("  " + "-" * 86)

    for label, r, n_trials in cases:
        n = len(r)
        Rinv = np.diag(1.0 / r)
        R2 = np.diag(r ** 2)
        Rinv2 = np.diag(1.0 / (r ** 2))
        I1 = np.where(np.isclose(r, r[0]))[0]
        Ig = np.where(r > r[0] + 1e-12)[0]
        found = 0
        max_id1 = 0.0
        max_id2 = 0.0
        max_sum = 0.0
        max_uii = -1e9
        max_hii = -1e9

        for _ in range(n_trials):
            x0 = rng.normal(size=n * n) * 1.5

            def res_E(xv):
                U = make_unitary_from_params(n, xv)
                B = U @ Rinv2 @ U.conj().T
                E = (U @ Rinv - Rinv @ U.conj().T) - (B @ R2 - R2 @ B)
                mix = np.linalg.norm(U[np.ix_(I1, Ig)]) + np.linalg.norm(U[np.ix_(Ig, I1)])
                return np.concatenate([E.real.ravel(), E.imag.ravel()]) * min(1.0 / np.sqrt(mix ** 2 + 1e-4), 10.0)

            sol = least_squares(res_E, x0, xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=450)
            U = make_unitary_from_params(n, sol.x)
            B = U @ Rinv2 @ U.conj().T
            E = (U @ Rinv - Rinv @ U.conj().T) - (B @ R2 - R2 @ B)
            mix = np.linalg.norm(U[np.ix_(I1, Ig)]) + np.linalg.norm(U[np.ix_(Ig, I1)])
            if np.linalg.norm(E) < 1e-9 and mix > 1e-2:
                P1U = U[np.ix_(I1, I1)]
                assert float(np.linalg.norm(P1U - P1U.conj().T)) < 1e-8
                _, W1 = np.linalg.eigh(0.5 * (P1U + P1U.conj().T))
                W = np.eye(n, dtype=complex)
                W[np.ix_(I1, I1)] = W1
                U = W.conj().T @ U @ W
                B = U @ Rinv2 @ U.conj().T
                C = Rinv @ U.conj().T @ R2 @ U @ Rinv
                Hmat = U @ Rinv + R2 @ B - C
                for i in I1:
                    if np.linalg.norm(U[i, Ig]) + np.linalg.norm(U[Ig, i]) > 1e-4:
                        found += 1
                        uii = float(np.real(U[i, i]))
                        bii = float(np.real(B[i, i]))
                        cii = float(np.real(C[i, i]))
                        hii = float(np.real(Hmat[i, i]))
                        lhs1 = r[i] * uii * (1.0 - r[i] ** 2 * bii)
                        rhs1 = sum(
                            (r[i] ** 2 / (r[j] ** 2 - r[i] ** 2))
                            * ((r[i] / r[j]) * np.real(U[i, j] * U[j, i]) - abs(U[j, i]) ** 2)
                            for j in Ig
                        )
                        lhs2 = r[i] * uii * (cii - 1.0)
                        rhs2 = sum(
                            (r[j] ** 2 / (r[j] ** 2 - r[i] ** 2))
                            * ((r[i] / r[j]) * np.real(U[i, j] * U[j, i]) - abs(U[i, j]) ** 2)
                            for j in Ig
                        )
                        lhs_sum = r[i] * uii * (cii - r[i] ** 2 * bii)
                        rhs_sum = sum(
                            (-r[j] ** 2 * abs(U[i, j]) ** 2 - r[i] ** 2 * abs(U[j, i]) ** 2
                             + (r[i] ** 2 + r[j] ** 2) * (r[i] / r[j]) * np.real(U[i, j] * U[j, i]))
                            / (r[j] ** 2 - r[i] ** 2)
                            for j in Ig
                        )
                        max_id1 = max(max_id1, abs(lhs1 - rhs1))
                        max_id2 = max(max_id2, abs(lhs2 - rhs2))
                        max_sum = max(max_sum, abs(lhs_sum - rhs_sum))
                        max_uii = max(max_uii, uii)
                        max_hii = max(max_hii, hii)
                        assert uii < 0.0 and hii < 0.0
        assert found >= 1 and max_sum < 1e-11
        print(f"  {label:18s} | {found:5d} | {max_id1:10.2e} | {max_id2:11.2e} | {max_sum:10.2e} | {max_uii:+9.4f} | {max_hii:+9.4f}")

    print("  [PASS] Suite 1: Exact SymPy SOS certificate and all-n D=I_n identities passed!\n")


# ==============================================================================
# SUITE 2: THEOREM 2 — GOLD-1, RESULTANT-FREE n=2, OSTROWSKI-TAUSSKY, GRAM-HOLDER
# ==============================================================================

def run_suite_2():
    print("=" * 84)
    print("SUITE 2 (THEOREM 2): GOLD-1 SIMILARITY, RESULTANT-FREE n=2, OSTROWSKI, GRAM-HOLDER")
    print("=" * 84)

    # --- 2A: Exact SymPy Q Proof of Resultant-Free n = 2 Complex Global Rigidity ---
    print("\n[Suite 2A] Exact SymPy Q Certification of ALL Branches of Resultant-Free n = 2 Proof:")
    t1, t2, Lam, c, s = sp.symbols("t1 t2 Lam c s", real=True, positive=True)
    x1, x2 = 1 + t1 ** 2, 1 + t2 ** 2
    X_m = sp.diag(x1, x2)
    Xinv_m = sp.diag(1 / x1, 1 / x2)
    T_m = sp.diag(t1, t2)
    Tinv_m = sp.diag(1 / t1, 1 / t2)

    # (i) Real O(2) branch (b_1 = 0, c != 0): exact GOLD-1 Tr(Z) - Tr(G) factorization
    for label, eps in [("SO(2) eps=+1", 1), ("O(2)\\SO(2) eps=-1", -1)]:
        U2 = sp.Matrix([[c, -s], [eps * s, eps * c]])
        G2 = Lam * Xinv_m * U2 * T_m
        G2inv = (1 / Lam) * Tinv_m * U2.T * X_m
        det_eq = sp.simplify(((sp.eye(2) - G2inv).det() - (sp.eye(2) - Xinv_m).det()).subs(s ** 2, 1 - c ** 2))
        c_sol = sp.solve(det_eq, c)[0]
        Z2 = Lam ** 2 * G2inv * G2inv * Xinv_m * (G2 - sp.eye(2))
        tr_diff = sp.factor(sp.simplify((Z2.trace() - G2.trace()).subs(s ** 2, 1 - c ** 2).subs(c, c_sol)))
        # Verify exact 2-factor identity
        f1 = x1 ** 2 * x2 ** 2 - eps * Lam ** 2 * t1 * t2
        f2 = x1 ** 2 * x2 ** 2 - Lam ** 2 * t1 ** 2 * t2 ** 2 * (1 + t1 ** 2 + t2 ** 2)
        expected = -f1 * f2 / (Lam ** 2 * t1 ** 2 * t2 ** 2 * x1 ** 2 * x2 ** 2 * (1 + eps * t1 * t2))
        assert sp.simplify(tr_diff - expected) == 0
        # Check Factor 2 kill!
        Lam2_f2 = x1 ** 2 * x2 ** 2 / (t1 ** 2 * t2 ** 2 * (1 + t1 ** 2 + t2 ** 2))
        c2m1_f2 = sp.factor(sp.simplify((c_sol ** 2 - 1).subs(Lam ** 2, Lam2_f2)))
        trP_expr = 1 / x1 + 1 / x2 - (c_sol / Lam) * (1 / t1 + eps / t2)
        trP_f2 = sp.factor(sp.simplify(trP_expr.subs(Lam ** 2, Lam2_f2)))
        discP_f2 = sp.factor(sp.simplify(trP_f2 ** 2 - 4 * t1 ** 2 * t2 ** 2 / (x1 ** 2 * x2 ** 2)))
        assert trP_f2 == 1 / (x1 * x2)
        assert sp.simplify(discP_f2 + (4 * t1 ** 2 * t2 ** 2 - 1) / (x1 ** 2 * x2 ** 2)) == 0
        if eps == 1:
            assert sp.simplify(c2m1_f2 + (2 * t1 * t2 - 1) / (t1 + t2) ** 2) == 0
        else:
            assert sp.simplify(c2m1_f2 - (2 * t1 * t2 + 1) / (t1 - t2) ** 2) == 0
        print(f"  Real {label:16s}: GOLD-1 Tr(Z)-Tr(G) EXACT | F2: c^2-1={c2m1_f2}, disc(P)={discP_f2}")

    # (ii) Edge cases: c = 0 (eps = -1) & (eps = -1, t1*t2 = 1)
    U_c0 = sp.Matrix([[0, -1], [-1, 0]])
    G_c0 = Lam * Xinv_m * U_c0 * T_m
    G_c0_inv = (1 / Lam) * Tinv_m * U_c0.T * X_m
    Z_c0 = Lam ** 2 * G_c0_inv * G_c0_inv * Xinv_m * (G_c0 - sp.eye(2))
    tr_c0 = sp.factor(sp.simplify(Z_c0.trace() - G_c0.trace()))
    assert sp.simplify(tr_c0 + (x1 + x2) / (t1 * t2)) == 0
    print(f"  Edge c=0, eps=-1     : GOLD-1 Tr(Z)-Tr(G) = {tr_c0} < 0 [EXACT]")

    t2_inv = 1 / t1
    x2_inv = 1 + t2_inv ** 2
    Lam2_e = (t1 ** 2 + 1) ** 4 / (t1 ** 2 * (t1 ** 4 + t1 ** 2 + 1))
    U_e = sp.Matrix([[c, -s], [-s, -c]])
    G_e = sp.sqrt(Lam2_e) * sp.diag(1 / x1, 1 / x2_inv) * U_e * sp.diag(t1, t2_inv)
    G_e_inv = (1 / sp.sqrt(Lam2_e)) * sp.diag(1 / t1, 1 / t2_inv) * U_e.T * sp.diag(x1, x2_inv)
    Z_e = Lam2_e * G_e_inv * G_e_inv * sp.diag(1 / x1, 1 / x2_inv) * (G_e - sp.eye(2))
    c_sol_e = sp.solve(sp.simplify((Z_e.trace() - G_e.trace()).subs(s ** 2, 1 - c ** 2)), c)[0]
    c2m1_e = sp.factor(sp.simplify(c_sol_e ** 2 - 1))
    assert sp.simplify(c2m1_e - 3 * t1 ** 2 / (t1 ** 2 - 1) ** 2) == 0
    print(f"  Edge t1*t2=1, eps=-1 : GOLD-1 => c^2 - 1 = {c2m1_e} > 0 [EXACT]")

    # (iii) Complex branch (b_1 != 0): exact u-cancellation & disc(P) < 0
    b1, c_v, u = sp.symbols("b1 c_v u", real=True)
    a2_e = ((t1 ** 2 - t2 ** 2) / u + u) / (2 * t1)
    a1_e = (u - (t1 ** 2 - t2 ** 2) / u) / (2 * t2)
    b1_sq = sp.factor(sp.simplify(1 - a1_e ** 2))
    w1b = a1_e + sp.I * b1
    w2b = a2_e - sp.I * (t2 / t1) * b1
    det_IG = 1 - (c_v / Lam) * (x1 * w1b / t1 + x2 * w2b / t2) + (x1 * x2 / (Lam ** 2 * t1 * t2)) * w1b * w2b
    im_det = sp.simplify(sp.im(det_IG) / b1)
    c_over_Lam = sp.solve(im_det, c_v)[0] / Lam
    re_det = sp.simplify(sp.re(det_IG).subs(c_v, Lam * c_over_Lam).subs(b1 ** 2, b1_sq) - t1 ** 2 * t2 ** 2 / (x1 * x2))
    Lam2_c = sp.factor(sp.solve(re_det, Lam ** 2)[0])
    c2_c = sp.factor(sp.simplify((c_over_Lam ** 2 * Lam ** 2).subs(Lam ** 2, Lam2_c)))
    trP_c = sp.factor(sp.simplify((1 / x1 + 1 / x2 - c_over_Lam * (a1_e / t1 + a2_e / t2)).subs(Lam ** 2, Lam2_c)))
    discP_c = sp.factor(sp.simplify(trP_c ** 2 - 4 * t1 ** 2 * t2 ** 2 / (x1 ** 2 * x2 ** 2)))
    assert sp.simplify(Lam2_c - x1 ** 2 * x2 ** 2 / (t1 ** 2 * t2 ** 2 * (1 + t1 ** 2 + t2 ** 2))) == 0
    assert sp.simplify(c2_c - (1 + t1 ** 2 + t2 ** 2) / u ** 2) == 0
    assert trP_c == 1 / (x1 * x2) and sp.simplify(discP_c + (4 * t1 ** 2 * t2 ** 2 - 1) / (x1 ** 2 * x2 ** 2)) == 0
    print(f"  Complex branch b1!=0 : Lam^2 = {Lam2_c}, c^2 = {c2_c}, disc(P) = {discP_c} < 0 [EXACT]")

    # (iv) Factor 1 (SO(2), Lam^2 t1 t2 = x1^2 x2^2): exact explicit D > 0 with G D = D X & P D^3 = Lam^-2 G D^3 G^T
    aa, bb, ss = sp.symbols("aa bb ss")
    t1p, t2p = aa ** 2, bb ** 2
    x1p, x2p = 1 + t1p ** 2, 1 + t2p ** 2
    Lam_p = x1p * x2p / (aa * bb)
    c_p = aa * bb * (x1p + x2p) / ((t1p + t2p) * (1 + t1p * t2p))
    F_poly = t1p ** 3 * t2p + t1p ** 2 * t2p ** 2 + t1p * t2p ** 3 + 2 * t1p * t2p - 1
    s2_val = -(t1p - t2p) ** 2 * F_poly / ((t1p + t2p) ** 2 * (1 + t1p * t2p) ** 2)

    def red_s(expr):
        num, den = sp.fraction(sp.together(expr))
        p = sp.Poly(sp.expand(num), ss)
        res = sp.Integer(0)
        for (deg,), coeff in p.terms():
            q, r_mod = divmod(deg, 2)
            res += coeff * (s2_val ** q) * (ss ** r_mod)
        return sp.cancel(res / den)

    Up = sp.Matrix([[c_p, -ss], [ss, c_p]])
    Gp = Lam_p * sp.diag(1 / x1p, 1 / x2p) * Up * sp.diag(t1p, t2p)
    Gpinv = (1 / Lam_p) * sp.diag(1 / t1p, 1 / t2p) * Up.T * sp.diag(x1p, x2p)
    Pp = (Gpinv * sp.diag(1 / x1p, 1 / x2p) * (Gp - sp.eye(2))).applyfunc(red_s)
    d2_p = t1p * x1p / (t2p * x2p)
    b_p = sp.factor(red_s(Gp[1, 0] / (x1p - Gp[1, 1])))
    D_p = sp.Matrix([[1, b_p], [b_p, d2_p]])
    det_D_p = sp.factor(red_s(D_p.det()))
    assert (Gp * D_p - D_p * sp.diag(x1p, x2p)).applyfunc(red_s) == sp.zeros(2, 2)
    R_p = (D_p ** 3).applyfunc(red_s)
    assert (Pp * R_p - (1 / Lam_p ** 2) * Gp * R_p * Gp.T).applyfunc(red_s) == sp.zeros(2, 2)
    assert sp.simplify(det_D_p - t1p * (t1p + t2p) ** 2 * (1 + t1p * t2p) / (t2p * x2p ** 2)) == 0
    print(f"  Factor 1 (SO(2))     : G D - D X = 0, P D^3 - Lam^-2 G D^3 G^T = 0, det(D) = {det_D_p} > 0 [EXACT]")

    # --- 2B: All-n Matrix & Adversarial Verifications ---
    print("\n[Suite 2B] All-n GOLD-1, R^-1-Polar Unitarity, Gram-Holder, Ostrowski-Taussky, & n=3 Diagnostics:")
    for rk in [2, 3, 4, 5]:
        Lm, ds, Q = solve_rg_p32_Q(rk)
        D = np.diag(ds)
        M = D + Q @ D @ Q
        X = np.diag(ds ** (-0.5)) @ M @ np.diag(ds ** (-0.5))
        G = np.diag(ds ** 0.5) @ M @ np.diag(ds ** (-1.5))
        R = np.diag(ds ** 3)
        Rinv = np.diag(ds ** (-3))
        Ginv = np.linalg.inv(G)
        Xinv = np.linalg.inv(X)
        P = Ginv @ Xinv @ (G - np.eye(rk))
        Z = (Lm ** 2) * Ginv @ Ginv @ Xinv @ (G - np.eye(rk))
        err_gold = float(np.linalg.norm(Z - R @ G.T @ Rinv))
        # Check R^-1-polar unitarity of L = Lam^-1 P^{-1/2} G: R^{-1/2} L R^{1/2} in U(rk)
        R12 = np.diag(ds ** 1.5)
        R12i = np.diag(ds ** (-1.5))
        P_sym = 0.5 * (R12i @ P @ R12 + (R12i @ P @ R12).T)
        evP, VP = np.linalg.eigh(P_sym)
        assert float(np.min(evP)) > 0.0
        P_m12_sym = (VP * (evP ** (-0.5))) @ VP.T
        W0 = (1.0 / Lm) * P_m12_sym @ (R12i @ G @ R12)
        err_unit = float(np.linalg.norm(W0 @ W0.T - np.eye(rk)))
        assert err_gold < 1e-11 and err_unit < 1e-12
        print(f"  r={rk} RG block: GOLD-1 err = {err_gold:.2e} | R^-1-polar unitarity err = {err_unit:.2e}")

    # Exact Gram-Schur & Strict Gram-Holder across 25 random complex non-symmetric (D, Q, Y)
    rng = np.random.default_rng(2026)
    max_gs_err = 0.0
    min_gh_gap = 1e9
    for _ in range(25):
        n = 4
        d = rng.uniform(0.1, 2.0, size=n)
        D = np.diag(d)
        Dinv = np.diag(1.0 / d)
        Uq = random_unitary(rng, n)
        Q = (Uq * rng.uniform(0.2, 2.5, size=n)) @ Uq.conj().T
        Y = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        A = D + Y @ D @ Q
        MQ = D + Q @ D @ Q
        MX_t = D + Y @ D @ Y.conj().T
        lhs = MX_t - A @ np.linalg.solve(MQ, A.conj().T)
        rhs = (Y - Q) @ np.linalg.solve(Dinv + Q @ Dinv @ Q, (Y - Q).conj().T)
        max_gs_err = max(max_gs_err, float(np.linalg.norm(lhs - rhs)))
        for q in (1.0, 2.0, 3.0):
            gap = schatten_norm(MX_t, q) * schatten_norm(MQ, q) - schatten_norm(A, q) ** 2
            min_gh_gap = min(min_gh_gap, gap)
            assert gap > 0.0
    assert max_gs_err < 1e-12
    print(f"  Gram-Schur & Gram-Holder (25 random complex n=4): max_id_err = {max_gs_err:.2e}, min_strict_gap = {min_gh_gap:+.3e}")

    # Ostrowski-Taussky Contraction Rigidity check over 30 random non-identity complex Z with Re(Z) <= I
    min_ot_gap = 1e9
    for _ in range(30):
        n = 4
        Uk = random_unitary(rng, n)
        K = (Uk * rng.uniform(0.05, 0.9, size=n)) @ Uk.conj().T
        K12 = mat_sqrt_pd(K)
        # Build Z = (I - P_pos) + i S_herm with P_pos >= 0, S_herm = S_herm^* (not both 0)
        G0 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        P_pos = 0.1 * (G0 @ G0.conj().T)
        S0 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        S_herm = 0.5 * (S0 + S0.conj().T)
        Z = (np.eye(n) - P_pos) + 1j * S_herm
        B = np.eye(n) - K12 @ Z @ K12
        gap = abs(np.linalg.det(B)) - float(np.real(np.linalg.det(np.eye(n) - K)))
        min_ot_gap = min(min_ot_gap, gap)
        assert gap > 0.0
    print(f"  Ostrowski-Taussky |det(I-K^1/2 Z K^1/2)| > det(I-K) (30 random complex n=4): min_gap = {min_ot_gap:+.3e}")

    # n=3 GOLD-1 R-free spectral test on RG3 X-spectrum (mult = 0.95, 1.00, 1.05)
    Lm3, ds3, Q3 = solve_rg_p32_Q(3)
    D3 = np.diag(ds3)
    M3 = D3 + Q3 @ D3 @ Q3
    X3_raw = np.diag(ds3 ** (-0.5)) @ M3 @ np.diag(ds3 ** (-0.5))
    x3 = np.sort(np.linalg.eigvalsh(X3_raw))
    t3 = np.sqrt(x3 - 1.0)
    X3 = np.diag(x3)
    X3inv = np.diag(1.0 / x3)
    T3 = np.diag(t3)
    T3inv = np.diag(1.0 / t3)
    striu3 = np.triu_indices(3, 1)
    triu3 = np.triu_indices(3)
    rng3 = np.random.default_rng(999)
    print("\n  n=3 GOLD-1 R-free spectral diagnostic on RG3 X-spectrum (SO(3), 20 restarts/mult):")
    for mult in (0.95, 1.00, 1.05):
        Lm_t = Lm3 * mult
        hits = 0
        max_sym_err = 0.0
        for _ in range(20):
            x0 = rng3.normal(size=3) * 0.9

            def res_cp(xv):
                Sm = np.zeros((3, 3))
                Sm[striu3] = xv
                Sm = Sm - Sm.T
                U = expm(Sm)
                Gm = Lm_t * X3inv @ U @ T3
                Gminv = (1.0 / Lm_t) * T3inv @ U.T @ X3
                Zm = (Lm_t ** 2) * Gminv @ Gminv @ X3inv @ (Gm - np.eye(3))
                return np.poly(Zm)[1:] - np.poly(Gm)[1:]

            sol = least_squares(res_cp, x0, xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=350)
            Sm = np.zeros((3, 3))
            Sm[striu3] = sol.x
            Sm = Sm - Sm.T
            U = expm(Sm)
            Gm = Lm_t * X3inv @ U @ T3
            Gminv = (1.0 / Lm_t) * T3inv @ U.T @ X3
            Zm = (Lm_t ** 2) * Gminv @ Gminv @ X3inv @ (Gm - np.eye(3))
            Pm = Gminv @ X3inv @ (Gm - np.eye(3))
            if np.linalg.norm(np.poly(Zm) - np.poly(Gm)) < 1e-10:
                evP = np.linalg.eigvals(Pm)
                if np.max(np.abs(evP.imag)) < 1e-8 and np.min(evP.real) > 0:
                    hits += 1
                    A_lin = np.zeros((9, 6))
                    for k in range(6):
                        E = np.zeros((3, 3))
                        ii, jj = triu3[0][k], triu3[1][k]
                        E[ii, jj] = E[jj, ii] = 1.0
                        A_lin[:, k] = (Pm @ E - (1.0 / Lm_t ** 2) * Gm @ E @ Gm.T).ravel()
                    _, _, Vt = np.linalg.svd(A_lin)
                    v = Vt[-1]
                    Rm = np.zeros((3, 3))
                    for k in range(6):
                        ii, jj = triu3[0][k], triu3[1][k]
                        Rm[ii, jj] = Rm[jj, ii] = v[k]
                    if np.trace(Rm) < 0:
                        Rm = -Rm
                    evR, VR = np.linalg.eigh(Rm)
                    assert float(evR[0]) > 1e-12
                    Dm = (VR * (evR ** (1.0 / 3.0))) @ VR.T
                    Dminv = (VR * (evR ** (-1.0 / 3.0))) @ VR.T
                    max_sym_err = max(max_sym_err, float(np.linalg.norm(Gm - Dm @ X3 @ Dminv)))
        if mult != 1.00:
            assert hits == 0
            print(f"    mult={mult:.2f} (Lam={Lm_t:.4f}): hits={hits:2d}/20 (0 off-manifold hits)")
        else:
            assert hits >= 15 and max_sym_err < 1e-9
            print(f"    mult={mult:.2f} (Lam={Lm_t:.4f}): hits={hits:2d}/20, ALL satisfy G=R^(1/3) X R^(-1/3) (max_err={max_sym_err:.2e})")

    print("  [PASS] Suite 2: ALL exact SymPy n=2 proofs, GOLD-1, Ostrowski, & Gram-Holder checks passed!\n")


# ==============================================================================
# SUITE 3: THEOREM 3 — DUAL 1-SQUARE, GAUGE, (R,W,Q), & 5-LINE S=S^* => S=P
# ==============================================================================

def run_suite_3():
    print("=" * 84)
    print("SUITE 3 (THEOREM 3): DUAL 1-SQUARE, GAUGE, (R,W,Q), & 5-LINE S=S^* => S=P")
    print("=" * 84)

    rng = np.random.default_rng(2026)

    # 3A: Non-Symmetric Dual 1-Square Identity across 25 random complex non-Hermitian Z_1
    max_d1sq_err = 0.0
    for _ in range(25):
        n = 3
        av = float(rng.uniform(1.15, 2.5))
        Lm = (1.0 + av ** 2) ** 2 / av
        Z1 = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        X = Z1.conj().T @ Z1
        sc = np.sqrt(0.8 * av ** 2 / float(np.max(np.linalg.eigvalsh(X))))
        Z1 = Z1 * sc
        X = Z1.conj().T @ Z1
        assert float(np.linalg.norm(Z1 - Z1.conj().T)) > 1e-2
        IpX_inv = np.linalg.inv(np.eye(n) + X)
        E_Z = Lm * Z1.conj().T @ IpX_inv @ Z1 - Z1 - Z1.conj().T
        q = float(rng.uniform(0.0, 0.9 * av))
        Mid = Lm * IpX_inv - q * np.eye(n)
        Phi = np.linalg.inv(Mid)
        lhs = E_Z - q * X + Phi
        rhs = (Z1.conj().T - Phi) @ Mid @ (Z1 - Phi)
        max_d1sq_err = max(max_d1sq_err, float(np.linalg.norm(lhs - rhs)))
    assert max_d1sq_err < 1e-12
    print(f"  [3A] Non-Symmetric Dual 1-Square (25 random complex non-Hermitian Z_1): max_err = {max_d1sq_err:.2e}")

    # 3B: Constructive Complex-to-Real Gauge Equivalence test on randomly phase/unitary-gauged r = 2, 3, 4 blocks
    max_im_Q = 0.0
    max_im_Y = 0.0
    max_comm_D = 0.0
    max_e0_err = 0.0
    for rk in [2, 3, 4]:
        Lm, ds, Q_real = solve_rg_p32_Q(rk)
        D = np.diag(ds)
        e0 = np.zeros(rk, dtype=complex)
        e0[0] = 1.0
        for _ in range(5):
            # Apply random diagonal complex phase gauge Phi in U(1)^rk fixing e0 (commuting with D)
            phases = np.concatenate([[1.0], np.exp(1j * rng.uniform(0, 2 * np.pi, size=rk - 1))])
            Pg = np.diag(phases)
            Q_c = Pg @ Q_real @ Pg.conj().T
            Y_c = Q_c.copy()
            X_c = np.diag(ds ** (-0.5)) @ (Y_c.conj().T @ D @ Y_c) @ np.diag(ds ** (-0.5))
            # Recover real gauge purely via Theorem 3(b) constructive proof!
            _, VQ = np.linalg.eigh(0.5 * (Q_c + Q_c.conj().T))
            _, VX = np.linalg.eigh(0.5 * (X_c + X_c.conj().T))
            # Align phases so U_Q e0 and U_X e0 are strictly positive real!
            phQ = VQ[0, :]
            phQ = phQ / np.abs(phQ)
            VQ = VQ * np.conj(phQ)[None, :]
            phX = VX[0, :]
            phX = phX / np.abs(phX)
            VX = VX * np.conj(phX)[None, :]
            UQ = VQ.conj().T
            UX = VX.conj().T
            S_mat = UX @ np.diag(ds ** 1.5) @ UQ.conj().T
            T_mat = UX @ (np.diag(ds ** 0.5) @ Y_c @ D) @ UQ.conj().T
            assert float(np.linalg.norm(S_mat.imag)) < 1e-12 and float(np.linalg.norm(T_mat.imag)) < 1e-12
            OX, _, OQt = np.linalg.svd(S_mat.real)
            # Align leading Perron column sign so OX^T 1_X = +e0
            if float(np.dot(OX[:, 0], (UX @ e0).real)) < 0:
                OX[:, 0] *= -1.0
                OQt[0, :] *= -1.0
            W = OX.T @ UX
            Q_rec = W @ Q_c @ W.conj().T
            Y_rec = W @ Y_c @ W.conj().T
            max_comm_D = max(max_comm_D, float(np.linalg.norm(W @ D - D @ W)))
            max_e0_err = max(max_e0_err, float(np.linalg.norm(W @ e0 - e0)))
            max_im_Q = max(max_im_Q, float(np.linalg.norm(Q_rec.imag)))
            max_im_Y = max(max_im_Y, float(np.linalg.norm(Y_rec.imag)))
    assert max(max_comm_D, max_e0_err, max_im_Q, max_im_Y) < 1e-12
    print(f"  [3B] Complex-to-Real Gauge Recovery (15 gauged r=2..4 blocks): [W,D]={max_comm_D:.2e}, |We0-e0|={max_e0_err:.2e}, |Im Q|={max_im_Q:.2e}, |Im Y|={max_im_Y:.2e}")

    # 3C: Exact (R, W, Q) Master Collapse W^* R W = R K_W on r = 2..5 RG blocks
    max_mr_err = 0.0
    for rk in [2, 3, 4, 5]:
        Lm, ds, Q = solve_rg_p32_Q(rk)
        D = np.diag(ds)
        Dinv = np.diag(1.0 / ds)
        R = np.diag(ds ** 3)
        W = Dinv @ Q @ D
        KW = Lm * W @ np.linalg.inv(np.eye(rk) + W @ Q) - np.eye(rk)
        _, xp = get_xpm_p32(Lm)
        av = np.sqrt(xp)
        spv = av * (av ** 2 - 1.0)
        F0 = Q @ D @ Q @ D @ Q - D @ Q @ D
        T_val = float(spv - F0[0, 0])
        e0e0 = np.zeros((rk, rk))
        e0e0[0, 0] = 1.0
        KW_alt = (W + spv * np.eye(rk) - T_val * e0e0) @ np.linalg.inv(Q)
        err1 = float(np.linalg.norm(W.T @ R @ W - R @ KW))
        err2 = float(np.linalg.norm(KW - KW_alt))
        max_mr_err = max(max_mr_err, err1, err2)
    assert max_mr_err < 1e-13
    print(f"  [3C] (R, W, Q) Master Collapse W^* R W = R K_W (r=2..5): max_err = {max_mr_err:.2e}")

    # 3D: 5-Line Unconditional All-n Complex S = S^* => S = P for Standalone (MIRACLE-3)
    # Part (i): Exact complex block-Schur & trace-contradiction identity across (p, q) in {(1,1), (2,1), (2,2), (3,2)}
    max_blk_err = 0.0
    max_tr_err = 0.0
    min_schur_ev = 1e9
    for p_dim, q_dim in [(1, 1), (2, 1), (2, 2), (3, 2)]:
        n_tot = p_dim + q_dim
        for trial in range(10):
            G0 = rng.normal(size=(n_tot, n_tot)) + 1j * rng.normal(size=(n_tot, n_tot))
            D_inv = G0 @ G0.conj().T + 0.3 * np.eye(n_tot)
            E_b = D_inv[:p_dim, :p_dim]
            K_b = -D_inv[:p_dim, p_dim:]
            H_b = D_inv[p_dim:, p_dim:]
            H_inv = np.linalg.inv(H_b)
            Schur_E = E_b - K_b @ H_inv @ K_b.conj().T
            min_schur_ev = min(min_schur_ev, float(np.min(np.linalg.eigvalsh(0.5 * (Schur_E + Schur_E.conj().T)))))
            if trial == 0:
                R_b = np.zeros((p_dim, q_dim), dtype=complex)
            else:
                R_b = rng.normal(size=(p_dim, q_dim)) + 1j * rng.normal(size=(p_dim, q_dim))
            Off = np.zeros((n_tot, n_tot), dtype=complex)
            Off[:p_dim, p_dim:] = R_b
            Off[p_dim:, :p_dim] = R_b.conj().T
            X_blk = D_inv @ Off @ D_inv
            # Exact block identities: X_{+-} = E R H + K R^* K (= -B_P), X_{--} = -(H R^* K + K^* R H) (= -C)
            B_P = -(E_b @ R_b @ H_b + K_b @ R_b.conj().T @ K_b)
            C_b = H_b @ R_b.conj().T @ K_b + K_b.conj().T @ R_b @ H_b
            err_pm = float(np.linalg.norm(X_blk[:p_dim, p_dim:] + B_P))
            err_mm = float(np.linalg.norm(X_blk[p_dim:, p_dim:] + C_b))
            max_blk_err = max(max_blk_err, err_pm, err_mm)
            # Exact trace identity: Re Tr(R^* B_P) + (1/2)||U + U^*||_F^2 = -Tr(H^{1/2} R^* (E - K H^{-1} K^*) R H^{1/2}) <= 0
            H12 = mat_sqrt_pd(H_b)
            Hm12 = np.linalg.inv(H12)
            U_b = H12 @ R_b.conj().T @ K_b @ Hm12
            lhs_tr = float(np.real(np.trace(R_b.conj().T @ B_P))) + 0.5 * float(np.linalg.norm(U_b + U_b.conj().T, "fro") ** 2)
            rhs_tr = -float(np.real(np.trace(H12 @ R_b.conj().T @ Schur_E @ R_b @ H12)))
            err_c = float(np.linalg.norm((U_b + U_b.conj().T) - Hm12 @ C_b @ Hm12))
            max_tr_err = max(max_tr_err, abs(lhs_tr - rhs_tr), err_c)
            assert rhs_tr <= 1e-13
    assert max_blk_err < 1e-12 and max_tr_err < 1e-12 and min_schur_ev > 0.0

    # Part (ii): Exact singular-kernel S = diag(1.5, -1.5, 0.0) spectral splitting verification
    S_sing = np.diag([1.5, -1.5, 0.0]).astype(complex)
    P_sing = np.array([
        [2.0, 0.4 + 0.3j, 0.0],
        [0.4 - 0.3j, 1.5, 0.0],
        [0.0, 0.0, 0.9],
    ], dtype=complex)
    assert float(np.min(np.linalg.eigvalsh(P_sing))) > 0.0
    assert float(np.linalg.norm(S_sing @ S_sing @ P_sing - P_sing @ S_sing @ S_sing)) < 1e-14
    S_plus = S_sing[:1, :1]
    S_minus = -S_sing[1:, 1:]
    B_sing = P_sing[:1, 1:]
    R_sing = 2.0 * (S_plus @ S_plus) @ B_sing
    RHS_sing = S_sing @ S_sing @ P_sing - S_sing @ P_sing @ S_sing
    RHS_exp = np.zeros((3, 3), dtype=complex)
    RHS_exp[:1, 1:] = R_sing
    RHS_exp[1:, :1] = R_sing.conj().T
    sing_err = max(
        float(np.linalg.norm(S_plus @ B_sing - B_sing @ S_minus)),
        float(np.linalg.norm(RHS_sing - RHS_exp)),
        abs(float(np.real(np.trace(R_sing.conj().T @ B_sing))) - 2.0 * float(np.linalg.norm(S_plus @ B_sing, "fro") ** 2)),
    )
    assert sing_err < 1e-14 and float(np.min(np.linalg.eigvalsh(S_minus + P_sing[1:, 1:]))) > 0.0

    # Part (iii): Adversarial multi-start brick-wall check for indefinite S = S^* (n = 2, 3 singular, 4)
    wall_cases = [
        ("n=2 (+-1.5)", np.array([1.5, -1.5]), [(0, 1)]),
        ("n=3 (+-1.5, 0)", np.array([1.5, -1.5, 0.0]), [(0, 1)]),
        ("n=4 (+-1.5, +-0.9)", np.array([1.5, -1.5, 0.9, -0.9]), [(0, 1), (2, 3)]),
    ]
    wall_results = []
    for label, s_diag, pairs in wall_cases:
        nk = len(s_diag)
        S_m = np.diag(s_diag)
        triu_k = np.triu_indices(nk)
        n_sym = len(triu_k[0])
        min_rel = 1e9
        for _ in range(10):
            x0 = rng.normal(size=n_sym + nk + len(pairs)) * 0.6

            def res_wall(xv):
                Hd = np.zeros((nk, nk))
                Hd[triu_k] = xv[:n_sym]
                Hd = Hd + Hd.T - np.diag(np.diag(Hd))
                evd, Vd = np.linalg.eigh(Hd)
                evd = np.clip(evd, -3.0, 3.0)
                Dm = (Vd * np.exp(evd)) @ Vd.T
                p_diag = np.exp(np.clip(xv[n_sym:n_sym + nk], -3.0, 3.0))
                Pm = np.diag(p_diag)
                for idx_p, (ii, jj) in enumerate(pairs):
                    # Parameterize off-diagonal strictly inside PD bound |b| < sqrt(p_i p_j)
                    b_val = 0.95 * np.sqrt(p_diag[ii] * p_diag[jj]) * np.tanh(xv[n_sym + nk + idx_p])
                    Pm[ii, jj] = Pm[jj, ii] = b_val
                diff = Dm @ (S_m - Pm) @ Dm - (S_m @ S_m @ Pm - S_m @ Pm @ S_m)
                scale = np.linalg.norm(Dm @ (S_m - Pm) @ Dm) + np.linalg.norm(S_m @ S_m @ Pm - S_m @ Pm @ S_m) + 1e-12
                return diff[triu_k] / scale

            sol = least_squares(res_wall, x0, xtol=1e-12, ftol=1e-12, gtol=1e-12, max_nfev=300)
            # Re-evaluate true Frobenius relative residual
            xv = sol.x
            Hd = np.zeros((nk, nk))
            Hd[triu_k] = xv[:n_sym]
            Hd = Hd + Hd.T - np.diag(np.diag(Hd))
            evd, Vd = np.linalg.eigh(Hd)
            evd = np.clip(evd, -3.0, 3.0)
            Dm = (Vd * np.exp(evd)) @ Vd.T
            p_diag = np.exp(np.clip(xv[n_sym:n_sym + nk], -3.0, 3.0))
            Pm = np.diag(p_diag)
            for idx_p, (ii, jj) in enumerate(pairs):
                b_val = 0.95 * np.sqrt(p_diag[ii] * p_diag[jj]) * np.tanh(xv[n_sym + nk + idx_p])
                Pm[ii, jj] = Pm[jj, ii] = b_val
            lhs_w = Dm @ (S_m - Pm) @ Dm
            rhs_w = S_m @ S_m @ Pm - S_m @ Pm @ S_m
            rel = float(np.linalg.norm(lhs_w - rhs_w)) / float(np.linalg.norm(lhs_w) + np.linalg.norm(rhs_w))
            min_rel = min(min_rel, rel)
        assert min_rel > 5e-2
        wall_results.append((label, min_rel))
    wall_str = ", ".join(f"{lbl}: {val:.3e}" for lbl, val in wall_results)
    print(f"  [3D] 5-Line S=S^* => S=P Proof (40 complex blocks + singular ker(S)): blk_err={max_blk_err:.2e}, tr_err={max_tr_err:.2e}, sing_err={sing_err:.2e}")
    print(f"       Adversarial Indefinite S=S^* Brick Wall (10 starts each): {wall_str}")
    print("  [PASS] Suite 3: ALL Dual 1-Square, Gauge, Master Collapse, & 5-Line S=S^* => S=P checks passed!\n")


# ==============================================================================
# SUITE 4: THEOREM 4 — Q-DOT-FREE LINEARIZED OPERATOR L(Delta) & (H, 3K) FORM Q_3
# ==============================================================================

def run_suite_4():
    print("=" * 84)
    print("SUITE 4 (THEOREM 4): Q-DOT-FREE OPERATOR L(Delta) & (H, 3K) COERCIVITY FORM Q_3")
    print("=" * 84)

    def eval_L(Lam, D, Q, M, Delta):
        return (Lam * D @ Delta @ D
                - ((Delta.conj().T - Delta) @ D @ Q + Q @ D @ Delta) @ M
                - M @ (Delta @ D @ Q - Q @ D @ Delta.conj().T))

    def eval_Q_metrics(Lam, D, Q):
        n = D.shape[0]
        M = D + Q @ D @ Q
        # Full n^2-dimensional orthonormal basis of complex Hermitian space H_n
        herm_B = []
        for i in range(n):
            E = np.zeros((n, n), dtype=complex)
            E[i, i] = 1.0
            herm_B.append(E)
        for i in range(n):
            for j in range(i + 1, n):
                Er = np.zeros((n, n), dtype=complex)
                Er[i, j] = Er[j, i] = 1.0 / np.sqrt(2.0)
                herm_B.append(Er)
                Ei = np.zeros((n, n), dtype=complex)
                Ei[i, j] = 1j / np.sqrt(2.0)
                Ei[j, i] = -1j / np.sqrt(2.0)
                herm_B.append(Ei)
        nH = len(herm_B)
        MQD_p = M @ Q @ D + D @ Q @ M
        QHH = np.zeros((nH, nH))
        id_err = 0.0
        for a_i in range(nH):
            Ha = herm_B[a_i]
            LH_a = eval_L(Lam, D, Q, M, Ha)
            q_dir = float(np.real(np.trace(Ha @ LH_a)))
            q_alg = float(np.real(
                Lam * np.trace(D @ Ha @ D @ Ha)
                + 0.5 * np.trace(Ha @ Ha @ MQD_p)
                - 2.0 * np.trace(Ha @ Q @ D @ Ha @ M)
            ))
            id_err = max(id_err, abs(q_dir - q_alg))
            for b_i in range(nH):
                Hb = herm_B[b_i]
                QHH[a_i, b_i] = float(np.real(
                    Lam * np.trace(D @ Ha @ D @ Hb)
                    + 0.25 * np.trace((Ha @ Hb + Hb @ Ha) @ MQD_p)
                    - np.trace(Ha @ Q @ D @ Hb @ M)
                    - np.trace(Hb @ Q @ D @ Ha @ M)
                ))
        min_HH = float(np.min(np.linalg.eigvalsh(0.5 * (QHH + QHH.T))))
        # Full complex basis in C^{n x n} ~= R^{2 n^2} -> check alpha = 1 and alpha = 3
        basis = []
        for k in range(n * n):
            E = np.zeros((n, n), dtype=complex)
            E.ravel()[k] = 1.0
            basis.append(E)
        for k in range(n * n):
            E = np.zeros((n, n), dtype=complex)
            E.ravel()[k] = 1j
            basis.append(E)
        LE = [eval_L(Lam, D, Q, M, E) for E in basis]
        dim = 2 * n * n
        Q1 = np.zeros((dim, dim))
        Q3 = np.zeros((dim, dim))
        for i in range(dim):
            W1 = basis[i].conj().T
            W3 = 2.0 * basis[i].conj().T - basis[i]
            for j in range(dim):
                Q1[i, j] = float(np.real(np.trace(W1 @ LE[j])))
                Q3[i, j] = float(np.real(np.trace(W3 @ LE[j])))
        min_Q1 = float(np.min(np.linalg.eigvalsh(0.5 * (Q1 + Q1.T))))
        min_Q3 = float(np.min(np.linalg.eigvalsh(0.5 * (Q3 + Q3.T))))
        return min_HH, min_Q1, min_Q3, id_err

    # 4A: Finite-difference verification of L(Delta) & exact alpha-weighted (H, alpha*K) decomposition
    rng = np.random.default_rng(314)
    Lm3, ds3, Q3 = solve_rg_p32_Q(3)
    D3 = np.diag(ds3)
    M3 = D3 + Q3 @ D3 @ Q3
    G_q = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    dQ = 0.5 * (G_q + G_q.conj().T)
    Delta = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    dY = dQ + Delta
    eps_fd = 1e-7

    def diff_g2_g4(Q_in, Y_in):
        Mm = D3 + Y_in.conj().T @ D3 @ Y_in
        Am = D3 + Y_in @ D3 @ Q_in
        return (Lm3 * D3 @ Y_in @ D3 - Mm @ Am) - (Lm3 * D3 @ Q_in @ D3 - Am @ Am.conj().T)

    fd = (diff_g2_g4(Q3 + eps_fd * dQ, Q3 + eps_fd * dY) - diff_g2_g4(Q3 - eps_fd * dQ, Q3 - eps_fd * dY)) / (2.0 * eps_fd)
    exact_L = eval_L(Lm3, D3, Q3, M3, Delta)
    fd_err = float(np.linalg.norm(fd - exact_L)) / float(np.linalg.norm(exact_L))
    assert fd_err < 1e-9

    # Verify exact alpha-weighted identity Re Tr((H - i alpha K) L(H + i K)) for alpha in {1, 2, 3, 4}
    H_t = 0.5 * (Delta + Delta.conj().T)
    K_t = -0.5j * (Delta - Delta.conj().T)
    S0_t = 0.5 * (D3 @ Q3 @ M3 + M3 @ Q3 @ D3)
    C_t = 1j * (D3 @ Q3 @ M3 - M3 @ Q3 @ D3)
    max_alpha_err = 0.0
    for alpha in (1.0, 2.0, 3.0, 4.0):
        lhs_a = float(np.real(np.trace((H_t - 1j * alpha * K_t) @ exact_L)))
        qhh_h = float(np.real(np.trace(H_t @ eval_L(Lm3, D3, Q3, M3, H_t))))
        qhh_k = float(np.real(np.trace(K_t @ eval_L(Lm3, D3, Q3, M3, K_t))))
        rhs_a = (
            qhh_h + alpha * qhh_k
            + 0.5 * (3.0 - alpha) * float(np.real(np.trace(1j * (H_t @ K_t - K_t @ H_t) @ S0_t)))
            + 0.5 * (3.0 + alpha) * float(np.real(np.trace(H_t @ K_t @ C_t)))
        )
        max_alpha_err = max(max_alpha_err, abs(lhs_a - rhs_a))
    assert max_alpha_err < 1e-13
    # SymPy exact check of commuting AM-GM bound Lam - 4a = (a^2 - 1)^2 / a >= 0 & Lam - q(1+q^2) = (1+q^2)/q > 0
    a_sym, q_sym = sp.symbols("a_sym q_sym", positive=True)
    assert sp.simplify((1 + a_sym ** 2) ** 2 / a_sym - 4 * a_sym - (a_sym ** 2 - 1) ** 2 / a_sym) == 0
    assert sp.simplify((1 + q_sym ** 2) ** 2 / q_sym - q_sym * (1 + q_sym ** 2) - (1 + q_sym ** 2) / q_sym) == 0
    print(f"  [4A] Finite-Difference L(Delta) rel_err = {fd_err:.2e} | Exact alpha-weighted id_err = {max_alpha_err:.2e} | SymPy commuting bounds EXACT")

    # 4B: RG blocks r = 2..8 table (showing Q_HH > 0, Q_3 > 0 on ALL r = 2..8 while Q_1 flips negative at r = 5!)
    print("\n  [4B] Coercivity Table on Exact Symmetric RG Blocks (m = 2, r = 2..8):")
    print(f"  {'Rank r':>6s} | {'min(Q_HH)':>11s} | {'min(Q_1)':>11s} | {'min(Q_3)':>11s} | {'Q_3/Q_HH':>9s} | {'QHH_id_err':>11s}")
    print("  " + "-" * 72)
    for rk in [2, 3, 4, 5, 6, 7, 8]:
        Lm, ds, Q = solve_rg_p32_Q(rk)
        mHH, mQ1, mQ3, ierr = eval_Q_metrics(Lm, np.diag(ds), Q)
        assert mHH > 0.0 and mQ3 > 0.0 and ierr < 1e-13
        print(f"  {rk:6d} | {mHH:+11.4e} | {mQ1:+11.4e} | {mQ3:+11.4e} | {mQ3 / mHH:9.5f} | {ierr:11.2e}")

    # 4C: Commuting Holden analytic coercivity check + Extreme complex 2x2 & real 3x3 non-RG Holden sweeps
    min_comm_Q3 = 1e9
    for av in (1.05, 1.5, 3.0):
        Lm = (1.0 + av ** 2) ** 2 / av
        xm, _ = get_xpm_p32(Lm)
        qm = np.sqrt(xm)
        for d2 in (0.001, 0.2, 5.0):
            _, _, mQ3, _ = eval_Q_metrics(Lm, np.diag([1.0, d2]), np.diag([qm, av]))
            min_comm_Q3 = min(min_comm_Q3, mQ3)
            assert mQ3 > 0.0
    print(f"\n  [4C] Commuting (D, Q) Sweep (9 cases, a in {{1.05, 1.5, 3.0}}, d2 in [0.001, 5]): min(Q_3) = {min_comm_Q3:+.3e}")

    # Extreme complex 2x2 non-RG sweep
    min_2x2_HH = 1e9
    min_2x2_Q3 = 1e9
    cnt2 = 0
    for Lm in (4.0005, 4.05, 5.0, 15.0, 100.0):
        for d2 in (1e-4, 0.01, 0.2, 0.9):
            for q12 in (0.01, 0.2, 0.8):
                def res2(xv):
                    xv_c = np.clip(xv, -15.0, 15.0)
                    q11, q22, dv = np.exp(xv_c[0]), np.exp(xv_c[1]), np.exp(xv_c[2])
                    Dm = np.diag([1.0, dv])
                    Qm = np.array([[q11, q12], [q12, q22]])
                    Mm = Dm + Qm @ Dm @ Qm
                    R = Mm @ Mm - Lm * Dm @ Qm @ Dm
                    return np.array([R[0, 0], R[0, 1], R[1, 1]])

                sol = least_squares(res2, np.log([0.5, 1.0, d2]), xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=300)
                xv_c = np.clip(sol.x, -15.0, 15.0)
                q11, q22, dv = np.exp(xv_c)
                Dm = np.diag([1.0, dv])
                ph = np.exp(1j * float(rng.uniform(0.0, 2.0 * np.pi)))
                Qm = np.array([[q11, q12 * ph], [q12 * np.conj(ph), q22]], dtype=complex)
                Mm = Dm + Qm @ Dm @ Qm
                if np.linalg.norm(Mm @ Mm - Lm * Dm @ Qm @ Dm) < 1e-9 and float(np.min(np.linalg.eigvalsh(Qm))) > 1e-5:
                    cnt2 += 1
                    mHH, _, mQ3, _ = eval_Q_metrics(Lm, Dm, Qm)
                    min_2x2_HH = min(min_2x2_HH, mHH)
                    min_2x2_Q3 = min(min_2x2_Q3, mQ3)
                    assert mHH > 0.0 and mQ3 > 0.0
    assert cnt2 >= 15
    print(f"       Extreme Complex 2x2 Non-RG Sweep ({cnt2} sols, Lam in [4.0005, 100]): min(Q_HH) = {min_2x2_HH:+.3e}, min(Q_3) = {min_2x2_Q3:+.3e}")

    # Non-RG 3x3 sweep
    min_3x3_Q3 = 1e9
    cnt3 = 0
    triu3 = np.triu_indices(3)
    for _ in range(15):
        Lm_t = float(rng.uniform(4.1, 20.0))
        d_t = np.array([1.0, float(rng.uniform(0.01, 0.9)), float(rng.uniform(0.001, 0.5))])
        D_t = np.diag(d_t)
        Q0 = Q3 + 0.1 * rng.normal(size=(3, 3))
        Q0 = 0.5 * (Q0 + Q0.T)

        def res3(xv):
            Qm = np.zeros((3, 3))
            Qm[triu3] = xv
            Qm = Qm + Qm.T - np.diag(np.diag(Qm))
            Mm = D_t + Qm @ D_t @ Qm
            R = Mm @ Mm - Lm_t * D_t @ Qm @ D_t
            return R[triu3]

        sol = least_squares(res3, Q0[triu3], xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=350)
        Qm = np.zeros((3, 3))
        Qm[triu3] = sol.x
        Qm = Qm + Qm.T - np.diag(np.diag(Qm))
        Mm = D_t + Qm @ D_t @ Qm
        if np.linalg.norm(Mm @ Mm - Lm_t * D_t @ Qm @ D_t) < 1e-9 and float(np.min(np.linalg.eigvalsh(Qm))) > 1e-4:
            cnt3 += 1
            _, _, mQ3, _ = eval_Q_metrics(Lm_t, D_t, Qm)
            min_3x3_Q3 = min(min_3x3_Q3, mQ3)
            assert mQ3 > 0.0
    assert cnt3 >= 10
    print(f"       Non-RG 3x3 Holden Sweep ({cnt3} sols, perturbed D & Lam): min(Q_3) = {min_3x3_Q3:+.3e}")
    print("  [PASS] Suite 4: ALL Q-dot-free L(Delta) & (H, 3K) coercivity verifications passed!\n")


# ==============================================================================
# SUITE 5: THEOREM 5 — 100-DPS SCHOENBERG DISPROOF OF ALL-ORDER STP
# ==============================================================================

def run_suite_5():
    print("=" * 84)
    print("SUITE 5 (THEOREM 5): 100-DPS SCHOENBERG DISPROOF OF ALL-ORDER STP FOR M & Phi*M")
    print("=" * 84)

    mp.mp.dps = 100
    cases = [
        ("a = 1.005 (generic)", mp.mpf("1.005"), mp.mpf("7.5"), [5, 7]),
        ("m = 2 (a_cont)", mp.mpf("1.1027583306433794"), mp.mpf("10.0"), [5, 6, 7]),
    ]
    print(f"  {'Case':22s} | {'pi/alpha':>9s} | {'k':>2s} | {'det(M_kxk)':>18s} | {'det((Phi*M)_kxk)':>18s}")
    print("  " + "-" * 80)
    for label, a, sh, ks in cases:
        Lm = (1 + a ** 2) ** 2 / a
        spv = a * (a ** 2 - 1)
        b = mp.sqrt(a ** 2 + 1)
        ca = (2 * a ** 2 - 1) * b / (2 * a ** 3)
        alpha = mp.acos(ca)
        qe = 1 / (a * (b + a) ** 2)
        for k in ks:
            ts = [mp.mpf("4.0") + i * mp.mpf("1.5") for i in range(k)]
            us = [mp.mpf("4.0") + j * mp.mpf("1.5") + sh for j in range(k)]
            qs = [a * (mp.cosh(t) - ca) / (mp.cosh(t) + b / (2 * a)) for t in ts]
            xs = [a ** 2 * (mp.cosh(u) - (a ** 4 + 2 * a ** 2 - 1) / (2 * a ** 4)) / (mp.cosh(u) + 1) for u in us]
            assert all(qe < q < a for q in qs) and all(0 < x < a ** 2 for x in xs)
            assert qs == sorted(qs) and xs == sorted(xs)
            Mmat = mp.matrix([[1 / (spv - x * q + (1 + x) / (Lm - (1 + x) * q)) for q in qs] for x in xs])
            Tmat = mp.matrix([[((1 + x) / (Lm - (1 + x) * q)) / (spv - x * q + (1 + x) / (Lm - (1 + x) * q)) for q in qs] for x in xs])
            dM = mp.det(Mmat)
            dT = mp.det(Tmat)
            if k in (5, 7):
                assert dM < 0 and dT < 0
            print(f"  {label:22s} | {mp.nstr(mp.pi / alpha, 6):>9s} | {k:2d} | {mp.nstr(dM, 10):>18s} | {mp.nstr(dT, 10):>18s}")

    # Integer-angle contrast: exact alpha_a = pi / 5 (where f_{pi/5} is PF_inf => Phi*M is STP!)
    def f_a5(av):
        return (2 * av ** 2 - 1) * mp.sqrt(av ** 2 + 1) / (2 * av ** 3) - mp.cos(mp.pi / 5)

    a5 = mp.findroot(f_a5, mp.mpf("1.1244"))
    Lm5 = (1 + a5 ** 2) ** 2 / a5
    sp5 = a5 * (a5 ** 2 - 1)
    b5 = mp.sqrt(a5 ** 2 + 1)
    ca5 = mp.cos(mp.pi / 5)
    ts5 = [mp.mpf("4.0") + i * mp.mpf("1.5") for i in range(7)]
    us5 = [mp.mpf("4.0") + j * mp.mpf("1.5") + mp.mpf("10.0") for j in range(7)]
    qs5 = [a5 * (mp.cosh(t) - ca5) / (mp.cosh(t) + b5 / (2 * a5)) for t in ts5]
    xs5 = [a5 ** 2 * (mp.cosh(u) - (a5 ** 4 + 2 * a5 ** 2 - 1) / (2 * a5 ** 4)) / (mp.cosh(u) + 1) for u in us5]
    M5 = mp.matrix([[1 / (sp5 - x * q + (1 + x) / (Lm5 - (1 + x) * q)) for q in qs5] for x in xs5])
    T5 = mp.matrix([[((1 + x) / (Lm5 - (1 + x) * q)) / (sp5 - x * q + (1 + x) / (Lm5 - (1 + x) * q)) for q in qs5] for x in xs5])
    dM5 = mp.det(M5)
    dT5 = mp.det(T5)
    assert dT5 > 0
    print(f"  {'a_5 (alpha=pi/5)':22s} | {'5.00000':>9s} |  7 | {mp.nstr(dM5, 10):>18s} | {mp.nstr(dT5, 10):>18s}")
    print("  [PASS] Suite 5: 100-dps Schoenberg disproof of generic-a STP certified!\n")


def main():
    t0 = time.time()
    print("\n" + "#" * 84)
    print("#  V9 ROUTE B GLOBAL & LOCAL RIGIDITY SUITE AT p = 3/2 (PERSPECTIVE 3)            #")
    print("#" * 84 + "\n")
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    dt = time.time() - t0
    print("=" * 84)
    print(f"ALL 5 SUITES PASSED WITH ZERO ERRORS ({dt:.2f}s total).")
    print("=" * 84)


if __name__ == "__main__":
    main()
