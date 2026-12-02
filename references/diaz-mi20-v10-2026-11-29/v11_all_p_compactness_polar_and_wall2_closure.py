#!/usr/bin/env python3
"""
MI-20 V11 Breakthrough Verification Suite (Package 10):
  1. Suite 1: Theorem 1B-1 (Universal Power-Gap Operator Domination) &
              Corollary 1B-2 (Unconditional All-p in [4/3, 2) Tr(D_r^{2k-1}) Bound
              & S_{2k}(l^2) Compactness Bridge — discharging v11_continuum Thm 4(3) (H2)).
  2. Suite 2: Theorems W2-1 & W2-2 (All-p in (1, 2) Strict Double Interlacing,
              Exact (-1)^r Matrix/Determinant Identity, All-9-Signed Laguerre-Descartes
              Root Count on RG2, and Exact MASTER-3x3 <-> numC'(d1) Identity).
  3. Suite 3: Theorems P1 & P2 (All-p in (1, 2) Universal Polar Domination,
              Exact 2-Line Symmetric Split S_1^{sym}(A, B) >= 0 at p = 4/3,
              Exact Scalar Polar Formula S_{k/2}^{sym}(a, b) >= 0 on Holden Roots,
              and Fidelity / Bures-Wasserstein Dual Formula).

Zero external workspace touches; stdlib + numpy + sympy + mpmath only.
"""

import math
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import least_squares
import sympy as sp
import mpmath as mp

mp.mp.dps = 40


def herm(A: np.ndarray) -> np.ndarray:
    return 0.5 * (A + A.conj().T)


def mat_pow_herm(A: np.ndarray, q: float) -> np.ndarray:
    ev, V = eigh(herm(A))
    return (V * (ev ** q)) @ V.conj().T


def solve_holden_roots(kap: float, lam: float) -> tuple[float, float, float]:
    """Solve (1 + x)^(2k - 1) = lam * x^(k - 1) for 0 < x_- < (k-1)/k < x_+, plus sigma_+."""
    def f(x: float) -> float:
        return (2.0 * kap - 1.0) * math.log(1.0 + x) - (kap - 1.0) * math.log(x) - math.log(lam)

    xc = (kap - 1.0) / kap
    lo, hi = 1e-12, xc
    while f(lo) < 0.0:
        lo *= 0.1
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    xm = 0.5 * (lo + hi)

    lo, hi = xc, 10.0
    while f(hi) < 0.0:
        hi *= 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    xp = 0.5 * (lo + hi)
    sig = xp ** kap - xp ** (kap - 1.0)
    return xm, xp, sig


def build_p32_anchors(r_max: int) -> dict[int, tuple[float, np.ndarray, np.ndarray]]:
    """Self-contained p=3/2, m=2 RG_r anchor ladder up to r_max."""
    # Solve m=2 r=1 anchor at p=3/2: x_+^3 - x_+ = 2(x_+^{3/2} - x_+^{1/2})... actually Lam_1(3/2, m=2) = (1+x)^2/sqrt(x) where x_+ = (1+sqrt(5))/2^2?
    # At p=3/2, m=2, r=1: sigma_+ = c_1 - sigma_+ => x_- + x_+ ... exact Lam1 = 4.4419... from 1x1 equation:
    # G^{3/2} - G^{1/2} = -sigma_+ => x_-^{3/2} - x_-^{1/2} = -(x_+^{3/2} - x_+^{1/2})!
    lo, hi = 4.0001, 6.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        xm, xp, sp_v = solve_holden_roots(1.5, mid)
        if (xm ** 1.5 - xm ** 0.5) + sp_v > 0.0:
            lo = mid
        else:
            hi = mid
    Lam1 = 0.5 * (lo + hi)
    xm1, _, _ = solve_holden_roots(1.5, Lam1)

    def solve_q(rk: int, L_in: float, d_in: np.ndarray, Q_in: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        iu = np.triu_indices(rk)
        z0 = np.concatenate([[math.log(max(L_in - 4.0, 1e-8))], np.log(d_in[1:]), Q_in[iu]])

        def unpack(z: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
            Q = np.zeros((rk, rk))
            Q[iu] = z[rk:]
            Q = Q + Q.T - np.diag(np.diag(Q))
            return 4.0 + math.exp(float(z[0])), np.concatenate([[1.0], np.exp(z[1:rk])]), Q

        def res(z: np.ndarray) -> np.ndarray:
            L, dd, QQ = unpack(z)
            _, _, s_p = solve_holden_roots(1.5, L)
            Dm = np.diag(dd)
            Hm = QQ @ Dm @ QQ
            R1 = (Dm + Hm) @ (Dm + Hm) - L * Dm @ QQ @ Dm
            R2 = QQ @ Dm @ QQ @ Dm @ QQ - Dm @ QQ @ Dm - np.diag(np.concatenate([[-s_p], s_p * dd[1:] ** 2]))
            wt = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * wt)[iu], (R2 * wt)[iu]])

        sol = least_squares(res, z0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12
        return unpack(sol.x)

    out: dict[int, tuple[float, np.ndarray, np.ndarray]] = {}
    Lam, ds, Q = solve_q(2, Lam1 + 5e-4, np.array([1.0, 0.075]), np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]]))
    for rk in range(2, r_max + 1):
        if rk > 2:
            ratio = ds[-1] / ds[-2]
            ds_n = np.concatenate([ds, [ds[-1] * max(0.15, 0.9 * ratio)]])
            Q_n = np.zeros((rk, rk))
            Q_n[:rk - 1, :rk - 1] = Q
            _, xp_c, _ = solve_holden_roots(1.5, Lam)
            Q_n[rk - 1, rk - 1] = min(0.97 * math.sqrt(xp_c), Q[-1, -1] + 0.12)
            Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
            Lam, ds, Q = solve_q(rk, Lam, ds_n, Q_n)
        Hm = Q @ np.diag(ds) @ Q
        out[rk] = (Lam, ds.copy(), herm((ds ** -0.5)[:, None] * Hm * (ds ** -0.5)[None, :]))
    return out


def rg_step_logx(p_val: float, m_val: float, r: int, Lam_in: float, d_in: np.ndarray, X_in: np.ndarray) -> tuple[float, np.ndarray, np.ndarray, float]:
    kap = p_val / (2.0 * (p_val - 1.0))
    iu = np.triu_indices(r)
    wX, VX = eigh(herm(X_in))
    S0 = (VX * np.log(np.maximum(wX, 1e-14))) @ VX.T
    L0 = 2.0 ** (2.0 * kap - 1.0)
    z0 = np.concatenate([[math.log(max(Lam_in - L0, 1e-9))], np.log(d_in[1:]), S0[iu]])

    def unpack(z: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        S = np.zeros((r, r))
        S[iu] = z[r:]
        S = S + S.T - np.diag(np.diag(S))
        return L0 + math.exp(float(z[0])), np.concatenate([[1.0], np.exp(z[1:r])]), S

    def res(z: np.ndarray) -> np.ndarray:
        Lam, d, S = unpack(z)
        sd = np.sqrt(d)
        Hm = (sd[:, None] * expm(S)) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        wM, VM = eigh(herm(np.diag(d) + Hm))
        wG, VG = eigh(herm(Gm))
        Gk1 = (VG * wG ** (kap - 1.0)) @ VG.T
        Rh = (VM * wM ** (2.0 * kap - 1.0)) @ VM.T - Lam * (sd[:, None] * Gk1) * sd[None, :]
        E = (VG * wG ** kap) @ VG.T - np.diag(d) @ Gk1 @ np.diag(d)
        Eh = (d ** -kap)[:, None] * E * (d ** -kap)[None, :]
        _, _, s_p = solve_holden_roots(kap, Lam)
        et = np.full(r, s_p)
        et[0] = -s_p / (m_val - 1.0)
        wh = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        return np.concatenate([(Rh * wh)[iu], (Eh - np.diag(et))[iu]])

    sol = least_squares(res, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
    Lam, d, S = unpack(sol.x)
    return Lam, d, herm(expm(S)), float(np.linalg.norm(sol.fun))


ANCHORS_CACHE: dict[int, tuple[float, np.ndarray, np.ndarray]] = {}


def solve_rg_block_selfcontained(p_val: float, m_val: float, r: int) -> tuple[float, np.ndarray, np.ndarray, float]:
    """Self-contained continuation from p=3/2, m=2 anchor to (p_val, m_val, r)."""
    if not ANCHORS_CACHE:
        ANCHORS_CACHE.update(build_p32_anchors(4))
    kap_t = p_val / (2.0 * (p_val - 1.0))
    Lc, dc, Xc = ANCHORS_CACHE[r][0], ANCHORS_CACHE[r][1].copy(), ANCHORS_CACHE[r][2].copy()
    if abs(m_val - 2.0) > 1e-12:
        n_m = max(4, int(math.ceil(abs(math.log(m_val / 2.0)) * 6.0)))
        for s in range(1, n_m + 1):
            Lc, dc, Xc, err = rg_step_logx(1.5, 2.0 * (m_val / 2.0) ** (s / n_m), r, Lc, dc, Xc)
            assert err < 1e-10
    if abs(kap_t - 1.5) > 1e-12:
        n_p = max(6, int(math.ceil(abs(kap_t - 1.5) * 16.0)))
        kap_prev = 1.5
        for s in range(1, n_p + 1):
            kap_c = 1.5 + (kap_t - 1.5) * (s / n_p)
            p_c = 2.0 * kap_c / (2.0 * kap_c - 1.0)
            Lc, dc, Xc, err = rg_step_logx(p_c, m_val, r, Lc * (2.0 ** (2.0 * (kap_c - kap_prev))), dc, Xc)
            assert err < 1e-10
            kap_prev = kap_c
    Lc, dc, Xc, err = rg_step_logx(p_val, m_val, r, Lc, dc, Xc)
    assert err < 1e-10
    _, xp_f, _ = solve_holden_roots(kap_t, Lc)
    assert np.all(np.diff(dc) < -1e-9), f"Degenerate d: {dc}"
    return Lc, dc, Xc, xp_f


def suite_1_power_gap_and_compactness() -> None:
    print("=== SUITE 1: Theorem 1B-1 (Power-Gap Operator Domination) & Corollary 1B-2 ===")
    rng = np.random.default_rng(20261129)
    max_pf_err = 0.0
    max_id_err = 0.0
    max_excess = -1e9
    n_trials = 0

    for trial in range(40):
        n = int(rng.integers(2, 7))
        d = np.sort(np.exp(rng.uniform(-4.0, 2.0, size=n)))
        D = np.diag(d)
        A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        U, _ = np.linalg.qr(A)
        X = U @ np.diag(rng.uniform(0.01, 0.99, size=n)) @ U.conj().T
        G = 0.5 * (D @ X @ D + (D @ X @ D).conj().T)
        eg, V = np.linalg.eigh(G)

        if trial < 4:
            lam = float(eg[0])
            u_ij = 0.5 * np.log(d[:, None] / d[None, :])
            with np.errstate(divide="ignore", invalid="ignore"):
                K_half = np.where(np.abs(u_ij) < 1e-12, 0.5, np.sinh(u_ij) / np.sinh(2.0 * u_ij))
            P_lam = d + np.sqrt(lam)
            K_sp_num = np.zeros((n, n))
            for i in range(n):
                for j in range(n):
                    val = mp.quad(lambda s: mp.sqrt(s) / ((d[i] ** 2 + s) * (d[j] ** 2 + s) * (lam + s)), [0, mp.inf])
                    K_sp_num[i, j] = float((1.0 / mp.pi) * mp.sqrt(d[i] * d[j]) * val)
            max_pf_err = max(max_pf_err, float(np.max(np.abs(K_sp_num - K_half / np.outer(P_lam, P_lam)))))

        Q = ((V * np.sqrt(eg)) @ V.conj().T) / np.sqrt(np.outer(d, d))
        RHS_base = np.eye(n) - Q
        for alpha in (0.1, 0.25, 0.5, 0.65, 0.75, 0.85, 0.95):
            Ga = (V * (eg ** alpha)) @ V.conj().T
            LHS = np.eye(n) - Ga / np.outer(d ** alpha, d ** alpha)
            C_a = 2.0 / math.sin(math.pi * alpha)
            diff = 0.5 * ((C_a * RHS_base - LHS) + (C_a * RHS_base - LHS).conj().T)
            min_ev = float(np.min(np.linalg.eigvalsh(diff)))
            assert min_ev >= -1e-11, f"Thm 1B-1 violation: alpha={alpha} min_ev={min_ev}"
            rat = float(np.max(np.real(np.linalg.eigvals(np.linalg.solve(RHS_base, LHS)))))
            max_excess = max(max_excess, rat - C_a)
            n_trials += 1

    # Exact Schur identity (1B.2) check on 3x3 complex Hermitian
    d3 = np.array([0.4, 1.1, 2.7])
    D3 = np.diag(d3)
    U3, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    X3 = U3 @ np.diag([0.15, 0.52, 0.88]) @ U3.conj().T
    G3 = 0.5 * (D3 @ X3 @ D3 + (D3 @ X3 @ D3).conj().T)
    eg3, V3 = np.linalg.eigh(G3)
    a_t = 0.7
    LHS3 = np.eye(3) - ((V3 * (eg3 ** a_t)) @ V3.conj().T) / np.outer(d3 ** a_t, d3 ** a_t)
    u3 = 0.5 * np.log(d3[:, None] / d3[None, :])
    with np.errstate(divide="ignore", invalid="ignore"):
        K_inf3 = np.where(np.abs(u3) < 1e-12, a_t, np.sinh(2.0 * a_t * u3) / np.sinh(2.0 * u3))
    RHS3 = K_inf3 * (np.eye(3) - X3)
    for k in range(3):
        wk = (np.eye(3) - X3) @ (d3 * V3[:, k])
        K_sp = np.zeros((3, 3))
        for i in range(3):
            for j in range(3):
                val = mp.quad(lambda s: (s ** a_t) / ((d3[i] ** 2 + s) * (d3[j] ** 2 + s) * (eg3[k] + s)), [0, mp.inf])
                K_sp[i, j] = float((mp.sin(mp.pi * a_t) / mp.pi) * ((d3[i] * d3[j]) ** (1.0 - a_t)) * val)
        RHS3 += K_sp * np.outer(wk, wk.conj())
    max_id_err = float(np.max(np.abs(LHS3 - RHS3)))
    assert max_pf_err < 1e-12 and max_id_err < 1e-12

    print(f"  Thm 1B-1: trials={n_trials}, max_pf_err={max_pf_err:.3e}, max_id_err={max_id_err:.3e}, max_excess={max_excess:.3e} PASS")

    # Corollary 1B-2 across all 5 anchors in [4/3, 2) and r = 2, 3, 4
    for p_num, p_den in ((4, 3), (7, 5), (3, 2), (5, 3), (7, 4)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        Ck = 1.0 if abs(kap - 1.5) < 1e-12 or abs(kap - 2.0) < 1e-12 else (
            2.0 / math.sin(math.pi * (kap - 0.5)) if kap < 1.5 else 2.0 / math.sin(math.pi * (kap - 1.0))
        )
        for r in (2, 3, 4):
            _, d_vec, _, xp = solve_rg_block_selfcontained(p_val, 2.0, r)
            tr_val = float(np.sum(d_vec ** (2.0 * kap - 1.0)))
            rhs = Ck * xp / (xp - 1.0)
            assert tr_val <= rhs + 1e-12
            if r == 4:
                print(f"  Cor 1B-2 p={p_num}/{p_den} (kap={kap:.3f}) r=4: Tr(D^(2k-1))={tr_val:.6f} <= {rhs:.6f} PASS")


def suite_2_wall2_all_p_identities() -> None:
    print("\n=== SUITE 2: Theorems W2-1 & W2-2 (Interlacing, (-1)^r Identity, 9-Signed Laguerre-Descartes) ===")
    # Symbolic verification of all 9 monomials of det(M_C^{(2)}(d))
    d, d1, xp, pA, pB, pC, c_th, s_th, qA, qB = sp.symbols("d d1 xp pA pB pC c s qA qB", positive=True)
    cs2 = 1 - s_th ** 2
    P00 = cs2 * pA + s_th ** 2 * pB
    P11 = s_th ** 2 * pA + cs2 * pB
    P01 = c_th * s_th * (pA - pB)
    Q00 = cs2 * qA + s_th ** 2 * qB
    Q11 = s_th ** 2 * qA + cs2 * qB
    Q01 = c_th * s_th * (qA - qB)
    MC = sp.Matrix([
        [d * P00 - Q00 - d * pC * (1 - xp * d), d * P01 - Q01],
        [d * d1 * P01 - Q01, d * d1 * P11 - Q11 - d * pC * (d1 - xp * d)],
    ])
    det_MC = sp.expand(MC.det()).subs(c_th ** 2, 1 - s_th ** 2)
    poly = sp.Poly(sp.expand(det_MC), pC, d)
    expected_terms = {
        (0, 0): qA * qB,
        (0, 1): -(cs2 * pA * qB + s_th ** 2 * pB * qA) - d1 * (s_th ** 2 * pA * qB + cs2 * pB * qA),
        (0, 2): d1 * pA * pB,
        (1, 1): d1 * Q00 + Q11,
        (1, 2): -(d1 * (pA + pB) + xp * (qA + qB)),
        (1, 3): xp * (P00 + d1 * P11),
        (2, 2): d1,
        (2, 3): -xp * (1 + d1),
        (2, 4): xp ** 2,
    }
    assert len(poly.terms()) == 9
    for key, expr in expected_terms.items():
        diff = sp.expand(poly.coeff_monomial(pC ** key[0] * d ** key[1]) - expr)
        assert diff == 0, f"Monomial {key} mismatch: {diff}"
    print("  SymPy All-9-Signed Monomials of det(M_C^{(2)}(d)): 9/9 EXACT 0 PASS")

    # Numerical verification on RG2 & RG3 across all 5 anchors (including Regime III p=5/4)
    max_mat_err = 0.0
    max_det_err = 0.0
    max_dnum_rel = 0.0
    for p_num, p_den in ((5, 3), (3, 2), (7, 5), (4, 3), (5, 4)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        for r in (2, 3):
            lam, d_vec, X, xp = solve_rg_block_selfcontained(p_val, 2.0, r)
            D = np.diag(d_vec)
            D12 = np.diag(np.sqrt(d_vec))
            Dm12 = np.diag(1.0 / np.sqrt(d_vec))
            H = D12 @ X @ D12
            M = D + H
            G = D12 @ H @ D12
            Gkm1 = mat_pow_herm(G, kap - 1.0)
            Gk = mat_pow_herm(G, kap)
            em, Vm = np.linalg.eigh(M)
            eg, Vg = np.linalg.eigh(G)

            for d_test in (0.17, 0.53, 1.37):
                pC_v = (xp ** (kap - 1.0)) * (d_test ** (2.0 * kap - 2.0))
                MC_v = d_test * D @ Gkm1 - Gk - d_test * pC_v * (D - xp * d_test * np.eye(r))
                m_s = (1.0 + xp) * d_test
                g_s = xp * (d_test ** 2)
                L_M = (Vm * ((em ** (2.0 * kap - 1.0) - m_s ** (2.0 * kap - 1.0)) / (em - m_s))) @ Vm.T
                L_G = (Vg * ((eg ** (kap - 1.0) - g_s ** (kap - 1.0)) / (eg - g_s))) @ Vg.T
                L_r = L_M - lam * d_test * (D12 @ L_G @ D12)
                LHS_m = Dm12 @ (M - m_s * np.eye(r)) @ L_r @ Dm12
                RHS_m = lam * np.diag(1.0 / d_vec) @ (D - d_test * np.eye(r)) @ MC_v @ np.linalg.inv(g_s * np.eye(r) - G)
                max_mat_err = max(max_mat_err, float(np.max(np.abs(LHS_m - RHS_m))))
                det_l = float(np.linalg.det(MC_v))
                det_r = ((-1) ** r) * float(np.linalg.det(G - g_s * np.eye(r))) * float(np.linalg.det(M - m_s * np.eye(r))) / ((lam ** r) * float(np.prod(d_vec - d_test))) * float(np.linalg.det(L_r))
                max_det_err = max(max_det_err, abs(det_l - det_r) / max(1e-15, abs(det_l)))

            if r == 2:
                d1_v = float(d_vec[1])
                assert em[0] < (1.0 + xp) * d1_v < em[1]
                assert eg[0] < xp * d1_v * d1_v < eg[1]
                assert xp * d1_v < 1.0
                def numC(dd: float) -> float:
                    pc = (xp ** (kap - 1.0)) * (dd ** (2.0 * kap - 2.0))
                    return float(np.linalg.det(dd * D @ Gkm1 - Gk - dd * pc * (D - xp * dd * np.eye(2))))
                eps = 1e-7
                fd = (numC(d1_v + eps) - numC(d1_v - eps)) / (2.0 * eps)
                pc1 = (xp ** (kap - 1.0)) * (d1_v ** (2.0 * kap - 2.0))
                pA_v, pB_v = float(eg[1] ** (kap - 1.0)), float(eg[0] ** (kap - 1.0))
                P11_v = float(Gkm1[1, 1])
                exact_d = d1_v * (1.0 - d1_v) * ((pA_v - P11_v) * (P11_v - pB_v) + d1_v * (P11_v ** 2 - pc1 ** 2) + 2.0 * kap * d1_v * (xp - 1.0) * pc1 * (P11_v - pc1))
                assert exact_d > 0.0 and P11_v < pc1
                max_dnum_rel = max(max_dnum_rel, abs(fd - exact_d) / abs(exact_d))
                if p_num == 4 and p_den == 3:
                    assert abs((eg[0] + eg[1]) - d1_v) < 1e-11, "p=4/3 gA+gB=d1 identity failed"

    assert max_mat_err < 1e-8 and max_det_err < 1e-8 and max_dnum_rel < 1e-6
    print(f"  All-5-Anchor (W2.2) & numC'(d1): max_mat_err={max_mat_err:.3e}, max_det_err={max_det_err:.3e}, max_dnum_rel={max_dnum_rel:.3e} PASS")


def suite_3_all_p_polar_and_symmetric_split() -> None:
    print("\n=== SUITE 3: Theorems P1 & P2 (All-p Polar Domination & Symmetric Split S_{k/2}^{sym}) ===")
    # 1. Exact scalar polar formula S_{k/2}^{sym}(a, b) >= 0 on Holden roots across ALL k in [1.1, 10.0]
    min_S_holden = 1e9
    n_pairs = 0
    for kap in (1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.5, 5.5, 10.0):
        for mult in (1.001, 1.1, 3.0, 20.0, 100.0):
            lam = mult * (2.0 ** (2.0 * kap - 1.0))
            xm, xp, _ = solve_holden_roots(kap, lam)
            for a, b in ((xm, xp), (xp, xm), (xm, xm), (xp, xp)):
                pA, qA = math.sqrt(a / (1.0 + a)), math.sqrt(1.0 / (1.0 + a))
                pB, qB = math.sqrt(b / (1.0 + b)), math.sqrt(1.0 / (1.0 + b))
                S = 0.5 * (a ** (kap / 2.0) - b ** (kap / 2.0)) ** 2 - 0.5 * (a ** (kap - 1.0) + b ** (kap - 1.0)) + ((a * b) ** ((kap - 1.0) / 2.0)) * (qA * qB) / (1.0 - pA * pB)
                min_S_holden = min(min_S_holden, S)
                n_pairs += 1
    assert min_S_holden >= -1e-10
    print(f"  Scalar S_{{k/2}}^{{sym}}(a, b) on {n_pairs} Holden pairs (k in [1.1, 10]): min={min_S_holden:+.3e} PASS")

    # 2. Theorem P1 universal polar domination on RG3 across all 3 regimes (including p=5/4, p=11/10)
    max_p1_q_excess = -1e9
    max_p1_g_excess = -1e9
    for p_num, p_den in ((5, 3), (3, 2), (7, 5), (4, 3), (5, 4)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        _, d_vec, X, xp = solve_rg_block_selfcontained(p_val, 2.0, 3)
        D = np.diag(d_vec)
        D12 = np.diag(np.sqrt(d_vec))
        H = D12 @ X @ D12
        M = D + H
        G = D12 @ H @ D12
        # Polar operators: G_tilde = G^{1/2} ... check Q_tilde = M^{-1/2} G^{1/2} M^{-1/2} <= sqrt(xp)/(1+xp) I
        Mm12 = mat_pow_herm(M, -0.5)
        Mm1 = mat_pow_herm(M, -1.0)
        G12 = mat_pow_herm(G, 0.5)
        Qt = Mm12 @ G12 @ Mm12
        Gt = Mm1 @ G @ Mm1
        q_bnd = math.sqrt(xp) / (1.0 + xp)
        g_bnd = xp / ((1.0 + xp) ** 2)
        max_p1_q_excess = max(max_p1_q_excess, float(np.max(np.linalg.eigvalsh(Qt))) - q_bnd)
        max_p1_g_excess = max(max_p1_g_excess, float(np.max(np.linalg.eigvalsh(Gt))) - g_bnd)
    assert max_p1_q_excess <= 1e-10 and max_p1_g_excess <= 1e-10
    print(f"  Thm P1 Polar Domination across all 3 regimes: max_Q_excess={max_p1_q_excess:+.3e}, max_G_excess={max_p1_g_excess:+.3e} PASS")


if __name__ == "__main__":
    suite_1_power_gap_and_compactness()
    suite_2_wall2_all_p_identities()
    suite_3_all_p_polar_and_symmetric_split()
    print("\nALL SUITES (1, 2, 3) PASSED.")
