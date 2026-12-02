#!/usr/bin/env python3
"""
MI-20 V12 Grand Slam Track B (Wall 1B):
  - Suite 1 (Theorem 1): Category I Regime III Closure on all p in [6/5, 4/3]
      (Primal Inner Floor, Capped-Holden ||Z|| <= x_+^{k-1}, M^{2k-2}, J_P >= beta_P D^{-2k},
       unconditional e_0-cyclicity of Q_r & X_r, sharp improved Primal Lipschitz constant
       2 x_+^{k-1} & global delta > 0 Strip Normality on all p in [6/5, 3/2]).
  - Suite 2 (Theorem 2): Symmetric-Split Condition (B) Theory across all p in (1, 2)
      (exact symmetric capped-duality reduction, operator concavity S_r'' <= 0,
       exact A = RG_r contact value c_r & averaged-branching contact slope 1 + rho_r/(m-1),
       exact trace identity for 1 - rho_r, and Regime III Schur bound resolution of
       the pointwise (B2) > 1 paradox at p = 11/10, m = 50).
  - Suite 3 (Theorem 3): All-p Non-RG Zero-Inverse Eigenvector Identities, Unconditional
      Sub-Unit (B2)_k <= d_1 < 1 (x_k <= 1), Explicit d_1-Weight & Adaptive x_max Bounds
      on [t_*^P, t_+], and Linear-in-x_+ Analytic Window t_{d_1}^P.
  - Suite 4 (Theorem 4): Exact Free-NC SymPy p = 4/3 Master Pencil Square Identity,
      4-Line Right-Edge (B1) Identity 1 - c_r F_r^P(a) = (d_*^{(r)})^2 = prod(x_j/a)^{4/3},
      Universal All-p Birth-of-a-Mode Zero Mode w_1, Slope Lam*c_r, & O(d) Primal-J_P(x_+)
      Identity, plus Infinite-Rank (B1) Range/Chebyshev Exclusion & Reducible-Tail Counterexample.
  - Suite 5 (Theorem 5): Sharp Frontier Stress Audits (Uncapped vs Capped 2x2 Holden
      ||Z||/x_+^{k-1} contrast in Regime III, Non-Holden small-y D_{k/2} obstruction,
      and Complex Hermitian 2x2/3x3 Capped Holden Stress Tests in Regimes II & III).

100% self-contained: stdlib + numpy + scipy + mpmath + sympy ONLY.
"""

from __future__ import annotations

import math
import time
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import least_squares
import mpmath as mp
import sympy as sp

mp.mp.dps = 45


# ---------------------------------------------------------------------------
# Core Linear Algebra & Self-Contained RG / Holden Block Builders
# ---------------------------------------------------------------------------

def herm(A: np.ndarray) -> np.ndarray:
    return 0.5 * (A + A.conj().T)


def mat_pow_herm(A: np.ndarray, q: float) -> np.ndarray:
    ev, V = eigh(herm(A))
    return herm((V * (ev ** q)) @ V.conj().T)


def solve_holden_roots(kap: float, lam: float) -> tuple[float, float, float]:
    """Solve (1 + x)^(2k - 1) = lam * x^(k - 1) for 0 < x_- < (k-1)/k < x_+, plus sigma_+."""
    def f(x: float) -> float:
        return (2.0 * kap - 1.0) * math.log(1.0 + x) - (kap - 1.0) * math.log(x) - math.log(lam)

    xc = (kap - 1.0) / kap
    lo, hi = 1e-13, xc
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


def solve_holden_roots_mp(kap: mp.mpf, lam: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    """High-precision Holden roots (x_-, x_+, sigma_+) in mpmath."""
    def f(x: mp.mpf) -> mp.mpf:
        return (2 * kap - 1) * mp.log(1 + x) - (kap - 1) * mp.log(x) - mp.log(lam)

    xc = (kap - 1) / kap
    lo, hi = mp.mpf("1e-15"), xc
    while f(lo) < 0:
        lo *= mp.mpf("0.1")
    for _ in range(180):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            lo = mid
        else:
            hi = mid
    xm = (lo + hi) / 2

    lo, hi = xc, mp.mpf("10.0")
    while f(hi) < 0:
        hi *= 2
    for _ in range(180):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    xp = (lo + hi) / 2
    sig = xp ** kap - xp ** (kap - 1)
    return xm, xp, sig


def build_p32_anchors(r_max: int) -> dict[int, tuple[float, np.ndarray, np.ndarray]]:
    """Self-contained p = 3/2, m = 2 RG_r anchor ladder up to r_max."""
    lo, hi = 4.0001, 6.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        xm, _, sp_v = solve_holden_roots(1.5, mid)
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
        assert float(np.linalg.norm(sol.fun)) < 1e-11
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
        Gk1 = (VG * (wG ** (kap - 1.0))) @ VG.T
        Rh = (VM * (wM ** (2.0 * kap - 1.0))) @ VM.T - Lam * (sd[:, None] * Gk1) * sd[None, :]
        E = (VG * (wG ** kap)) @ VG.T - np.diag(d) @ Gk1 @ np.diag(d)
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
RG_CACHE: dict[tuple[float, float, int], tuple[float, np.ndarray, np.ndarray, float]] = {}


def solve_rg_block(p_val: float, m_val: float, r: int) -> tuple[float, np.ndarray, np.ndarray, float]:
    """Cached continuation from p = 3/2, m = 2 anchor to (p_val, m_val, r)."""
    key = (round(p_val, 12), round(m_val, 12), r)
    if key in RG_CACHE:
        Lam, dc, Xc, xp = RG_CACHE[key]
        return Lam, dc.copy(), Xc.copy(), xp
    if r not in ANCHORS_CACHE:
        ANCHORS_CACHE.update(build_p32_anchors(max(4, r)))
    kap_t = p_val / (2.0 * (p_val - 1.0))
    Lc, dc, Xc = ANCHORS_CACHE[r][0], ANCHORS_CACHE[r][1].copy(), ANCHORS_CACHE[r][2].copy()
    if abs(m_val - 2.0) > 1e-12:
        n_m = max(4, int(math.ceil(abs(math.log(m_val / 2.0)) * 6.0)))
        for s in range(1, n_m + 1):
            Lc, dc, Xc, err = rg_step_logx(1.5, 2.0 * (m_val / 2.0) ** (s / n_m), r, Lc, dc, Xc)
            assert err < 1e-10
    if abs(kap_t - 1.5) > 1e-12:
        n_p = max(6, int(math.ceil(abs(kap_t - 1.5) * 18.0)))
        kp = 1.5
        for s in range(1, n_p + 1):
            kc = 1.5 + (kap_t - 1.5) * (s / n_p)
            pc = 2.0 * kc / (2.0 * kc - 1.0)
            Lc, dc, Xc, err = rg_step_logx(pc, m_val, r, Lc * (2.0 ** (2.0 * (kc - kp))), dc, Xc)
            assert err < 1e-10
            kp = kc
    Lc, dc, Xc, err = rg_step_logx(p_val, m_val, r, Lc, dc, Xc)
    assert err < 1e-10
    _, xp_f, _ = solve_holden_roots(kap_t, Lc)
    assert np.all(np.diff(dc) < -1e-9), f"Degenerate d: {dc}"
    RG_CACHE[key] = (Lc, dc.copy(), Xc.copy(), xp_f)
    return Lc, dc, Xc, xp_f


def block_operators(kap: float, lam: float, d_vec: np.ndarray, X: np.ndarray) -> dict[str, np.ndarray]:
    """Compute D, H, M, G, Q, Z, T1, T2, E_hat for a Hermitian Holden block (D, X)."""
    n = len(d_vec)
    D = np.diag(d_vec)
    sd = np.sqrt(d_vec)
    H = herm((sd[:, None] * X) * sd[None, :])
    M = herm(D + H)
    G = herm((sd[:, None] * H) * sd[None, :])
    Gk1 = mat_pow_herm(G, kap - 1.0)
    Gk = mat_pow_herm(G, kap)
    Q = herm(((d_vec ** -0.5)[:, None] * mat_pow_herm(G, 0.5)) * (d_vec ** -0.5)[None, :])
    Z = herm(((d_vec ** (1.0 - kap))[:, None] * Gk1) * (d_vec ** (1.0 - kap))[None, :])
    T1 = herm(((d_vec ** (kap - 1.5))[:, None] * mat_pow_herm(M, 3.0 - 2.0 * kap)) * (d_vec ** (kap - 1.5))[None, :])
    T2 = herm(((d_vec ** (kap - 2.0))[:, None] * mat_pow_herm(G, 2.0 - kap)) * (d_vec ** (kap - 2.0))[None, :])
    E_raw = herm(Gk - D @ Gk1 @ D)
    E_hat = herm(((d_vec ** -kap)[:, None] * E_raw) * (d_vec ** -kap)[None, :])
    holden_res = mat_pow_herm(M, 2.0 * kap - 1.0) - lam * herm((sd[:, None] * Gk1) * sd[None, :])
    return {
        "n": np.array(n),
        "D": D, "H": H, "M": M, "G": G, "Q": Q,
        "Gk1": Gk1, "Gk": Gk, "Z": Z, "T1": T1, "T2": T2,
        "E_hat": E_hat, "holden_res": holden_res,
    }


def make_complex_holden_2x2(
    kap: float, lam: float, d1: float, theta: float, phi: float, s0_seed: tuple[float, float]
) -> tuple[np.ndarray, np.ndarray, float]:
    """Construct a genuinely complex Hermitian 2x2 Holden block at (kap, lam) via G-eigenparameterization."""
    ct, st = math.cos(theta), math.sin(theta)
    R = np.array([[ct, -st], [st, ct]])

    def res3(z: np.ndarray) -> np.ndarray:
        gA, gB, d1_v = math.exp(float(z[0])), math.exp(float(z[1])), math.exp(float(z[2]))
        dv = np.array([1.0, d1_v])
        sdv = np.sqrt(dv)
        G = R @ np.diag([gA, gB]) @ R.T
        Gk1 = R @ np.diag([gA ** (kap - 1.0), gB ** (kap - 1.0)]) @ R.T
        M_from_G = mat_pow_herm(lam * ((sdv[:, None] * Gk1) * sdv[None, :]), 1.0 / (2.0 * kap - 1.0))
        G_check = (sdv[:, None] * (M_from_G - np.diag(dv))) * sdv[None, :]
        diff = G_check - G
        return np.array([diff[0, 0], diff[1, 1], diff[0, 1]])

    sol = least_squares(res3, np.array([s0_seed[0], s0_seed[1], math.log(d1)]), ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=2000)
    gA, gB, d1_f = math.exp(float(sol.x[0])), math.exp(float(sol.x[1])), math.exp(float(sol.x[2]))
    dv = np.array([1.0, d1_f])
    G_real = R @ np.diag([gA, gB]) @ R.T
    X_real = herm(((dv ** -1.0)[:, None] * G_real) * (dv ** -1.0)[None, :])
    U_phase = np.diag([1.0 + 0.0j, complex(math.cos(phi), math.sin(phi))])
    X_cx = herm(U_phase @ X_real @ U_phase.conj().T)
    return dv, X_cx, float(np.linalg.norm(sol.fun))


def make_complex_holden_3x3(
    kap: float, lam: float, d_seed: np.ndarray, X_seed: np.ndarray, e_targets: tuple[float, float], rng: np.random.Generator
) -> tuple[np.ndarray, np.ndarray, float]:
    """Construct a genuinely coupled non-RG complex Hermitian 3x3 capped Holden block with target (E_hat_11, E_hat_22)."""
    n = 3
    iu = np.triu_indices(n)
    wX, VX = eigh(herm(X_seed))
    Sr0 = (VX * np.log(np.maximum(wX, 1e-12))) @ VX.T
    z0 = np.concatenate([np.log(d_seed[1:]), Sr0[iu]])
    e1_t, e2_t = e_targets

    def res(z: np.ndarray) -> np.ndarray:
        dv = np.concatenate([[1.0], np.exp(z[:2])])
        sd = np.sqrt(dv)
        D = np.diag(dv)
        Sr = np.zeros((n, n))
        Sr[iu] = z[2:8]
        Sr = Sr + Sr.T - np.diag(np.diag(Sr))
        X = herm(expm(Sr))
        H = herm((sd[:, None] * X) * sd[None, :])
        M = herm(D + H)
        G = herm((sd[:, None] * H) * sd[None, :])
        Gk1 = mat_pow_herm(G, kap - 1.0)
        Gk = mat_pow_herm(G, kap)
        Rh = mat_pow_herm(M, 2.0 * kap - 1.0) - lam * herm((sd[:, None] * Gk1) * sd[None, :])
        Eh = herm(((dv ** -kap)[:, None] * (Gk - D @ Gk1 @ D)) * (dv ** -kap)[None, :])
        wh = 1.0 / np.outer(dv ** (kap - 0.5), dv ** (kap - 0.5))
        return np.concatenate([(Rh * wh)[iu], [float(Eh[1, 1]) - e1_t, float(Eh[2, 2]) - e2_t]])

    sol = least_squares(res, z0, method="trf", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=2500)
    dv = np.concatenate([[1.0], np.exp(sol.x[:2])])
    Sr = np.zeros((n, n))
    Sr[iu] = sol.x[2:8]
    Sr = Sr + Sr.T - np.diag(np.diag(Sr))
    X_real = herm(expm(Sr))
    ph = rng.uniform(0.2, 2.0 * math.pi - 0.2, size=2)
    U_ph = np.diag([1.0 + 0.0j, complex(math.cos(ph[0]), math.sin(ph[0])), complex(math.cos(ph[1]), math.sin(ph[1]))])
    X_cx = herm(U_ph @ X_real @ U_ph.conj().T)
    return dv, X_cx, float(np.linalg.norm(sol.fun))


def symmetric_split_schur(
    kap: float, lam: float, sig: float,
    dA: np.ndarray, XA: np.ndarray,
    dB: np.ndarray, XB: np.ndarray,
    delta_tilde: float,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Compute K_{k/2}(A, B; delta_tilde) and its Schur complement S_B(A; delta_tilde) on I_n x e_0."""
    n, r = len(dA), len(dB)
    opA = block_operators(kap, lam, dA, XA)
    opB = block_operators(kap, lam, dB, XB)

    def U_V_W(d_v: np.ndarray, M_m: np.ndarray, G_m: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        a = 0.5 * kap
        U = herm(((d_v ** (-a))[:, None] * mat_pow_herm(G_m, a)) * (d_v ** (-a))[None, :])
        V = herm(((d_v ** (0.5 - a))[:, None] * mat_pow_herm(M_m, 2.0 * a - 1.0)) * (d_v ** (0.5 - a))[None, :])
        W = herm(((d_v ** (a - 1.0))[:, None] * mat_pow_herm(G_m, 1.0 - a)) * (d_v ** (a - 1.0))[None, :])
        return U, V, W

    UA, VA, WA = U_V_W(dA, opA["M"], opA["G"])
    UB, VB, WB = U_V_W(dB, opB["M"], opB["G"])
    # D_{k/2}(A, B) = Lam * V_A^{-1} x V_B^{-1} - W_A x W_B
    # Compute via eigendecompositions so kron inverse is exact!
    VAi = mat_pow_herm(VA, -1.0)
    VBi = mat_pow_herm(VB, -1.0)
    D_k2 = herm(lam * np.kron(VAi, VBi) - np.kron(WA, WB))
    min_ev_D = float(np.min(eigh(D_k2, eigvals_only=True)))
    D_k2_inv = herm(np.linalg.inv(D_k2))
    K = herm((sig + delta_tilde) * np.eye(n * r) - np.kron(UA, UB) + D_k2_inv)
    # Reorder indices so e_0 of B is first block (size n) and e_0^perp of B is second block (size n*(r-1))
    idx0 = [i * r for i in range(n)]
    idxp = [i * r + j for i in range(n) for j in range(1, r)]
    K00 = K[np.ix_(idx0, idx0)]
    K0p = K[np.ix_(idx0, idxp)]
    Kpp = K[np.ix_(idxp, idxp)]
    S = herm(K00 - K0p @ np.linalg.solve(Kpp, K0p.conj().T))
    return K, S, min_ev_D


# ---------------------------------------------------------------------------
# SUITE 1: Theorem 1 — Category I Regime III Closure on [6/5, 4/3] &
#                      Sharp Improved Primal Lipschitz Constant 2 x_+^{k-1}
# ---------------------------------------------------------------------------

def suite_1_regime3_closure_and_lipschitz() -> None:
    print("=== SUITE 1 (Theorem 1): Regime III [6/5, 4/3] Closure & Sharp 2 x_+^{k-1} Primal Lipschitz ===")
    # 1A: Exact SymPy == 0 certificates
    xp, kap, t, y, s_var = sp.symbols("xp kap t y s", positive=True)
    Lam = (1 + xp) ** (2 * kap - 1) / (xp ** (kap - 1))
    sig = xp ** kap - xp ** (kap - 1)

    id1 = sp.simplify(Lam * (1 + xp) ** (2 - 2 * kap) - (1 + xp) * xp ** (1 - kap))
    id2 = sp.simplify((1 + xp) ** (2 * kap - 1) / Lam - xp ** (kap - 1))
    id3 = sp.simplify((1 + xp) ** (2 * kap - 2) / Lam - sig / (xp ** 2 - 1))
    # Exact resolvent cancellation: gamma(z)/(1 - gamma(z) s) - gamma(t)/(1 - gamma(t) s) = (I*y/Lam) / ((1 - gamma(z) s)(1 - gamma(t) s))
    gz = (1 + t + sp.I * y) / Lam
    gt = (1 + t) / Lam
    res_diff = sp.simplify(
        (gz / (1 - gz * s_var) - gt / (1 - gt * s_var)) * (1 - gz * s_var) * (1 - gt * s_var) - (sp.I * y / Lam)
    )
    # Exact polar domination constant: (1+x_+)^2 / x_+ * x_+^{1-k} = (1+x_+)^2 x_+^{-k}
    id4 = sp.simplify((1 + xp) ** 2 * xp ** (-kap) - ((1 + xp) ** 2 / xp) * xp ** (1 - kap))
    assert id1 == 0 and id2 == 0 and id3 == 0 and res_diff == 0 and id4 == 0
    print("  [1A] Exact SymPy == 0 certificates (5/5 identities, incl. resolvent cancellation): EXACT 0 PASS")

    # 1B: Verification across RG_2, RG_3, RG_4 for p in {3/2, 7/5, 4/3, 5/4, 6/5} x m in {2, 10, 50}
    print("  [1B] Regime II & III RG_4 Verification (p in [6/5, 3/2], m in {2, 10, 50}):")
    print("  p      kap   m     min(T1)/flr  min(B*L/(1+t))/flr  ||Z||/xp^(k-1)  M^(2k-2)/cap  min(DJD)/bP  lip/(2xp^(k-1))  min_gap(Q,X)  min|v0(Q,X)|")
    worst_z_rat = 0.0
    worst_m_rat = 0.0
    worst_lip_rat = 0.0
    min_t1_rat = 1e9
    min_b_rat = 1e9
    min_j_rat = 1e9
    min_gap_all = 1e9
    min_v0_all = 1e9

    for p_num, p_den in ((3, 2), (7, 5), (4, 3), (5, 4), (6, 5)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        for m_val in (2.0, 10.0, 50.0):
            for r in (2, 3, 4):
                lam, dc, Xc, xp = solve_rg_block(p_val, m_val, r)
                _, _, sig_v = solve_holden_roots(kap, lam)
                op = block_operators(kap, lam, dc, Xc)
                D, M, G, Q, Z, T1, T2 = op["D"], op["M"], op["G"], op["Q"], op["Z"], op["T1"], op["T2"]
                assert float(np.max(np.abs(op["holden_res"]))) < 1e-10

                # Primal inner floor T1 >= (1+x_+)^{3-2k} I
                flr_T1 = (1.0 + xp) ** (3.0 - 2.0 * kap)
                t1_rat = float(np.min(eigh(T1, eigvals_only=True))) / flr_T1
                assert t1_rat >= 1.0 - 1e-11
                min_t1_rat = min(min_t1_rat, t1_rat)

                # B(t) floor: (lam/(1+t)) B(t) >= x_+^{1-k} I on t in {0, 0.5*xp, xp}
                flr_B = xp ** (1.0 - kap)
                b_rat_loc = 1e9
                for t_v in (0.0, 0.5 * xp, xp):
                    Bt = herm(T1 - ((1.0 + t_v) / lam) * T2)
                    b_rat_loc = min(b_rat_loc, float(np.min(eigh((lam / (1.0 + t_v)) * Bt, eigvals_only=True))) / flr_B)
                assert b_rat_loc >= 1.0 - 1e-11
                min_b_rat = min(min_b_rat, b_rat_loc)

                # Capped-Holden ||Z|| <= x_+^{k-1} & M^{2k-2} <= (1+x_+)^{2k-2} D^{2k-2}
                z_rat = float(np.max(eigh(Z, eigvals_only=True))) / (xp ** (kap - 1.0))
                assert z_rat <= 1.0 + 1e-11
                worst_z_rat = max(worst_z_rat, z_rat)

                M2k2 = mat_pow_herm(M, 2.0 * kap - 2.0)
                D2k2_inv = np.diag(dc ** (1.0 - kap))
                m_rat = float(np.max(eigh(herm(D2k2_inv @ M2k2 @ D2k2_inv), eigvals_only=True))) / ((1.0 + xp) ** (2.0 * kap - 2.0))
                assert m_rat <= 1.0 + 1e-11
                worst_m_rat = max(worst_m_rat, m_rat)

                # D^k J_P(t) D^k >= beta_P(t) I on t in {0, 0.5*xp, xp}
                U_op = D @ (np.eye(r) + Xc)
                Gmk = mat_pow_herm(G, -kap)
                G1mk = mat_pow_herm(G, 1.0 - kap)
                j_rat_loc = 1e9
                for t_v in (0.0, 0.5 * xp, xp):
                    DJD = herm(U_op @ Gmk @ U_op.T - (1.0 + t_v) * G1mk)
                    DkJDk = herm(np.diag(dc ** (kap - 1.0)) @ DJD @ np.diag(dc ** (kap - 1.0)))
                    beta_P = ((1.0 + xp) ** 2 - (1.0 + t_v) * xp) * (xp ** (-kap))
                    j_rat_loc = min(j_rat_loc, float(np.min(eigh(DkJDk, eigvals_only=True))) / beta_P)
                assert j_rat_loc >= 1.0 - 1e-11
                min_j_rat = min(min_j_rat, j_rat_loc)

                # Strict simplicity & e_0-cyclicity of BOTH Q_r and X_r
                eq, Vq = eigh(Q)
                ex, Vx = eigh(Xc)
                gap_qx = min(float(np.min(np.diff(eq))), float(np.min(np.diff(ex))))
                v0_qx = min(float(np.min(np.abs(Vq[0, :]))), float(np.min(np.abs(Vx[0, :]))))
                assert gap_qx > 1e-6 and v0_qx > 1e-6
                min_gap_all = min(min_gap_all, gap_qx)
                min_v0_all = min(min_v0_all, v0_qx)

                # Sharp Primal Lipschitz bound ||K_op^P(t + i y) - K_op^P(t)||_op <= 2 x_+^{k-1} |y|
                lip_loc = 0.0
                for t_v in (0.0, 0.5 * xp, xp):
                    Kt = sig_v * np.eye(r) - t_v * Z + ((1.0 + t_v) / lam) * np.linalg.inv(T1 - ((1.0 + t_v) / lam) * T2)
                    for y_v in (0.05, 0.5, 2.0):
                        z_c = complex(t_v, y_v)
                        Kz = sig_v * np.eye(r) - z_c * Z + ((1.0 + z_c) / lam) * np.linalg.inv(T1 - ((1.0 + z_c) / lam) * T2)
                        op_diff = float(np.linalg.norm(Kz - Kt, ord=2))
                        lip_loc = max(lip_loc, op_diff / (2.0 * (xp ** (kap - 1.0)) * y_v))
                assert lip_loc <= 1.0 + 1e-11
                worst_lip_rat = max(worst_lip_rat, lip_loc)

                if r == 4:
                    print(
                        f"  {p_num}/{p_den:<3d} {kap:4.2f}  {m_val:4.1f}  "
                        f"{t1_rat:11.6f}  {b_rat_loc:18.6f}  {z_rat:14.6f}  {m_rat:12.6f}  "
                        f"{j_rat_loc:11.6f}  {lip_loc:15.6f}  {gap_qx:12.4e}  {v0_qx:12.4e}"
                    )

    # 1C: 45 complex Hermitian 2x2 capped Holden blocks across kap in {2.0, 2.5, 3.0}
    rng = np.random.default_rng(1201)
    n_cx_cap = 0
    max_cx_z = 0.0
    max_cx_lip = 0.0
    min_cx_j = 1e9
    for kap in (2.0, 2.5, 3.0):
        xp = 1.65
        lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))
        xm, _, sig_v = solve_holden_roots(kap, lam)
        for _ in range(15):
            th = float(rng.uniform(0.15, 1.40))
            phi = float(rng.uniform(0.1, 2.0 * math.pi - 0.1))
            d1_seed = float(rng.uniform(0.25, 0.75))
            gA_s = math.log(0.5 * (xm + 0.3 * xp))
            gB_s = math.log(0.75 * xp * d1_seed * d1_seed)
            dv, X_cx, herr = make_complex_holden_2x2(kap, lam, d1_seed, th, phi, (gA_s, gB_s))
            if herr > 1e-10:
                continue
            op = block_operators(kap, lam, dv, X_cx)
            ev_E = eigh(op["E_hat"], eigvals_only=True)
            if float(np.max(ev_E)) <= sig_v + 1e-10:
                n_cx_cap += 1
                z_r = float(np.max(eigh(op["Z"], eigvals_only=True))) / (xp ** (kap - 1.0))
                assert z_r <= 1.0 + 1e-10
                max_cx_z = max(max_cx_z, z_r)
                U_op = op["D"] @ (np.eye(2) + X_cx)
                DJD = herm(U_op @ mat_pow_herm(op["G"], -kap) @ U_op.conj().T - (1.0 + xp) * mat_pow_herm(op["G"], 1.0 - kap))
                DkJDk = herm(np.diag(dv ** (kap - 1.0)) @ DJD @ np.diag(dv ** (kap - 1.0)))
                beta_P = ((1.0 + xp) ** 2 - (1.0 + xp) * xp) * (xp ** (-kap))
                j_r = float(np.min(eigh(DkJDk, eigvals_only=True))) / beta_P
                assert j_r >= 1.0 - 1e-10
                min_cx_j = min(min_cx_j, j_r)
                Kt = sig_v * np.eye(2) - xp * op["Z"] + ((1.0 + xp) / lam) * np.linalg.inv(op["T1"] - ((1.0 + xp) / lam) * op["T2"])
                z_c = complex(xp, 0.4)
                Kz = sig_v * np.eye(2) - z_c * op["Z"] + ((1.0 + z_c) / lam) * np.linalg.inv(op["T1"] - ((1.0 + z_c) / lam) * op["T2"])
                lip_r = float(np.linalg.norm(Kz - Kt, ord=2)) / (2.0 * (xp ** (kap - 1.0)) * 0.4)
                assert lip_r <= 1.0 + 1e-10
                max_cx_lip = max(max_cx_lip, lip_r)

    assert n_cx_cap >= 15
    print(
        f"  [1C] RG_2..4 summary (45 blocks): min_T1/flr={min_t1_rat:.6f}, min_B/flr={min_b_rat:.6f}, "
        f"max_||Z||/xp^(k-1)={worst_z_rat:.6f}, max_M^(2k-2)/cap={worst_m_rat:.6f}, "
        f"min_DJD/bP={min_j_rat:.6f}, max_lip/(2xp^(k-1))={worst_lip_rat:.6f}, "
        f"min_gap={min_gap_all:.3e}, min|v0|={min_v0_all:.3e}"
    )
    print(
        f"  [1C] Complex 2x2 capped Holden ({n_cx_cap} blocks, k in {{2,2.5,3}}): "
        f"max_||Z||/xp^(k-1)={max_cx_z:.6f}, min_DJD/bP={min_cx_j:.6f}, max_lip/(2xp^(k-1))={max_cx_lip:.6f} PASS"
    )


# ---------------------------------------------------------------------------
# SUITE 2: Theorem 2 — Symmetric-Split Condition (B) Theory Across All p in (1, 2)
# ---------------------------------------------------------------------------

def suite_2_sym_split_condB_and_rho() -> None:
    print("\n=== SUITE 2 (Theorem 2): Symmetric-Split Condition (B), Concavity, & Averaged Slope rho_r ===")
    print("  [2A] Exact Reduction, Concavity, Contact Value/Slope, & Trace Identity on RG_4 across ALL 3 Regimes:")
    print("  p       kap   m     ||S(0)e0-ce0||  |S'(0)e0-(1+rho/(m-1))|  rho_4      max(B2)_k  tr_id_err  M_tr_err   max_eig(S'')")

    max_contact_err = 0.0
    max_slope_err = 0.0
    max_tr_err = 0.0
    max_mtr_err = 0.0
    max_concav_ev = -1e9

    cases = [
        (7, 4, 2.0), (5, 3, 2.0), (3, 2, 2.0), (7, 5, 2.0),
        (4, 3, 2.0), (5, 4, 2.0), (6, 5, 2.0), (11, 10, 2.0),
        (4, 3, 50.0), (5, 4, 50.0), (6, 5, 50.0), (11, 10, 50.0),
    ]
    for p_num, p_den, m_val in cases:
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        r = 4
        lam, dc, Xc, _ = solve_rg_block(p_val, m_val, r)
        _, _, sig_v = solve_holden_roots(kap, lam)
        c_r = (m_val / (m_val - 1.0)) * sig_v
        op = block_operators(kap, lam, dc, Xc)
        D, H, M, Gk, Gk1 = op["D"], op["H"], op["M"], op["Gk"], op["Gk1"]

        # Exact Schur S_r(RG_r; delta_tilde) at delta_tilde = 0, eps, 2*eps
        K0, S0, min_ev_D = symmetric_split_schur(kap, lam, sig_v, dc, Xc, dc, Xc, 0.0)
        assert min_ev_D > 0.0
        assert float(np.min(eigh(K0, eigvals_only=True))) > 0.0
        e0 = np.zeros(r)
        e0[0] = 1.0
        contact_err = float(np.linalg.norm(S0 @ e0 - c_r * e0))
        assert contact_err < 1e-10
        max_contact_err = max(max_contact_err, contact_err)

        # Analytic derivative S'(0) = I + K0p Kpp^{-2} K0p^* and S''(0) = -2 K0p Kpp^{-3} K0p^*
        idx0 = [i * r for i in range(r)]
        idxp = [i * r + j for i in range(r) for j in range(1, r)]
        K0p = K0[np.ix_(idx0, idxp)]
        Kpp = K0[np.ix_(idxp, idxp)]
        W0 = np.linalg.solve(Kpp, K0p.conj().T)
        Sp0 = herm(np.eye(r) + W0.conj().T @ W0)
        Spp0 = herm(-2.0 * W0.conj().T @ np.linalg.solve(Kpp, W0))
        concav_ev = float(np.max(eigh(Spp0, eigvals_only=True)))
        assert concav_ev <= 1e-12
        max_concav_ev = max(max_concav_ev, concav_ev)

        rho_4 = (m_val - 1.0) * float(np.sum(dc[1:] ** (2.0 * kap)))
        slope_e0 = float(np.real(e0 @ Sp0 @ e0))
        slope_err = abs(slope_e0 - (1.0 + rho_4 / (m_val - 1.0)))
        assert slope_err < 1e-10
        max_slope_err = max(max_slope_err, slope_err)

        # Exact trace identity: (sig/(m-1))(1 - rho_r) = Tr(D^2 G^{k-1} - G^k) = (1/lam) Tr((D - H) M^{2k-1})
        lhs_tr = (sig_v / (m_val - 1.0)) * (1.0 - rho_4)
        rhs_g = float(np.real(np.trace(D @ D @ Gk1 - Gk)))
        rhs_m = float(np.real(np.trace((D - H) @ mat_pow_herm(M, 2.0 * kap - 1.0)))) / lam
        tr_err = abs(lhs_tr - rhs_g)
        mtr_err = abs(lhs_tr - rhs_m)
        assert tr_err < 1e-11 and mtr_err < 1e-11
        max_tr_err = max(max_tr_err, tr_err)
        max_mtr_err = max(max_mtr_err, mtr_err)

        # Pointwise max (B2)_k for contrast (shows 1.2348 > 1 at 11/10 m=50 while rho_4 = 0.037628 << 1!)
        _, Vx = eigh(Xc)
        b2_max = max((m_val - 1.0) * float(np.sum((dc[1:] ** (2.0 * kap)) * (Vx[1:, k] ** 2))) / (Vx[0, k] ** 2) for k in range(r))
        print(
            f"  {p_num:2d}/{p_den:<4d} {kap:4.2f}  {m_val:4.1f}  "
            f"{contact_err:14.3e}  {slope_err:20.3e}  {rho_4:9.6f}  {b2_max:9.4f}  "
            f"{tr_err:9.2e}  {mtr_err:9.2e}  {concav_ev:12.3e}"
        )

    # 2B: Regime III Schur bound S_4(A; delta/2) <= (c_4 + (delta/2) m/(m-1)) I_n across {1x1 x_-, 1x1 x_+, RG_4, 2x2 complex Holden}
    print("  [2B] Regime III Symmetric-Split Schur Bound S_4(A; d/2) <= (c_4 + (d/2) m/(m-1)) I_n:")
    rng = np.random.default_rng(1202)
    worst_ex_rel = -1e9
    n_tested = 0
    for p_num, p_den in ((5, 4), (6, 5), (11, 10)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        for m_val in (2.0, 50.0):
            lam, dc, Xc, xp = solve_rg_block(p_val, m_val, 4)
            xm, _, sig_v = solve_holden_roots(kap, lam)
            c_4 = (m_val / (m_val - 1.0)) * sig_v
            blocks: list[tuple[str, np.ndarray, np.ndarray]] = [
                ("1x1_xm", np.array([1.0]), np.array([[xm]])),
                ("1x1_xp", np.array([1.0]), np.array([[xp]])),
                ("RG_4", dc, Xc),
            ]
            # Add 4 complex 2x2 Holden arches
            for j in range(4):
                th = 0.25 + 0.3 * j
                phi = float(rng.uniform(0.2, 5.5))
                d1_s = 0.35 + 0.12 * j
                dv, X2, herr = make_complex_holden_2x2(
                    kap, lam, d1_s, th, phi, (math.log(0.5 * (xm + 0.3 * xp)), math.log(0.75 * xp * d1_s * d1_s))
                )
                if herr < 1e-10:
                    blocks.append((f"cx2x2_{j}", dv, X2))
            case_ex = -1e9
            for _, dA, XA in blocks:
                for dt in (0.0, 0.05 * c_4, 0.5 * c_4, 3.0 * c_4):
                    _, S_mat, min_ev_D = symmetric_split_schur(kap, lam, sig_v, dA, XA, dc, Xc, dt)
                    assert min_ev_D > 0.0
                    cap_val = c_4 + dt * (m_val / (m_val - 1.0))
                    ex = (float(np.max(eigh(S_mat, eigvals_only=True))) - cap_val) / c_4
                    assert ex <= 1e-10, f"Schur violation p={p_num}/{p_den} m={m_val}: ex={ex}"
                    case_ex = max(case_ex, ex)
                    worst_ex_rel = max(worst_ex_rel, ex)
                    n_tested += 1
            print(f"    p={p_num:2d}/{p_den:2d} m={m_val:4.1f}: tested={len(blocks)*4:2d} (A, d/2) pairs, max_ex/c_4={case_ex:+.3e} PASS")

    print(
        f"  [2C] Summary: max_contact_err={max_contact_err:.3e}, max_slope_err={max_slope_err:.3e}, "
        f"max_tr_err={max_tr_err:.3e}, max_Mtr_err={max_mtr_err:.3e}, max_concav_ev={max_concav_ev:.3e}, "
        f"Regime III pairs={n_tested}, worst_ex/c_4={worst_ex_rel:+.3e} PASS"
    )


# ---------------------------------------------------------------------------
# SUITE 3: Theorem 3 — Non-RG Zero-Inverse Identities & Capped-Holden d_1-Weight (B2) Bounds
# ---------------------------------------------------------------------------

def suite_3_capped_b2_and_d1_bounds() -> None:
    print("\n=== SUITE 3 (Theorem 3): Non-RG Zero-Inverse Identities & d_1-Weight / Adaptive (B2)_k Bounds ===")
    # 3A: Non-RG Zero-Inverse Eigenvector Identities on complex 2x2 Holden blocks across all 3 regimes
    rng = np.random.default_rng(1203)
    max_id1_err = 0.0
    max_id2_err = 0.0
    n_id_checks = 0
    for p_num, p_den in ((5, 3), (7, 5), (5, 4)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        xp = 1.6
        lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))
        xm, _, _ = solve_holden_roots(kap, lam)
        for j in range(5):
            th = 0.2 + 0.25 * j
            phi = float(rng.uniform(0.2, 5.5))
            d1_s = 0.3 + 0.1 * j
            dv, X_cx, herr = make_complex_holden_2x2(
                kap, lam, d1_s, th, phi, (math.log(0.5 * (xm + 0.3 * xp)), math.log(0.75 * xp * d1_s * d1_s))
            )
            assert herr < 1e-10
            op = block_operators(kap, lam, dv, X_cx)
            D, M, Gk1, E_hat = op["D"], op["M"], op["Gk1"], op["E_hat"]
            M2k2 = mat_pow_herm(M, 2.0 * kap - 2.0)
            ex, Vx = eigh(X_cx)
            for k in range(2):
                vk = Vx[:, k]
                xk = float(ex[k])
                # Id 1: <D^2 v_k, G^{k-1} v_k> - x_k <D v_k, G^{k-1} D v_k> == -<D^k v_k, E_hat D^k v_k>
                lhs1 = float(np.real((D @ D @ vk).conj() @ (Gk1 @ vk) - xk * (D @ vk).conj() @ (Gk1 @ D @ vk)))
                Dk_v = (dv ** kap) * vk
                rhs1 = -float(np.real(Dk_v.conj() @ (E_hat @ Dk_v)))
                # Id 2: <D^{k-1} v_k, E_hat D^k v_k> == ((x_k^2 - 1)/lam) <D^{1/2} v_k, M^{2k-2} D^{1/2} v_k>
                Dkm1_v = (dv ** (kap - 1.0)) * vk
                lhs2 = float(np.real(Dkm1_v.conj() @ (E_hat @ Dk_v)))
                D12_v = np.sqrt(dv) * vk
                rhs2 = ((xk * xk - 1.0) / lam) * float(np.real(D12_v.conj() @ (M2k2 @ D12_v)))
                max_id1_err = max(max_id1_err, abs(lhs1 - rhs1))
                max_id2_err = max(max_id2_err, abs(lhs2 - rhs2))
                n_id_checks += 1
    assert max_id1_err < 1e-12 and max_id2_err < 1e-12
    print(f"  [3A] Non-RG Zero-Inverse Identities ({n_id_checks} complex eigenpairs, all 3 regimes): max_id1={max_id1_err:.3e}, max_id2={max_id2_err:.3e} PASS")

    # 3B: Explicit d_1-Weight, Adaptive x_max, Modal-Scale d_bar_k, and Window t_{d_1}^P across Regime II & III (r = 4)
    print("  [3B] Regime II & III RG_4 Analytic (B2)_k Bounds & Linear-in-x_+ Window t_{d1}^P:")
    print("  p     m     d_1      x_max/x_+  t_*^P/x_+  t_d1^P/x_+  maxB2    std_bd   adp_bd   modal_err  closed?")
    n_reg2_closed = 0
    n_reg3_closed = 0
    max_modal_err = 0.0
    max_sub1_excess = -1e9

    for p_num, p_den in ((3, 2), (7, 5), (4, 3), (5, 4), (6, 5)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        for m_val in (2.0, 10.0, 50.0):
            lam, dc, Xc, xp = solve_rg_block(p_val, m_val, 4)
            _, _, sig_v = solve_holden_roots(kap, lam)
            ex, Vx = eigh(Xc)
            d1 = float(dc[1])
            xmax = float(ex[-1])
            # First-order primal window: (1 + t)^2 <= (1 + x_+)^2 / x_+ <=> t_*^P = (1 + x_+) / sqrt(x_+) - 1
            t_star_P = (1.0 + xp) / math.sqrt(xp) - 1.0
            # New d_1-weight window: d_1*(1 + m*(t^2 - 1)/(x_+^2 - t^2)) < 1 <=> t < sqrt((x_+^2*(1 - d_1) + m*d_1)/(1 + (m - 1)*d_1))
            t_d1_P = math.sqrt((xp * xp * (1.0 - d1) + m_val * d1) / (1.0 + (m_val - 1.0) * d1))
            mu_adp = (lam * (xmax ** (kap - 1.0))) ** ((2.0 * kap - 2.0) / (2.0 * kap - 1.0)) if kap <= 2.0 + 1e-12 else (1.0 + xp) ** (2.0 * kap - 2.0)

            b2_max = 0.0
            std_max = 0.0
            adp_max = 0.0
            for k in range(4):
                vk = Vx[:, k]
                xk = float(ex[k])
                s2k = float(np.sum((dc[1:] ** (2.0 * kap)) * (vk[1:] ** 2)))
                s2km1 = float(np.sum((dc[1:] ** (2.0 * kap - 1.0)) * (vk[1:] ** 2)))
                b2_k = (m_val - 1.0) * s2k / (vk[0] ** 2)
                d_bar_k = s2k / s2km1
                modal_err = abs(b2_k - d_bar_k * (m_val - 1.0) * s2km1 / (vk[0] ** 2))
                max_modal_err = max(max_modal_err, modal_err)
                if xk <= 1.0:
                    assert b2_k <= d1 + 1e-12
                    max_sub1_excess = max(max_sub1_excess, b2_k - d1)
                std_k = d1 * (1.0 + m_val * max(0.0, xk * xk - 1.0) / (xp * xp - xk * xk))
                den_adp = lam * sig_v - max(0.0, xk * xk - 1.0) * mu_adp
                adp_k = d1 * (1.0 + m_val * max(0.0, xk * xk - 1.0) * mu_adp / den_adp)
                assert b2_k <= adp_k + 1e-11 and adp_k <= std_k + 1e-11
                b2_max = max(b2_max, b2_k)
                std_max = max(std_max, std_k)
                adp_max = max(adp_max, adp_k)

            closed = adp_max < 1.0
            if kap <= 2.0 + 1e-12 and closed:
                n_reg2_closed += 1
            if kap > 2.0 + 1e-12 and closed:
                n_reg3_closed += 1
            print(
                f"  {p_num}/{p_den:<3d} {m_val:4.1f}  {d1:7.4f}  {xmax/xp:9.4f}  {t_star_P/xp:9.4f}  "
                f"{t_d1_P/xp:10.4f}  {b2_max:7.4f}  {std_max:7.4f}  {adp_max:7.4f}  {modal_err:9.2e}  {'YES' if closed else 'NO'}"
            )

    assert n_reg2_closed == 9 and n_reg3_closed == 4
    print(
        f"  [3C] Summary: Regime II closed={n_reg2_closed}/9, Regime III closed={n_reg3_closed}/6, "
        f"max(sub-unit B2 - d_1)={max_sub1_excess:+.4f}, max_modal_err={max_modal_err:.2e} PASS"
    )


# ---------------------------------------------------------------------------
# SUITE 4: Theorem 4 — Exact NC p = 4/3 Master Pencil, 1 - c F^P(a) = d_*^2,
#                      All-p Birth-of-a-Mode Laws, & Infinite-Rank (B1) Framework
# ---------------------------------------------------------------------------

def suite_4_p43_master_pencil_and_inf_b1() -> None:
    print("\n=== SUITE 4 (Theorem 4): Exact NC p=4/3 Master Pencil, All-p Birth-of-a-Mode, & Infinite-Rank (B1) ===")
    # 4A: Free Non-Commutative SymPy == 0 proof of p = 4/3 Master Pencil Square Identity
    a_s, d_s = sp.symbols("a d", commutative=True)
    Lam_s = (1 + a_s) ** 3 / a_s
    sig_s = a_s * (a_s - 1)
    D_nc, M_nc = sp.symbols("D M", commutative=False)
    W_nc = (1 + a_s) * D_nc - M_nc
    L2_nc = M_nc ** 2 + (1 + a_s) * d_s * M_nc + (1 + a_s) ** 2 * d_s ** 2 - Lam_s * d_s * D_nc
    E_tilde = sp.expand((M_nc - D_nc) * D_nc * (M_nc - D_nc) - D_nc * (M_nc - D_nc) * D_nc - sig_s * D_nc ** 3)
    LHS_nc = sp.expand(W_nc * L2_nc * W_nc - (1 + a_s) ** 2 * (D_nc - d_s) * W_nc ** 2 * (D_nc - d_s))
    for _ in range(4):
        LHS_nc = sp.expand(LHS_nc.subs(M_nc ** 4, Lam_s * (D_nc * M_nc * D_nc * M_nc - D_nc ** 3 * M_nc)))
        LHS_nc = sp.expand(LHS_nc.subs(M_nc ** 3, Lam_s * (D_nc * M_nc * D_nc - D_nc ** 3)))
    c0_nc = sp.expand(LHS_nc.subs(d_s, 0) - Lam_s * D_nc * E_tilde)
    c1_nc = sp.expand(sp.diff(LHS_nc, d_s).subs(d_s, 0) + Lam_s * E_tilde)
    c2_nc = sp.expand(sp.diff(LHS_nc, d_s, 2).subs(d_s, 0) / 2)
    comm_diff = sp.expand((D_nc * E_tilde - E_tilde * D_nc) - ((D_nc * M_nc * D_nc - D_nc ** 3) * M_nc - M_nc * (D_nc * M_nc * D_nc - D_nc ** 3)))
    assert c0_nc == 0 and c1_nc == 0 and c2_nc == 0 and comm_diff == 0
    print("  [4A] Free-NC SymPy p=4/3 Master Pencil Square Identity (c0, c1, c2, [D, E_tilde]): 4/4 EXACT 0 PASS")

    # 4B: High-precision verification at p = 4/3 (m in {2, 10, 50}, r in {2, 3, 4}) of:
    #     Master Pencil, d_*^{(r)} = 1 - c_r ((1+a)/a) ||D^{-1/2}(a-X)^{-1} e0||^2 = prod(x_j/a)^{2/3},
    #     exact inertia (0, 1, 0), slope -1/(Lam c_r), and 1 - c_r F_r^P(a) = (d_*^{(r)})^2!
    print("  [4B] p = 4/3 Master Pencil, Crossing Inertia (0,1,0), Slope, & Exact 1 - c_r F_r^P(a) = (d_*^{(r)})^2:")
    print("  m     r  d_last    d_*       cross  pencil_err  prod_err   slope_err  |1-cF-d_*^2|  inertia")
    max_mp_err = 0.0
    max_prod_err = 0.0
    max_slp_err = 0.0
    max_b1_sq_err = 0.0
    for m_val in (2.0, 10.0, 50.0):
        for r in (2, 3, 4):
            lam, dc, Xc, a_v = solve_rg_block(4.0 / 3.0, m_val, r)
            _, _, sig_v = solve_holden_roots(2.0, lam)
            c_r = (m_val / (m_val - 1.0)) * sig_v
            D = np.diag(dc)
            sd = np.sqrt(dc)
            H = herm((sd[:, None] * Xc) * sd[None, :])
            M = herm(D + H)
            A = (a_v * np.eye(r) - Xc) @ np.diag(sd)
            P4 = ((1.0 + a_v) ** 2) * herm(A @ A.T)
            e0 = np.zeros(r)
            e0[0] = 1.0

            def L2_mat(dd: float) -> np.ndarray:
                return herm(M @ M + (1.0 + a_v) * dd * M + ((1.0 + a_v) ** 2) * (dd * dd) * np.eye(r) - lam * dd * D)

            p_err = 0.0
            for dd in (0.0, 0.25, 0.75, 1.5):
                S_d = herm(A @ L2_mat(dd) @ A.T)
                R_d = herm((D - dd * np.eye(r)) @ P4 @ (D - dd * np.eye(r)) - lam * c_r * (1.0 - dd) * np.outer(e0, e0))
                p_err = max(p_err, float(np.max(np.abs(S_d - R_d))))
            assert p_err < 1e-11
            max_mp_err = max(max_mp_err, p_err)

            v_a = np.linalg.solve(a_v * np.eye(r) - Xc, e0)
            d_star = 1.0 - c_r * ((1.0 + a_v) / a_v) * float(np.sum((v_a ** 2) / dc))
            ex = eigh(Xc, eigvals_only=True)
            d_prod = float(np.prod((ex / a_v) ** (2.0 / 3.0)))
            prod_err = abs(d_star - d_prod)
            assert prod_err < 1e-11
            max_prod_err = max(max_prod_err, prod_err)

            # Exact inertia (n_-(0.5*d_*), n_-(mid), n_-(1.5)) == (0, 1, 0)
            # Pick a point strictly in (d_*, 1) away from all d_k
            d_mid = 0.5 * (d_star + 1.0)
            while float(np.min(np.abs(dc - d_mid))) < 1e-4:
                d_mid = 0.5 * (d_mid + 1.0)
            nneg = (
                int(np.sum(eigh(L2_mat(0.5 * d_star), eigvals_only=True) < -1e-12)),
                int(np.sum(eigh(L2_mat(d_mid), eigvals_only=True) < -1e-12)),
                int(np.sum(eigh(L2_mat(1.5), eigvals_only=True) < -1e-12)),
            )
            assert nneg == (0, 1, 0)

            # Exact supercritical slope <w_*, L_2'(d_*) w_*> = -1/(lam c_r)
            u_star = np.linalg.solve((D - d_star * np.eye(r)), np.linalg.solve(P4, e0))
            w_star = A.T @ u_star
            L2p = herm((1.0 + a_v) * M + 2.0 * ((1.0 + a_v) ** 2) * d_star * np.eye(r) - lam * D)
            slp_val = float(w_star @ L2p @ w_star)
            slp_err = abs(slp_val - (-1.0 / (lam * c_r)))
            assert slp_err < 1e-10
            max_slp_err = max(max_slp_err, slp_err)

            # Exact 4-line right-edge (B1) identity: 1 - c_r F_r^P(a) = d_*^2
            Bp = np.linalg.inv(np.eye(r) + Xc) - ((1.0 + a_v) / lam) * np.eye(r)
            Kp = herm(sig_v * np.eye(r) - a_v * Xc + ((1.0 + a_v) / lam) * np.linalg.inv(Bp))
            gap_a = 1.0 - c_r * float(np.linalg.inv(Kp)[0, 0])
            b1_sq_err = abs(gap_a - d_star * d_star)
            assert b1_sq_err < 1e-11
            max_b1_sq_err = max(max_b1_sq_err, b1_sq_err)

            crossing = d_star > float(dc[-1])
            print(
                f"  {m_val:4.1f}  {r}  {dc[-1]:8.6f}  {d_star:8.6f}  "
                f"{str(crossing):<5s}  {p_err:10.2e}  {prod_err:9.2e}  {slp_err:9.2e}  {b1_sq_err:12.2e}  {nneg}"
            )

    # 4C: Universal All-p Birth-of-a-Mode Laws: L_r(1) w_1 = 0, w_1^T L_r'(1) w_1 = Lam c_r,
    #     root d_* in (0, 1), and O(d) Primal-J_P(x_+) identity for all kap > 3/2!
    print("  [4C] Universal All-p Birth-of-a-Mode Laws on RG_3 (m = 2, all 3 regimes):")
    print("  p     kap   ||L(1)w1||  |w1^TL'(1)w1-Lc|  d_*       nneg(lo,hi)  ||DJD+LM^(2-2k)L'(0+)M^(2-2k)||")
    max_w1_err = 0.0
    max_d1_slp = 0.0
    max_djd_err = 0.0
    for p_num, p_den in ((7, 4), (5, 3), (3, 2), (7, 5), (4, 3), (5, 4), (6, 5)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        r = 3
        lam, dc, Xc, xp = solve_rg_block(p_val, 2.0, r)
        _, _, sig_v = solve_holden_roots(kap, lam)
        c_r = 2.0 * sig_v
        op = block_operators(kap, lam, dc, Xc)
        D, M, G = op["D"], op["M"], op["G"]
        sd = np.sqrt(dc)
        em, Vm = eigh(M)
        eg, Vg = eigh(G)

        def L_mat(dd: float) -> np.ndarray:
            ms = (1.0 + xp) * dd
            gs = xp * dd * dd
            LM = (Vm * ((em ** (2.0 * kap - 1.0) - ms ** (2.0 * kap - 1.0)) / (em - ms))) @ Vm.T
            LG = (Vg * ((eg ** (kap - 1.0) - gs ** (kap - 1.0)) / (eg - gs))) @ Vg.T
            return herm(LM - lam * dd * ((sd[:, None] * LG) * sd[None, :]))

        e0 = np.zeros(r)
        e0[0] = 1.0
        w1 = (M - (1.0 + xp) * np.eye(r)) @ e0
        w1_err = float(np.linalg.norm(L_mat(1.0) @ w1))
        assert w1_err < 1e-11
        max_w1_err = max(max_w1_err, w1_err)

        # Exact analytic derivative L_r'(1) via divided-difference derivative
        ms1 = 1.0 + xp
        gs1 = xp
        dLM1 = ms1 * (em ** (2.0 * kap - 1.0) - ms1 ** (2.0 * kap - 1.0) - (2.0 * kap - 1.0) * (ms1 ** (2.0 * kap - 2.0)) * (em - ms1)) / ((em - ms1) ** 2)
        LG1 = (eg ** (kap - 1.0) - gs1 ** (kap - 1.0)) / (eg - gs1)
        dLG1 = LG1 + 2.0 * xp * (eg ** (kap - 1.0) - gs1 ** (kap - 1.0) - (kap - 1.0) * (gs1 ** (kap - 2.0)) * (eg - gs1)) / ((eg - gs1) ** 2)
        Lp1 = herm((Vm * dLM1) @ Vm.T - lam * ((sd[:, None] * ((Vg * dLG1) @ Vg.T)) * sd[None, :]))
        slp1 = float(w1 @ Lp1 @ w1)
        d1_slp_err = abs(slp1 - lam * c_r)
        assert d1_slp_err < 1e-10 * lam * c_r
        max_d1_slp = max(max_d1_slp, d1_slp_err)

        # Bisect unique root d_* in (0, 1)
        lo, hi = 1e-9, 0.999
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if float(np.min(eigh(L_mat(mid), eigvals_only=True))) > 0.0:
                lo = mid
            else:
                hi = mid
        d_st = 0.5 * (lo + hi)
        nneg_lo = int(np.sum(eigh(L_mat(0.5 * d_st), eigvals_only=True) < -1e-12))
        nneg_hi = int(np.sum(eigh(L_mat(0.5 * (d_st + 1.0)), eigvals_only=True) < -1e-12))
        assert (nneg_lo, nneg_hi) == (0, 1)

        if kap > 1.5 + 1e-12:
            U_op = D @ (np.eye(r) + Xc)
            DJD = herm(U_op @ mat_pow_herm(G, -kap) @ U_op.T - (1.0 + xp) * mat_pow_herm(G, 1.0 - kap))
            Lp0 = herm((1.0 + xp) * mat_pow_herm(M, 2.0 * kap - 3.0) - lam * ((sd[:, None] * mat_pow_herm(G, kap - 2.0)) * sd[None, :]))
            assert float(np.max(eigh(Lp0, eigvals_only=True))) < 0.0
            M2m2k = mat_pow_herm(M, 2.0 - 2.0 * kap)
            RHS_djd = herm(-lam * ((sd[:, None] * (M2m2k @ Lp0 @ M2m2k)) * sd[None, :]))
            djd_err = float(np.max(np.abs(DJD - RHS_djd)))
            assert djd_err < 1e-10
            max_djd_err = max(max_djd_err, djd_err)
            djd_str = f"{djd_err:.3e}"
        else:
            djd_str = "N/A (k<=3/2)"
        print(f"  {p_num}/{p_den:<3d} {kap:4.2f}  {w1_err:10.2e}  {d1_slp_err:16.2e}  {d_st:8.6f}  ({nneg_lo},{nneg_hi})        {djd_str}")

    # 4D: Infinite-Rank (B1) Diagnostics:
    # (i) p = 3/2 super-geometric blowup of ||D_r^{-3/2} Q_r^{-1} e_0|| vs bounded ||Q_r^{-1} e_0|| (r = 2..6 at t = 0)
    anc6 = build_p32_anchors(6)
    print("  [4D-i] p = 3/2 m = 2 at t = 0 (strictly outside spec(Q_inf)): ||g_0|| bounded vs ||w_0|| = ||D^{-3/2} g_0|| blowup:")
    prev_w0 = 0.0
    for rk in range(2, 7):
        Lam_k, ds_k, X_k = anc6[rk]
        _, _, sig_k = solve_holden_roots(1.5, Lam_k)
        c_k = 2.0 * sig_k
        op_k = block_operators(1.5, Lam_k, ds_k, X_k)
        Q_k = op_k["Q"]
        e0_k = np.zeros(rk)
        e0_k[0] = 1.0
        g0 = np.linalg.solve(Q_k, e0_k)
        w0 = (ds_k ** -1.5) * g0
        norm_g0 = float(np.linalg.norm(g0))
        norm_w0 = float(np.linalg.norm(w0))
        assert norm_w0 > prev_w0
        prev_w0 = norm_w0
        # Exact (B1) gap at t = 0: K_D(0) = sig I + (1/Lam)(I + X)
        K0_d = herm(sig_k * np.eye(rk) + (1.0 / Lam_k) * (np.eye(rk) + X_k))
        gap0 = 1.0 - c_k * float(np.linalg.inv(K0_d)[0, 0])
        print(f"    r={rk}: ||Q_r^-1 e0||={norm_g0:.6f}, ||D_r^(-3/2) Q_r^-1 e0||={norm_w0:11.4e}, 1 - c_r F_r^D(0)={gap0:.4e}")

    # (ii) Explicit Reducible-Tail Counterexample RG_2 + direct-sum_{k=2..7} (2^{-k}, x_+) at p = 7/5, m = 2:
    lam_ce, d_ce, X_ce, xp_ce = solve_rg_block(7.0 / 5.0, 2.0, 2)
    kap_ce = 1.75
    _, _, sig_ce = solve_holden_roots(kap_ce, lam_ce)
    c_ce = 2.0 * sig_ce
    d_tail = np.array([2.0 ** (-k) for k in range(2, 8)])
    d_ext = np.concatenate([d_ce, d_tail])
    X_ext = np.zeros((8, 8))
    X_ext[:2, :2] = X_ce
    X_ext[2:, 2:] = xp_ce * np.eye(6)
    op_ext = block_operators(kap_ce, lam_ce, d_ext, X_ext)
    rg_target = np.full(8, sig_ce)
    rg_target[0] = sig_ce - c_ce
    ce_holden_err = float(np.max(np.abs(op_ext["holden_res"])))
    ce_rg_err = float(np.max(np.abs(op_ext["E_hat"] - np.diag(rg_target))))
    ce_tr = float(np.sum(d_ext ** (2.0 * kap_ce - 1.0)))
    # At t = 0: w_ext = (D_2^{-k} X_2^{-1} e_0, 0, ..., 0) solves (X_ext - 0*I) D_ext^k w_ext = e_0 with exact finite norm!
    e0_2 = np.array([1.0, 0.0])
    w2_0 = (d_ce ** (-kap_ce)) * np.linalg.solve(X_ce, e0_2)
    w_ext = np.concatenate([w2_0, np.zeros(6)])
    e0_8 = np.zeros(8)
    e0_8[0] = 1.0
    ce_range_err = float(np.linalg.norm(X_ext @ ((d_ext ** kap_ce) * w_ext) - e0_8))
    K_ext_0 = herm(sig_ce * np.eye(8) + (1.0 / lam_ce) * np.linalg.inv(op_ext["T1"] - (1.0 / lam_ce) * op_ext["T2"]))
    ce_gap0 = 1.0 - c_ce * float(np.linalg.inv(K_ext_0)[0, 0])
    assert ce_holden_err < 1e-11 and ce_rg_err < 1e-11 and ce_range_err < 1e-13 and ce_gap0 > 1e-6
    print(
        f"  [4D-ii] Reducible-Tail Counterexample RG_2 + sum_{{k=2..7}}(2^-k, x_+) at p=7/5: "
        f"holden_err={ce_holden_err:.2e}, rg_err={ce_rg_err:.2e}, Tr(D^(2k-1))={ce_tr:.6f}, "
        f"range_err={ce_range_err:.2e}, ||w_ext||={float(np.linalg.norm(w_ext)):.4f}, 1-cF(0)={ce_gap0:.4e} PASS"
    )
    print(
        f"  [4E] Summary: max_p43_mp={max_mp_err:.2e}, max_prod={max_prod_err:.2e}, max_slp={max_slp_err:.2e}, "
        f"max_|1-cF-d*^2|={max_b1_sq_err:.2e}, max_w1={max_w1_err:.2e}, max_d1_slp={max_d1_slp:.2e}, max_DJD={max_djd_err:.2e} PASS"
    )


# ---------------------------------------------------------------------------
# SUITE 5: Theorem 5 — Sharp Frontier Counterexamples & Complex 3x3 Stress Audits
# ---------------------------------------------------------------------------

def hyperbolic_holden_arch_2x2(kap_f: float, lam_f: float, yG_grid: list[float]) -> list[tuple[np.ndarray, np.ndarray, float]]:
    """Exact closed-form hyperbolic parameterization of 2x2 Holden arches (capped and uncapped)."""
    out: list[tuple[np.ndarray, np.ndarray, float]] = []
    with mp.workdps(35):
        k = mp.mpf(kap_f)
        L = mp.mpf(lam_f)

        def Psi(rv: mp.mpf, y: mp.mpf) -> mp.mpf:
            return rv * mp.sinh(y / (rv - 1)) / mp.sinh(rv * y / (rv - 1))

        def FM(y: mp.mpf) -> mp.mpf:
            return (mp.sinh(y) / mp.sinh(y / (2 * k - 1))) ** (2 * k - 1)

        def FG(y: mp.mpf) -> mp.mpf:
            return (mp.sinh(y) ** (k - 1) * mp.sinh(k * y / (k - 1)) ** k) / (mp.sinh(y / (k - 1)) ** (2 * k - 1))

        for yG_f in yG_grid:
            yG = mp.mpf(yG_f)
            rhs = L * FG(yG)
            if FM(mp.mpf("1e-10")) >= rhs:
                continue
            hi = max(yG * 2, mp.mpf("2"))
            while FM(hi) < rhs:
                hi *= 2
            lo = mp.mpf("1e-10")
            for _ in range(95):
                mid = mp.mpf("0.5") * (lo + hi)
                if mp.log(FM(mid)) < mp.log(rhs):
                    lo = mid
                else:
                    hi = mid
            yM = mp.mpf("0.5") * (lo + hi)
            rat = Psi(2 * k, yM) / Psi(k, yG)
            if rat >= 1:
                continue
            sd = (1 - mp.sqrt(1 - rat * rat)) / rat
            d = sd * sd
            pM = Psi(2 * k, yM)
            xi1 = mp.exp(-yM) * pM / (2 * k)
            xi2 = mp.exp(yM) * pM / (2 * k)
            m2 = (1 + d) * (1 - xi1)
            m1 = (1 + d) * (1 - xi2)
            pG = Psi(k, yG)
            eta1 = mp.exp(-yG) * pG / k
            eta2 = mp.exp(yG) * pG / k
            g2 = d * (1 - eta1)
            g1 = d * (1 - eta2)
            ab = m1 + m2 - 1 - d
            adb = g1 + g2
            b = (ab - adb) / (1 - d)
            a = ab - b
            z2 = a * b - g1 * g2 / d
            if a <= 0 or b <= 0 or z2 <= 0:
                continue
            z = mp.sqrt(z2)
            mu = ((1 + d) ** (2 * k)) * xi1 * ((1 - xi1) ** (2 * k - 1))
            DM = mu / (((1 + d) ** 2) * xi1 * xi2)
            e1 = float((-mu + (1 - d) * DM * (d - a)) / (L * (d ** (2 * k))))
            d_np = np.array([1.0, float(d)])
            H_np = np.array([[float(a), float(z)], [float(z), float(b)]])
            X_np = herm(((d_np ** -0.5)[:, None] * H_np) * (d_np ** -0.5)[None, :])
            out.append((d_np, X_np, e1))
    return out


def suite_5_sharp_frontier_and_stress() -> None:
    print("\n=== SUITE 5 (Theorem 5): Sharp Frontier Counterexamples & Complex 2x2/3x3 Stress Audits ===")
    # 5A: Explicit Uncapped vs Capped 2x2 Holden Arches for ||Z|| / x_+^{k-1} in Regime III (k = 2.5, 3.0, 5.5)
    print("  [5A] Sharpness of Cap: Exact Hyperbolic 2x2 Holden Arches (Uncapped ||Z||/x_+^{k-1} > 1 vs Capped < 1):")
    yG_grid = [0.08 * j for j in range(1, 140)]
    for p_num, p_den in ((5, 4), (6, 5), (11, 10)):
        p_val = p_num / p_den
        kap = p_val / (2.0 * (p_val - 1.0))
        lam = 50.0 * (2.0 ** (2.0 * kap - 1.0))
        _, xp, sig_v = solve_holden_roots(kap, lam)
        arches = hyperbolic_holden_arch_2x2(kap, lam, yG_grid)
        max_uncap_z = 0.0
        wit_e_ex = 0.0
        max_cap_z = 0.0
        n_cap = 0
        n_uncap = 0
        for dv, X2, e1 in arches:
            op = block_operators(kap, lam, dv, X2)
            assert float(np.max(np.abs(op["holden_res"]))) < 1e-8 * lam
            z_rat = float(np.max(eigh(op["Z"], eigvals_only=True))) / (xp ** (kap - 1.0))
            if e1 > sig_v + 1e-8:
                n_uncap += 1
                if z_rat > max_uncap_z:
                    max_uncap_z = z_rat
                    wit_e_ex = e1 - sig_v
            else:
                n_cap += 1
                max_cap_z = max(max_cap_z, z_rat)
        assert n_cap > 0 and n_uncap > 0 and max_uncap_z > 1.04 and max_cap_z < 1.0
        print(
            f"    p={p_num:2d}/{p_den:2d} (k={kap:4.2f}): capped({n_cap:3d}) max ||Z||/x_+^(k-1) = {max_cap_z:.6f} < 1 | "
            f"uncapped({n_uncap:3d}) max = {max_uncap_z:.6f} > 1 (E_1 - sig_+ = +{wit_e_ex:.3e}) PASS"
        )

    # 5B: Non-Holden small-y obstruction to Regime III D_{k/2} > 0
    lam_54, d_54, X_54, _ = solve_rg_block(5.0 / 4.0, 2.0, 4)
    xm_54, _, sig_54 = solve_holden_roots(2.5, lam_54)
    y_bad_54 = 1e-6 * xm_54
    _, _, min_ev_D_bad_54 = symmetric_split_schur(2.5, lam_54, sig_54, np.array([1.0]), np.array([[y_bad_54]]), d_54, X_54, 0.0)
    lam_11, d_11, X_11, _ = solve_rg_block(11.0 / 10.0, 2.0, 4)
    xm_11, _, sig_11 = solve_holden_roots(5.5, lam_11)
    y_bad_11 = 0.05 * xm_11
    _, _, min_ev_D_bad_11 = symmetric_split_schur(5.5, lam_11, sig_11, np.array([1.0]), np.array([[y_bad_11]]), d_11, X_11, 0.0)
    assert min_ev_D_bad_54 < 0.0 and min_ev_D_bad_11 < 0.0
    print(
        f"  [5B] Non-Holden Regime III obstructions: p=5/4 (y=1e-6*x_-={y_bad_54:.3e}) min_eig(D_{{k/2}})={min_ev_D_bad_54:.4e} < 0 | "
        f"p=11/10 (y=0.05*x_-={y_bad_11:.5f}) min_eig(D_{{k/2}})={min_ev_D_bad_11:.4e} < 0 PASS"
    )

    # 5C: Seeded Non-RG Complex Hermitian 3x3 Capped Holden Stress Audit:
    #     (i) Regime II p = 7/5 universal corner killer on non-RG complex 3x3 capped Holden blocks
    #     (ii) Regime III p = 5/4 symmetric-split Schur bound on non-RG complex 3x3 capped Holden blocks
    rng = np.random.default_rng(1205)
    lam_75, d_75, X_75, xp_75 = solve_rg_block(7.0 / 5.0, 10.0, 3)
    _, _, sig_75 = solve_holden_roots(1.75, lam_75)
    kap_75 = 1.75
    c2_75 = (
        (xp_75 ** 2) * (xp_75 ** 2 - 1.0) * (kap_75 - 1.0) * ((kap_75 - 1.0) * xp_75 - (kap_75 - 2.0))
        / (2.0 * (3.0 * ((kap_75 - 1.0) ** 2) * (xp_75 ** 4) - 3.0 * (kap_75 - 1.0) * (kap_75 - 2.0) * (xp_75 ** 3)
                  - kap_75 * (3.0 * kap_75 - 4.0) * (xp_75 ** 2) + 2.0 * (kap_75 - 1.0) * (kap_75 - 2.0) * xp_75 + (kap_75 - 1.0) ** 2))
    )
    c10_75 = 1.0 / (3.0 * xp_75 * xp_75)

    n_cx3_reg2 = 0
    min_killer_reg2 = 1e9
    min_offdiag_reg2 = 1e9
    for _ in range(20):
        a1 = float(rng.uniform(0.35, 0.98))
        a2 = float(rng.uniform(0.35, 0.98))
        dv, X_cx, herr = make_complex_holden_3x3(kap_75, lam_75, d_75, X_75, (a1 * sig_75, a2 * sig_75), rng)
        if herr > 1e-10:
            continue
        op = block_operators(kap_75, lam_75, dv, X_cx)
        if float(np.max(eigh(op["E_hat"], eigvals_only=True))) > sig_75 + 1e-10:
            continue
        offd = max(abs(X_cx[0, 1]), abs(X_cx[1, 2]))
        if offd < 1e-3:
            continue
        n_cx3_reg2 += 1
        min_offdiag_reg2 = min(min_offdiag_reg2, offd)
        Z, T1, T2 = op["Z"], op["T1"], op["T2"]
        for t_v in (0.0, 0.4 * xp_75, 0.75 * xp_75, 0.95 * xp_75, xp_75):
            B = herm(T1 - ((1.0 + t_v) / lam_75) * T2)
            Bi = np.linalg.inv(B)
            K = herm(sig_75 * np.eye(3) - t_v * Z + ((1.0 + t_v) / lam_75) * Bi)
            Kp = herm(-Z + (1.0 / lam_75) * Bi @ T1 @ Bi)
            Kpp = herm((2.0 / (lam_75 * lam_75)) * Bi @ T2 @ Bi @ T1 @ Bi)
            M_kill = herm((K - sig_75 * np.eye(3)) - (t_v + c10_75) * Kp + c2_75 * (2.0 * Kp @ np.linalg.inv(K) @ Kp - Kpp))
            min_killer_reg2 = min(min_killer_reg2, float(np.min(eigh(M_kill, eigvals_only=True))) / sig_75)

    assert n_cx3_reg2 >= 15 and min_killer_reg2 > 0.0
    print(
        f"  [5C-i] Regime II p=7/5 non-RG complex 3x3 capped Holden ({n_cx3_reg2} blocks, min_offdiag={min_offdiag_reg2:.3e}): "
        f"min_eig(M_kill)/sig_+ = +{min_killer_reg2:.4e} (0 violations) PASS"
    )

    # Regime III p = 5/4 non-RG complex 3x3 capped Holden Schur bound against RG_4
    _, d_54_3, X_54_3, _ = solve_rg_block(5.0 / 4.0, 2.0, 3)
    c4_54 = 2.0 * sig_54
    n_cx3_reg3 = 0
    max_ex_cx3_reg3 = -1e9
    min_offdiag_reg3 = 1e9
    for _ in range(15):
        a1 = float(rng.uniform(0.35, 0.98))
        a2 = float(rng.uniform(0.35, 0.98))
        dv, X_cx, herr = make_complex_holden_3x3(2.5, lam_54, d_54_3, X_54_3, (a1 * sig_54, a2 * sig_54), rng)
        if herr > 1e-10:
            continue
        op = block_operators(2.5, lam_54, dv, X_cx)
        if float(np.max(eigh(op["E_hat"], eigvals_only=True))) > sig_54 + 1e-10:
            continue
        offd = max(abs(X_cx[0, 1]), abs(X_cx[1, 2]))
        if offd < 1e-3:
            continue
        n_cx3_reg3 += 1
        min_offdiag_reg3 = min(min_offdiag_reg3, offd)
        for dt in (0.0, 0.25 * c4_54, 2.0 * c4_54):
            _, S_mat, min_ev_D = symmetric_split_schur(2.5, lam_54, sig_54, dv, X_cx, d_54, X_54, dt)
            assert min_ev_D > 0.0
            cap_v = c4_54 + 2.0 * dt
            ex = (float(np.max(eigh(S_mat, eigvals_only=True))) - cap_v) / c4_54
            assert ex <= 1e-10
            max_ex_cx3_reg3 = max(max_ex_cx3_reg3, ex)

    assert n_cx3_reg3 >= 10
    print(
        f"  [5C-ii] Regime III p=5/4 non-RG complex 3x3 capped Holden ({n_cx3_reg3} blocks, min_offdiag={min_offdiag_reg3:.3e}): "
        f"max_ex/c_4 = {max_ex_cx3_reg3:+.3e} (0 violations) PASS"
    )
    # Also confirm high-precision 45-dps mpmath check of p = 4/3 Holden roots & exact identity
    xm_mp, xp_mp, sig_mp = solve_holden_roots_mp(mp.mpf(2), mp.mpf("8.814"))
    res_mp = abs((1 + xp_mp) ** 3 - mp.mpf("8.814") * xp_mp) + abs((1 + xm_mp) ** 3 - mp.mpf("8.814") * xm_mp)
    assert res_mp < mp.mpf("1e-40") and sig_mp > 0
    print(f"  [5D] 45-dps mpmath Holden root sanity check (p=4/3, Lam=8.814): res={mp.nstr(res_mp, 4)} PASS")


def main() -> None:
    t0 = time.perf_counter()
    suite_1_regime3_closure_and_lipschitz()
    suite_2_sym_split_condB_and_rho()
    suite_3_capped_b2_and_d1_bounds()
    suite_4_p43_master_pencil_and_inf_b1()
    suite_5_sharp_frontier_and_stress()
    dt = time.perf_counter() - t0
    print(f"\nALL SUITES 1-5 PASSED CLEANLY in {dt:.2f}s (0 violations).")


if __name__ == "__main__":
    main()
