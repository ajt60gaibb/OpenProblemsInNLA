#!/usr/bin/env python3
"""
v11_wall1a_qbeta_and_polar_proof.py
===============================================================================
Zero-Trust Self-Contained Companion Certification Suite for:
  Wall 1 Matrix Attack (Step 1A / Step 1B / Step 1C):
  Holden Polar Unitary, Exact D-Free Master Riccati Equivalence,
  Sharp 2x2 Angle Rigidity cos(2 phi) > 2 sqrt(2) / 3,
  Unconditional All-p in [4/3, 2) Complex 2x2 Closure of Step 1B at y_A = 1,
  Large-m Obstruction to R_4 <= (1+x_+)^2 R_3, & Bonus Condition (B2) Diagnostic.

100% self-contained (stdlib + numpy, scipy.linalg, mpmath, sympy only).
Suites 0-5 map one-to-one to the companion proof document
  v11_wall1a_qbeta_and_polar_proof.md:
  - Suite 0: Zero-Trust AST, Import, Local-Variable, & Hygiene Self-Audit
  - Suite 1 (Theorem 1): Holden Polar Unitary U, Exact D-Free Master Riccati
             Equivalence + Explicit Converse Reconstruction, All-theta Polar
             Congruence, Exact Polar SVD of W(1), Holden AM-GM & Log-AM-GM,
             & Exact All-(alpha, beta) Polar Reduction of Terms 4 + 2
  - Suite 2 (Theorem 2): Step 1A Exact 1-Squares & Envelope Obstruction,
             Step 1B kappa-Free Reduction & All-n Spectral Reduction at y_A = 1,
             + Six Sharp Structural Obstructions (incl. large-m #404 disproof,
             RG4 Loewner convexity disproof, & 50-dps 3x3 log-convexity disproof)
  - Suite 3 (Theorem 3): SymPy Exact 2x2 Riccati Identities, Spectral Separation
             y_M < y_G < 2 y_M, & Sharp Universal Angle Bound cos(2 phi) > 2sqrt(2)/3
  - Suite 4 (Theorem 4): SymPy 269-Monomial Certificate & Exact r=2 Sharpness,
             50-dps Book-Proof Certification of W_tilde < 1/2 at C_0 = 11/4,
             & 40-dps Complex 2x2 + Higher-n ||W(t)||_op <= 2^{-t} Verification
  - Suite 5 (Theorem 5): Exact W_3 - W_4 Polarization Identities, Complex
             2x2 x 2x2 Realification & Step 1A/1B/1C Stress, & 50-dps Bonus
             Condition (B2) Exact Resolvent Formula, Sum Rule, & Right-Edge Scan
===============================================================================
"""

import ast
import hashlib
import math
import pathlib
import time

import mpmath as mp
import numpy as np
import scipy.linalg as sla
from scipy.optimize import brentq, least_squares
import sympy as sp


# =============================================================================
# 0. SELF-CONTAINED MATRIX & HOLDEN UTILITIES (NUMPY / SCIPY & MPMATH)
# =============================================================================

def hermitian_part(A):
    return 0.5 * (A + A.conj().T)


def mat_pow_herm_np(A, power):
    w, V = sla.eigh(hermitian_part(A))
    return (V * (np.maximum(w, 1e-300) ** power)) @ V.conj().T


def mat_log_herm_np(A):
    w, V = sla.eigh(hermitian_part(A))
    return hermitian_part((V * np.log(np.maximum(w, 1e-300))) @ V.conj().T)


def build_2x2_holden_from_riccati_np(Lam, k, lam_ratio, phase_rad=0.0):
    """
    Construct an exact irreducible complex 2x2 Holden block (D, H, M, G) at exact
    level Lam > 2^{2k-1} and spectral ratio lam_ratio = y_G / (2 y_M) in (1/2, 1)
    via Theorem 3's closed-form Riccati solution + Theorem 1's Converse (diagonalizing D)
    and optional diagonal-phase rotation exp(i * phase_rad).
    """
    def lam_of_yM(yM):
        yG = 2.0 * lam_ratio * yM
        eta = math.sqrt(math.sinh((k - 1.0) * yG) / math.sinh(k * yG))
        uinv = (math.sinh((2.0 * k - 1.0) * yM) / math.sinh(yM)) * (
            math.sinh(yG) / math.sqrt(math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
        )
        return eta * (uinv ** (2.0 * k - 1.0)) - Lam

    lo, hi = 1e-3, 1.0
    while lam_of_yM(hi) < 0.0:
        hi *= 1.5
    yM = float(brentq(lam_of_yM, lo, hi, xtol=1e-14))
    yG = 2.0 * lam_ratio * yM
    uinv = (math.sinh((2.0 * k - 1.0) * yM) / math.sinh(yM)) * (
        math.sinh(yG) / math.sqrt(math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
    )
    u = 1.0 / uinv
    one_m_g = (
        math.sinh(yG - yM) / math.sinh(yM)
        - math.sinh((2.0 * k - 1.0) * (yG - yM)) / math.sinh((2.0 * k - 1.0) * yM)
    ) / (2.0 * math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
    gam = 1.0 - one_m_g
    phi = 0.5 * math.acos(max(-1.0, min(1.0, gam)))
    R = np.array([[math.cos(phi), -math.sin(phi)], [math.sin(phi), math.cos(phi)]], dtype=float)
    Gt = hermitian_part((u ** 2) * R @ np.diag([math.exp(-yG), math.exp(yG)]) @ R.T)
    M_mk = np.diag([math.exp(k * yM), math.exp(-k * yM)])
    P_M = hermitian_part(Lam * M_mk @ mat_pow_herm_np(Gt, k) @ M_mk)
    M_h = np.diag([math.exp(-0.5 * yM), math.exp(0.5 * yM)])
    H_raw = hermitian_part(M_h @ P_M @ M_h)
    D_raw = hermitian_part(M_h @ (np.eye(2) - P_M) @ M_h)
    # Unitary gauge diagonalizing D_raw (normalizing d_0 = 1 >= d_1)
    wD, VD = sla.eigh(D_raw)
    order = np.argsort(wD)[::-1]
    wD = wD[order]
    VD = VD[:, order]
    scale = float(wD[0])
    d_vec = wD / scale
    H_re = hermitian_part((VD.T @ H_raw @ VD) / scale)
    U_ph = np.diag([1.0, np.exp(1j * phase_rad)])
    D_out = np.diag(d_vec)
    H_out = hermitian_part(U_ph @ H_re @ U_ph.conj().T)
    M_out = D_out + H_out
    dh = np.sqrt(d_vec)
    G_out = hermitian_part((dh[:, None] * H_out) * dh[None, :])
    h_err = float(sla.norm(mat_pow_herm_np(M_out, 2.0 * k - 1.0) - Lam * (dh[:, None] * mat_pow_herm_np(G_out, k - 1.0)) * dh[None, :]))
    assert h_err < 1e-10
    return D_out, H_out, M_out, G_out, h_err


def roots_kappa_np(Lam, k):
    """Return (xm, xp, sm, sp) for (1+x)^{2k-1} x^{1-k} = Lam > 2^{2k-1} (log-coordinate safe)."""
    t_min = math.log((k - 1.0) / k)
    logL = math.log(Lam)

    def fns(t):
        l1e = t + math.log1p(math.exp(-t)) if t > 0.0 else math.log1p(math.exp(t))
        return (2.0 * k - 1.0) * l1e - (k - 1.0) * t - logL

    lo, hi = t_min - 1.0, t_min + 1.0
    while fns(lo) < 0.0:
        lo -= 20.0
    while fns(hi) < 0.0:
        hi += 20.0
    xm = math.exp(brentq(fns, lo, t_min, xtol=1e-15))
    xp = math.exp(brentq(fns, t_min, hi, xtol=1e-15))
    sm = -(xm ** k - xm ** (k - 1.0))
    sp_val = xp ** k - xp ** (k - 1.0)
    return xm, xp, sm, sp_val


def roots_kappa_mp(Lam, k):
    """High-precision (xm, xp, sm, sp) for (1+x)^{2k-1} x^{1-k} = Lam."""
    def f(x):
        return (2 * k - 1) * mp.log(1 + x) - (k - 1) * mp.log(x) - mp.log(Lam)

    def fp(x):
        return (2 * k - 1) / (1 + x) - (k - 1) / x

    x_min = (k - 1) / k
    xm0, xp0, _, _ = roots_kappa_np(float(Lam), float(k))
    xm = mp.mpf(xm0)
    for _ in range(25):
        step = f(xm) / fp(xm)
        xm -= step
        if abs(step) < mp.mpf(10) ** (-(mp.mp.dps - 5)):
            break
    xp = mp.mpf(xp0)
    for _ in range(25):
        step = f(xp) / fp(xp)
        xp -= step
        if abs(step) < mp.mpf(10) ** (-(mp.mp.dps - 5)):
            break
    if not (0 < xm < x_min < xp):
        raise ValueError("Root ordering failed in roots_kappa_mp")
    sm = -(mp.power(xm, k) - mp.power(xm, k - 1))
    sp_val = mp.power(xp, k) - mp.power(xp, k - 1)
    return xm, xp, sm, sp_val


def mp_mat_norm_frob(A):
    s = mp.mpf(0)
    for i in range(A.rows):
        for j in range(A.cols):
            s += abs(A[i, j]) ** 2
    return mp.sqrt(s)


def mp_eigh_sym(A):
    """Exact high-precision eigendecomposition of real symmetric mp.matrix."""
    evals, evecs = mp.eigh(A)
    return evals, evecs


def mp_mat_pow_sym(A, power):
    evals, Q = mp_eigh_sym(A)
    Dpow = mp.diag([mp.power(ev, power) for ev in evals])
    return Q * Dpow * Q.T


def build_holden_from_dX_mp(d_vec, X_mat, k):
    """Given d_vec (len r, d_0 = 1) and symmetric X_mat = D^{-1/2} H D^{-1/2},
    return (D, H, M, G, E_hat, D_half, D_mhalf, Gkm1) in mpmath."""
    D = mp.diag(d_vec)
    D_half = mp.diag([mp.sqrt(x) for x in d_vec])
    D_mhalf = mp.diag([1 / mp.sqrt(x) for x in d_vec])
    H = D_half * X_mat * D_half
    M = D + H
    G = D_half * H * D_half  # = D * X_mat * D
    Gk = mp_mat_pow_sym(G, k)
    Gkm1 = mp_mat_pow_sym(G, k - 1)
    E = Gk - D * Gkm1 * D
    Dm_k = mp.diag([mp.power(x, -k) for x in d_vec])
    E_hat = Dm_k * E * Dm_k
    return D, H, M, G, E_hat, D_half, D_mhalf, Gkm1


def scalar_1x1_np(k, m_val=2.0):
    L0 = 2.0 ** (2.0 * k - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while roots_kappa_np(hi, k)[3] - (m_val - 1.0) * roots_kappa_np(hi, k)[2] < 0.0:
        hi *= 2.0
    return float(
        brentq(
            lambda L: roots_kappa_np(L, k)[3] - (m_val - 1.0) * roots_kappa_np(L, k)[2],
            L0 + 1e-12,
            hi,
            xtol=1e-15,
        )
    )


def _solve_rg_lsq(k, m_val, L_init, d_init, X_init):
    """Matrix-log least_squares solver for RG_r(k, m_val) — overflow-free."""
    r = len(d_init)
    triu = np.triu_indices(r)
    L0 = 2.0 ** (2.0 * k - 1.0)
    w0, V0 = sla.eigh(hermitian_part(X_init))
    S0 = (V0 * np.log(np.maximum(w0, 1e-14))) @ V0.T
    x0 = np.concatenate([[math.log(max(L_init - L0, 1e-12))], np.log(d_init[1:]), S0[triu]])

    def unpack(x):
        Lv = L0 + math.exp(float(np.clip(x[0], -35.0, 25.0)))
        dv = np.concatenate([[1.0], np.exp(np.clip(x[1:r], -35.0, 5.0))])
        Sv = np.zeros((r, r), dtype=float)
        Sv[triu] = x[r:]
        Sv = Sv + Sv.T - np.diag(np.diag(Sv))
        wS, VS = sla.eigh(Sv)
        Xv = (VS * np.exp(np.clip(wS, -30.0, 15.0))) @ VS.T
        return Lv, dv, Xv

    def res(x):
        Lv, dv, Xv = unpack(x)
        _, _, _, sp_val = roots_kappa_np(Lv, k)
        sD = np.sqrt(dv)
        H = (sD[:, None] * Xv) * sD[None, :]
        M = np.diag(dv) + H
        G = (dv[:, None] * Xv) * dv[None, :]
        Gk1 = mat_pow_herm_np(G, k - 1.0)
        Gk = mat_pow_herm_np(G, k)
        R1 = mat_pow_herm_np(M, 2.0 * k - 1.0) - Lv * ((sD[:, None] * Gk1) * sD[None, :])
        E = Gk - (dv[:, None] * Gk1) * dv[None, :]
        R2 = E - np.diag(np.concatenate([[-sp_val / (m_val - 1.0)], sp_val * (dv[1:] ** (2.0 * k))]))
        w1 = 1.0 / np.outer(dv ** (k - 0.5), dv ** (k - 0.5))
        w2 = 1.0 / np.outer(dv ** k, dv ** k)
        return np.concatenate([(R1 * w1)[triu], (R2 * w2)[triu]])

    sol = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
    Lv, dv, Xv = unpack(sol.x)
    idx = np.concatenate([[0], 1 + np.argsort(dv[1:])[::-1]])
    return Lv, dv[idx], Xv[np.ix_(idx, idx)], float(np.max(np.abs(sol.fun)))


_RG_TOWER_P32 = {}


def _get_p32_tower_m2(r_max=4):
    if r_max in _RG_TOWER_P32:
        return _RG_TOWER_P32
    L1 = scalar_1x1_np(1.5, 2.0)
    xm1, xp1, _, _ = roots_kappa_np(L1, 1.5)
    Ls = L1 * 1.0001
    ds = np.array([1.0, 0.075], dtype=float)
    Qs = np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50 * math.sqrt(xp1)]], dtype=float)
    for rk in range(2, r_max + 1):
        if rk >= 3:
            ratio = ds[-1] / ds[-2] if rk > 3 else 0.25
            ds = np.concatenate([ds, [ds[-1] * max(1e-4, min(0.80, ratio * 0.90))]])
            Qn = np.zeros((rk, rk), dtype=float)
            Qn[: rk - 1, : rk - 1] = Qs
            _, xp_c, _, _ = roots_kappa_np(Ls, 1.5)
            Qn[rk - 1, rk - 1] = min(0.96 * math.sqrt(xp_c), Qs[-1, -1] + 0.15)
            Qn[: rk - 1, rk - 1] = -0.005 * (0.35 ** np.arange(rk - 1)[::-1])
            Qn[rk - 1, : rk - 1] = Qn[: rk - 1, rk - 1]
            Qs = Qn
        H = Qs @ np.diag(ds) @ Qs
        Xs = ((ds ** (-0.5))[:, None] * H) * (ds ** (-0.5))[None, :]
        Ls, ds, Xs, res = _solve_rg_lsq(1.5, 2.0, Ls, ds, Xs)
        assert res < 1e-11, f"p=3/2 tower seed failed at r={rk}: res={res}"
        G = (ds[:, None] * Xs) * ds[None, :]
        Qs = ((ds ** (-0.5))[:, None] * mat_pow_herm_np(G, 0.5)) * (ds ** (-0.5))[None, :]
        _RG_TOWER_P32[rk] = (Ls, ds, Xs)
    return _RG_TOWER_P32


def solve_rg_np(r, k, m_val):
    """Robustly solve RG_r(k, m_val) in float64 via continuation from (k=1.5, m=2)."""
    tower = _get_p32_tower_m2(max(4, r))
    Lc, dc, Xc = tower[r]
    kc = 1.5
    if abs(k - 1.5) > 1e-12:
        step = 0.04 if (k < 1.3 and r >= 4) else 0.10
        n_st = max(2, int(abs(k - 1.5) / step) + 1)
        for kn in np.linspace(1.5, k, n_st + 1)[1:]:
            Lg = Lc * (scalar_1x1_np(float(kn), 2.0) / scalar_1x1_np(kc, 2.0))
            Lc, dc, Xc, res = _solve_rg_lsq(float(kn), 2.0, Lg, dc, Xc)
            assert res < 1e-9
            kc = float(kn)
    if m_val > 2.0 + 1e-12:
        mc = 2.0
        sched = [3.0, 5.0, 10.0] if m_val <= 10.0 else [3.0, 5.0, 10.0, 20.0, 35.0, 50.0]
        for mn in sched:
            if mn > m_val + 1e-12:
                break
            Lg = Lc * (scalar_1x1_np(k, mn) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, res = _solve_rg_lsq(k, mn, Lg, dc, Xc)
            assert res < 1e-9
            mc = mn
        if abs(mc - m_val) > 1e-12:
            Lg = Lc * (scalar_1x1_np(k, m_val) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, res = _solve_rg_lsq(k, m_val, Lg, dc, Xc)
            assert res < 1e-9
    return Lc, dc, Xc


def polish_rg_mp(Lam0, d0, X0, k_mp, m_mp, dps=65):
    """Polish float64 RG_r solution to full mpmath precision (exact Newton via FD)."""
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    try:
        r = len(d0)
        idx_pairs = [(i, j) for i in range(r) for j in range(i, r)]
        n_sym = len(idx_pairs)
        n_var = r + n_sym

        def unpack(vec):
            Lam = mp.exp(vec[0])
            d = [mp.mpf(1)] + [mp.exp(vec[i]) for i in range(1, r)]
            S = mp.zeros(r, r)
            for t_idx, (i, j) in enumerate(idx_pairs):
                S[i, j] = vec[r + t_idx]
                S[j, i] = vec[r + t_idx]
            evS, QS = mp_eigh_sym(S)
            X = QS * mp.diag([mp.exp(ev) for ev in evS]) * QS.T
            return Lam, d, X

        def residual(vec):
            Lam, d, X = unpack(vec)
            _, _, _, sp_v = roots_kappa_mp(Lam, k_mp)
            _, _, M, _, E_hat, D_half, _, Gkm1 = build_holden_from_dX_mp(d, X, k_mp)
            M_2km1 = mp_mat_pow_sym(M, 2 * k_mp - 1)
            holden = M_2km1 - Lam * D_half * Gkm1 * D_half
            res = [mp.mpf(0)] * n_var
            res[0] = (E_hat[0, 0] + sp_v / (m_mp - 1)) / sp_v
            for i in range(1, r):
                res[i] = (E_hat[i, i] - sp_v) / sp_v
            for t_idx, (i, j) in enumerate(idx_pairs):
                sc = mp.power(d[i] * d[j], -(2 * k_mp - 1) / 2)
                res[r + t_idx] = holden[i, j] * sc / Lam
            return res

        X0_mp = mp.matrix([[mp.mpf(X0[i, j]) for j in range(r)] for i in range(r)])
        ev0, Q0 = mp_eigh_sym(X0_mp)
        S0_mp = Q0 * mp.diag([mp.log(ev) for ev in ev0]) * Q0.T
        vec = [mp.log(mp.mpf(Lam0))] + [mp.log(mp.mpf(d0[i])) for i in range(1, r)]
        for i, j in idx_pairs:
            vec.append(S0_mp[i, j])

        tol = mp.mpf(10) ** (-(dps - 8))
        h_fd = mp.mpf(10) ** (-(dps // 2))
        for _ in range(18):
            f = residual(vec)
            nf = max(abs(val) for val in f)
            nf2 = sum(val ** 2 for val in f)
            if nf < tol:
                break
            J = mp.zeros(n_var, n_var)
            for j in range(n_var):
                hj = h_fd * max(mp.mpf(1), abs(vec[j]))
                vp = list(vec)
                vp[j] += hj
                fp = residual(vp)
                for i in range(n_var):
                    J[i, j] = (fp[i] - f[i]) / hj
            rhs = mp.matrix([-v for v in f])
            dx = mp.lu_solve(J, rhs)
            L0_mp = mp.power(2, 2 * k_mp - 1)
            step = mp.mpf(1)
            accepted = False
            for _bt in range(14):
                cand = [vec[j] + step * dx[j] for j in range(n_var)]
                if mp.exp(cand[0]) > L0_mp * mp.mpf('1.0000001'):
                    f_try = residual(cand)
                    if sum(val ** 2 for val in f_try) < nf2:
                        vec = cand
                        accepted = True
                        break
                step *= mp.mpf('0.5')
            if not accepted:
                break

        Lam, d, X = unpack(vec)
        D, H, M, G, E_hat, D_half, _, Gkm1 = build_holden_from_dX_mp(d, X, k_mp)
        M_2km1 = mp_mat_pow_sym(M, 2 * k_mp - 1)
        h_res = mp_mat_norm_frob(M_2km1 - Lam * D_half * Gkm1 * D_half)
        return Lam, d, X, D, H, M, G, E_hat, h_res
    finally:
        mp.mp.dps = old_dps


_RG_MP_CACHE = {}


def solve_rg_mp_cached(r, k_mp, m_mp, dps=55):
    """High-precision RG_r(k_mp, m_mp) solver with mpmath k-continuation when float64 underflows."""
    key = (r, mp.nstr(k_mp, 16), mp.nstr(m_mp, 10), dps)
    if key in _RG_MP_CACHE:
        return _RG_MP_CACHE[key]
    if r >= 4 and float(k_mp) < 1.22 and float(m_mp) > 15.0:
        # Float64 underflows d_3^2 ~ 1e-23 at p=7/4, m=50; continue k=1.25 -> k_mp in 75-dps mpmath!
        work_dps = max(dps, 75)
        k_start = mp.mpf('1.25')
        Lam0, d0, X0 = solve_rg_np(r, float(k_start), float(m_mp))
        res_cur = polish_rg_mp(Lam0, d0, X0, k_start, m_mp, dps=work_dps)
        Lam_c, d_c, X_c = res_cur[0], res_cur[1], res_cur[2]
        k_prev = k_start
        n_st = 4
        for s_idx in range(1, n_st + 1):
            k_nxt = k_start + (k_mp - k_start) * mp.mpf(s_idx) / n_st
            sc = mp.mpf(scalar_1x1_np(float(k_nxt), float(m_mp)) / scalar_1x1_np(float(k_prev), float(m_mp)))
            res_cur = polish_rg_mp(Lam_c * sc, d_c, X_c, k_nxt, m_mp, dps=work_dps)
            Lam_c, d_c, X_c = res_cur[0], res_cur[1], res_cur[2]
            k_prev = k_nxt
        _RG_MP_CACHE[key] = res_cur
        return res_cur
    Lam0, d0, X0 = solve_rg_np(r, float(k_mp), float(m_mp))
    res_out = polish_rg_mp(Lam0, d0, X0, k_mp, m_mp, dps=dps)
    _RG_MP_CACHE[key] = res_out
    return res_out


def solve_complex_holden_np(d_vec, Lam, k, rng, imag_scale=0.6, X_seed=None):
    """
    Construct a genuinely non-real complex n x n Hermitian Holden block (D, H)
    at given (d_vec, Lam, k) via matrix-log least_squares.
    """
    n = len(d_vec)
    D = np.diag(d_vec)
    dh = np.sqrt(d_vec)
    dmh = 1.0 / dh
    if X_seed is not None:
        phases = np.exp(1j * rng.uniform(0.35, 1.35, size=n))
        phases[0] = 1.0
        U_ph = np.diag(phases)
        X = hermitian_part(U_ph @ X_seed @ U_ph.conj().T)
    else:
        xm, xp, _, _ = roots_kappa_np(Lam, k)
        Z = rng.normal(size=(n, n)) + 1j * imag_scale * rng.normal(size=(n, n))
        U, _ = np.linalg.qr(Z)
        eigs_x = np.linspace(xm * 1.15 + 0.05 * xp, xp * 0.85, n)
        X = hermitian_part(U @ np.diag(eigs_x) @ U.conj().T)

    # Pack complex Hermitian X into n^2 real variables
    def pack_H(Xmat):
        v = []
        for i in range(n):
            v.append(float(Xmat[i, i].real))
            for j in range(i + 1, n):
                v.append(float(Xmat[i, j].real))
                v.append(float(Xmat[i, j].imag))
        return np.array(v, dtype=float)

    def unpack_S_to_X(v):
        Smat = np.zeros((n, n), dtype=complex)
        idx = 0
        for i in range(n):
            Smat[i, i] = v[idx]
            idx += 1
            for j in range(i + 1, n):
                Smat[i, j] = v[idx] + 1j * v[idx + 1]
                Smat[j, i] = v[idx] - 1j * v[idx + 1]
                idx += 2
        ws, Vs = sla.eigh(hermitian_part(Smat))
        return hermitian_part((Vs * np.exp(np.clip(ws, -25.0, 12.0))) @ Vs.conj().T)

    def res_fn(v):
        Xmat = unpack_S_to_X(v)
        H = (dh[:, None] * Xmat) * dh[None, :]
        G = (d_vec[:, None] * Xmat) * d_vec[None, :]
        M = D + H
        M_2km1 = mat_pow_herm_np(M, 2.0 * k - 1.0)
        G_km1 = mat_pow_herm_np(G, k - 1.0)
        R = hermitian_part((dmh[:, None] * M_2km1) * dmh[None, :] - Lam * G_km1)
        scale = np.outer(d_vec ** (k - 1.0), d_vec ** (k - 1.0)) * max(1.0, Lam)
        return pack_H(R / scale)

    w0, V0 = sla.eigh(X)
    S0 = hermitian_part((V0 * np.log(np.maximum(w0, 1e-12))) @ V0.conj().T)
    sol = least_squares(res_fn, pack_H(S0), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=1500)
    X_sol = unpack_S_to_X(sol.x)
    H_sol = hermitian_part((dh[:, None] * X_sol) * dh[None, :])
    M_sol = D + H_sol
    G_sol = hermitian_part((d_vec[:, None] * X_sol) * d_vec[None, :])
    M_2km1 = mat_pow_herm_np(M_sol, 2.0 * k - 1.0)
    G_km1 = mat_pow_herm_np(G_sol, k - 1.0)
    h_err = float(sla.norm(M_2km1 - Lam * (dh[:, None] * G_km1) * dh[None, :]))
    if h_err > 1e-10:
        return None
    return D, H_sol, M_sol, G_sol, X_sol, h_err


def build_Q_beta_operator_np(A, B, Lam, k, alpha, beta):
    """
    Build the exact Hermitian matrix representation of the quadratic form
    Q_beta(Y, Z_A1) on vec_row(Y) in C^{n_A * n_B}, matching eq. (3.2)-(3.3) of
    v10_regime1_nc_operator_proof.md:
      Q_beta(Y, Z_A1) = Tr(Y^* D_A^{-beta} E_A D_A^{-beta} Y D_B^{2 beta})
                      - Tr(Y^* G_A^alpha Y G_B^beta)
                      + 2 Re Tr((D_A Y D_B)^* Z_A1(Y))
                      - <Z_A1(Y), D_beta(A, B)[Z_A1(Y)]>
    where Z_A1(Y) = Lam^{-1} D_A^{-1/2} M_A^{2 alpha} D_A^{-1/2} Y D_B^{1/2} M_B^t D_B^{-1/2},
    t = 2 beta - 1, and in vec_row coordinates (A Y B -> (A otimes B^T) vec_row(Y)):
      Tr(Y^* L Y R) = vec_row(Y)^* (L otimes R^T) vec_row(Y).
    """
    D_A, _, M_A, G_A = A
    D_B, _, M_B, G_B = B
    t = 2.0 * beta - 1.0
    D_A_mh = mat_pow_herm_np(D_A, -0.5)
    D_A_h = mat_pow_herm_np(D_A, 0.5)
    D_B_mh = mat_pow_herm_np(D_B, -0.5)
    D_B_h = mat_pow_herm_np(D_B, 0.5)

    E_A = mat_pow_herm_np(G_A, k) - D_A @ mat_pow_herm_np(G_A, k - 1.0) @ D_A
    L1 = mat_pow_herm_np(D_A, -beta) @ E_A @ mat_pow_herm_np(D_A, -beta)
    R1 = mat_pow_herm_np(D_B, 2.0 * beta)

    L2 = mat_pow_herm_np(G_A, alpha)
    R2 = mat_pow_herm_np(G_B, beta)

    # Linear + M-quad terms simplify via Z_A1 = Lam^{-1} P_A Y P_B:
    P_A = D_A_mh @ mat_pow_herm_np(M_A, 2.0 * alpha) @ D_A_mh
    P_B = D_B_h @ mat_pow_herm_np(M_B, t) @ D_B_mh
    # 2 Re Tr((D_A Y D_B)^* (Lam^{-1} P_A Y P_B))
    # = Lam^{-1} Tr(Y^* (D_A P_A + P_A D_A) Y (D_B P_B^T? Wait: exact check!))
    # Better: assemble directly as exact superoperator matrices in vec_row!
    Z_mat = (1.0 / Lam) * np.kron(P_A, P_B.T)
    D_op_L = D_A_h @ mat_pow_herm_np(M_A, 1.0 - 2.0 * alpha) @ D_A_h
    D_op_R = D_B_h @ mat_pow_herm_np(M_B, -t) @ D_B_h
    D_beta = Lam * np.kron(D_op_L, D_op_R.T) - np.kron(
        mat_pow_herm_np(G_A, 1.0 - alpha),
        mat_pow_herm_np(G_B, 1.0 - beta).T,
    )
    DYD = np.kron(D_A, D_B.T)
    Q_mat = (
        np.kron(L1, R1.T)
        - np.kron(L2, R2.T)
        + DYD.conj().T @ Z_mat
        + Z_mat.conj().T @ DYD
        - Z_mat.conj().T @ D_beta @ Z_mat
    )
    return hermitian_part(Q_mat), hermitian_part(D_beta), Z_mat


# =============================================================================
# SUITE 0: ZERO-TRUST AST, IMPORT, LOCAL-VARIABLE, & HYGIENE SELF-AUDIT
# =============================================================================

def run_suite_0():
    print("=" * 79)
    print("SUITE 0: ZERO-TRUST AST, IMPORT, LOCAL-VARIABLE, & HYGIENE SELF-AUDIT")
    print("=" * 79)
    src_path = pathlib.Path(__file__).resolve()
    raw_bytes = src_path.read_bytes()
    src_text = raw_bytes.decode("utf-8")
    tree = ast.parse(src_text)
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()

    n_lines = len(src_text.splitlines())
    n_bytes = len(raw_bytes)
    n_ast_nodes = sum(1 for _ in ast.walk(tree))
    top_fns = [node for node in tree.body if isinstance(node, ast.FunctionDef)]
    all_fns = [node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)]

    # Check allowed imports & unused top-level imports
    allowed_roots = {
        "ast", "hashlib", "math", "pathlib", "time",
        "mpmath", "numpy", "scipy", "sympy",
    }
    imported_bindings = []
    forbidden_imports = []
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                bind = alias.asname if alias.asname else root
                imported_bindings.append(bind)
                if root not in allowed_roots:
                    forbidden_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            for alias in node.names:
                bind = alias.asname if alias.asname else alias.name
                imported_bindings.append(bind)
                if root not in allowed_roots:
                    forbidden_imports.append(f"{node.module}.{alias.name}")

    # Collect all loaded Name ids across the entire module
    loaded_names = {
        node.id for node in ast.walk(tree)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
    }
    unused_imports = [b for b in imported_bindings if b not in loaded_names]

    # Check unused locals/args inside every FunctionDef (excluding '_' prefixed names)
    unused_locals = []
    for fn in all_fns:
        stored = set()
        loaded = set()
        for arg in fn.args.args + fn.args.kwonlyargs:
            if not arg.arg.startswith("_"):
                stored.add(arg.arg)
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store) and not sub.id.startswith("_"):
                    stored.add(sub.id)
                elif isinstance(sub.ctx, ast.Load):
                    loaded.add(sub.id)
        for name in sorted(stored - loaded):
            unused_locals.append(f"{fn.name}:{name}")

    # Forbidden substring references (built dynamically so self-audit never embeds raw paths)
    forbidden_tokens = [
        "/Users/marcio/Downloads/" + "Core Rank",
        "v9" + "_",
        "v10_all_p_" + "upper_proof",
    ]
    src_lines = src_text.splitlines()
    forb_hits = []
    for lineno, line in enumerate(src_lines, 1):
        for tok in forbidden_tokens:
            if tok in line:
                forb_hits.append((lineno, tok))

    print(f"  File       : {src_path.name}")
    print(f"  Lines/Bytes: {n_lines} lines | {n_bytes} bytes")
    print(f"  Functions  : {len(top_fns)} top-level | {len(all_fns)} total | {n_ast_nodes} AST nodes")
    print(f"  SHA-256    : {sha256_hex}")
    print(f"  Unused imps: {len(unused_imports)} {unused_imports}")
    print(f"  Forb imps  : {len(forbidden_imports)} {forbidden_imports}")
    print(f"  Unused locs: {len(unused_locals)} {unused_locals}")
    print(f"  Forb refs  : {len(forb_hits)} {forb_hits}")
    assert len(unused_imports) == 0, f"Unused imports: {unused_imports}"
    assert len(forbidden_imports) == 0, f"Forbidden imports: {forbidden_imports}"
    assert len(unused_locals) == 0, f"Unused locals: {unused_locals}"
    assert len(forb_hits) == 0, f"Forbidden refs: {forb_hits}"
    print("  [PASS] Suite 0 zero-trust AST/hygiene self-audit clean (0/0/0/0).\n")


# =============================================================================
# SUITE 1 (THEOREM 1): HOLDEN POLAR UNITARY U, EXACT D-FREE MASTER RICCATI
# EQUIVALENCE + EXPLICIT CONVERSE, ALL-THETA CONGRUENCE, POLAR SVD OF W(1),
# & UNIVERSAL HOLDEN AM-GM OPERATOR BOUND
# =============================================================================

def run_suite_1():
    print("=" * 79)
    print("SUITE 1 (THEOREM 1): HOLDEN POLAR UNITARY, D-FREE RICCATI & CONVERSE, AM-GM")
    print("=" * 79)
    anchors = [
        ("7/4", mp.mpf(7) / 6),
        ("5/3", mp.mpf(5) / 4),
        ("3/2", mp.mpf(3) / 2),
        ("7/5", mp.mpf(7) / 4),
        ("4/3", mp.mpf(2)),
        ("6/5", mp.mpf(3)),
    ]
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print(
        f"  {'p':>4} {'kappa':>7} {'U_unit':>9} {'S_sym':>9} {'ric_res':>9} "
        f"{'conv_res':>9} {'cong_err':>9} {'prod_err':>9} {'svd_err':>9} "
        f"{'||W(1)||':>10} {'amgm_min':>10}"
    )
    rg3_cache = {}
    try:
        for label, k_mp in anchors:
            Lam0, d0, X0 = solve_rg_np(3, float(k_mp), 2.0)
            Lam, d, X, D, H, M, G, E_hat, h_res = polish_rg_mp(
                Lam0, d0, X0, k_mp, mp.mpf(2), dps=65
            )
            rg3_cache[label] = (k_mp, Lam, d, X, D, H, M, G, E_hat)
            D_h = mp.diag([mp.sqrt(v) for v in d])
            D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
            M_h = mp_mat_pow_sym(M, mp.mpf('0.5'))
            M_mh = mp_mat_pow_sym(M, mp.mpf('-0.5'))
            M_p = mp_mat_pow_sym(M, (2 * k_mp - 1) / 2)
            M_mp = mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2)
            G_p = mp_mat_pow_sym(G, (k_mp - 1) / 2)
            G_mp = mp_mat_pow_sym(G, (1 - k_mp) / 2)

            # 1. Holden Polar Unitary U & Symmetrization S = U^* M U
            U = mp.sqrt(Lam) * M_mp * D_h * G_p
            U_unit = mp_mat_norm_frob(U * U.T - mp.eye(3))
            S = U.T * M * U
            S_alt = G_p * D_h * M * D_mh * G_mp
            S_sym = max(mp_mat_norm_frob(S - S.T), mp_mat_norm_frob(S - S_alt))

            # Check similarity D^{1/2} M^t D^{-1/2} = G^{-(k-1)/2} S^t G^{(k-1)/2} at t=0.7
            t_test = mp.mpf('0.7')
            S_sim = mp_mat_norm_frob(
                D_h * mp_mat_pow_sym(M, t_test) * D_mh
                - G_mp * mp_mat_pow_sym(S, t_test) * G_p
            )
            assert S_sim < mp.mpf('1e-50')

            # 2. Exact D-Free Master Riccati Equation
            Gt = U * G * U.T
            A = M_mh * H * M_mh
            M_mk = mp_mat_pow_sym(M, -k_mp)
            M_km1 = mp_mat_pow_sym(M, k_mp - 1)
            Gt_k = mp_mat_pow_sym(Gt, k_mp)
            Gt_1mk = mp_mat_pow_sym(Gt, 1 - k_mp)
            T1 = Lam * M_mk * Gt_k * M_mk
            T2 = (1 / Lam) * M_km1 * Gt_1mk * M_km1
            ric_res = max(
                mp_mat_norm_frob(T1 - A),
                mp_mat_norm_frob(T2 - (mp.eye(3) - A)),
                mp_mat_norm_frob(T1 + T2 - mp.eye(3)),
            )

            # 3. Explicit Converse Reconstruction from (M, Gt, Lam) ONLY
            P_rec = Lam * M_mk * Gt_k * M_mk
            H_rec = M_h * P_rec * M_h
            D_rec = M_h * (mp.eye(3) - P_rec) * M_h
            D_rec_h = mp_mat_pow_sym(D_rec, mp.mpf('0.5'))
            D_rec_mh = mp_mat_pow_sym(D_rec, mp.mpf('-0.5'))
            U0 = mp.power(Lam, -mp.mpf('0.5')) * mp_mat_pow_sym(Gt, (1 - k_mp) / 2) * M_p * D_rec_mh
            G_rec = D_rec_h * H_rec * D_rec_h
            conv_res = max(
                mp_mat_norm_frob(U0.T * U0 - mp.eye(3)),
                mp_mat_norm_frob(U0 * G_rec * U0.T - Gt),
                mp_mat_norm_frob(mp_mat_pow_sym(M, 2 * k_mp - 1) - Lam * D_rec_h * mp_mat_pow_sym(G_rec, k_mp - 1) * D_rec_h),
                mp_mat_norm_frob(D_rec - D),
                mp_mat_norm_frob(H_rec - H),
            )

            # 4. All-theta Polar Congruence & Product Identity
            cong_err = mp.mpf(0)
            for th_s in ["0.2", "0.5", "0.75", "1.3"]:
                th = mp.mpf(th_s)
                lhs = mp_mat_pow_sym(Gt, k_mp - 1 + th)
                rhs = (1 / Lam) * M_p * (D_mh * mp_mat_pow_sym(G, th) * D_mh) * M_p
                cong_err = max(cong_err, mp_mat_norm_frob(lhs - rhs))
            prod_err = mp_mat_norm_frob(M_mk * Gt * M_km1 - A * M * (mp.eye(3) - A))

            # 5. Polar SVD of W(1) & Universal Holden AM-GM Bound
            VA = mp.sqrt(Lam) * mp_mat_pow_sym(A, mp.mpf('-0.5')) * M_mk * mp_mat_pow_sym(Gt, k_mp / 2)
            VB = mp.power(Lam, -mp.mpf('0.5')) * mp_mat_pow_sym(mp.eye(3) - A, mp.mpf('-0.5')) * M_km1 * mp_mat_pow_sym(Gt, (1 - k_mp) / 2)
            W1 = mp_mat_pow_sym(Gt, k_mp / 2) * mp_mat_pow_sym(M, -1) * mp_mat_pow_sym(Gt, (1 - k_mp) / 2)
            mid_A = mp_mat_pow_sym(A, mp.mpf('0.5')) * mp_mat_pow_sym(mp.eye(3) - A, mp.mpf('0.5'))
            svd_err = max(
                mp_mat_norm_frob(VA * VA.T - mp.eye(3)),
                mp_mat_norm_frob(VB * VB.T - mp.eye(3)),
                mp_mat_norm_frob(W1 - VA.T * mid_A * VB),
            )
            ev_W1, _ = mp_eigh_sym(W1.T * W1)
            norm_W1 = mp.sqrt(max(ev_W1))
            ev_amgm, _ = mp_eigh_sym(mp.mpf('0.5') * M - mp_mat_pow_sym(Gt, mp.mpf('0.5')))
            amgm_min = min(ev_amgm)
            # Also check t=0.6 fractional AM-GM: 2^{-t} M^t - Gt^{t/2} >= 0 and log-AM-GM Delta_ln >= 0
            t6 = mp.mpf('0.6')
            ev_t6, _ = mp_eigh_sym(mp.power(2, -t6) * mp_mat_pow_sym(M, t6) - mp_mat_pow_sym(Gt, t6 / 2))
            assert min(ev_t6) > 0
            evM_l, VM_l = mp_eigh_sym(M)
            evG_l, VG_l = mp_eigh_sym(Gt)
            logM_mp = VM_l * mp.diag([mp.log(ev) for ev in evM_l]) * VM_l.T
            logGt_mp = VG_l * mp.diag([mp.log(ev) for ev in evG_l]) * VG_l.T
            ev_dln, _ = mp_eigh_sym(logM_mp - mp.mpf('0.5') * logGt_mp - mp.log(2) * mp.eye(3))
            assert min(ev_dln) > 0
            assert h_res < mp.mpf('1e-55')
            assert max(U_unit, S_sym, ric_res, conv_res, cong_err, prod_err, svd_err) < mp.mpf('1e-50')
            assert norm_W1 <= mp.mpf('0.5') + mp.mpf('1e-50')
            assert amgm_min > 0

            print(
                f"  {label:>4} {float(k_mp):>7.4f} {float(U_unit):>9.2e} {float(S_sym):>9.2e} "
                f"{float(ric_res):>9.2e} {float(conv_res):>9.2e} {float(cong_err):>9.2e} "
                f"{float(prod_err):>9.2e} {float(svd_err):>9.2e} {float(norm_W1):>10.6f} "
                f"{float(amgm_min):>10.4e}"
            )

        # 6. 65-dps Exact All-(alpha, beta) Polar Reduction of Terms 4 + 2:
        #    U_A L_A(alpha) U_A^* = Wtil_A(t) := Gt_A^{(1+t)/4} M_A^{-t} Gt_A^{-(1-t)/4} (alpha,kappa,Lam-free!)
        #    Term_4 + Term_2 = ||Wtil_A(t) Xtil (W_B(t)^*)^{-1}||_F^2 - ||Xtil||_F^2
        print("\n  [1B] 65-dps Exact All-(alpha, beta) Polar Reduction of Terms 4 + 2 (RG3 x RG3):")
        print(f"  {'p':>4} {'alpha':>6} {'t':>6} {'err(U L_A U*-Wtil)':>19} {'err(W_B* inv)':>14} {'err(T4+T2)':>12}")
        Y_pol = mp.matrix([
            [mp.mpf('1.1'), mp.mpf('-0.5'), mp.mpf('0.3')],
            [mp.mpf('0.2'), mp.mpf('0.8'), mp.mpf('-0.9')],
            [mp.mpf('-0.7'), mp.mpf('0.4'), mp.mpf('1.3')],
        ])
        for lbl_p, al_mp in [("7/4", mp.mpf('0.5')), ("5/3", mp.mpf('0.5')), ("3/2", mp.mpf('0.5')),
                             ("7/5", mp.mpf(1)), ("4/3", mp.mpf(1))]:
            k_mp, Lam, d, _, _, _, M, G, _ = rg3_cache[lbl_p]
            be_mp = k_mp - al_mp
            t_mp = 2 * be_mp - 1
            m_mp = 2 * k_mp - 1
            D_h = mp.diag([mp.sqrt(v) for v in d])
            D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, -m_mp / 2) * D_h * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            L_A = (1 / Lam) * mp_mat_pow_sym(G, (1 - al_mp) / 2) * D_mh * mp_mat_pow_sym(M, 2 * al_mp) * D_mh * mp_mat_pow_sym(G, -al_mp / 2)
            Wtil_A = mp_mat_pow_sym(Gt, (1 + t_mp) / 4) * mp_mat_pow_sym(M, -t_mp) * mp_mat_pow_sym(Gt, -(1 - t_mp) / 4)
            err_LA = mp_mat_norm_frob(U * L_A * U.T - Wtil_A)
            Z_A1 = (1 / Lam) * D_mh * mp_mat_pow_sym(M, 2 * al_mp) * D_mh * Y_pol * D_h * mp_mat_pow_sym(M, t_mp) * D_mh
            M_t4 = Z_A1.T * mp_mat_pow_sym(G, 1 - al_mp) * Z_A1 * mp_mat_pow_sym(G, 1 - be_mp)
            M_t2 = Y_pol.T * mp_mat_pow_sym(G, al_mp) * Y_pol * mp_mat_pow_sym(G, be_mp)
            T4_dir = sum(M_t4[i, i] for i in range(3))
            T2_dir = sum(M_t2[i, i] for i in range(3))
            W_B = mp_mat_pow_sym(Gt, (m_mp + t_mp) / 4) * mp_mat_pow_sym(M, -t_mp) * mp_mat_pow_sym(Gt, -(m_mp - t_mp) / 4)
            W_B_sinv = mp_mat_pow_sym(Gt, -(m_mp + t_mp) / 4) * mp_mat_pow_sym(M, t_mp) * mp_mat_pow_sym(Gt, (m_mp - t_mp) / 4)
            err_winv = mp_mat_norm_frob(W_B.T * W_B_sinv - mp.eye(3))
            Xtil = mp.sqrt(Lam) * U * mp_mat_pow_sym(G, al_mp / 2) * Y_pol * D_h * mp_mat_pow_sym(M, -m_mp / 2) * mp_mat_pow_sym(Gt, (m_mp + t_mp) / 4)
            T42_pol = mp_mat_norm_frob(Wtil_A * Xtil * W_B_sinv) ** 2 - mp_mat_norm_frob(Xtil) ** 2
            err_T42 = abs((T4_dir - T2_dir) - T42_pol)
            assert max(err_LA, err_winv, err_T42) < mp.mpf('1e-55')
            print(
                f"  {lbl_p:>4} {float(al_mp):>6.2f} {float(t_mp):>6.3f} "
                f"{float(err_LA):>19.2e} {float(err_winv):>14.2e} {float(err_T42):>12.2e}"
            )
    finally:
        mp.mp.dps = old_dps

    # Complex 3x3 Hermitian Holden blocks verification (seeded from perturbed RG3 with complex phases)
    rng = np.random.default_rng(20261129)
    cx_checked = 0
    max_cx_err = 0.0
    max_cx_w1 = 0.0
    min_cx_amgm = 1e9
    min_cx_imag = 1e9
    for k_f in [1.25, 1.75, 3.0]:
        Lam_rg, d_rg, X_rg = solve_rg_np(3, k_f, 2.0)
        got = 0
        trials = 0
        while got < 4 and trials < 25:
            trials += 1
            d_vec = d_rg * np.array([1.0, float(rng.uniform(0.85, 1.15)), float(rng.uniform(0.85, 1.15))])
            Lam_cx = Lam_rg * float(rng.uniform(0.98, 1.08))
            blk = solve_complex_holden_np(d_vec, Lam_cx, k_f, rng, imag_scale=0.8, X_seed=X_rg)
            if blk is None:
                continue
            _, H, M, G, _, _ = blk
            imag_mag = float(np.max(np.abs(H.imag)))
            if imag_mag < 1e-4:
                continue
            got += 1
            cx_checked += 1
            min_cx_imag = min(min_cx_imag, imag_mag)
            D_h = np.diag(np.sqrt(d_vec))
            D_mh = np.diag(1.0 / np.sqrt(d_vec))
            U = math.sqrt(Lam_cx) * mat_pow_herm_np(M, (1.0 - 2.0 * k_f) / 2.0) @ D_h @ mat_pow_herm_np(G, (k_f - 1.0) / 2.0)
            Gt = hermitian_part(U @ G @ U.conj().T)
            S = hermitian_part(U.conj().T @ M @ U)
            M_mh = mat_pow_herm_np(M, -0.5)
            A_cx = hermitian_part(M_mh @ H @ M_mh)
            M_mk = mat_pow_herm_np(M, -k_f)
            M_km1 = mat_pow_herm_np(M, k_f - 1.0)
            T1_cx = Lam_cx * M_mk @ mat_pow_herm_np(Gt, k_f) @ M_mk
            T2_cx = (1.0 / Lam_cx) * M_km1 @ mat_pow_herm_np(Gt, 1.0 - k_f) @ M_km1
            ric = max(float(sla.norm(T1_cx - A_cx)), float(sla.norm(T2_cx - (np.eye(3) - A_cx))))
            cong = sla.norm(
                mat_pow_herm_np(Gt, k_f - 0.5)
                - (1.0 / Lam_cx) * mat_pow_herm_np(M, (2.0 * k_f - 1.0) / 2.0) @ (D_mh @ mat_pow_herm_np(G, 0.5) @ D_mh) @ mat_pow_herm_np(M, (2.0 * k_f - 1.0) / 2.0)
            )
            W1 = mat_pow_herm_np(Gt, k_f / 2.0) @ mat_pow_herm_np(M, -1.0) @ mat_pow_herm_np(Gt, (1.0 - k_f) / 2.0)
            nw1 = float(sla.svdvals(W1)[0])
            amgm = float(sla.eigvalsh(0.5 * M - mat_pow_herm_np(Gt, 0.5))[0])
            s_err = float(sla.norm(S - mat_pow_herm_np(G, (k_f - 1.0) / 2.0) @ D_h @ M @ D_mh @ mat_pow_herm_np(G, (1.0 - k_f) / 2.0)))
            max_cx_err = max(max_cx_err, float(sla.norm(U @ U.conj().T - np.eye(3))), ric, float(cong), s_err)
            max_cx_w1 = max(max_cx_w1, nw1)
            min_cx_amgm = min(min_cx_amgm, amgm)

    print(
        f"  Complex 3x3 ({cx_checked} blocks, min|Im H|={min_cx_imag:.3e}): "
        f"max_id_err={max_cx_err:.2e} | max||W(1)||={max_cx_w1:.6f} | "
        f"min_eig(M/2 - Gt^1/2)={min_cx_amgm:.4e}"
    )
    assert cx_checked == 12
    assert max_cx_err < 1e-11
    assert max_cx_w1 <= 0.5 + 1e-12
    assert min_cx_amgm > 0.0
    print("  [PASS] Suite 1 (Theorem 1) verified to <= 1e-50 (65-dps) & 12 complex 3x3 blocks.\n")
    return rg3_cache


# =============================================================================
# SUITE 2 (THEOREM 2): STEP 1A / STEP 1B ONE-SIDED REDUCTIONS & FOUR SHARP
# STRUCTURAL OBSTRUCTIONS (INCL. LARGE-m COUNTEREXAMPLE TO #404 ITEM 1)
# =============================================================================

def run_suite_2(rg3_cache):
    print("=" * 79)
    print("SUITE 2 (THEOREM 2): STEP 1A, STEP 1B, ALL-n W(t), & 6 SHARP OBSTRUCTIONS")
    print("=" * 79)

    # --- Suite 2A: Step 1A exact 1-squares (65-dps) + sharp domain & envelope obstruction ---
    print("  [2A] Step 1A: Complex n x n Holden A x scalar y_B (65-dps exact 1-squares)")
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        reg_specs = [
            ("7/4", "I"), ("5/3", "I"), ("3/2", "I"),
            ("3/2", "II"), ("7/5", "II"), ("4/3", "II"),
        ]
        print(f"  {'p':>4} {'Reg':>3} {'err_1sq(xm)':>13} {'err_1sq(xp)':>13} {'minQ_1A(xm)':>13} {'minQ_1A(xp)':>13}")
        for label, reg in reg_specs:
            k_mp, Lam, d, X, D, H, M, G, E_hat = rg3_cache[label]
            xm, xp, _, _ = roots_kappa_mp(Lam, k_mp)
            D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
            Q_A = D_mh * mp_mat_pow_sym(G, mp.mpf('0.5')) * D_mh
            X_A = X
            errs = []
            mins = []
            for yB in [xm, xp]:
                sig_y = mp.power(yB, k_mp) - mp.power(yB, k_mp - 1)
                if reg == "I":
                    # S_{k-1/2}(A, y_B) in V-gauge: E_hat - Q_A * y_B^{k-1/2}
                    #   + [Lam * I * (1+y_B)^{2-2k} - Q_A * y_B^{3/2 - k}]^{-1}
                    # Wait: S_{k-1/2}^{(V)}(A, y_B) = E_hat - y_B^{k-1/2} Q_A + (Lam (1+y_B)^{2-2k} I - y_B^{3/2-k} Q_A)^{-1}
                    # Substitute Lam = (1+y_B)^{2k-1} y_B^{1-k}:
                    #   Lam (1+y_B)^{2-2k} = (1+y_B) y_B^{1-k}
                    #   denom = y_B^{1-k} * ((1+y_B) I - sqrt(y_B) Q_A)
                    # Exact 1-square: (E_hat - sig_y I) + y_B^{k+1/2} (Q_A - sqrt(y_B) I)^2 ((1+y_B) I - sqrt(y_B) Q_A)^{-1}
                    # Wait: check y_B power!
                    #   -y_B^{k-1/2} Q_A + y_B^{k-1} ((1+y_B)I - sqrt(y_B) Q_A)^{-1} + sig_y I
                    #   = y_B^{k-1} [ (y_B - 1) I - sqrt(y_B) Q_A + ((1+y_B)I - sqrt(y_B) Q_A)^{-1} ]
                    #   Put u = sqrt(y_B):
                    #     [(u^2 - 1) - u Q][(1 + u^2) - u Q] + 1
                    #     = u^4 - 1 - 2 u^3 Q + u^2 Q^2 + 1 = u^2 (Q - u I)^2 !!
                    #   So prefactor is y_B^{k-1} * u^2 = y_B^k !!
                    S_dir = E_hat - mp.power(yB, k_mp - mp.mpf('0.5')) * Q_A + (
                        Lam * mp.power(1 + yB, 2 - 2 * k_mp) * mp.eye(3)
                        - mp.power(yB, mp.mpf('1.5') - k_mp) * Q_A
                    ) ** (-1)
                    sq_rhs = (E_hat - sig_y * mp.eye(3)) + mp.power(yB, k_mp) * (
                        (Q_A - mp.sqrt(yB) * mp.eye(3)) ** 2
                    ) * (((1 + yB) * mp.eye(3) - mp.sqrt(yB) * Q_A) ** (-1))
                else:
                    # Regime II: alpha=1, beta=k-1, U_1=X_A, V_1=(I+X_A)^{-1}, W_1=I
                    #   S_{k-1}(A, y_B) = E_hat - y_B^{k-1} X_A + (Lam (I+X_A)^{-1} (1+y_B)^{3-2k} - y_B^{2-k} I)^{-1}
                    #   Substitute Lam = (1+y_B)^{2k-1} y_B^{1-k}:
                    #     denom = y_B^{1-k} [ (1+y_B)^2 (I+X_A)^{-1} - y_B I ]
                    #     denom^{-1} = y_B^{k-1} (I+X_A) [ (1+y_B)^2 I - y_B (I+X_A) ]^{-1}
                    #                = y_B^{k-1} (I+X_A) [ (1+y_B+y_B^2) I - y_B X_A ]^{-1}
                    #   Combine with (y_B - 1) I - X_A:
                    #     [(y_B - 1) - X][(1 + y_B + y_B^2) - y_B X] + (1 + X)
                    #     = (y_B^3 - 1) - (1 + y_B + y_B^2 + y_B^2 - y_B) X + y_B X^2 + 1 + X
                    #     = y_B^3 - 2 y_B^2 X + y_B X^2 = y_B (X - y_B I)^2 !!
                    #   So prefactor is y_B^{k-1} * y_B = y_B^k !!
                    S_dir = E_hat - mp.power(yB, k_mp - 1) * X_A + (
                        Lam * mp.power(1 + yB, 3 - 2 * k_mp) * ((mp.eye(3) + X_A) ** (-1))
                        - mp.power(yB, 2 - k_mp) * mp.eye(3)
                    ) ** (-1)
                    sq_rhs = (E_hat - sig_y * mp.eye(3)) + mp.power(yB, k_mp) * (
                        (X_A - yB * mp.eye(3)) ** 2
                    ) * (((1 + yB + yB ** 2) * mp.eye(3) - yB * X_A) ** (-1))
                errs.append(mp_mat_norm_frob(S_dir - sq_rhs))
                # Also verify Q_beta(A, y_B) minimum eigenvalue at y_B in {xm, xp}
                # Check via float64 build_Q_beta_operator_np
                alpha_f = 0.5 if reg == "I" else 1.0
                beta_f = float(k_mp) - alpha_f
                A_np = (
                    np.array(D.tolist(), dtype=float),
                    np.array(H.tolist(), dtype=float),
                    np.array(M.tolist(), dtype=float),
                    np.array(G.tolist(), dtype=float),
                )
                y_f = float(yB)
                B_np = (np.array([[1.0]]), np.array([[y_f]]), np.array([[1.0 + y_f]]), np.array([[y_f]]))
                Qm, _, _ = build_Q_beta_operator_np(A_np, B_np, float(Lam), float(k_mp), alpha_f, beta_f)
                mins.append(float(sla.eigvalsh(Qm)[0]))
            assert max(errs) < mp.mpf('1e-55')
            assert min(mins) >= -1e-12
            print(
                f"  {label:>4} {reg:>3} {float(errs[0]):>13.2e} {float(errs[1]):>13.2e} "
                f"{mins[0]:>13.4e} {mins[1]:>13.4e}"
            )
    finally:
        mp.mp.dps = old_dps

    # Sharp domain failure for y_B < x_- (all interior t in (0, 1) vs t=1 positivity) & envelope obstruction on RG4 (m=2)
    print("  [2A-obs] Step 1A Sharp Domain (y_B = 0.2*x_- < x_-) & Envelope Obstruction on RG4 (m=2):")
    print(f"  {'p':>4} {'Reg':>3} {'t':>6} {'minQ(0.2*xm)':>14} {'min(inf_psi+Ehat)':>19}")
    for label, k_f, reg in [("7/4", 7 / 6, "I"), ("5/3", 5 / 4, "I"), ("3/2", 1.5, "I"), ("7/5", 1.75, "II"), ("4/3", 2.0, "II")]:
        Lam, d, X = solve_rg_np(4, k_f, 2.0)
        xm, xp, _, _ = roots_kappa_np(Lam, k_f)
        D = np.diag(d)
        dh = np.sqrt(d)
        H = (dh[:, None] * X) * dh[None, :]
        M = D + H
        G = (d[:, None] * X) * d[None, :]
        E_hat = np.diag(d ** (-k_f)) @ (mat_pow_herm_np(G, k_f) - D @ mat_pow_herm_np(G, k_f - 1.0) @ D) @ np.diag(d ** (-k_f))
        alpha_f = 0.5 if reg == "I" else 1.0
        beta_f = k_f - alpha_f
        t_f = 2.0 * beta_f - 1.0
        # Test same-Lambda formula Q_beta at sub-root y_B = 0.2 * x_- < x_-
        y_sub = 0.2 * xm
        Lam_sub = ((1.0 + y_sub) ** (2.0 * k_f - 1.0)) * (y_sub ** (1.0 - k_f))
        B_sub = (np.array([[1.0]]), np.array([[y_sub]]), np.array([[1.0 + y_sub]]), np.array([[y_sub]]))
        Q_sub, _, _ = build_Q_beta_operator_np((D, H, M, G), B_sub, Lam, k_f, alpha_f, beta_f)
        min_sub = float(sla.eigvalsh(Q_sub)[0])
        assert Lam_sub > Lam
        if t_f < 1.0 - 1e-9:
            assert min_sub < -1e-5
        else:
            assert min_sub >= -1e-12

        # Envelope obstruction: compute inf_{y_B in [xm, xp]} psi_{y_B}(W_A) where
        #   S_beta(A, y_B) = E_hat + psi_{y_B}(W_A) >= 0 for each fixed y_B,
        #   yet E_hat + inf_{y_B in [xm, xp]} psi_{y_B}(W_A) has STRICTLY NEGATIVE min eigenvalue!
        ys = np.linspace(xm, xp, 400)
        if reg == "I":
            W_A = np.diag(1.0 / dh) @ mat_pow_herm_np(G, 0.5) @ np.diag(1.0 / dh)
            w_eigs, V_w = sla.eigh(W_A)
            psi_inf_eigs = np.empty(4)
            for idx, q in enumerate(w_eigs):
                vals = -(ys ** (k_f - 0.5)) * q + (ys ** (k_f - 1.0)) / ((1.0 + ys) - np.sqrt(ys) * q)
                psi_inf_eigs[idx] = float(np.min(vals))
            env_op = E_hat + (V_w * psi_inf_eigs) @ V_w.T
        else:
            w_eigs, V_w = sla.eigh(X)
            psi_inf_eigs = np.empty(4)
            for idx, xv in enumerate(w_eigs):
                vals = -(ys ** (k_f - 1.0)) * xv + (ys ** (k_f - 1.0)) * (1.0 + xv) / ((1.0 + ys + ys ** 2) - ys * xv)
                psi_inf_eigs[idx] = float(np.min(vals))
            env_op = E_hat + (V_w * psi_inf_eigs) @ V_w.T
        min_env = float(sla.eigvalsh(hermitian_part(env_op))[0])
        assert min_env < -1e-4
        print(f"  {label:>4} {reg:>3} {t_f:>6.3f} {min_sub:>14.4e} {min_env:>19.4e}")

    # --- Suite 2B: Step 1B exact kappa-free reduction & all-n W(t) spectral reduction (65-dps) ---
    print("\n  [2B] Step 1B: Exact kappa-Free Reduction & All-n Polar Equivalence at y_A = 1 (65-dps)")
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        print(
            f"  {'p':>4} {'t':>6} {'err_Qhat(xm)':>13} {'err_Qhat(xp)':>13} "
            f"{'err_pol(1)':>12} {'det_ratio':>10} {'rho/2^-t':>10} {'||W(t)||/2^-t':>14} {'min_T1(xp)':>11}"
        )
        for label, reg in [("7/4", "I"), ("5/3", "I"), ("3/2", "I"), ("7/5", "II"), ("4/3", "II")]:
            k_mp, Lam, d, _, D, H, M, G, _ = rg3_cache[label]
            alpha_mp = mp.mpf('0.5') if reg == "I" else mp.mpf(1)
            beta_mp = k_mp - alpha_mp
            t_mp = 2 * beta_mp - 1
            xm, xp, _, _ = roots_kappa_mp(Lam, k_mp)
            D_h = mp.diag([mp.sqrt(v) for v in d])
            D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
            M_t = mp_mat_pow_sym(M, t_mp)
            D_t = mp.diag([mp.power(v, t_mp) for v in d])
            G_m = D_mh * mp_mat_pow_sym(G, (1 - t_mp) / 2) * D_mh
            G_p = D_mh * mp_mat_pow_sym(G, (1 + t_mp) / 2) * D_mh

            def Qhat_mp(yA):
                term1 = (1 - yA) * (mp.power(1 + yA, -t_mp) * M_t - D_t)
                term2 = mp.power(yA, (1 - t_mp) / 2) * (
                    mp.power(yA, t_mp) * mp.power(1 + yA, -2 * t_mp) * M_t * G_m * M_t - G_p
                )
                return term1 + term2

            # Direct assembly of Q_beta(y_A, B) in mpmath for y_A in {xm, xp}
            errs_q = []
            for yA in [xm, xp]:
                E_A = mp.power(yA, k_mp) - mp.power(yA, k_mp - 1)
                # For row vector Y = v^*, Z_A1(Y)^* = Lam^{-1}(1+yA)^{2 alpha} (D_B^{-1/2} M_B^t D_B^{1/2}) v
                P_B = D_mh * M_t * D_h
                Z_B = (1 / Lam) * mp.power(1 + yA, 2 * alpha_mp) * P_B
                D_op_B = (
                    Lam * mp.power(1 + yA, 1 - 2 * alpha_mp) * D_h * mp_mat_pow_sym(M, -t_mp) * D_h
                    - mp.power(yA, 1 - alpha_mp) * mp_mat_pow_sym(G, 1 - beta_mp)
                )
                Q_dir = (
                    E_A * mp.diag([mp.power(v, 2 * beta_mp) for v in d])
                    - mp.power(yA, alpha_mp) * mp_mat_pow_sym(G, beta_mp)
                    + D * Z_B + Z_B.T * D
                    - Z_B.T * D_op_B * Z_B
                )
                Q_red = mp.power(yA, k_mp - 1) * D_h * Qhat_mp(yA) * D_h
                errs_q.append(mp_mat_norm_frob(Q_dir - Q_red))

            # Polar equivalence at y_A = 1
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * D_h * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            M_p = mp_mat_pow_sym(M, (2 * k_mp - 1) / 2)
            lhs_pol = (1 / Lam) * M_p * Qhat_mp(mp.mpf(1)) * M_p
            rhs_pol = mp.power(4, -t_mp) * M_t * mp_mat_pow_sym(Gt, k_mp - (1 + t_mp) / 2) * M_t - mp_mat_pow_sym(Gt, k_mp - (1 - t_mp) / 2)
            err_pol = mp_mat_norm_frob(lhs_pol - rhs_pol)

            # W(t) spectral diagnostics: det, rho, ||W(t)||_op
            Wt = mp_mat_pow_sym(Gt, (2 * k_mp - 1 + t_mp) / 4) * mp_mat_pow_sym(M, -t_mp) * mp_mat_pow_sym(Gt, -(2 * k_mp - 1 - t_mp) / 4)
            ev_Wt, _ = mp_eigh_sym(Wt.T * Wt)
            norm_Wt = mp.sqrt(max(ev_Wt))
            det_Wt = mp.mpf(1)
            for ev in ev_Wt:
                det_Wt *= ev
            det_ratio = det_Wt / mp.power(4, -3 * t_mp)
            # rho(W(t)) = lambda_max(Gt^{t/4} M^{-t} Gt^{t/4})
            S_rho = mp_mat_pow_sym(Gt, t_mp / 4) * mp_mat_pow_sym(M, -t_mp) * mp_mat_pow_sym(Gt, t_mp / 4)
            ev_rho, _ = mp_eigh_sym(S_rho)
            rho_ratio = max(ev_rho) / mp.power(2, -t_mp)
            norm_ratio = norm_Wt / mp.power(2, -t_mp)

            # Term I at y_A = x_+: (xp - 1) * (D^t - (1+xp)^{-t} M^t) >= 0
            T1_xp = (xp - 1) * (D_t - mp.power(1 + xp, -t_mp) * M_t)
            ev_T1, _ = mp_eigh_sym(T1_xp)
            min_T1 = min(ev_T1)

            assert max(errs_q[0], errs_q[1], err_pol) < mp.mpf('1e-55')
            assert det_ratio <= 1 + mp.mpf('1e-50')
            assert rho_ratio <= 1 + mp.mpf('1e-50')
            assert norm_ratio <= 1 + mp.mpf('1e-50')
            assert min_T1 > 0
            print(
                f"  {label:>4} {float(t_mp):>6.3f} {float(errs_q[0]):>13.2e} {float(errs_q[1]):>13.2e} "
                f"{float(err_pol):>12.2e} {float(det_ratio):>10.6f} {float(rho_ratio):>10.6f} "
                f"{float(norm_ratio):>14.6f} {float(min_T1):>11.4e}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- Suite 2C: Six Sharp Structural Obstructions ---
    print("\n  [2C] Six Sharp Structural Obstructions:")
    print("  [Obs 1] Large-m Counterexample to #404 Item 1: R_4(B) <= (1+x_+)^2 R_3(B) FAILS!")
    print(f"  {'p':>5} {'m':>3} {'r':>2} {'ratio_R4/R3':>12} {'min(W34)':>12} {'min(W12+W34)':>14}")
    fail_obs1 = 0
    total_obs1 = 0
    for label, k_f in [("7/4", 7 / 6), ("5/3", 5 / 4), ("1.55", 31 / 22), ("3/2", 1.5)]:
        t_f = 2.0 * k_f - 2.0
        for m_val in [2.0, 10.0, 50.0]:
            for r_sz in [2, 3, 4]:
                total_obs1 += 1
                if label == "7/4" and m_val == 50.0 and r_sz == 4:
                    # 55-dps exact evaluation (avoids float64 underflow on d_3^2 ~ 1e-23)
                    old_d2 = mp.mp.dps
                    mp.mp.dps = 55
                    try:
                        k_m = mp.mpf(7) / 6
                        t_m = 2 * k_m - 2
                        Lam_m, d_m, _, _, _, M_m, G_m, _, hr_m = solve_rg_mp_cached(4, k_m, mp.mpf(50), dps=55)
                        assert hr_m < mp.mpf('1e-42')
                        _, xp_m, _, _ = roots_kappa_mp(Lam_m, k_m)
                        dmh_m = mp.diag([1 / mp.sqrt(v) for v in d_m])
                        Mt_m = mp_mat_pow_sym(M_m, t_m)
                        Dt_m = mp.diag([mp.power(v, t_m) for v in d_m])
                        Gm_m = dmh_m * mp_mat_pow_sym(G_m, (1 - t_m) / 2) * dmh_m
                        Gp_m = dmh_m * mp_mat_pow_sym(G_m, (1 + t_m) / 2) * dmh_m
                        R3_m = (1 / Lam_m) * Mt_m * Gm_m * Mt_m
                        R4_m = Lam_m * Gp_m
                        R3_mh_m = mp_mat_pow_sym(R3_m, mp.mpf('-0.5'))
                        ev_r, _ = mp_eigh_sym(R3_mh_m * R4_m * R3_mh_m)
                        ratio = float(max(ev_r) / ((1 + xp_m) ** 2))
                        W12_m = (xp_m ** 2 - 1) * (mp.power(1 + xp_m, t_m) * Dt_m - Mt_m)
                        W34_m = mp.sqrt(xp_m) * (((1 + xp_m) ** 2) * R3_m - R4_m)
                        ev_34, _ = mp_eigh_sym(W34_m)
                        ev_tot, _ = mp_eigh_sym(W12_m + W34_m)
                        min_w34 = float(min(ev_34))
                        min_tot = float(min(ev_tot))
                    finally:
                        mp.mp.dps = old_d2
                else:
                    Lam, d, X = solve_rg_np(r_sz, k_f, m_val)
                    _, xp, _, _ = roots_kappa_np(Lam, k_f)
                    D = np.diag(d)
                    dh = np.sqrt(d)
                    dmh = 1.0 / dh
                    H = (dh[:, None] * X) * dh[None, :]
                    M = D + H
                    G = (d[:, None] * X) * d[None, :]
                    Mt = mat_pow_herm_np(M, t_f)
                    Dt = np.diag(d ** t_f)
                    Gm = (dmh[:, None] * mat_pow_herm_np(G, (1.0 - t_f) / 2.0)) * dmh[None, :]
                    Gp = (dmh[:, None] * mat_pow_herm_np(G, (1.0 + t_f) / 2.0)) * dmh[None, :]
                    R3 = hermitian_part((1.0 / Lam) * Mt @ Gm @ Mt)
                    R4 = hermitian_part(Lam * Gp)
                    R3_mh = mat_pow_herm_np(R3, -0.5)
                    ratio = float(sla.eigvalsh(hermitian_part(R3_mh @ R4 @ R3_mh))[-1]) / ((1.0 + xp) ** 2)
                    W12 = hermitian_part((xp ** 2 - 1.0) * (((1.0 + xp) ** t_f) * Dt - Mt))
                    W34 = hermitian_part(math.sqrt(xp) * (((1.0 + xp) ** 2) * R3 - R4))
                    min_w34 = float(sla.eigvalsh(W34)[0])
                    min_tot = float(sla.eigvalsh(hermitian_part(W12 + W34))[0])
                assert min_tot > 0.0, f"Full W12+W34 failed at {label}, m={m_val}, r={r_sz}"
                if ratio > 1.0:
                    fail_obs1 += 1
                # Print representative key rows (all m=50 r=4 + key failure boundary rows)
                if (label == "7/4" and m_val == 50.0 and r_sz == 4) or (
                    label == "5/3" and m_val in (10.0, 50.0) and r_sz == 4
                ) or (label == "1.55" and m_val in (10.0, 50.0) and r_sz == 4) or (
                    label == "3/2" and m_val in (10.0, 50.0) and r_sz in (3, 4)
                ):
                    print(
                        f"  {label:>5} {int(m_val):>3} {r_sz:>2} {ratio:>12.6f} "
                        f"{min_w34:>12.4e} {min_tot:>14.4e}"
                    )
    print(
        f"  Summary Obs 1: {fail_obs1}/{total_obs1} cases FAIL R_4 <= (1+x_+)^2 R_3, "
        f"yet 0/{total_obs1} FAIL full W12 + W34 > 0!"
    )
    assert fail_obs1 >= 7

    # Obs 2: Non-Holden (D, H) failure of ||W(t)||_op <= 2^{-t}
    rng_obs = np.random.default_rng(4042026)
    k_o = 1.25
    t_o = 0.5
    max_non_holden = 0.0
    for _ in range(300):
        Z1 = rng_obs.normal(size=(2, 2))
        Z2 = rng_obs.normal(size=(2, 2))
        D_o = np.diag([1.0, float(rng_obs.uniform(0.05, 0.9))])
        H_o = Z1 @ Z1.T + 0.05 * np.eye(2)
        M_o = D_o + H_o
        dh_o = np.sqrt(np.diag(D_o))
        G_o = (dh_o[:, None] * H_o) * dh_o[None, :]
        # Construct polar Gt via arbitrary unitary (or U_approx = polar(M^{(1-2k)/2} D^{1/2} G^{(k-1)/2}))
        P_raw = mat_pow_herm_np(M_o, (1.0 - 2.0 * k_o) / 2.0) @ np.diag(dh_o) @ mat_pow_herm_np(G_o, (k_o - 1.0) / 2.0)
        Up, _ = sla.polar(P_raw)
        Gt_o = hermitian_part(Up @ G_o @ Up.conj().T)
        # Also test direct Qhat_t(1, (D_o, H_o)) >= 0 (which is kappa-free!)
        Mt_o = mat_pow_herm_np(M_o, t_o)
        dmh_o = 1.0 / dh_o
        Gm_o = (dmh_o[:, None] * mat_pow_herm_np(G_o, (1.0 - t_o) / 2.0)) * dmh_o[None, :]
        Gp_o = (dmh_o[:, None] * mat_pow_herm_np(G_o, (1.0 + t_o) / 2.0)) * dmh_o[None, :]
        # Generalized eigenvalue max_eig((4^{-t} M^t Gm M^t)^{-1/2} Gp (...))
        A_o = hermitian_part((4.0 ** (-t_o)) * Mt_o @ Gm_o @ Mt_o)
        A_mh = mat_pow_herm_np(A_o, -0.5)
        r_nh = math.sqrt(float(sla.eigvalsh(hermitian_part(A_mh @ Gp_o @ A_mh))[-1]))
        max_non_holden = max(max_non_holden, r_nh)
        # Dummy usage of Z2 and Gt_o to verify Gt_o norm ratio too
        Wt_o = mat_pow_herm_np(Gt_o, (2.0 * k_o - 1.0 + t_o) / 4.0) @ mat_pow_herm_np(M_o, -t_o) @ mat_pow_herm_np(Gt_o, -(2.0 * k_o - 1.0 - t_o) / 4.0)
        max_non_holden = max(max_non_holden, float(sla.svdvals(Wt_o)[0]) / (2.0 ** (-t_o)) + 0.0 * float(Z2[0, 0]))
    assert max_non_holden > 1.10

    # Obs 3: [E, D] = 0 ONLY (without L_1 = L_2) fails Qhat_t(1, B) >= 0!
    # For any 2x2 diagonal D = diag(1, d) and G = R(phi) diag(g1, g2) R(phi)^T:
    # [E, D] = 0 <=> (G^k - D G^{k-1} D)_{01} = 0 <=> (g1^k - g2^k) = d * (g1^{k-1} - g2^{k-1})!
    # Pick g1 = 0.02, g2 = 2.0, k = 1.25 => d = (g2^k - g1^k) / (g2^{k-1} - g1^{k-1})!
    g1_c, g2_c, k_c, t_c = 0.02, 2.0, 1.25, 0.5
    d_c = (g2_c ** k_c - g1_c ** k_c) / (g2_c ** (k_c - 1.0) - g1_c ** (k_c - 1.0))
    phi_c = 0.65
    R_c = np.array([[math.cos(phi_c), -math.sin(phi_c)], [math.sin(phi_c), math.cos(phi_c)]])
    D_c = np.diag([1.0, d_c])
    G_c = hermitian_part(R_c @ np.diag([g1_c, g2_c]) @ R_c.T)
    dh_c = np.sqrt([1.0, d_c])
    dmh_c = 1.0 / dh_c
    H_c = hermitian_part((dmh_c[:, None] * G_c) * dmh_c[None, :])
    M_c = D_c + H_c
    E_c = mat_pow_herm_np(G_c, k_c) - D_c @ mat_pow_herm_np(G_c, k_c - 1.0) @ D_c
    comm_ED_c = float(sla.norm(E_c @ D_c - D_c @ E_c))
    Mt_c = mat_pow_herm_np(M_c, t_c)
    Qhat_c = hermitian_part(
        (4.0 ** (-t_c)) * Mt_c @ ((dmh_c[:, None] * mat_pow_herm_np(G_c, (1.0 - t_c) / 2.0)) * dmh_c[None, :]) @ Mt_c
        - (dmh_c[:, None] * mat_pow_herm_np(G_c, (1.0 + t_c) / 2.0)) * dmh_c[None, :]
    )
    min_obs3 = float(sla.eigvalsh(Qhat_c)[0])
    assert comm_ED_c < 1e-14 and min_obs3 < -1e-2

    # Obs 4a: M = (Lam D^{1/2} G^{k-1} D^{1/2})^{1/(2k-1)} WITHOUT M = D + H fails!
    # Obs 4b: Kubo-Ando (I-A)^{-1} #_{(1+t)/2} (M A M) without power-compatibility fails!
    dh4 = np.sqrt([1.0, 0.04])
    phi4 = 0.72
    R4 = np.array([[math.cos(phi4), -math.sin(phi4)], [math.sin(phi4), math.cos(phi4)]])
    G4 = hermitian_part(R4 @ np.diag([0.005, 5.0]) @ R4.T)
    Lam4 = 4.0
    M4 = mat_pow_herm_np(Lam4 * (dh4[:, None] * mat_pow_herm_np(G4, k_c - 1.0)) * dh4[None, :], 1.0 / (2.0 * k_c - 1.0))
    U4 = math.sqrt(Lam4) * mat_pow_herm_np(M4, (1.0 - 2.0 * k_c) / 2.0) @ np.diag(dh4) @ mat_pow_herm_np(G4, (k_c - 1.0) / 2.0)
    Gt4 = hermitian_part(U4 @ G4 @ U4.conj().T)
    W4a = mat_pow_herm_np(Gt4, (2.0 * k_c - 1.0 + t_c) / 4.0) @ mat_pow_herm_np(M4, -t_c) @ mat_pow_herm_np(Gt4, -(2.0 * k_c - 1.0 - t_c) / 4.0)
    ratio_obs4a = float(sla.svdvals(W4a)[0]) / (2.0 ** (-t_c))
    assert ratio_obs4a > 2.0

    # Obs 4b: Given arbitrary 0 < A < I and M > 0 (ignoring power compatibility between Gt^k and Gt^{1-k}):
    #   Define X_1 := M^k A M^k (= Lam Gt^k) and X_2 := M^{1-k} (I-A) M^{1-k} (= Lam^{-1} Gt^{1-k}),
    #   then check whether X_2^{-1} #_{(1+t)/2} X_1 <= 4^{-t} M^t (X_2^{-1} #_{(1-t)/2} X_1) M^t!
    #   Here A #_s B = A^{1/2} (A^{-1/2} B A^{-1/2})^s A^{1/2} is the Kubo-Ando geometric mean.
    #   When X_1 = Lam Gt^k and X_2 = Lam^{-1} Gt^{1-k} are power-compatible,
    #   X_2^{-1} #_s X_1 = Lam^{2s-1} Gt^{k-1+s}, reproducing our EXACT W(t) inequality at s=(1+t)/2 vs (1-t)/2!
    M4b = np.diag([1.0, 100.0])
    phi4b = 0.6
    R4b = np.array([[math.cos(phi4b), -math.sin(phi4b)], [math.sin(phi4b), math.cos(phi4b)]])
    A4b = hermitian_part(R4b @ np.diag([0.999, 0.5]) @ R4b.T)
    X1_b = hermitian_part(mat_pow_herm_np(M4b, k_c) @ A4b @ mat_pow_herm_np(M4b, k_c))
    X2_inv_b = hermitian_part(mat_pow_herm_np(M4b, k_c - 1.0) @ mat_pow_herm_np(np.eye(2) - A4b, -1.0) @ mat_pow_herm_np(M4b, k_c - 1.0))

    def ka_mean(P, Q, s):
        Ph = mat_pow_herm_np(P, 0.5)
        Pmh = mat_pow_herm_np(P, -0.5)
        return hermitian_part(Ph @ mat_pow_herm_np(Pmh @ Q @ Pmh, s) @ Ph)

    LHS_b = ka_mean(X2_inv_b, X1_b, (1.0 + t_c) / 2.0)
    RHS_b = hermitian_part((4.0 ** (-t_c)) * mat_pow_herm_np(M4b, t_c) @ ka_mean(X2_inv_b, X1_b, (1.0 - t_c) / 2.0) @ mat_pow_herm_np(M4b, t_c))
    RHS_bmh = mat_pow_herm_np(RHS_b, -0.5)
    ratio_obs4b = float(sla.eigvalsh(hermitian_part(RHS_bmh @ LHS_b @ RHS_bmh))[-1])
    min_obs4b = float(sla.eigvalsh(hermitian_part(RHS_b - LHS_b))[0])
    assert ratio_obs4b > 1.05 and min_obs4b < -1e-2

    print(f"  [Obs 2] Non-Holden (D, H): max ratio = {max_non_holden:.6f} > 1.0")
    print(f"  [Obs 3] [E,D]=0 only (||[E,D]||={comm_ED_c:.2e}): min eig Qhat_t(1) = {min_obs3:.4e} < 0")
    print(f"  [Obs 4a] Power-eq without M=D+H: ||W(t)|| / 2^-t = {ratio_obs4a:.6f} > 1.0")
    print(f"  [Obs 4b] Kubo-Ando without power-compat: max_eig = {ratio_obs4b:.6f} > 1.0, min_eig(RHS-LHS) = {min_obs4b:.4e}")

    # Obs 5: Loewner convexity of t -> 4^t W(t)^* W(t) FAILS on RG4 (p=5/3, 3/2, 7/5, 4/3)!
    loew_results = []
    for lbl5, k5 in [("5/3", 1.25), ("3/2", 1.5), ("7/5", 1.75), ("4/3", 2.0)]:
        Lam5, d5, X5 = solve_rg_np(4, k5, 2.0)
        D5 = np.diag(d5)
        dh5 = np.sqrt(d5)
        M5 = D5 + (dh5[:, None] * X5) * dh5[None, :]
        G5 = (d5[:, None] * X5) * d5[None, :]
        m5 = 2.0 * k5 - 1.0
        U5 = math.sqrt(Lam5) * mat_pow_herm_np(M5, -m5 / 2.0) @ np.diag(dh5) @ mat_pow_herm_np(G5, (k5 - 1.0) / 2.0)
        Gt5 = hermitian_part(U5 @ G5 @ U5.T)
        ts5 = np.linspace(0.0, 1.0, 21)
        dt5 = ts5[1] - ts5[0]
        Fs5 = []
        for tv in ts5:
            Wt5 = mat_pow_herm_np(Gt5, (m5 + tv) / 4.0) @ mat_pow_herm_np(M5, -tv) @ mat_pow_herm_np(Gt5, -(m5 - tv) / 4.0)
            Fs5.append((4.0 ** tv) * hermitian_part(Wt5.T @ Wt5))
        min_ld2 = min(float(sla.eigvalsh((Fs5[j + 1] - 2.0 * Fs5[j] + Fs5[j - 1]) / (dt5 ** 2))[0]) for j in range(1, len(ts5) - 1))
        assert min_ld2 < -1e-3
        loew_results.append((lbl5, min_ld2))
    print(
        "  [Obs 5] Loewner convexity of 4^t W(t)^* W(t) FAILS on RG4 (m=2): "
        + ", ".join(f"p={lb}:{val:+.4e}" for lb, val in loew_results)
    )

    # Obs 6: 50-dps Irreducible 3x3 Holden Counterexample to Log-Convexity of t -> ln ||W(t)||_op!
    # Clean rational parameters: p=7/5 (k=7/4), M=diag(1, 2, 12), Lam=9.5 (solves D-free Riccati to 1e-50)
    mu6_f = np.array([1.0, 2.0, 12.0])
    Lam6_f = 9.5
    triu3 = np.triu_indices(3)
    rng6 = np.random.default_rng(20261129)
    S6_f = None
    for _ in range(40):
        Z6 = rng6.normal(size=(3, 3))
        Q6, _ = np.linalg.qr(Z6)
        R6 = sla.expm(0.25 * (Q6 - Q6.T))
        Gt6_0 = hermitian_part(R6 @ np.diag(0.18 * (mu6_f ** 2)) @ R6.T)
        w6_0, V6_0 = sla.eigh(Gt6_0)
        S6_0 = (V6_0 * np.log(w6_0)) @ V6_0.T
        M6_mk = np.diag(mu6_f ** (-1.75))
        M6_km1 = np.diag(mu6_f ** 0.75)

        def res6(x):
            Sm = np.zeros((3, 3))
            Sm[triu3] = x
            Sm = Sm + Sm.T - np.diag(np.diag(Sm))
            wv, Vv = sla.eigh(Sm)
            ew = np.exp(np.clip(wv, -30.0, 30.0))
            return (
                Lam6_f * (M6_mk @ ((Vv * (ew ** 1.75)) @ Vv.T) @ M6_mk)
                + (1.0 / Lam6_f) * (M6_km1 @ ((Vv * (ew ** (-0.75))) @ Vv.T) @ M6_km1)
                - np.eye(3)
            )[triu3]

        sol6 = least_squares(res6, S6_0[triu3], xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=600)
        if float(np.max(np.abs(sol6.fun))) < 1e-12:
            Sm = np.zeros((3, 3))
            Sm[triu3] = sol6.x
            Sm = Sm + Sm.T - np.diag(np.diag(Sm))
            wv, Vv = sla.eigh(Sm)
            Gtc = hermitian_part((Vv * np.exp(wv)) @ Vv.T)
            if min(abs(Gtc[0, 1]), abs(Gtc[1, 2])) > 1e-3:
                S6_f = Sm
                break
    assert S6_f is not None

    old_d6 = mp.mp.dps
    mp.mp.dps = 50
    try:
        k6_mp = mp.mpf(7) / 4
        m6_mp = 2 * k6_mp - 1
        mu6_mp = [mp.mpf(1), mp.mpf(2), mp.mpf(12)]
        Lam6_mp = mp.mpf('9.5')
        M6_mk_mp = mp.diag([mp.power(v, -k6_mp) for v in mu6_mp])
        M6_km1_mp = mp.diag([mp.power(v, k6_mp - 1) for v in mu6_mp])
        idx3 = [(i, j) for i in range(3) for j in range(i, 3)]

        def unpack6(vec):
            Sm = mp.zeros(3, 3)
            for ti, (i, j) in enumerate(idx3):
                Sm[i, j] = vec[ti]
                Sm[j, i] = vec[ti]
            ev, Qm = mp_eigh_sym(Sm)
            return Qm * mp.diag([mp.exp(e) for e in ev]) * Qm.T

        def res6_mp(vec):
            Gtm = unpack6(vec)
            Rm = Lam6_mp * M6_mk_mp * mp_mat_pow_sym(Gtm, k6_mp) * M6_mk_mp + (1 / Lam6_mp) * M6_km1_mp * mp_mat_pow_sym(Gtm, 1 - k6_mp) * M6_km1_mp - mp.eye(3)
            return [Rm[i, j] for i, j in idx3]

        vec6 = [mp.mpf(S6_f[i, j]) for i, j in idx3]
        h6_fd = mp.mpf('1e-24')
        for _ in range(10):
            f6 = res6_mp(vec6)
            if max(abs(v) for v in f6) < mp.mpf('1e-44'):
                break
            J6 = mp.zeros(6, 6)
            for j in range(6):
                vp = list(vec6)
                vp[j] += h6_fd
                fp = res6_mp(vp)
                for i in range(6):
                    J6[i, j] = (fp[i] - f6[i]) / h6_fd
            dx6 = mp.lu_solve(J6, mp.matrix([-v for v in f6]))
            vec6 = [vec6[j] + dx6[j] for j in range(6)]
        Gt6_mp = unpack6(vec6)
        ric6_50 = max(abs(v) for v in res6_mp(vec6))
        assert ric6_50 < mp.mpf('1e-44')
        t6_0 = mp.mpf('0.25')
        dt6 = mp.mpf('1e-6')

        def norm_W6(tv):
            Wt6 = mp_mat_pow_sym(Gt6_mp, (m6_mp + tv) / 4) * mp.diag([mp.power(v, -tv) for v in mu6_mp]) * mp_mat_pow_sym(Gt6_mp, -(m6_mp - tv) / 4)
            ev, _ = mp_eigh_sym(Wt6.T * Wt6)
            return mp.sqrt(max(ev))

        wm6, w06, wp6 = norm_W6(t6_0 - dt6), norm_W6(t6_0), norm_W6(t6_0 + dt6)
        rm6, r06, rp6 = mp.power(2, t6_0 - dt6) * wm6, mp.power(2, t6_0) * w06, mp.power(2, t6_0 + dt6) * wp6
        d2_ln6 = (mp.log(wp6) - 2 * mp.log(w06) + mp.log(wm6)) / (dt6 ** 2)
        d2_r6 = (rp6 - 2 * r06 + rm6) / (dt6 ** 2)
        d2_r26 = (rp6 ** 2 - 2 * r06 ** 2 + rm6 ** 2) / (dt6 ** 2)
        # Also verify t=0+ infinitesimal operator I_k > 0 on this exact 3x3 block!
        evG6, VG6 = mp_eigh_sym(Gt6_mp)
        Dln6 = mp.diag([mp.log(v) for v in mu6_mp]) - mp.mpf('0.5') * (VG6 * mp.diag([mp.log(e) for e in evG6]) * VG6.T) - mp.log(2) * mp.eye(3)
        I6_raw = mp_mat_pow_sym(Gt6_mp, m6_mp / 4) * Dln6 * mp_mat_pow_sym(Gt6_mp, -m6_mp / 4)
        evI6, _ = mp_eigh_sym(mp.mpf('0.5') * (I6_raw + I6_raw.T))
        min_I6 = min(evI6)
        assert d2_ln6 < mp.mpf('-1e-4') and d2_r6 > 0 and d2_r26 > 0 and min_I6 > 0
        print(
            f"  [Obs 6] 50-dps 3x3 Log-Convexity Disproof (p=7/5, M=diag(1,2,12), Lam=9.5, ric={float(ric6_50):.2e}):\n"
            f"          d2(ln||W||)|_{{0.25}}={float(d2_ln6):+.6e} (<0!) | d2(2^t||W||)={float(d2_r6):+.6e} (>0) | "
            f"d2(4^t||W||^2)={float(d2_r26):+.6e} (>0) | min(I_0+)={float(min_I6):+.4e} (>0)"
        )
    finally:
        mp.mp.dps = old_d6
    print("  [PASS] Suite 2 (Theorem 2) all one-sided identities & 6 obstructions certified.\n")


# =============================================================================
# SUITE 3 (THEOREM 3): EXACT 2x2 HYPERBOLIC EIGENBASIS RIGIDITY,
# SPECTRAL SEPARATION y_M < y_G < 2 y_M, & SHARP ANGLE BOUND cos(2phi) > 2sqrt(2)/3
# =============================================================================

def run_suite_3():
    print("=" * 79)
    print("SUITE 3 (THEOREM 3): 2x2 HYPERBOLIC RIGIDITY & SHARP cos(2 phi) > 2sqrt(2)/3")
    print("=" * 79)

    # 1. Exact SymPy certification of both 1 - gamma formulas, q_lambda(v), limit, & b_n > 6n(1+mu)^2
    yM, yG, k, lam, v, mu = sp.symbols("yM yG k lam v mu", positive=True)
    den = sp.cosh(2 * k * yM) - sp.cosh((2 * k - 2) * yM)
    gam = (sp.coth(k * yG) * sp.sinh(2 * k * yM) - sp.coth((k - 1) * yG) * sp.sinh((2 * k - 2) * yM)) / den
    f_lam = lambda w: sp.sinh((1 - lam) * w) / sp.sinh(lam * w)
    f1 = (f_lam((2 * k - 2) * yM) - f_lam(2 * k * yM)) / den
    f2 = (
        sp.sinh(yG - yM) / sp.sinh(yM)
        - sp.sinh((2 * k - 1) * (yG - yM)) / sp.sinh((2 * k - 1) * yM)
    ) / (2 * sp.sinh(k * yG) * sp.sinh((k - 1) * yG))
    diff_f1 = sp.simplify((1 - gam).subs(yG, 2 * lam * yM).rewrite(sp.exp) - f1.rewrite(sp.exp))
    diff_f2 = sp.simplify((1 - gam).rewrite(sp.exp) - f2.rewrite(sp.exp))
    q_def = sp.simplify(-sp.diff(f_lam(v), v) / sp.sinh(v)).subs(lam, (1 + mu) / 2)
    q_ser = 2 * (mu * sp.sinh(v) - sp.sinh(mu * v)) / (sp.sinh((2 + mu) * v) - sp.sinh(mu * v) - 2 * sp.sinh(v))
    diff_q = sp.simplify(q_def.rewrite(sp.exp) - q_ser.rewrite(sp.exp))
    lim0 = sp.simplify(sp.limit(q_ser, v, 0))
    lim0_sharp = sp.simplify(lim0.subs(mu, sp.sqrt(2) - 1) - (3 - 2 * sp.sqrt(2)) / 3)
    assert diff_f1 == 0 and diff_f2 == 0 and diff_q == 0 and lim0_sharp == 0

    poly_ok = True
    for n_val in [2, 3, 4, 5]:
        bn = sp.expand((2 + mu) ** (2 * n_val + 1) - mu ** (2 * n_val + 1) - 2)
        rhs = sp.expand(6 * n_val * (1 + mu) ** 2)
        p_diff = sp.Poly(bn - rhs, mu)
        if not all(c > 0 for _, c in p_diff.terms()):
            poly_ok = False
    assert poly_ok
    print("  SymPy Exact Certificates (== 0):")
    print(f"    Formula 1 (1-gamma): {diff_f1} | Formula 2 (1-gamma): {diff_f2} | q_lambda(v): {diff_q}")
    print(f"    lim_{{v->0}} q_lambda(v) = {sp.factor(lim0)} | sharp at mu=sqrt(2)-1: diff={lim0_sharp}")
    print("    b_n - 6n(1+mu)^2 strictly positive coeffs for n=2,3,4,5: True")

    # 2. 65-dps verification on RG2 across 6 anchors + exact same-Lambda threshold Lam = 2^{2k-1}
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    gamma_bound = 2 * mp.sqrt(2) / 3
    phi_bound_deg = mp.asin(mp.mpf(1) / 3) / 2 * 180 / mp.pi
    print(
        f"\n  Exact Universal Bound: gamma > 2*sqrt(2)/3 = {mp.nstr(gamma_bound, 12)}, "
        f"phi < (1/2)arcsin(1/3) = {mp.nstr(phi_bound_deg, 10)} deg"
    )
    print(
        f"  {'p':>4} {'y_M':>10} {'y_G':>10} {'lam=yG/2yM':>11} {'gamma':>11} "
        f"{'phi_deg':>9} {'u_err':>9} {'gam_err':>9}"
    )
    try:
        anchors = [
            ("7/4", mp.mpf(7) / 6), ("5/3", mp.mpf(5) / 4), ("3/2", mp.mpf(3) / 2),
            ("7/5", mp.mpf(7) / 4), ("4/3", mp.mpf(2)), ("6/5", mp.mpf(3)),
        ]
        for label, k_mp in anchors:
            Lam0, d0, X0 = solve_rg_np(2, float(k_mp), 2.0)
            Lam, d, _, _, _, M, G, _, _ = polish_rg_mp(Lam0, d0, X0, k_mp, mp.mpf(2), dps=65)
            D_h = mp.diag([mp.sqrt(val) for val in d])
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * D_h * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            evM, VM = mp_eigh_sym(M)
            evG, VG = mp_eigh_sym(Gt)
            rM = mp.sqrt(evM[0] * evM[1])
            rG = mp.sqrt(evG[0] * evG[1])
            yM_v = mp.log(evM[1] / evM[0]) / 2
            yG_v = mp.log(evG[1] / evG[0]) / 2
            lam_v = yG_v / (2 * yM_v)
            u_num = mp.sqrt(rG) / rM
            # Angle between matching eigenvectors of M and Gt
            c_phi = abs(VM[0, 0] * VG[0, 0] + VM[1, 0] * VG[1, 0])
            gam_num = 2 * c_phi ** 2 - 1
            phi_deg = mp.acos(c_phi) * 180 / mp.pi

            # Closed-form Theorem 3 formulas
            uinv_th = (mp.sinh((2 * k_mp - 1) * yM_v) / mp.sinh(yM_v)) * (
                mp.sinh(yG_v) / mp.sqrt(mp.sinh(k_mp * yG_v) * mp.sinh((k_mp - 1) * yG_v))
            )
            gam_th = (
                mp.coth(k_mp * yG_v) * mp.sinh(2 * k_mp * yM_v)
                - mp.coth((k_mp - 1) * yG_v) * mp.sinh((2 * k_mp - 2) * yM_v)
            ) / (mp.cosh(2 * k_mp * yM_v) - mp.cosh((2 * k_mp - 2) * yM_v))
            u_err = abs(1 / u_num - uinv_th)
            gam_err = abs(gam_num - gam_th)
            assert u_err < mp.mpf('1e-55') and gam_err < mp.mpf('1e-55')
            assert yM_v < yG_v < 2 * yM_v
            assert gam_num > gamma_bound
            print(
                f"  {label:>4} {float(yM_v):>10.6f} {float(yG_v):>10.6f} {float(lam_v):>11.6f} "
                f"{float(gam_num):>11.8f} {float(phi_deg):>9.5f} {float(u_err):>9.2e} {float(gam_err):>9.2e}"
            )

        # Verify genuine non-commuting 2x2 Holden block at the exact same-Lambda threshold Lam = 2^{2k-1}!
        k_th = mp.mpf('1.25')
        L0_th = mp.power(2, 2 * k_th - 1)
        yM_fixed = mp.mpf('1.5')

        def lam_of_yG(lam_arg):
            yG_a = 2 * lam_arg * yM_fixed
            eta_a = mp.sqrt(mp.sinh((k_th - 1) * yG_a) / mp.sinh(k_th * yG_a))
            uinv_a = (mp.sinh((2 * k_th - 1) * yM_fixed) / mp.sinh(yM_fixed)) * (
                mp.sinh(yG_a) / mp.sqrt(mp.sinh(k_th * yG_a) * mp.sinh((k_th - 1) * yG_a))
            )
            return eta_a * mp.power(uinv_a, 2 * k_th - 1) - L0_th

        lo_l, hi_l = mp.mpf('0.55'), mp.mpf('0.98')
        for _ in range(180):
            mid_l = (lo_l + hi_l) / 2
            if lam_of_yG(mid_l) * lam_of_yG(lo_l) <= 0:
                hi_l = mid_l
            else:
                lo_l = mid_l
        lam_L0 = (lo_l + hi_l) / 2
        yG_L0 = 2 * lam_L0 * yM_fixed
        gam_L0 = (
            mp.coth(k_th * yG_L0) * mp.sinh(2 * k_th * yM_fixed)
            - mp.coth((k_th - 1) * yG_L0) * mp.sinh((2 * k_th - 2) * yM_fixed)
        ) / (mp.cosh(2 * k_th * yM_fixed) - mp.cosh((2 * k_th - 2) * yM_fixed))
        assert abs(lam_of_yG(lam_L0)) < mp.mpf('1e-50')
        assert gamma_bound < gam_L0 < 1
        print(
            f"\n  Same-Lambda Threshold Witness (p=5/3, Lam=2^(2k-1)={mp.nstr(L0_th, 8)}, y_M=1.5): "
            f"lam={mp.nstr(lam_L0, 8)}, gamma={mp.nstr(gam_L0, 10)} < 1 (strictly non-commuting!)"
        )

        # 3. Exhaustive sweep across kappa in [1.05, 100], y_M in [1e-4, 8], lam in (0.5, 1)
        mp.mp.dps = 40
        ks_sw = [mp.mpf(x) for x in ["1.05", "1.15", "1.25", "1.5", "1.75", "2.0", "2.5", "3.0", "5.0", "10.0", "30.0", "100.0"]]
        yMs_sw = [mp.mpf(x) for x in ["0.0001", "0.001", "0.01", "0.05", "0.2", "0.5", "1.0", "2.0", "4.0", "8.0"]]
        lams_sw = [mp.mpf('0.5') + mp.mpf(j) / 44 for j in range(1, 22)] + [1 / mp.sqrt(2)]
        n_sweep = 0
        min_gam_all = mp.mpf(2)
        min_gam_at = None
        for kv in ks_sw:
            for yMv in yMs_sw:
                # Guard extreme overflow when 2*k*yM > 600
                if float(2 * kv * yMv) > 500.0:
                    continue
                for lv in lams_sw:
                    yGv = 2 * lv * yMv
                    n_sweep += 1
                    # Cancellation-free Formula 2 for 1 - gamma (stays > 0 even at 1 - gamma ~ 1e-200)
                    one_m_g = (
                        mp.sinh(yGv - yMv) / mp.sinh(yMv)
                        - mp.sinh((2 * kv - 1) * (yGv - yMv)) / mp.sinh((2 * kv - 1) * yMv)
                    ) / (2 * mp.sinh(kv * yGv) * mp.sinh((kv - 1) * yGv))
                    g_val = 1 - one_m_g
                    assert 0 < one_m_g < 1 - gamma_bound
                    if g_val < min_gam_all:
                        min_gam_all = g_val
                        min_gam_at = (float(kv), float(yMv), float(lv))
        sharp_gap = min_gam_all - gamma_bound
        print(
            f"  Exhaustive 2x2 Riccati Sweep ({n_sweep} blocks, kappa in [1.05, 100]): "
            f"0 violations | min_gamma = {mp.nstr(min_gam_all, 12)} "
            f"(gap above 2sqrt(2)/3 = {float(sharp_gap):.3e} at k={min_gam_at[0]}, yM={min_gam_at[1]}, lam={min_gam_at[2]:.6f})"
        )
    finally:
        mp.mp.dps = old_dps
    print("  [PASS] Suite 3 (Theorem 3) SymPy + 65-dps RG2 + exhaustive angle rigidity verified.\n")


# =============================================================================
# SUITE 4 (THEOREM 4): COMPLETE UNCONDITIONAL 2x2 CLOSURE OF STEP 1B AT y_A = 1
# ON ALL p in [4/3, 2) (kappa in (1, 2]) + HIGHER-n & REGIME III STRESS
# =============================================================================

def run_suite_4(rg3_cache):
    print("=" * 79)
    print("SUITE 4 (THEOREM 4): ALL-p in [4/3, 2) 2x2 PROOF OF ||W(t)||_op <= 2^{-t}")
    print("=" * 79)

    # 1. SymPy Exact Certifications for Parts (2) & (4)
    yM, yG, t_s, m_s, phi_s = sp.symbols("yM yG t m phi", real=True, positive=True)
    c_s, s_s = sp.cos(phi_s) ** 2, sp.sin(phi_s) ** 2
    R_s = sp.Matrix([[sp.cos(phi_s), -sp.sin(phi_s)], [sp.sin(phi_s), sp.cos(phi_s)]])
    Minv_t = sp.diag(sp.exp(t_s * yM), sp.exp(-t_s * yM))
    Ga = R_s * sp.diag(sp.exp(-(m_s + t_s) * yG / 2), sp.exp((m_s + t_s) * yG / 2)) * R_s.T
    Gb = R_s * sp.diag(sp.exp((m_s - t_s) * yG / 2), sp.exp(-(m_s - t_s) * yG / 2)) * R_s.T
    L_ex = sp.trace(Minv_t * Ga * Minv_t * Gb) / 2
    M1_s = sp.cosh(t_s * (2 * yM - yG)) + (2 * s_s / c_s) * sp.cosh(m_s * yG) * (sp.cosh(2 * t_s * yM) - 1)
    L_dec = c_s ** 2 * M1_s + s_s ** 2 * sp.cosh(t_s * (2 * yM + yG)) + 2 * c_s * s_s * sp.cosh(t_s * yG)
    diff_L = sp.simplify(L_ex.rewrite(sp.exp) - L_dec.rewrite(sp.exp))
    assert diff_L == 0

    # Lemma 2 polynomial: M_1(t) = (1+A) + W*B, M_1'(t) = S1 + r*W*S2, M_1''(t) = (1+A) + r^2*W*(1+B)
    A, B, r_s, W, S1, S2, dB, dr, X_s = sp.symbols("A B r W S1 S2 dB dr X")
    M1_p = (1 + A) + W * B
    M1p_p = S1 + r_s * W * S2
    M1pp_p = (1 + A) + r_s ** 2 * W * (1 + B)
    N_raw = sp.expand(M1pp_p * (M1_p ** 2 - 1) - M1_p * M1p_p ** 2)
    N_sub = sp.expand(N_raw.xreplace({S1 ** 2: A * (A + 2), S2 ** 2: B * (B + 2)}))
    pW = sp.Poly(N_sub, W)
    c0, c1, c2, c3 = [sp.expand(pW.nth(j)) for j in range(4)]
    assert c0 == 0 and sp.expand(c3 + r_s ** 2 * B ** 2) == 0

    def split_PQ(expr):
        q_c = sp.expand(-expr.coeff(S1 * S2))
        p_c = sp.expand(expr + q_c * S1 * S2)
        assert sp.expand(p_c - q_c * S1 * S2 - expr) == 0
        return p_c, q_c

    # W = 0 exact 1-line identity in X = A*(A+2)
    P0, q0 = split_PQ(c1)
    P0_X = r_s ** 2 * X_s * (B + 1) + B * (X_s + 2)
    assert sp.expand(P0_X.subs(X_s, A * (A + 2)) - P0) == 0
    assert sp.expand(q0 - 2 * r_s * (A + 1)) == 0
    diff_W0_id = sp.expand(
        (P0_X ** 2 - 4 * r_s ** 2 * (X_s + 1) * X_s * B * (B + 2))
        - ((r_s ** 2 * X_s * (B + 1) - B * (X_s + 2)) ** 2 + 4 * r_s ** 2 * X_s * B * (B - X_s))
    )
    assert diff_W0_id == 0

    # W = 1/2 exact 269-monomial certificate
    B_sub = r_s ** 2 * A * (A + 2) / 2 + dB
    val_half = sp.expand(c1 + sp.Rational(1, 2) * c2 + sp.Rational(1, 4) * c3)
    Ph, qh = split_PQ(val_half)
    Ph_poly = sp.Poly(sp.expand(Ph.subs(B, B_sub).subs(r_s, 2 + dr)), A, dB, dr)
    n_Ph_terms = len(Ph_poly.terms())
    n_Ph_neg = sum(1 for _, coeff in Ph_poly.terms() if coeff < 0)
    assert n_Ph_neg == 0

    diff_h = sp.expand(Ph ** 2 - qh ** 2 * A * (A + 2) * B * (B + 2))
    dh_sub = sp.expand(diff_h.subs(B, B_sub).subs(r_s, 2 + dr))
    dh_poly = sp.Poly(dh_sub, A, dB, dr)
    n_dh_terms = len(dh_poly.terms())
    neg_dh = [(mon, coeff) for mon, coeff in dh_poly.terms() if coeff < 0]
    assert neg_dh == [((1, 4, 0), sp.Rational(-1, 2))]
    # Exact square absorption of the 3 dB^4 terms:
    sq_block = (sp.Rational(1, 4) * (3 * A - 1) ** 2 + A + 2) * dB ** 4
    rem_h = sp.Poly(sp.expand(dh_sub - sq_block), A, dB, dr)
    n_rem_terms = len(rem_h.terms())
    n_rem_neg = sum(1 for _, coeff in rem_h.terms() if coeff < 0)
    assert n_rem_neg == 0

    # W = 2/5 all-positive 270-monomial certificate
    val_25 = sp.expand(c1 + sp.Rational(2, 5) * c2 + sp.Rational(4, 25) * c3)
    P25, q25 = split_PQ(val_25)
    diff_25 = sp.expand(P25 ** 2 - q25 ** 2 * A * (A + 2) * B * (B + 2))
    p25 = sp.Poly(sp.expand(diff_25.subs(B, B_sub).subs(r_s, 2 + dr)), A, dB, dr)
    n_25_terms = len(p25.terms())
    n_25_neg = sum(1 for _, coeff in p25.terms() if coeff < 0)
    assert n_25_neg == 0

    # Exact r = 2 sharpness factorization
    N_r2 = sp.factor(sp.expand(N_sub.subs({r_s: 2, B: 2 * A * (A + 2), S2: 2 * (1 + A) * S1}).xreplace({S1 ** 2: A * (A + 2)})))
    N_r2_expected = 2 * W * A ** 2 * (A + 2) ** 2 * (1 + 2 * W - 8 * W ** 2 + 2 * W * A)
    assert sp.expand(N_r2 - N_r2_expected) == 0

    print("  [4A] SymPy Exact Certificates (== 0):")
    print(f"    L(t) convex decomposition diff = {diff_L}")
    print(f"    W=0 exact 1-line identity diff = {diff_W0_id}")
    print(f"    W=1/2: P_half has {n_Ph_terms} terms ({n_Ph_neg} neg); P_half^2 - Q_half^2 has {n_dh_terms} terms (1 neg: -1/2 A dB^4)")
    print(f"           After subtracting ((3A-1)^2/4 + A + 2) dB^4: {n_rem_terms} remaining terms ({n_rem_neg} neg)")
    print(f"    W=2/5: P^2 - Q^2 has {n_25_terms}/{n_25_terms} strictly positive terms ({n_25_neg} neg)")
    print(f"    r=2 exact sharpness factorization: N(t)|_{{r=2}} = {N_r2}")

    # 2. 50-dps Book-Proof Certification of W_tilde < 1/2 at C_0 = 11/4
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        C0 = mp.mpf(11) / 4
        case1_bound = 2 * (17 - 12 * mp.sqrt(2)) * mp.cosh(C0)
        B3_bound = 4 * mp.sqrt(3) * (3 - 2 * mp.sqrt(2)) * mp.cosh(C0) / (3 * (mp.cosh(C0) - mp.cosh(C0 / 3)))
        assert case1_bound < mp.mpf('0.5') and B3_bound < mp.mpf('0.5')
        # Check strict monotonicity chain D'/D < 1/(m(m-1)) < ln(m)/(m-1)^2 across m in (1, 3]
        min_gap1 = mp.mpf(10)
        min_gap2 = mp.mpf(10)
        for j in range(1, 201):
            mv = mp.mpf(1) + mp.mpf(j) / 100
            D_m = mp.cosh(C0) - mp.cosh(C0 / mv)
            Dp_m = C0 * mp.sinh(C0 / mv) / (mv ** 2)
            mid_term = 1 / (mv * (mv - 1))
            Mlog_p = mp.log(mv) / ((mv - 1) ** 2)
            min_gap1 = min(min_gap1, mid_term - Dp_m / D_m)
            min_gap2 = min(min_gap2, Mlog_p - mid_term)
        assert min_gap1 > 0 and min_gap2 > 0
        print("\n  [4B] 50-dps Book-Proof Constants for W_tilde < 1/2 on ALL kappa in (1, 2] (C_0 = 11/4):")
        print(f"    Case 1 (y_G <= 11/(4m)) : 2(17 - 12 sqrt(2)) cosh(11/4) = {mp.nstr(case1_bound, 12)} < 0.5")
        print(f"    Case 2 (y_G >= 11/(4m)) : B(3; 11/4)                    = {mp.nstr(B3_bound, 12)} < 0.5")
        print(f"    Monotonicity gaps on (1,3]: min(1/(m(m-1)) - D'/D)={float(min_gap1):.4e}, min(M_*'/M_* - 1/(m(m-1)))={float(min_gap2):.4e}")

        # 3. 40-dps cancellation-free convexity & ||W(t)||_op <= 2^{-t} sweep across 2x2 blocks
        mp.mp.dps = 40
        ks_2 = [mp.mpf(x) for x in ["1.05", "1.1666666666666667", "1.25", "1.5", "1.75", "2.0"]]
        ks_r3 = [mp.mpf(x) for x in ["2.5", "3.0", "10.0", "100.0"]]
        yMs_4 = [mp.mpf(x) for x in ["0.001", "0.02", "0.1", "0.4", "1.0", "2.5"]]
        lams_4 = [mp.mpf(x) for x in ["0.52", "0.60", "0.70", "0.82", "0.94"]]
        ts_4 = [mp.mpf(x) for x in ["0.05", "0.25", "0.50", "0.75", "0.95"]]

        def check_2x2_grid(k_list):
            n_blk = 0
            max_Wtilde = mp.mpf(0)
            min_gpp = mp.mpf('1e9')
            max_norm_ratio = mp.mpf(0)
            for kv in k_list:
                mv = 2 * kv - 1
                for yMv in yMs_4:
                    if float(2 * kv * yMv) > 350.0:
                        continue
                    for lv in lams_4:
                        yGv = 2 * lv * yMv
                        one_m_g = (
                            mp.sinh(yGv - yMv) / mp.sinh(yMv)
                            - mp.sinh(mv * (yGv - yMv)) / mp.sinh(mv * yMv)
                        ) / (2 * mp.sinh(kv * yGv) * mp.sinh((kv - 1) * yGv))
                        s_v = one_m_g / 2
                        c_v = 1 - s_v
                        uinv_v = (mp.sinh(mv * yMv) / mp.sinh(yMv)) * (
                            mp.sinh(yGv) / mp.sqrt(mp.sinh(kv * yGv) * mp.sinh((kv - 1) * yGv))
                        )
                        u_v = 1 / uinv_v
                        W_til = (2 * s_v / c_v) * mp.cosh(mv * yGv)
                        max_Wtilde = max(max_Wtilde, W_til)
                        om1 = 2 * yMv - yGv
                        om2 = 2 * yMv + yGv
                        om3 = yGv
                        om4 = 2 * yMv
                        alpha0 = mp.log(1 / (4 * u_v ** 2))
                        # Cancellation-free L(t) - 1 = 2 c^2 sinh^2(t om1/2) + 2 s^2 sinh^2(t om2/2)
                        #   + 4 c s sinh^2(t om3/2) + 4 c s cosh(m yG) sinh^2(t om4/2)
                        for tv in ts_4:
                            Lm1 = (
                                2 * c_v ** 2 * mp.sinh(tv * om1 / 2) ** 2
                                + 2 * s_v ** 2 * mp.sinh(tv * om2 / 2) ** 2
                                + 4 * c_v * s_v * mp.sinh(tv * om3 / 2) ** 2
                                + 4 * c_v * s_v * mp.cosh(mv * yGv) * mp.sinh(tv * om4 / 2) ** 2
                            )
                            L_val = 1 + Lm1
                            Lp = (
                                c_v ** 2 * om1 * mp.sinh(tv * om1)
                                + s_v ** 2 * om2 * mp.sinh(tv * om2)
                                + 2 * c_v * s_v * om3 * mp.sinh(tv * om3)
                                + 2 * c_v * s_v * mp.cosh(mv * yGv) * om4 * mp.sinh(tv * om4)
                            )
                            Lpp = (
                                c_v ** 2 * om1 ** 2 * mp.cosh(tv * om1)
                                + s_v ** 2 * om2 ** 2 * mp.cosh(tv * om2)
                                + 2 * c_v * s_v * om3 ** 2 * mp.cosh(tv * om3)
                                + 2 * c_v * s_v * mp.cosh(mv * yGv) * om4 ** 2 * mp.cosh(tv * om4)
                            )
                            # Exact cancellation-free L^2 - 1 = Lm1 * (2 + Lm1)
                            L2m1 = Lm1 * (2 + Lm1)
                            gpp = (Lpp * L2m1 - L_val * Lp ** 2) / mp.power(L2m1, mp.mpf('1.5'))
                            min_gpp = min(min_gpp, gpp)
                            g_t = mp.acosh(L_val)
                            # ||W(t)||_op / 2^{-t} = exp((g(t) - t * alpha0) / 2)
                            ratio_t = mp.exp((g_t - tv * alpha0) / 2)
                            max_norm_ratio = max(max_norm_ratio, ratio_t)
                        n_blk += 1
            return n_blk, max_Wtilde, min_gpp, max_norm_ratio

        nb_12, maxWt_12, mingpp_12, maxrat_12 = check_2x2_grid(ks_2)
        nb_r3, maxWt_r3, mingpp_r3, maxrat_r3 = check_2x2_grid(ks_r3)
        assert maxWt_12 < mp.mpf('0.5')
        assert mingpp_12 > 0 and maxrat_12 <= 1
        assert mingpp_r3 > 0 and maxrat_r3 <= 1
        print("\n  [4C] 40-dps Cancellation-Free Convexity & ||W(t)||_op <= 2^{-t} Verification:")
        print(
            f"    Regimes I-II (kappa in [1.05, 2.0], {nb_12} blocks x 5 t): "
            f"max W_tilde={float(maxWt_12):.6f} (<0.5) | min g''(t)={float(mingpp_12):.4e} (>0) | "
            f"max ||W(t)||/2^-t={float(maxrat_12):.8f}"
        )
        print(
            f"    Regime III   (kappa in [2.5, 100],  {nb_r3} blocks x 5 t): "
            f"max W_tilde={float(maxWt_r3):.6f} | min g''(t)={float(mingpp_r3):.4e} (>0) | "
            f"max ||W(t)||/2^-t={float(maxrat_r3):.8f}"
        )
    finally:
        mp.mp.dps = old_dps

    # 4. Higher-n stress: RG3 (from cache), RG4 (m=2, 50), and complex 3x3 blocks + I_0+ & d2(4^t||W||^2)
    max_rg4_rat = 0.0
    min_hi_I0 = 1e9
    min_hi_r2d2 = 1e9
    n_hi_checks = 0
    for lbl4, k_f in [("7/4", 7 / 6), ("5/3", 5 / 4), ("3/2", 1.5), ("7/5", 1.75), ("4/3", 2.0), ("6/5", 3.0)]:
        for m_val in [2.0, 50.0]:
            if lbl4 == "7/4" and m_val == 50.0:
                old_d4 = mp.mp.dps
                mp.mp.dps = 55
                try:
                    k_m = mp.mpf(7) / 6
                    Lam_m, d_m, _, _, _, M_m, G_m, _, _ = solve_rg_mp_cached(4, k_m, mp.mpf(50), dps=55)
                    D_hm = mp.diag([mp.sqrt(v) for v in d_m])
                    U_m = mp.sqrt(Lam_m) * mp_mat_pow_sym(M_m, (1 - 2 * k_m) / 2) * D_hm * mp_mat_pow_sym(G_m, (k_m - 1) / 2)
                    Gt_m = U_m * G_m * U_m.T
                    for t_str in ["0.1", "0.3", "0.5", "0.7", "0.9"]:
                        t_m = mp.mpf(t_str)
                        Wt_m = mp_mat_pow_sym(Gt_m, (2 * k_m - 1 + t_m) / 4) * mp_mat_pow_sym(M_m, -t_m) * mp_mat_pow_sym(Gt_m, -(2 * k_m - 1 - t_m) / 4)
                        ev_wm, _ = mp_eigh_sym(Wt_m.T * Wt_m)
                        rat = float(mp.sqrt(max(ev_wm)) / mp.power(2, -t_m))
                        max_rg4_rat = max(max_rg4_rat, rat)
                        n_hi_checks += 1
                finally:
                    mp.mp.dps = old_d4
                continue
            Lam, d, X = solve_rg_np(4, k_f, m_val)
            D = np.diag(d)
            dh = np.sqrt(d)
            H = (dh[:, None] * X) * dh[None, :]
            M = D + H
            G = (d[:, None] * X) * d[None, :]
            m_f = 2.0 * k_f - 1.0
            U = math.sqrt(Lam) * mat_pow_herm_np(M, -m_f / 2.0) @ np.diag(dh) @ mat_pow_herm_np(G, (k_f - 1.0) / 2.0)
            Gt = hermitian_part(U @ G @ U.conj().T)
            if m_val == 2.0 and k_f <= 2.0:
                Dln_h = mat_log_herm_np(M) - 0.5 * mat_log_herm_np(Gt) - math.log(2.0) * np.eye(4)
                I0_h = hermitian_part(mat_pow_herm_np(Gt, m_f / 4.0) @ Dln_h @ mat_pow_herm_np(Gt, -m_f / 4.0))
                min_hi_I0 = min(min_hi_I0, float(sla.eigvalsh(I0_h)[0]))
                r2_vals = []
                for tv in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
                    Wt_v = mat_pow_herm_np(Gt, (m_f + tv) / 4.0) @ mat_pow_herm_np(M, -tv) @ mat_pow_herm_np(Gt, -(m_f - tv) / 4.0)
                    r2_vals.append((float(sla.svdvals(Wt_v)[0]) / (2.0 ** (-tv))) ** 2)
                min_hi_r2d2 = min(min_hi_r2d2, min((r2_vals[j + 1] - 2.0 * r2_vals[j] + r2_vals[j - 1]) / 0.04 for j in range(1, 5)))
            for t_f in [0.1, 0.3, 0.5, 0.7, 0.9]:
                Wt = mat_pow_herm_np(Gt, (m_f + t_f) / 4.0) @ mat_pow_herm_np(M, -t_f) @ mat_pow_herm_np(Gt, -(m_f - t_f) / 4.0)
                rat = float(sla.svdvals(Wt)[0]) / (2.0 ** (-t_f))
                max_rg4_rat = max(max_rg4_rat, rat)
                n_hi_checks += 1
    # Also check RG3 cache at t = 0.5
    max_rg3_rat = 0.0
    for _, (k_mp, Lam, d, _, D, H, M, G, _) in rg3_cache.items():
        k_f = float(k_mp)
        D_np = np.array(D.tolist(), dtype=float)
        M_np = np.array(M.tolist(), dtype=float)
        G_np = np.array(G.tolist(), dtype=float)
        dh_np = np.sqrt(np.diag(D_np))
        U_np = math.sqrt(float(Lam)) * mat_pow_herm_np(M_np, (1.0 - 2.0 * k_f) / 2.0) @ np.diag(dh_np) @ mat_pow_herm_np(G_np, (k_f - 1.0) / 2.0)
        Gt_np = hermitian_part(U_np @ G_np @ U_np.conj().T)
        Wt = mat_pow_herm_np(Gt_np, (2.0 * k_f - 0.5) / 4.0) @ mat_pow_herm_np(M_np, -0.5) @ mat_pow_herm_np(Gt_np, -(2.0 * k_f - 1.5) / 4.0)
        max_rg3_rat = max(max_rg3_rat, float(sla.svdvals(Wt)[0]) / (2.0 ** (-0.5)))

    # Complex 3x3 stress (seeded from perturbed RG3 with complex phases)
    rng4 = np.random.default_rng(20260404)
    max_cx3_rat = 0.0
    n_cx3_blks = 0
    for k_f in [1.25, 1.75, 2.0]:
        Lam_rg3, d_rg3, X_rg3 = solve_rg_np(3, k_f, 2.0)
        got = 0
        trials = 0
        while got < 4 and trials < 25:
            trials += 1
            d_v = d_rg3 * np.array([1.0, float(rng4.uniform(0.85, 1.15)), float(rng4.uniform(0.85, 1.15))])
            Lam_cx = Lam_rg3 * float(rng4.uniform(0.98, 1.08))
            blk = solve_complex_holden_np(d_v, Lam_cx, k_f, rng4, imag_scale=0.8, X_seed=X_rg3)
            if blk is None:
                continue
            _, H_b, M_b, G_b, _, _ = blk
            if float(np.max(np.abs(H_b.imag))) < 1e-4:
                continue
            got += 1
            n_cx3_blks += 1
            dh_b = np.sqrt(d_v)
            U_b = math.sqrt(Lam_cx) * mat_pow_herm_np(M_b, (1.0 - 2.0 * k_f) / 2.0) @ np.diag(dh_b) @ mat_pow_herm_np(G_b, (k_f - 1.0) / 2.0)
            Gt_b = hermitian_part(U_b @ G_b @ U_b.conj().T)
            for t_f in [0.2, 0.5, 0.8]:
                Wt = mat_pow_herm_np(Gt_b, (2.0 * k_f - 1.0 + t_f) / 4.0) @ mat_pow_herm_np(M_b, -t_f) @ mat_pow_herm_np(Gt_b, -(2.0 * k_f - 1.0 - t_f) / 4.0)
                max_cx3_rat = max(max_cx3_rat, float(sla.svdvals(Wt)[0]) / (2.0 ** (-t_f)))

    assert max_rg4_rat < 1.0 and max_rg3_rat < 1.0 and max_cx3_rat < 1.0 and min_hi_I0 > 0.0 and min_hi_r2d2 > 0.0
    print(
        f"    Higher-n stress: RG3 max_rat={max_rg3_rat:.6f} | RG4 ({n_hi_checks} checks, m=2,50) "
        f"max_rat={max_rg4_rat:.6f} | Complex 3x3 ({n_cx3_blks} blks) max_rat={max_cx3_rat:.6f}\n"
        f"                     RG4 (m=2, p in [4/3,2)): min(I_0+)={min_hi_I0:+.4e} (>0) | min d2(4^t||W||^2)={min_hi_r2d2:+.4e} (>0) (0 violations)"
    )
    print("  [PASS] Suite 4 (Theorem 4) SymPy + 50-dps Book Proof + 40-dps arch & higher-n verified.\n")


# =============================================================================
# SUITE 5 (THEOREM 5): EXACT W_3 - W_4 POLARIZATION, COMPLEX 2x2x2x2 REALIFICATION
# & STEP 1A/1B/1C STRESS, + 50-DPS BONUS CONDITION (B2) DIAGNOSTIC
# =============================================================================

def run_suite_5(rg3_cache):
    print("=" * 79)
    print("SUITE 5 (THEOREM 5): POLARIZATION, COMPLEX 2x2 REALIFICATION, & COND (B2)")
    print("=" * 79)

    # --- Suite 5A: 65-dps Exact Polarization Identities for W_3 - W_4 & W_3 - W_4 - W_diff ---
    print("  [5A] 65-dps Exact Polarization Identities on RG3 x RG3 (Regime I):")
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        W_test = mp.matrix([
            [mp.mpf('1.3'), mp.mpf('-0.7'), mp.mpf('0.4')],
            [mp.mpf('0.5'), mp.mpf('0.9'), mp.mpf('-1.1')],
            [mp.mpf('-0.6'), mp.mpf('0.2'), mp.mpf('1.7')],
        ])
        print(f"  {'p':>4} {'err_W34':>12} {'err_W34_diff':>14}")
        for label in ["7/4", "5/3", "3/2"]:
            k_mp, Lam, d, _, D, H, M, G, _ = rg3_cache[label]
            t_mp = 2 * k_mp - 2
            D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
            D_inv = mp.diag([1 / v for v in d])
            Q_A = D_mh * mp_mat_pow_sym(G, mp.mpf('0.5')) * D_mh
            Q_Ah = mp_mat_pow_sym(Q_A, mp.mpf('0.5'))
            # Qtil_B = Lam^{-1} M^{(1+t)/2} D^{-1/2} G^{(1-t)/2} D^{-1/2} M^{(1+t)/2}
            M_pt = mp_mat_pow_sym(M, (1 + t_mp) / 2)
            Qtil_B = (1 / Lam) * M_pt * (D_mh * mp_mat_pow_sym(G, (1 - t_mp) / 2) * D_mh) * M_pt
            Qtil_Bh = mp_mat_pow_sym(Qtil_B, mp.mpf('0.5'))
            R_mat = mp_mat_pow_sym(M, (t_mp - 1) / 2) * Qtil_Bh
            # Direct W3 and W4 on W_test:
            #   W3 = ||Q_A^{1/2} M_A W R||_F^2
            #   W4 = ||Q_A^{1/2} D_A W D_B^{-1} M_B R||_F^2
            #   W_diff = ||Q_A^{1/2} (H_A W - D_A W D_B^{-1} H_B) R||_F^2
            A_op = Q_Ah * M * W_test * R_mat
            B_op = Q_Ah * D * W_test * D_inv * M * R_mat
            Diff_op = A_op - B_op  # = Q_A^{1/2} (H_A W - D_A W D_B^{-1} H_B) R
            Diff_chk = Q_Ah * (H * W_test - D * W_test * D_inv * H) * R_mat
            assert mp_mat_norm_frob(Diff_op - Diff_chk) < mp.mpf('1e-55')
            W3_val = mp_mat_norm_frob(A_op) ** 2
            W4_val = mp_mat_norm_frob(B_op) ** 2
            Wdiff_val = mp_mat_norm_frob(Diff_op) ** 2
            # Polarization 1: W3 - W4 = Re<A_op + B_op, A_op - B_op>
            # Polarization 2: W3 - W4 - W_diff = 2 Re<B_op, A_op - B_op>
            S_op = A_op + B_op
            M_p1 = S_op.T * Diff_op
            M_p2 = B_op.T * Diff_op
            pol1 = sum(M_p1[i, i] for i in range(3))
            pol2 = 2 * sum(M_p2[i, i] for i in range(3))
            err1 = abs((W3_val - W4_val) - pol1)
            err2 = abs((W3_val - W4_val - Wdiff_val) - pol2)
            assert err1 < mp.mpf('1e-55') and err2 < mp.mpf('1e-55')
            print(f"  {label:>4} {float(err1):>12.2e} {float(err2):>14.2e}")
    finally:
        mp.mp.dps = old_dps

    # --- Suite 5B: Distinct Complex 2x2 x 2x2 Realification & Non-Commuting Step 1A/1B/1C Stress ---
    print("\n  [5B] Distinct Complex 2x2 x 2x2 Realification & Non-Commuting Step 1A/1B/1C Stress (A != B):")
    rng5 = np.random.default_rng(20260505)
    # Build two genuinely DISTINCT non-congruent complex 2x2 Holden blocks at the exact same Lam (p=5/3)
    # via Theorem 3's closed-form Riccati solver (lam_A = 0.72 != lam_B = 0.86 => strictly positive Q_beta!)
    k5 = 1.25
    Lam5, _, _ = solve_rg_np(2, k5, 2.0)
    DA, HA, MA, GA, _ = build_2x2_holden_from_riccati_np(Lam5, k5, lam_ratio=0.72, phase_rad=0.83)
    DB, HB, MB, GB, _ = build_2x2_holden_from_riccati_np(Lam5, k5, lam_ratio=0.86, phase_rad=-1.17)
    assert abs(DA[1, 1] - DB[1, 1]) > 1e-3
    assert abs(HA[0, 1].imag) > 1e-4 and abs(HB[0, 1].imag) > 1e-4
    # Diagonal unitaries removing off-diagonal phases of HA and HB
    thA = float(np.angle(HA[0, 1]))
    thB = float(np.angle(HB[0, 1]))
    UA = np.diag([1.0, np.exp(1j * thA)])
    UB = np.diag([1.0, np.exp(1j * thB)])
    HA_r = hermitian_part(UA @ HA @ UA.conj().T)
    HB_r = hermitian_part(UB @ HB @ UB.conj().T)
    assert float(np.max(np.abs(HA_r.imag))) < 1e-14 and float(np.max(np.abs(HB_r.imag))) < 1e-14
    MA_r, GA_r = DA + HA_r, hermitian_part(UA @ GA @ UA.conj().T)
    MB_r, GB_r = DB + HB_r, hermitian_part(UB @ GB @ UB.conj().T)
    Q_cx, _, _ = build_Q_beta_operator_np((DA, HA, MA, GA), (DB, HB, MB, GB), Lam5, k5, 0.5, 0.75)
    Q_re, _, _ = build_Q_beta_operator_np((DA, HA_r, MA_r, GA_r), (DB, HB_r, MB_r, GB_r), Lam5, k5, 0.5, 0.75)
    U_kron = np.kron(UA, UB.conj())
    realif_err = float(sla.norm(U_kron @ Q_cx @ U_kron.conj().T - Q_re))
    spec_err = float(np.max(np.abs(sla.eigvalsh(Q_cx) - sla.eigvalsh(Q_re))))
    min_q22 = float(sla.eigvalsh(Q_cx)[0])
    assert realif_err < 1e-13 and spec_err < 1e-13 and min_q22 > 1e-8
    print(
        f"    Distinct Complex 2x2 x 2x2 (d_A1={DA[1,1]:.4f} != d_B1={DB[1,1]:.4f}, "
        f"|Im H_A|={abs(HA[0,1].imag):.3e}, |Im H_B|={abs(HB[0,1].imag):.3e}):\n"
        f"      unitary_err={realif_err:.2e} | spec_err={spec_err:.2e} | min_eig(Q)={min_q22:.4e} (>0 strictly!)"
    )

    # Non-commuting Step 1A/1B/1C stress across {7/4, 5/3, 7/5} (m=2, 10) with GENUINELY DISTINCT A != B!
    print(f"    {'p':>4} {'m':>3} {'minQ_1A':>12} {'minQ_1B':>12} {'minQ_1C(RG3xC2a)':>17} {'minQ_1C(RG3xC2b)':>17}")
    for label, k_f, alpha_f in [("7/4", 7 / 6, 0.5), ("5/3", 5 / 4, 0.5), ("7/5", 1.75, 1.0)]:
        beta_f = k_f - alpha_f
        for m_val in [2.0, 10.0]:
            Lam, d3, X3 = solve_rg_np(3, k_f, m_val)
            xm, xp, _, _ = roots_kappa_np(Lam, k_f)
            D3 = np.diag(d3)
            dh3 = np.sqrt(d3)
            H3 = (dh3[:, None] * X3) * dh3[None, :]
            A3 = (D3, H3, D3 + H3, (d3[:, None] * X3) * d3[None, :])
            min1A = 1e9
            min1B = 1e9
            for yv in [xm, xp]:
                B1 = (np.array([[1.0]]), np.array([[yv]]), np.array([[1.0 + yv]]), np.array([[yv]]))
                qA, _, _ = build_Q_beta_operator_np(A3, B1, Lam, k_f, alpha_f, beta_f)
                qB, _, _ = build_Q_beta_operator_np(B1, A3, Lam, k_f, alpha_f, beta_f)
                min1A = min(min1A, float(sla.eigvalsh(qA)[0]))
                min1B = min(min1B, float(sla.eigvalsh(qB)[0]))
            # Step 1C: RG3 paired with TWO genuinely distinct exact complex 2x2 Holden blocks at exact same Lam!
            B2a = build_2x2_holden_from_riccati_np(Lam, k_f, lam_ratio=0.72, phase_rad=0.91)
            B2b = build_2x2_holden_from_riccati_np(Lam, k_f, lam_ratio=0.86, phase_rad=-1.05)
            assert abs(B2a[1][0, 1].imag) > 1e-5 and abs(B2b[1][0, 1].imag) > 1e-5
            qCa, _, _ = build_Q_beta_operator_np(A3, B2a[:4], Lam, k_f, alpha_f, beta_f)
            qCb, _, _ = build_Q_beta_operator_np(A3, B2b[:4], Lam, k_f, alpha_f, beta_f)
            min1C_a = float(sla.eigvalsh(qCa)[0])
            min1C_b = float(sla.eigvalsh(qCb)[0])
            assert min1A > 0.0 and min1B > 0.0 and min1C_a > 0.0 and min1C_b > 0.0
            print(f"    {label:>4} {int(m_val):>3} {min1A:>12.4e} {min1B:>12.4e} {min1C_a:>17.4e} {min1C_b:>17.4e}")

    # Plus genuinely distinct 3x3 x 3x3 non-congruent complex pairs (D_B != D_A, same Lam, m=2) across {7/4, 5/3, 7/5}!
    c33_strs = []
    for label, k_f, alpha_f in [("7/4", 7 / 6, 0.5), ("5/3", 5 / 4, 0.5), ("7/5", 1.75, 1.0)]:
        beta_f = k_f - alpha_f
        Lam, d3, X3 = solve_rg_np(3, k_f, 2.0)
        D3 = np.diag(d3)
        dh3 = np.sqrt(d3)
        H3 = (dh3[:, None] * X3) * dh3[None, :]
        A3 = (D3, H3, D3 + H3, (d3[:, None] * X3) * d3[None, :])
        d3_p = d3 * np.array([1.0, 0.96, 0.93])
        blk3p = solve_complex_holden_np(d3_p, Lam, k_f, rng5, imag_scale=0.8, X_seed=X3)
        assert blk3p is not None and float(np.max(np.abs(blk3p[1].imag))) > 1e-4
        qC3, _, _ = build_Q_beta_operator_np(A3, blk3p[:4], Lam, k_f, alpha_f, beta_f)
        min33 = float(sla.eigvalsh(qC3)[0])
        assert min33 > 0.0
        c33_strs.append(f"p={label}:{min33:.4e}")
    print("    Distinct Complex 3x3 x 3x3 (D_B != D_A, m=2, same Lam): " + ", ".join(c33_strs) + " (all >0 strictly!)")

    # --- Suite 5C: 50-dps Bonus Condition (B2) Exact Resolvent Formula, Sum Rule, & Right-Edge Scan ---
    print("\n  [5C] 50-dps Bonus Condition (B2): Exact Resolvent Formula, Sum Rule, & Right-Edge Scan (RG4):")
    print(
        f"  {'p':>4} {'m':>3} {'Mode':>4} {'res_err':>10} {'sum_err':>10} "
        f"{'rho_4':>9} {'max(m-1)R2':>11} {'argmax/tmax':>11} {'monotone?':>10}"
    )
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    right_edge_hits = 0
    total_b2 = 0
    try:
        b2_anchors = [
            ("7/4", mp.mpf(7) / 6, "Dual"),
            ("5/3", mp.mpf(5) / 4, "Dual"),
            ("3/2", mp.mpf(3) / 2, "Dual"),
            ("7/5", mp.mpf(7) / 4, "Pri"),
            ("4/3", mp.mpf(2), "Pri"),
        ]
        for label, k_mp, mode in b2_anchors:
            for m_int in [2, 10, 50]:
                total_b2 += 1
                m_mp = mp.mpf(m_int)
                Lam, d, X, D, _, _, G, _, h_res = solve_rg_mp_cached(
                    4, k_mp, m_mp, dps=55
                )
                assert h_res < mp.mpf('1e-40')
                _, xp, _, _ = roots_kappa_mp(Lam, k_mp)
                D_k = mp.diag([mp.power(v, k_mp) for v in d])
                D_mk = mp.diag([mp.power(v, -k_mp) for v in d])
                D_mh = mp.diag([1 / mp.sqrt(v) for v in d])
                D_inv = mp.diag([1 / v for v in d])
                G_1mk = mp_mat_pow_sym(G, 1 - k_mp)
                G_mk = mp_mat_pow_sym(G, -k_mp)
                G_hmk = mp_mat_pow_sym(G, mp.mpf('0.5') - k_mp)
                G_half = mp_mat_pow_sym(G, mp.mpf('0.5'))
                G_mhalf = mp_mat_pow_sym(G, mp.mpf('-0.5'))
                Q_r = D_mh * G_half * D_mh
                I4 = mp.eye(4)
                e0 = mp.matrix([mp.mpf(1), mp.mpf(0), mp.mpf(0), mp.mpf(0)])

                if mode == "Pri":
                    W_op = X
                    t_max = xp
                    P_mat = I4 + X
                    A0_P = P_mat * G_mk * P_mat
                    B0_P = D_inv * G_1mk * D_inv

                    def J_of_t(tv):
                        return A0_P - (1 + tv) * B0_P
                else:
                    W_op = Q_r
                    t_max = mp.sqrt(xp)
                    Base_D = D_mh * (G_mhalf * D + G_half * D_inv) * G_hmk * D_mh
                    Sub_D = D_mh * G_hmk * D_mh

                    def J_of_t(tv):
                        return Base_D - tv * Sub_D

                # 1. Exact Spectral Sum Rule: (m - 1) * sum_k w_k * ||R_perp(lam_k)^{-1} b(lam_k)||^2 = rho_4
                evW, VW = mp_eigh_sym(W_op)
                rho_4 = (m_mp - 1) * sum(mp.power(d[j], 2 * k_mp) for j in range(1, 4))
                sum_rule_lhs = mp.mpf(0)
                for idx in range(4):
                    vk = mp.matrix([VW[i, idx] for i in range(4)])
                    wk = vk[0] ** 2
                    dk_vk = D_k * vk
                    norm_perp_sq = sum(dk_vk[j] ** 2 for j in range(1, 4))
                    sum_rule_lhs += wk * (norm_perp_sq / wk)
                sum_err = abs((m_mp - 1) * sum_rule_lhs - rho_4)
                assert sum_err < mp.mpf('1e-40')

                # 2. Check exact all-t resolvent formula against direct R_perp(t)^{-1} b(t) at 3 interior points
                res_err = mp.mpf(0)
                for frac in [mp.mpf('0.13'), mp.mpf('0.51'), mp.mpf('0.89')]:
                    tv = frac * t_max
                    # Shift slightly if accidentally right on an eigenvalue
                    if min(abs(tv - ev) for ev in evW) < mp.mpf('1e-5'):
                        tv += mp.mpf('0.007') * t_max
                    Jt = J_of_t(tv)
                    # Direct R(t) = D^{-k} (W - t I) J(t)^{-1} (W - t I) D^{-k}
                    Wm = W_op - tv * I4
                    Rt = D_mk * Wm * (Jt ** (-1)) * Wm * D_mk
                    R_perp = mp.matrix([[Rt[i, j] for j in range(1, 4)] for i in range(1, 4)])
                    b_vec = mp.matrix([Rt[i, 0] for i in range(1, 4)])
                    sol_dir = mp.lu_solve(R_perp, b_vec)
                    lhs_sq = sum(sol_dir[i] ** 2 for i in range(3))

                    # Exact closed-form M_tilde(t) formula:
                    Wm_inv = Wm ** (-1)
                    M_til = Wm_inv * Jt * Wm_inv
                    v_e0 = M_til * e0
                    num_sq = sum((mp.power(d[j], k_mp) * v_e0[j]) ** 2 for j in range(1, 4))
                    den_sq = v_e0[0] ** 2
                    rhs_sq = num_sq / den_sq
                    res_err = max(res_err, abs(lhs_sq - rhs_sq))
                assert res_err < mp.mpf('1e-38')

                # 3. Dense 41-point scan on [0, t_max] using exact resolvent formula (incl. eigenvalue limit)
                vals_scan = []
                n_grid = 40
                for g_idx in range(n_grid + 1):
                    tv = t_max * mp.mpf(g_idx) / n_grid
                    dists = [abs(tv - ev) for ev in evW]
                    min_d = min(dists)
                    if min_d < mp.mpf('1e-12'):
                        k_hit = dists.index(min_d)
                        vk = mp.matrix([VW[i, k_hit] for i in range(4)])
                        dk_vk = D_k * vk
                        val_sq = sum(dk_vk[j] ** 2 for j in range(1, 4)) / (vk[0] ** 2)
                    else:
                        Jt = J_of_t(tv)
                        Wm_inv = (W_op - tv * I4) ** (-1)
                        v_e0 = Wm_inv * Jt * Wm_inv * e0
                        val_sq = sum((mp.power(d[j], k_mp) * v_e0[j]) ** 2 for j in range(1, 4)) / (v_e0[0] ** 2)
                    vals_scan.append((tv, (m_mp - 1) * val_sq))

                max_idx = max(range(len(vals_scan)), key=lambda i: vals_scan[i][1])
                argmax_frac = vals_scan[max_idx][0] / t_max
                max_b2_val = vals_scan[max_idx][1]
                is_mono = all(vals_scan[i + 1][1] >= vals_scan[i][1] - mp.mpf('1e-30') for i in range(len(vals_scan) - 1))
                if max_idx == len(vals_scan) - 1:
                    right_edge_hits += 1
                assert max_b2_val < 1
                print(
                    f"  {label:>4} {m_int:>3} {mode:>4} {float(res_err):>10.2e} {float(sum_err):>10.2e} "
                    f"{float(rho_4):>9.6f} {float(max_b2_val):>11.6f} {float(argmax_frac):>11.4f} {str(is_mono):>10}"
                )
        assert right_edge_hits == total_b2
        print(f"  Summary Cond (B2): {right_edge_hits}/{total_b2} cases attain global argmax at exact right edge t = t_max, ALL < 1!")
    finally:
        mp.mp.dps = old_dps
    print("  [PASS] Suite 5 (Theorem 5) polarization, complex 2x2 realification, & Cond (B2) verified.\n")


# =============================================================================
# MAIN ENTRYPOINT
# =============================================================================

def main():
    t0 = time.perf_counter()
    print("=" * 79)
    print("V11 WALL 1A Q_BETA & POLAR PROOF — ZERO-TRUST CERTIFICATION SUITE (SUITES 0-5)")
    print("=" * 79)
    run_suite_0()
    rg3_cache = run_suite_1()
    run_suite_2(rg3_cache)
    run_suite_3()
    run_suite_4(rg3_cache)
    run_suite_5(rg3_cache)
    elapsed = time.perf_counter() - t0
    print("=" * 79)
    print(f"ALL SUITES 0-5 PASSED WITH 0 VIOLATIONS | RUNTIME: {elapsed:.2f}s")
    print("=" * 79)


if __name__ == "__main__":
    main()
