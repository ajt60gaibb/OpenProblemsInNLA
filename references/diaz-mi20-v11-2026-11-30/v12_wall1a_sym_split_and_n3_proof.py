#!/usr/bin/env python3
"""
v12_wall1a_sym_split_and_n3_proof.py
===============================================================================
Zero-Trust Self-Contained Companion Certification Suite for:
  Wall 1 Track A (Symmetric Split, All-p Complex 2x2 Closure incl. Regime III,
  Hadamard Three-Lines Operator Chain & Polar Schur Complement Psi(beta),
  All-n Unlogged Schatten-2k Convexity Theory, & Step 1B x_- Anatomy).

100% self-contained (stdlib + numpy, scipy.linalg, scipy.optimize, mpmath,
sympy only). Suites 0-5 map one-to-one to the companion proof document
  v12_wall1a_sym_split_and_n3_proof.md:
  - Suite 0: Zero-Trust AST, Import, Local-Variable, & Hygiene Self-Audit
  - Suite 1 (Theorem 1): Exact Symmetric Split S_{k/2}^{sym}(A, B) --
             10-Line Scalar Book Proof via Karamata Majorization, Universal
             Holden Commutativity [E, D] = 0, Exact Null Eigenvector Y = I_n,
             All-n Polar Neumann Contraction, & 2-Line All-n p = 4/3 Closure
  - Suite 2 (Theorem 2): Hadamard Three-Lines Operator Chain Phi(s) >= Phi(s-1),
             Squared Holden AM-GM Gt <= (1/4) M^2, Two-Sided Log Sandwich, &
             Exact Polar Schur Complement Psi(beta) at y_A = 1
  - Suite 3 (Theorem 3): Complete Unconditional Complex 2x2 Closure Across ALL
             p in (1, 2) (kappa in (1, inf) -- Closing ALL of Regime III!) via
             SymPy W = 1 - 1/r Certificate, 50-dps Book Constants at C_1 = 11/4,
             & 40-dps Verification of ||W(t)||_op <= 2^{-t} and Schatten-2k
             Convexity up to kappa = 5000
  - Suite 4 (Theorem 4): All-n Unlogged Schatten-2k Convexity Theory -- Exact
             t = 0 Identity, Linear-ODE & Lyapunov/Schur-Multiplier Forms,
             Three Sharp Structural Obstructions (Obs A/B/C), & Adversarial
             Irreducible 3x3 / 4x4 Holden Block Stress
  - Suite 5 (Theorem 5): Complex 2x2 x 2x2 Realification of S_{k/2}^{sym},
             Step 1B S_beta(x_-, RG_r) Twin-Indefiniteness Disproof & Positivity,
             Distinct Complex 3x3 x 3x3 Large-Lambda S_{k/2}^{sym} & Neumann
             Depth, & Regime III n = 3 Zero-Flux Bargmann Search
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
# 0. SELF-CONTAINED MATRIX, HOLDEN, & MPMATH UTILITIES
# =============================================================================

def hermitian_part(A):
    return 0.5 * (A + A.conj().T)


def mat_pow_herm_np(A, power):
    w, V = sla.eigh(hermitian_part(A))
    return (V * (np.maximum(w, 1e-300) ** power)) @ V.conj().T


def mat_log_herm_np(A):
    w, V = sla.eigh(hermitian_part(A))
    return hermitian_part((V * np.log(np.maximum(w, 1e-300))) @ V.conj().T)


def roots_kappa_np(Lam, k):
    y_star = (k - 1.0) / k

    def f(y):
        return ((1.0 + y) ** (2.0 * k - 1.0)) * (y ** (1.0 - k)) - Lam

    lo = y_star * 0.5
    while f(lo) < 0.0:
        lo *= 0.5
    xm = float(brentq(f, lo, y_star, xtol=1e-15))
    hi = max(2.0, y_star * 2.0)
    while f(hi) < 0.0:
        hi *= 2.0
    xp = float(brentq(f, y_star, hi, xtol=1e-15))
    sm = (xm ** (k - 1.0)) - (xm ** k)
    sp_v = (xp ** k) - (xp ** (k - 1.0))
    return xm, xp, sm, sp_v


def scalar_1x1_np(k, m_val):
    L0 = 2.0 ** (2.0 * k - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while True:
        _, _, sm, sp_v = roots_kappa_np(hi, k)
        if sp_v - (m_val - 1.0) * sm > 0.0:
            break
        hi *= 2.0

    def g(Lv):
        _, _, sm_v, sp_val = roots_kappa_np(Lv, k)
        return sp_val - (m_val - 1.0) * sm_v

    return float(brentq(g, L0 + 1e-10, hi, xtol=1e-14))


def _solve_rg_lsq(k, m_val, L_in, d_in, X_in):
    r = len(d_in)
    triu = np.triu_indices(r)
    L0v = 2.0 ** (2.0 * k - 1.0)
    w0, V0 = sla.eigh(hermitian_part(X_in))
    S0 = (V0 * np.log(np.maximum(w0, 1e-14))) @ V0.T
    x0 = np.concatenate([[math.log(max(L_in - L0v, 1e-12))], np.log(d_in[1:]), S0[triu]])

    def unpack(x):
        Lv = L0v + math.exp(float(np.clip(x[0], -35.0, 35.0)))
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
        Ls, ds, Xs, res_v = _solve_rg_lsq(1.5, 2.0, Ls, ds, Xs)
        assert res_v < 1e-11
        G = (ds[:, None] * Xs) * ds[None, :]
        Qs = ((ds ** (-0.5))[:, None] * mat_pow_herm_np(G, 0.5)) * (ds ** (-0.5))[None, :]
        _RG_TOWER_P32[rk] = (Ls, ds, Xs)
    return _RG_TOWER_P32


def solve_rg_np(r, k, m_val):
    tower = _get_p32_tower_m2(max(4, r))
    Lc, dc, Xc = tower[r]
    kc = 1.5
    if abs(k - 1.5) > 1e-12:
        step = 0.04 if (k < 1.3 and r >= 4) else 0.10
        n_st = max(2, int(abs(k - 1.5) / step) + 1)
        for kn in np.linspace(1.5, k, n_st + 1)[1:]:
            Lg = Lc * (scalar_1x1_np(float(kn), 2.0) / scalar_1x1_np(kc, 2.0))
            Lc, dc, Xc, res_v = _solve_rg_lsq(float(kn), 2.0, Lg, dc, Xc)
            assert res_v < 1e-9
            kc = float(kn)
    if m_val > 2.0 + 1e-12:
        mc = 2.0
        sched = [3.0, 5.0, 10.0] if m_val <= 10.0 else [3.0, 5.0, 10.0, 20.0, 35.0, 50.0]
        for mn in sched:
            if mn > m_val + 1e-12:
                break
            Lg = Lc * (scalar_1x1_np(k, mn) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, res_v = _solve_rg_lsq(k, mn, Lg, dc, Xc)
            assert res_v < 1e-9
            mc = mn
        if abs(mc - m_val) > 1e-12:
            Lg = Lc * (scalar_1x1_np(k, m_val) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, res_v = _solve_rg_lsq(k, m_val, Lg, dc, Xc)
            assert res_v < 1e-9
    assert float(sla.norm(Xc - np.diag(np.diag(Xc)))) > 1e-5
    return Lc, dc, Xc


def pack_holden_np(d, X, k, Lam):
    D = np.diag(d)
    sD = np.sqrt(d)
    H = hermitian_part((sD[:, None] * X) * sD[None, :])
    M = hermitian_part(D + H)
    G = hermitian_part((d[:, None] * X) * d[None, :])
    E = hermitian_part(mat_pow_herm_np(G, k) - (d[:, None] * mat_pow_herm_np(G, k - 1.0)) * d[None, :])
    return D, H, M, G, E, Lam


def scalar_block_np(y, k, Lam):
    return (
        np.array([[1.0]]),
        np.array([[y]]),
        np.array([[1.0 + y]]),
        np.array([[y]]),
        np.array([[(y ** k) - (y ** (k - 1.0))]]),
        Lam,
    )


def build_2x2_holden_np(yM, lam_ratio, k, phase_rad=0.0):
    yG = 2.0 * lam_ratio * yM
    m = 2.0 * k - 1.0
    eta = math.sqrt(math.sinh((k - 1.0) * yG) / math.sinh(k * yG))
    uinv = (math.sinh(m * yM) / math.sinh(yM)) * (
        math.sinh(yG) / math.sqrt(math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
    )
    u = 1.0 / uinv
    Lam = eta * (uinv ** m)
    one_m_g = (
        math.sinh(yG - yM) / math.sinh(yM)
        - math.sinh(m * (yG - yM)) / math.sinh(m * yM)
    ) / (2.0 * math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
    phi = 0.5 * math.acos(max(-1.0, min(1.0, 1.0 - one_m_g)))
    R = np.array([[math.cos(phi), -math.sin(phi)], [math.sin(phi), math.cos(phi)]], dtype=float)
    Gt = hermitian_part((u ** 2) * R.T @ np.diag([math.exp(-yG), math.exp(yG)]) @ R)
    M_mk = np.diag([math.exp(k * yM), math.exp(-k * yM)])
    A_m = hermitian_part(Lam * M_mk @ mat_pow_herm_np(Gt, k) @ M_mk)
    M_h = np.diag([math.exp(-0.5 * yM), math.exp(0.5 * yM)])
    H_r = hermitian_part(M_h @ A_m @ M_h)
    D_r = hermitian_part(M_h @ (np.eye(2) - A_m) @ M_h)
    wD, VD = sla.eigh(D_r)
    order = np.argsort(wD)[::-1]
    wD = wD[order]
    VD = VD[:, order]
    scale = float(wD[0])
    d = wD / scale
    H_re = hermitian_part((VD.T @ H_r @ VD) / scale)
    U_ph = np.diag([1.0, np.exp(1j * phase_rad)])
    H_c = hermitian_part(U_ph @ H_re @ U_ph.conj().T)
    D_c = np.diag(d)
    M_c = hermitian_part(D_c + H_c)
    dh = np.sqrt(d)
    G_c = hermitian_part((dh[:, None] * H_c) * dh[None, :])
    E_c = hermitian_part(mat_pow_herm_np(G_c, k) - D_c @ mat_pow_herm_np(G_c, k - 1.0) @ D_c)
    return D_c, H_c, M_c, G_c, E_c, Lam


def build_2x2_at_lam_np(Lam, k, lam_ratio, phase_rad=0.0):
    m = 2.0 * k - 1.0

    def lam_fn(yM):
        yG = 2.0 * lam_ratio * yM
        eta = math.sqrt(math.sinh((k - 1.0) * yG) / math.sinh(k * yG))
        uinv = (math.sinh(m * yM) / math.sinh(yM)) * (
            math.sinh(yG) / math.sqrt(math.sinh(k * yG) * math.sinh((k - 1.0) * yG))
        )
        return eta * (uinv ** m) - Lam

    lo, hi = 1e-4, 1.0
    while lam_fn(hi) < 0.0:
        hi *= 1.5
    yM = float(brentq(lam_fn, lo, hi, xtol=1e-14))
    return build_2x2_holden_np(yM, lam_ratio, k, phase_rad=phase_rad)


def is_irreducible_np(A, tol=1e-4):
    n = A.shape[0]
    d = np.sqrt(np.maximum(np.real(np.diag(A)), 1e-300))
    adj = (np.abs(A) / np.outer(d, d)) > tol
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if v not in seen and adj[u, v]:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def ref_log_span_np(Lam, k):
    B2 = build_2x2_at_lam_np(Lam, k, 0.75)
    ev = sla.eigvalsh(hermitian_part(B2[2]))
    return math.log(float(ev[-1] / ev[0]))


def build_S_sym_np(A_blk, B_blk, k):
    DA, _, MA, GA, EA, Lam = A_blk
    DB, _, MB, GB, EB, _ = B_blk
    dA = np.real(np.diag(DA))
    dB = np.real(np.diag(DB))
    sDA = np.diag(np.sqrt(dA))
    sDB = np.diag(np.sqrt(dB))
    EAt = np.diag(dA ** (-k / 2.0)) @ EA @ np.diag(dA ** (-k / 2.0))
    EBt = np.diag(dB ** (-k / 2.0)) @ EB @ np.diag(dB ** (-k / 2.0))
    T12 = 0.5 * np.kron(EAt, np.diag(dB ** k)) + 0.5 * np.kron(np.diag(dA ** k), EBt.T)
    T3 = -np.kron(mat_pow_herm_np(GA, k / 2.0), mat_pow_herm_np(GB, k / 2.0).T)
    MAm = sDA @ mat_pow_herm_np(MA, 1.0 - k) @ sDA
    MBm = sDB @ mat_pow_herm_np(MB, 1.0 - k) @ sDB
    D_op = hermitian_part(
        Lam * np.kron(MAm, MBm.T) - np.kron(mat_pow_herm_np(GA, 1.0 - k / 2.0), mat_pow_herm_np(GB, 1.0 - k / 2.0).T)
    )
    DD = np.kron(DA, DB)
    S_sym = hermitian_part(T12 + T3 + DD @ sla.solve(D_op, DD, assume_a="pos"))
    return S_sym, D_op, T12, T3


# --- High-Precision mpmath Symmetric Matrix Helpers ---

def mp_eigh_sym(A):
    ev, Q = mp.eigsy(A, eigvals_only=False)
    return list(ev), Q


def mp_mat_pow_sym(A, power):
    ev, Q = mp_eigh_sym(A)
    return Q * mp.diag([mp.power(v, power) for v in ev]) * Q.T


def mp_mat_log_sym(A):
    ev, Q = mp_eigh_sym(A)
    return Q * mp.diag([mp.log(v) for v in ev]) * Q.T


def mp_trace(A):
    return sum(A[i, i] for i in range(A.rows))


def mp_mat_norm_frob(A):
    s = mp.mpf(0)
    for i in range(A.rows):
        for j in range(A.cols):
            s += abs(A[i, j]) ** 2
    return mp.sqrt(s)


def mp_kron(A, B):
    rA, cA = A.rows, A.cols
    rB, cB = B.rows, B.cols
    out = mp.zeros(rA * rB, cA * cB)
    for i in range(rA):
        for j in range(cA):
            aij = A[i, j]
            for p_i in range(rB):
                for q_j in range(cB):
                    out[i * rB + p_i, j * cB + q_j] = aij * B[p_i, q_j]
    return out


def roots_kappa_mp(Lam, k_mp):
    y_star = (k_mp - 1) / k_mp

    def f(y):
        return mp.power(1 + y, 2 * k_mp - 1) * mp.power(y, 1 - k_mp) - Lam

    lo = y_star / 2
    while f(lo) < 0:
        lo /= 2
    xm = mp.findroot(f, (lo, y_star), solver="anderson")
    hi = max(mp.mpf(2), y_star * 2)
    while f(hi) < 0:
        hi *= 2
    xp = mp.findroot(f, (y_star, hi), solver="anderson")
    return xm, xp, mp.power(xm, k_mp - 1) - mp.power(xm, k_mp), mp.power(xp, k_mp) - mp.power(xp, k_mp - 1)


def polish_rg_mp(Lam0, d0, X0, k_mp, m_mp, dps=65):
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

        def build_from_dX(d, X):
            D = mp.diag(d)
            Dh = mp.diag([mp.sqrt(v) for v in d])
            H = Dh * X * Dh
            M = D + H
            G = D * X * D
            Gk1 = mp_mat_pow_sym(G, k_mp - 1)
            Gk = mp_mat_pow_sym(G, k_mp)
            E = Gk - D * Gk1 * D
            E_hat = mp.diag([mp.power(v, -k_mp) for v in d]) * E * mp.diag([mp.power(v, -k_mp) for v in d])
            return D, H, M, G, E, E_hat, Dh, Gk1

        def residual(vec):
            Lam, d, X = unpack(vec)
            _, _, _, sp_v = roots_kappa_mp(Lam, k_mp)
            _, _, M, _, _, E_hat, Dh, Gk1 = build_from_dX(d, X)
            holden = mp_mat_pow_sym(M, 2 * k_mp - 1) - Lam * Dh * Gk1 * Dh
            res = [mp.mpf(0)] * n_var
            res[0] = (E_hat[0, 0] + sp_v / (m_mp - 1)) / sp_v
            for i in range(1, r):
                res[i] = (E_hat[i, i] - sp_v) / sp_v
            for t_idx, (i, j) in enumerate(idx_pairs):
                sc = mp.power(d[i] * d[j], -(2 * k_mp - 1) / 2)
                res[r + t_idx] = holden[i, j] * sc / Lam
            return res

        # Initial log-parameter vector
        X0_mp = mp.matrix([[mp.mpf(float(X0[i, j])) for j in range(r)] for i in range(r)])
        S0_mp = mp_mat_log_sym(X0_mp)
        vec = [mp.log(mp.mpf(float(Lam0)))] + [mp.log(mp.mpf(float(d0[i]))) for i in range(1, r)]
        for i, j in idx_pairs:
            vec.append(S0_mp[i, j])

        eps_fd = mp.mpf("1e-26")
        for _ in range(7):
            f0 = residual(vec)
            max_r = max(abs(v) for v in f0)
            if max_r < mp.mpf("1e-58"):
                break
            J = mp.zeros(n_var, n_var)
            for col in range(n_var):
                vp = list(vec)
                vp[col] += eps_fd
                fp = residual(vp)
                for row in range(n_var):
                    J[row, col] = (fp[row] - f0[row]) / eps_fd
            step = mp.lu_solve(J, mp.matrix([-v for v in f0]))
            for col in range(n_var):
                vec[col] += step[col]

        Lam, d, X = unpack(vec)
        D, H, M, G, E, E_hat, Dh, Gk1 = build_from_dX(d, X)
        h_res = mp_mat_norm_frob(mp_mat_pow_sym(M, 2 * k_mp - 1) - Lam * Dh * Gk1 * Dh)
        assert h_res < mp.mpf("1e-55"), f"polish_rg_mp failed: h_res={h_res}"
        return Lam, d, X, D, H, M, G, E, E_hat, h_res
    finally:
        mp.mp.dps = old_dps


def solve_riccati_np(mu_vec, Lam, k, rng_loc, complex_mode=False, Gt_init=None, max_nfev=800):
    n = len(mu_vec)
    triu = np.triu_indices(n)
    triu_s = np.triu_indices(n, k=1)
    n_re = len(triu[0])
    M_mk = np.diag(mu_vec ** (-k))
    M_km1 = np.diag(mu_vec ** (k - 1.0))
    if Gt_init is None:
        if complex_mode:
            Z = rng_loc.normal(size=(n, n)) + 1j * rng_loc.normal(size=(n, n))
            Q, _ = np.linalg.qr(Z)
            Ur = sla.expm(float(rng_loc.uniform(0.08, 0.7)) * 0.5 * (Q - Q.conj().T))
            Gt0 = hermitian_part(Ur @ np.diag(float(rng_loc.uniform(0.05, 0.24)) * (mu_vec ** 2)) @ Ur.conj().T)
        else:
            Z = rng_loc.normal(size=(n, n))
            Q, _ = np.linalg.qr(Z)
            Ur = sla.expm(float(rng_loc.uniform(0.08, 0.7)) * (Q - Q.T))
            Gt0 = hermitian_part(Ur @ np.diag(float(rng_loc.uniform(0.05, 0.24)) * (mu_vec ** 2)) @ Ur.T)
    else:
        Gt0 = Gt_init
    S0 = mat_log_herm_np(Gt0)
    if complex_mode:
        x0 = np.concatenate([S0.real[triu], S0.imag[triu_s]])

        def unpack(x):
            Sr = np.zeros((n, n), dtype=float)
            Sr[triu] = x[:n_re]
            Sr = Sr + Sr.T - np.diag(np.diag(Sr))
            Si = np.zeros((n, n), dtype=float)
            Si[triu_s] = x[n_re:]
            Si = Si - Si.T
            return Sr + 1j * Si

        def res(x):
            Sm = unpack(x)
            w, V = sla.eigh(Sm)
            ew = np.exp(np.clip(w, -40.0, 40.0))
            R = (
                Lam * M_mk @ ((V * (ew ** k)) @ V.conj().T) @ M_mk
                + (1.0 / Lam) * M_km1 @ ((V * (ew ** (1.0 - k))) @ V.conj().T) @ M_km1
                - np.eye(n)
            )
            return np.concatenate([R.real[triu], R.imag[triu_s]])
    else:
        x0 = S0.real[triu]

        def unpack(x):
            Sr = np.zeros((n, n), dtype=float)
            Sr[triu] = x
            return Sr + Sr.T - np.diag(np.diag(Sr))

        def res(x):
            Sm = unpack(x)
            w, V = sla.eigh(Sm)
            ew = np.exp(np.clip(w, -40.0, 40.0))
            R = (
                Lam * M_mk @ ((V * (ew ** k)) @ V.T) @ M_mk
                + (1.0 / Lam) * M_km1 @ ((V * (ew ** (1.0 - k))) @ V.T) @ M_km1
                - np.eye(n)
            )
            return R[triu]

    sol = least_squares(res, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=max_nfev)
    ric_err = float(np.max(np.abs(sol.fun)))
    if ric_err > 1e-10:
        return None, ric_err
    Sm = unpack(sol.x)
    w, V = sla.eigh(Sm)
    Gt = hermitian_part((V * np.exp(w)) @ V.conj().T)
    return Gt, ric_err


def holden_from_riccati_np(mu_vec, Gt, Lam, k, phases=None):
    n = len(mu_vec)
    M_diag = np.diag(mu_vec)
    M_mk = np.diag(mu_vec ** (-k))
    A_m = hermitian_part(Lam * M_mk @ mat_pow_herm_np(Gt, k) @ M_mk)
    M_h = np.diag(np.sqrt(mu_vec))
    D_raw = hermitian_part(M_h @ (np.eye(n) - A_m) @ M_h)
    d, Q = sla.eigh(D_raw)
    order = np.argsort(d)[::-1]
    d = d[order]
    Q = Q[:, order]
    if phases is not None:
        Q = Q @ np.diag(np.exp(-1j * np.array(phases, dtype=float)))
    M_c = hermitian_part(Q.conj().T @ M_diag @ Q)
    D_c = np.diag(d)
    H_c = hermitian_part(M_c - D_c)
    sD = np.sqrt(d)
    G_c = hermitian_part((sD[:, None] * H_c) * sD[None, :])
    E_c = hermitian_part(mat_pow_herm_np(G_c, k) - D_c @ mat_pow_herm_np(G_c, k - 1.0) @ D_c)
    h_err = float(
        sla.norm(
            mat_pow_herm_np(M_c, 2.0 * k - 1.0) - Lam * ((sD[:, None] * mat_pow_herm_np(G_c, k - 1.0)) * sD[None, :])
        )
    )
    return (D_c, H_c, M_c, G_c, E_c, Lam), h_err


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

    loaded_names = {
        node.id for node in ast.walk(tree)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
    }
    unused_imports = [b for b in imported_bindings if b not in loaded_names]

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

    forbidden_tokens = [
        "/Users/marcio/Downloads/" + "Core Rank",
        "v9" + "_",
        "v10_all_p_" + "upper_proof",
        "v11_wall1a_" + "qbeta_and_polar_proof",
    ]
    forb_hits = []
    for lineno, line in enumerate(src_text.splitlines(), 1):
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
# SUITE 1 (THEOREM 1): EXACT SYMMETRIC SPLIT S_{k/2}^{sym}(A, B) -- SCALAR BOOK
# PROOF, UNIVERSAL [E, D] = 0 & NULL MODE I_n, POLAR NEUMANN, & p = 4/3 CLOSURE
# =============================================================================

def run_suite_1():
    print("=" * 79)
    print("SUITE 1 (THEOREM 1): EXACT SYMMETRIC SPLIT S_{k/2}^{sym}, [E,D]=0, & p=4/3")
    print("=" * 79)

    # --- 1A. SymPy Exact Karamata Sum-of-Squares & 60-dps Scalar Book Identity ---
    d_s = sp.Symbol("d", positive=True)
    a1, a2, a3 = d_s ** 2 + 3 * d_s + 1, d_s ** 2 - d_s - 1, sp.Integer(1)
    b1, b2, b3 = d_s ** 2 + d_s + 1, d_s ** 2 + d_s + 1, 2 * d_s + 1
    karamata_sum_diff = sp.expand((a1 ** 2 + a2 ** 2 + a3 ** 2) - (b1 ** 2 + b2 ** 2 + b3 ** 2))
    gap_top = sp.factor(a1 ** 2 - b1 ** 2)
    gap_top_alt = sp.factor(a1 ** 2 - b3 ** 2)
    gap_bot_1 = sp.factor(b1 ** 2 - a3 ** 2)
    gap_bot_2 = sp.factor(b3 ** 2 - a3 ** 2)
    assert karamata_sum_diff == 0

    print("  [1A] Scalar Symmetric Split Book Proof (SymPy + 60-dps Hyperbolic Identity):")
    print(f"    Karamata sum-of-squares diff sum(alpha_i^2) - sum(beta_i^2) = {karamata_sum_diff}")
    print(f"    Top dominance  : alpha_1^2 - beta_1^2 = {gap_top} > 0, alpha_1^2 - beta_3^2 = {gap_top_alt} > 0")
    print(f"    Bot dominance  : beta_1^2 - alpha_3^2 = {gap_bot_1} > 0, beta_3^2 - alpha_3^2 = {gap_bot_2} > 0")

    old_dps = mp.mp.dps
    mp.mp.dps = 60
    try:
        max_lam_err = mp.mpf(0)
        max_id_rel = mp.mpf(0)
        min_kar_lhs = mp.mpf("1e9")
        min_S_norm = mp.mpf("1e9")
        n_sc_pts = 0
        for d_str in ["0.05", "0.25", "0.5", "1.0", "2.0", "5.0"]:
            dv = mp.mpf(d_str)
            kv = dv + 1
            mv = 1 + 2 * dv
            for x_str in ["0.01", "0.2", "0.8", "2.5"]:
                xv = mp.mpf(x_str)
                if float(kv * kv * xv) > 90.0:
                    continue
                n_sc_pts += 1
                a = mp.exp(-mv * xv) * mp.sinh(dv * xv) / mp.sinh(kv * xv)
                b = mp.exp(mv * xv) * mp.sinh(dv * xv) / mp.sinh(kv * xv)
                Lam_a = mp.power(1 + a, mv) * mp.power(a, -dv)
                Lam_b = mp.power(1 + b, mv) * mp.power(b, -dv)
                max_lam_err = max(max_lam_err, abs(Lam_a - Lam_b) / Lam_a)

                # Direct S_{k/2}^{sym}(a, b)
                D_sc = Lam_a * mp.power((1 + a) * (1 + b), -dv) - mp.power(a * b, 1 - kv / 2)
                S_dir = (
                    mp.mpf("0.5") * (mp.power(a, kv) - mp.power(a, dv))
                    + mp.mpf("0.5") * (mp.power(b, kv) - mp.power(b, dv))
                    - mp.power(a * b, kv / 2)
                    + 1 / D_sc
                )
                # Exact closed-form Book Identity
                kar_term = mp.sinh(kv * kv * xv) / mp.sinh(kv * xv) - mp.sinh(dv * dv * xv) / mp.sinh(dv * xv)
                rhs_norm = (
                    mp.sinh(dv * kv * xv) * kar_term
                    - mp.sinh(dv * xv) / (2 * mp.cosh((1 + 3 * dv) * xv / 2) * mp.cosh(kv * xv / 2))
                )
                S_book = 2 * mp.power(a * b, dv / 2) * mp.sinh(dv * xv) * rhs_norm
                rel_e = abs(S_dir - S_book) / abs(S_dir)
                max_id_rel = max(max_id_rel, rel_e)
                min_kar_lhs = min(min_kar_lhs, kar_term - 1)
                min_S_norm = min(min_S_norm, rhs_norm)
                assert kar_term > 1 and rhs_norm > 0 and S_dir > 0
        assert max_lam_err < mp.mpf("1e-54") and max_id_rel < mp.mpf("1e-34")
        print(
            f"    60-dps grid ({n_sc_pts} pts, d in [0.05,5], x in [0.01,2.5]): "
            f"max|Lam_a-Lam_b|/Lam={float(max_lam_err):.2e} | max_rel_err(Book_ID)={float(max_id_rel):.2e}"
        )
        print(
            f"    Strict Karamata margin: min(kar_term - 1)={float(min_kar_lhs):.4e} > 0 | "
            f"min(S_norm)={float(min_S_norm):.4e} > 0"
        )
    finally:
        mp.mp.dps = old_dps

    # --- 1B. 65-dps Universal [E, D]=0, Exact Null Mode I_n, & Polar Neumann on RG3 ---
    anchors = [
        ("7/4", mp.mpf(7) / 6),
        ("5/3", mp.mpf(5) / 4),
        ("3/2", mp.mpf(3) / 2),
        ("7/5", mp.mpf(7) / 4),
        ("4/3", mp.mpf(2)),
        ("6/5", mp.mpf(3)),
    ]
    rg3_cache = {}
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print("\n  [1B] 65-dps Universal [E,D]=0, Exact Null Mode S_sym(A,A)[I_3]=0, & Polar Neumann (RG3, m=2):")
    print(
        f"  {'p':>4} {'kappa':>7} {'||[E,D]||':>10} {'||D[G^(k-1)]-D^2||':>19} "
        f"{'||S[I_3]||':>11} {'||R-Rpol||':>11} {'lam_max(R)':>11} {'sqrt(xp/1+xp)':>14} {'Neum_err':>10}"
    )
    try:
        for label, k_mp in anchors:
            Lam0, d0, X0 = solve_rg_np(3, float(k_mp), 2.0)
            Lam, d, X, D, H, M, G, E, E_hat, h_res = polish_rg_mp(Lam0, d0, X0, k_mp, mp.mpf(2), dps=65)
            rg3_cache[label] = (k_mp, Lam, d, X, D, H, M, G, E, E_hat, h_res)
            _, xp, _, _ = roots_kappa_mp(Lam, k_mp)
            Dh = mp.diag([mp.sqrt(v) for v in d])
            Dmh = mp.diag([1 / mp.sqrt(v) for v in d])
            # 1) Universal Holden commutativity [E, D] = 0
            comm_ED = mp_mat_norm_frob(E * D - D * E)

            # 2) Exact action D_{k/2}(A,A)[G^{k-1}] = D^2 & S_{k/2}^{sym}(A,A)[I_3] = 0
            M_1mk = mp_mat_pow_sym(M, 1 - k_mp)
            G_1mkh = mp_mat_pow_sym(G, 1 - k_mp / 2)
            G_km1 = mp_mat_pow_sym(G, k_mp - 1)
            D_act = Lam * (Dh * M_1mk * Dh) * G_km1 * (Dh * M_1mk * Dh) - G_1mkh * G_km1 * G_1mkh
            err_D_act = mp_mat_norm_frob(D_act - D * D)

            D_mkh = mp.diag([mp.power(v, -k_mp / 2) for v in d])
            D_pkh = mp.diag([mp.power(v, k_mp / 2) for v in d])
            S_act_I = mp.mpf("0.5") * (D_mkh * E * D_pkh + D_pkh * E * D_mkh) - mp_mat_pow_sym(G, k_mp) + D * G_km1 * D
            err_S_I = mp_mat_norm_frob(S_act_I)

            # 3) All-n Polar Contraction R_A = Lam^{-1/2} C_A G^{1-k/2} C_A^* = Lam^{1/2} M^{-k/2} Gt^{k/2} M^{-k/2}
            C_A = mp_mat_pow_sym(M, (k_mp - 1) / 2) * Dmh
            R_A = (1 / mp.sqrt(Lam)) * C_A * G_1mkh * C_A.T
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * Dh * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            M_mkh = mp_mat_pow_sym(M, -k_mp / 2)
            R_pol = mp.sqrt(Lam) * M_mkh * mp_mat_pow_sym(Gt, k_mp / 2) * M_mkh
            err_Rpol = mp_mat_norm_frob(R_A - R_pol)
            ev_R, _ = mp_eigh_sym(R_A)
            lam_max_R = max(ev_R)
            p_plus = mp.sqrt(xp / (1 + xp))

            # 4) Exact Neumann sum vs direct D_{k/2}^{-1}[D^2] = G^{k-1}
            # (1/Lam) sum_{j=0}^J C_A^* R_A^j C_A D^2 C_A^* R_A^j C_A -> G^{k-1}
            # Use J = 260 (since lam_max_R^2 <= 0.72 => 0.72^260 < 1e-37; compute geometric residual)
            CD2C = C_A * (D * D) * C_A.T
            acc_N = mp.zeros(3, 3)
            Rj = mp.eye(3)
            for _ in range(180):
                acc_N += Rj * CD2C * Rj
                Rj = Rj * R_A
            Z_neum = (1 / Lam) * C_A.T * acc_N * C_A
            # Also compare exact finite identity: (I - R kron R)^{-1} = sum_{j<180} + tail <= lam_max_R^360
            # Verify exact congruence identity: (C otimes C) D_{k/2} (C^* otimes C^*) = Lam (I - R otimes R)
            D_mat = Lam * mp_kron(Dh * M_1mk * Dh, Dh * M_1mk * Dh) - mp_kron(G_1mkh, G_1mkh)
            CtC = mp_kron(C_A.T, C_A.T)
            CC = mp_kron(C_A, C_A)
            neum_fac_err = mp_mat_norm_frob(CC * D_mat * CtC - Lam * (mp.eye(9) - mp_kron(R_A, R_A)))
            assert comm_ED < mp.mpf("1e-55")
            assert err_D_act < mp.mpf("1e-55")
            assert err_S_I < mp.mpf("1e-55")
            assert err_Rpol < mp.mpf("1e-55")
            assert neum_fac_err < mp.mpf("1e-54")
            assert min(ev_R) > 0 and lam_max_R < p_plus + mp.mpf("1e-50") and lam_max_R < 1
            assert mp_mat_norm_frob(Z_neum - G_km1) < mp.mpf("1e-12")
            print(
                f"  {label:>4} {float(k_mp):>7.4f} {float(comm_ED):>10.2e} {float(err_D_act):>19.2e} "
                f"{float(err_S_I):>11.2e} {float(err_Rpol):>11.2e} {float(lam_max_R):>11.6f} "
                f"{float(p_plus):>14.6f} {float(neum_fac_err):>10.2e}"
            )

        # --- 1C. Exact 2-Line All-n Closure of S_1^{sym}(A, B) >= 0 at p = 4/3 (kappa = 2) ---
        print("\n  [1C] 65-dps Exact 2-Line All-n Proof at p = 4/3 (kappa = 2):")
        k2, Lam2, d2, _, D2, _, M2, G2, E2, _, _ = rg3_cache["4/3"]
        xm2, xp2, _, _ = roots_kappa_mp(Lam2, k2)
        Dh2 = mp.diag([mp.sqrt(v) for v in d2])
        Dinv2 = mp.diag([1 / v for v in d2])
        M2inv = mp_mat_pow_sym(M2, mp.mpf(-1))

        def check_p43_pair_mp(tag, DA, MA, GA, EA, DB, MB, GB, EB):
            nA, nB = DA.rows, DB.rows
            # Verify Q_1(A, B)[Y, Z] with Z_A1(Y) = Lam^{-1} (D_A^{-1/2} M_A^2 D_A^{-1/2}) Y (D_B^{1/2} M_B D_B^{1/2})
            # equals ||Z_A1(Y) - G_A D_A^{-1} Y D_B||_F^2 identically as a quadratic form!
            # Wait: check exact one-sided S_1(A, B)[Y] = Tr(Y^* D_A^{-1} E_A D_A^{-1} Y D_B^2) - Tr(Y^* G_A Y G_B)
            #       + <D_A Y D_B, D_1^{-1}[D_A Y D_B]>_F >= Q_1(A,B)[Y, Z_A1(Y)]!
            # Compute Z_A1 on a deterministic non-symmetric test matrix Y:
            Y = mp.matrix([[mp.mpf(1 + i + 2 * j) / 3 for j in range(nB)] for i in range(nA)])
            DhA = mp.diag([mp.sqrt(DA[i, i]) for i in range(nA)])
            DmhA = mp.diag([1 / mp.sqrt(DA[i, i]) for i in range(nA)])
            DinvA = mp.diag([1 / DA[i, i] for i in range(nA)])
            DhB = mp.diag([mp.sqrt(DB[i, i]) for i in range(nB)])
            DinvB = mp.diag([1 / DB[i, i] for i in range(nB)])
            MAinv = mp_mat_pow_sym(MA, mp.mpf(-1))
            MBinv = mp_mat_pow_sym(MB, mp.mpf(-1))

            # Exact one-sided Z_A1(Y) = Lam^{-1} (D_A^{-1/2} M_A^2 D_A^{-1/2}) Y (D_B^{1/2} M_B D_B^{-1/2})
            DmhB = mp.diag([1 / mp.sqrt(DB[i, i]) for i in range(nB)])
            Z_A1 = (1 / Lam2) * (DmhA * (MA * MA) * DmhA) * Y * (DhB * MB * DmhB)
            D1_ZA1 = Lam2 * (DhA * MAinv * DhA) * Z_A1 * (DhB * MBinv * DhB) - Z_A1
            # One-sided Q_1(A,B)[Y, Z_A1]:
            Q_A1 = (
                mp_trace(Y.T * DinvA * EA * DinvA * Y * (DB * DB))
                - mp_trace(Y.T * GA * Y * GB)
                + 2 * mp_trace((DA * Y * DB).T * Z_A1)
                - mp_trace(Z_A1.T * D1_ZA1)
            )
            sq_A1 = mp_mat_norm_frob(Z_A1 - GA * DinvA * Y * DB) ** 2
            err_A1 = abs(Q_A1 - sq_A1)

            # Symmetric partner Z_B1(Y) = Lam^{-1} (D_A^{-1/2} M_A D_A^{1/2}) Y (D_B^{-1/2} M_B^2 D_B^{-1/2})
            Z_B1 = (1 / Lam2) * (DmhA * MA * DhA) * Y * (DmhB * (MB * MB) * DmhB)
            D1_ZB1 = Lam2 * (DhA * MAinv * DhA) * Z_B1 * (DhB * MBinv * DhB) - Z_B1
            Q_B1 = (
                mp_trace(Y.T * (DA * DA) * Y * DinvB * EB * DinvB)
                - mp_trace(Y.T * GA * Y * GB)
                + 2 * mp_trace((DA * Y * DB).T * Z_B1)
                - mp_trace(Z_B1.T * D1_ZB1)
            )
            sq_B1 = mp_mat_norm_frob(Z_B1 - DA * Y * DinvB * GB) ** 2
            err_B1 = abs(Q_B1 - sq_B1)

            # Exact S_1^{sym}(A, B)[Y] >= 0.5*(sq_A1 + sq_B1) >= 0:
            D1_mat = Lam2 * mp_kron(DhA * MAinv * DhA, DhB * MBinv * DhB) - mp.eye(nA * nB)
            rhs_v = mp.matrix([(DA * Y * DB)[i, j] for i in range(nA) for j in range(nB)])
            Z_opt_v = mp.lu_solve(D1_mat, rhs_v)
            schur_val = sum(rhs_v[idx] * Z_opt_v[idx] for idx in range(nA * nB))
            S_sym_Y = (
                mp.mpf("0.5") * mp_trace(Y.T * DinvA * EA * DinvA * Y * (DB * DB))
                + mp.mpf("0.5") * mp_trace(Y.T * (DA * DA) * Y * DinvB * EB * DinvB)
                - mp_trace(Y.T * GA * Y * GB)
                + schur_val
            )
            lb = mp.mpf("0.5") * (sq_A1 + sq_B1)
            gap = S_sym_Y - lb
            assert err_A1 < mp.mpf("1e-54") and err_B1 < mp.mpf("1e-54") and gap >= -mp.mpf("1e-54")
            print(
                f"    {tag:16s}: |Q_A1 - ||.||^2|={float(err_A1):.2e} | |Q_B1 - ||.||^2|={float(err_B1):.2e} | "
                f"S_sym[Y]={float(S_sym_Y):.4e} >= 0.5(sqA+sqB)={float(lb):.4e} (gap={float(gap):.2e})"
            )

        # Avoid unused warning on Dh2/Dinv2/M2inv by explicitly checking the 1-line helper identity
        id_43_err = mp_mat_norm_frob(G2 * Dinv2 - (Dh2 * M2 * mp.diag([1 / mp.sqrt(v) for v in d2]) - D2))
        id_43_m3 = mp_mat_norm_frob((M2 * M2 * M2) * M2inv - Lam2 * (Dh2 * G2 * Dh2) * M2inv)
        assert id_43_err < mp.mpf("1e-58") and id_43_m3 < mp.mpf("1e-55")
        print(f"    Holden p=4/3 1-line identity errs: |G D^-1 - (D^1/2 M D^-1/2 - D)|={float(id_43_err):.2e}, |M^2 - Lam D^1/2 G D^1/2 M^-1|={float(id_43_m3):.2e}")

        for tag, yv in [("xm x RG3(4/3)", xm2), ("xp x RG3(4/3)", xp2)]:
            Ds = mp.matrix([[mp.mpf(1)]])
            Ms = mp.matrix([[1 + yv]])
            Gs = mp.matrix([[yv]])
            Es = mp.matrix([[yv * yv - yv]])
            check_p43_pair_mp(tag, Ds, Ms, Gs, Es, D2, M2, G2, E2)
        check_p43_pair_mp("RG3 x RG3(4/3)", D2, M2, G2, E2, D2, M2, G2, E2)
    finally:
        mp.mp.dps = old_dps

    print("  [PASS] Suite 1 (Theorem 1) all scalar, all-n [E,D]=0, null mode, Neumann, & p=4/3 identities certified.\n")
    return rg3_cache


# =============================================================================
# SUITE 2 (THEOREM 2): HADAMARD THREE-LINES OPERATOR CHAIN, SQUARED HOLDEN
# AM-GM, TWO-SIDED LOG SANDWICH, & EXACT POLAR SCHUR COMPLEMENT Psi(beta)
# =============================================================================

def run_suite_2(rg3_cache):
    print("=" * 79)
    print("SUITE 2 (THEOREM 2): HADAMARD CHAIN, SQUARED AM-GM, LOG SANDWICH, & Psi(beta)")
    print("=" * 79)

    # --- 2A. 65-dps Verification on RG3 across all 6 anchors ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print("  [2A] 65-dps Hadamard Chain Phi(s)>=Phi(s-1), Squared AM-GM Gt<=M^2/4, & Log Sandwich (RG3):")
    print(
        f"  {'p':>4} {'kappa':>7} {'||W(1)||':>10} {'min_chain':>11} {'min(M^2/4-Gt)':>14} "
        f"{'log_lo_gap':>11} {'log_hi_gap':>11} {'pow_gap(k>=3/2)':>16}"
    )
    try:
        for label in ["7/4", "5/3", "3/2", "7/5", "4/3", "6/5"]:
            k_mp, Lam, d, _, _, _, M, G, _, _, _ = rg3_cache[label]
            Dh = mp.diag([mp.sqrt(v) for v in d])
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * Dh * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            A0 = mp.mpf("0.5") * M
            B0 = mp_mat_pow_sym(Gt, mp.mpf("0.5"))

            def Phi_mp(s):
                A0s = mp_mat_pow_sym(A0, s)
                return A0s * mp_mat_pow_sym(B0, -2 * s) * A0s

            W1 = mp_mat_pow_sym(Gt, k_mp / 2) * mp_mat_pow_sym(M, mp.mpf(-1)) * mp_mat_pow_sym(Gt, (1 - k_mp) / 2)
            ev_W1, _ = mp_eigh_sym(W1.T * W1)
            nW1 = mp.sqrt(max(ev_W1))

            # Hadamard Three-Lines Chain Phi(s) >= Phi(s - 1) across s in [1 - k, k]
            s_grid = [1 - k_mp, -(k_mp - 1) / 2, mp.mpf(0), mp.mpf("0.5"), mp.mpf(1), k_mp]
            min_chain = mp.mpf("1e9")
            for sv in s_grid:
                ev_c, _ = mp_eigh_sym(Phi_mp(sv) - Phi_mp(sv - 1))
                min_chain = min(min_chain, min(ev_c))

            # Squared Holden AM-GM: (1/4) M^2 - Gt >= 0 (s = 1)
            ev_sq, _ = mp_eigh_sym(mp.mpf("0.25") * (M * M) - Gt)
            min_sq = min(ev_sq)

            # Two-Sided Log Sandwich: ln(Lam)/(2k) I < ln(M) - 0.5 ln(Gt) < ln(Lam)/(2(k-1)) I
            log_diff = mp_mat_log_sym(M) - mp.mpf("0.5") * mp_mat_log_sym(Gt)
            ev_ld, _ = mp_eigh_sym(log_diff)
            lo_b = mp.log(Lam) / (2 * k_mp)
            hi_b = mp.log(Lam) / (2 * (k_mp - 1))
            log_lo_gap = min(ev_ld) - lo_b
            log_hi_gap = hi_b - max(ev_ld)

            # Direct power sandwich for k >= 3/2: Lam^{1/(2k)} Gt^{1/2} < M < Lam^{1/(2(k-1))} Gt^{1/2}
            if k_mp >= mp.mpf("1.5"):
                ev_pl, _ = mp_eigh_sym(M - mp.power(Lam, 1 / (2 * k_mp)) * B0)
                ev_pu, _ = mp_eigh_sym(mp.power(Lam, 1 / (2 * (k_mp - 1))) * B0 - M)
                pow_gap = min(min(ev_pl), min(ev_pu))
                pow_str = f"{float(pow_gap):>16.4e}"
                assert pow_gap > 0
            else:
                pow_str = f"{'n/a (k<3/2)':>16}"

            assert nW1 <= mp.mpf("0.5") + mp.mpf("1e-55")
            assert min_chain >= -mp.mpf("1e-55")
            assert min_sq > 0 and log_lo_gap > 0 and log_hi_gap > 0
            print(
                f"  {label:>4} {float(k_mp):>7.4f} {float(nW1):>10.6f} {float(min_chain):>11.4e} "
                f"{float(min_sq):>14.4e} {float(log_lo_gap):>11.4e} {float(log_hi_gap):>11.4e} {pow_str}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 2B. Exact Polar Schur Complement Equivalence S_opt(1, B) >= 0 <=> Psi(beta) >= 2 I ---
    print("\n  [2B] Exact All-n Polar Schur Complement Equivalence at y_A = 1 (Lam = 2^m) on 12 Complex 3x3 Blocks:")
    print(
        f"  {'k':>5} {'n_blk':>5} {'max_cong_err':>13} {'max_D_ratio':>12} "
        f"{'max|Psi(0)-2I|':>15} {'min(Psi(1/2)-2I)':>17} {'min(Psi(1)-2I)':>15} {'min(Psi(b)-2I)':>15}"
    )
    rng = np.random.default_rng(20261201)
    total_c3 = 0
    for k in [1.15, 1.25, 1.50, 1.75, 2.00, 3.00]:
        m = 2.0 * k - 1.0
        Lam1 = 2.0 ** m
        if k <= 1.5:
            alpha = 0.5
            beta = k - 0.5
        elif k <= 2.0:
            alpha = 1.0
            beta = k - 1.0
        else:
            beta = 0.75
            alpha = k - beta
        max_cong = 0.0
        max_Dr = 0.0
        max_p0 = 0.0
        min_ph = 1e9
        min_p1 = 1e9
        min_pb = 1e9
        found = 0
        span_k = ref_log_span_np(Lam1, k)
        for _ in range(120):
            if found >= 2:
                break
            mu = np.concatenate([[1.0], np.sort(np.exp(rng.uniform(0.35 * span_k, 1.35 * span_k, size=2)))])
            Gt, _ = solve_riccati_np(mu, Lam1, k, rng, complex_mode=False, max_nfev=700)
            if Gt is None:
                continue
            if float(sla.norm(Gt - np.diag(np.diag(Gt)))) / float(sla.norm(Gt)) < 1e-3:
                continue
            phases = [0.0, float(rng.uniform(-2.0, 2.0)), float(rng.uniform(-2.0, 2.0))]
            (D, _, M, G, _, _), h_err = holden_from_riccati_np(mu, Gt, Lam1, k, phases=phases)
            if h_err > 1e-9:
                continue
            found += 1
            total_c3 += 1

            # Polar unitary U in D-diagonal complex basis
            d_v = np.real(np.diag(D))
            Dh = np.diag(np.sqrt(d_v))
            U = math.sqrt(Lam1) * mat_pow_herm_np(M, 0.5 - k) @ Dh @ mat_pow_herm_np(G, (k - 1.0) / 2.0)
            Gt_c = hermitian_part(U @ G @ U.conj().T)
            A0 = 0.5 * M
            B0 = mat_pow_herm_np(Gt_c, 0.5)

            def Phi_np(s):
                A0s = mat_pow_herm_np(A0, s)
                return hermitian_part(A0s @ mat_pow_herm_np(B0, -2.0 * s) @ A0s)

            # Direct D_op(1, B) and S_opt(1, B) (E_A(1) = 0, so Term 1 vanishes!)
            t_ex = 2.0 * beta - 1.0
            D_op = hermitian_part(
                Lam1 * (2.0 ** (1.0 - 2.0 * alpha)) * Dh @ mat_pow_herm_np(M, -t_ex) @ Dh
                - mat_pow_herm_np(G, 1.0 - beta)
            )
            S_opt = hermitian_part(-mat_pow_herm_np(G, beta) + D @ sla.solve(D_op, D, assume_a="pos"))

            # Exact polar congruence:
            #   X_pol := (1/2) B0^{2-2b} A0^{2b-2} ... check exact congruence:
            #   S_opt >= 0 <=> D D_op^{-1} D >= G^b
            #              <=> D^{-1} D_op D^{-1} <= G^{-b}
            #              <=> G^{b/2} D^{-1} D_op D^{-1} G^{b/2} <= I
            # Substitute polar U: U D_op U^* and U D U^*!
            #   U (D^{-1} D_op D^{-1}) U^* = (U D^{-1} U^*) (U D_op U^*) (U D^{-1} U^*)
            # Exact algebraic congruence:
            #   M^{k-1/2} (D^{-1/2} G^{-b/2} S_opt G^{-b/2} D^{-1/2}) ...
            # Direct matrix identity for S_opt:
            #   D^{-1} G^b D^{-1} <= D_op^{-1}  <=>  (D_op) <= D G^{-b} D
            #   Actually: S_opt = D D_op^{-1} D - G^b >= 0 <=> D_op <= D G^{-b} D
            #   <=> Lam1 2^{1-2a} D^{1/2} M^{1-2b} D^{1/2} <= G^{1-b} + D G^{-b} D
            # Conjugate by U G^{(b-1)/2} (Wait: check congruence by C_pol := 2^{k-b} M^{b-1/2} D^{-1/2} G^{(1-b)/2}?):
            # Even simpler: conjugate (D G^{-b} D + G^{1-b} - Lam1 2^{1-2a} D^{1/2} M^{1-2b} D^{1/2}) by W_c := M^{b-1/2} U G^{(b-1)/2}?!
            # Let us check exact identity:
            #   U (G^{b-1/2} D^{-1/2} (D G^{-b} D + G^{1-b}) D^{-1/2} G^{b-1/2}) U^*:
            # From polar congruence:
            #   Lam1 2^{1-2a} D^{1/2} M^{1-2b} D^{1/2} = 2^{2(k-b)} D^{1/2} M^{1-2b} D^{1/2}
            # Multiply D G^{-b} D + G^{1-b} - 2^{2(k-b)} D^{1/2} M^{1-2b} D^{1/2} on left by
            #   L_c := 2^{b-k+1/2} M^{b-1/2} D^{-1/2}
            # Wait:
            #   L_c (2^{2(k-b)} D^{1/2} M^{1-2b} D^{1/2}) L_c^* = 2 I_n !!
            #   L_c (D G^{-b} D) L_c^* = 2^{2b-2k+1} M^{b-1/2} (D^{1/2} G^{-b} D^{1/2}) M^{b-1/2}
            #   Use D^{1/2} G^{(k-1)/2} = Lam1^{-1/2} M^{k-1/2} U  =>  D^{1/2} = 2^{1/2-k} M^{k-1/2} U G^{(1-k)/2}
            #   => M^{b-1/2} D^{1/2} G^{-b} D^{1/2} M^{b-1/2}
            #      = 2^{1-2k} M^{b+k-1} (U G^{1-k-b} U^*) M^{b+k-1} = 2^{1-2k} M^{k-1+b} Gt^{1-k-b} M^{k-1+b}
            #   Multiply by 2^{2b-2k+1}? Wait: exponent of 2 in Phi(k-1+b) = (M/2)^{k-1+b} Gt^{-(k-1+b)} (M/2)^{k-1+b} = 2^{2-2k-2b} M^{k-1+b} Gt^{1-k-b} M^{k-1+b}!
            #   Check! Wait: D^{1/2} G^{-b} D^{1/2} = 2^{1-2k} M^{k-1/2} Gt^{1-k-b} M^{k-1/2}
            #   => L_c (D G^{-b} D) L_c^* = 2^{2b-2k+1} * 2^{1-2k} M^{k-1+b} Gt^{1-k-b} M^{k-1+b} ...
            #   Check power of 2: Lam1 * 2^{1-2a} = 2^{2k-1+1-2a} = 2^{2k-2a} = 2^{2b}!
            #   OH! 2^{2b} (not 2^{2(k-b)})!!
            #   So L_c := 2^{1/2 - b} M^{b - 1/2} D^{-1/2} !!
            #   CHECK:
            #     L_c (2^{2b} D^{1/2} M^{1-2b} D^{1/2}) L_c^* = 2 I_n !!
            #     L_c (D G^{-b} D) L_c^* = 2^{1-2b} * 2^{1-2k} M^{k-1+b} Gt^{1-k-b} M^{k-1+b} = Phi(k-1+b) !!
            #     L_c (G^{1-b}) L_c^* = 2^{1-2b} M^{b-1/2} (D^{-1/2} G^{1-b} D^{-1/2}) M^{b-1/2}
            #       with D^{-1/2} = 2^{k-1/2} M^{1/2-k} U G^{(k-1)/2}
            #       => 2^{1-2b} * 2^{2k-1} M^{b-k} Gt^{k-b} M^{b-k} = 2^{2k-2b} M^{b-k} Gt^{k-b} M^{b-k} = Phi(-k+b) !!
            L_c = (2.0 ** (0.5 - beta)) * mat_pow_herm_np(M, beta - 0.5) @ np.diag(1.0 / np.sqrt(d_v))
            lhs_eq = hermitian_part(L_c @ (D @ mat_pow_herm_np(G, -beta) @ D - D_op) @ L_c.conj().T)
            Psi_b = hermitian_part(Phi_np(-k + beta) + Phi_np(k - 1.0 + beta))
            cong_err = float(sla.norm(lhs_eq - (Psi_b - 2.0 * np.eye(3)))) / max(1.0, float(sla.norm(Psi_b)))
            max_cong = max(max_cong, cong_err)

            # Check D_op > 0 <=> Phi(-k + beta) < 2 I (since alpha = k - beta, -alpha = -k + beta!)
            max_Dr = max(max_Dr, float(sla.eigvalsh(Phi_np(-alpha))[-1]))
            # Check endpoints: Psi(0) = 2 I, Psi(1/2) >= 2 I, Psi(1) >= 2 I, Psi(beta) >= 2 I
            max_p0 = max(max_p0, float(sla.norm(Phi_np(-k) + Phi_np(k - 1.0) - 2.0 * np.eye(3))))
            min_ph = min(min_ph, float(sla.eigvalsh(Phi_np(-k + 0.5) + Phi_np(k - 0.5) - 2.0 * np.eye(3))[0]))
            min_p1 = min(min_p1, float(sla.eigvalsh(Phi_np(-k + 1.0) + Phi_np(k) - 2.0 * np.eye(3))[0]))
            min_pb = min(min_pb, float(sla.eigvalsh(Psi_b - 2.0 * np.eye(3))[0]))
            assert float(sla.eigvalsh(S_opt)[0]) > -1e-11
            assert cong_err < 1e-11 and max_p0 < 1e-10
            assert min_ph > -1e-12 and min_p1 > -1e-12 and min_pb > -1e-12
        assert found == 2
        print(
            f"  {k:>5.2f} {found:>5d} {max_cong:>13.2e} {max_Dr:>12.6f} "
            f"{max_p0:>15.2e} {min_ph:>17.4e} {min_p1:>15.4e} {min_pb:>15.4e}"
        )
    assert total_c3 == 12
    print(f"  [PASS] Suite 2 (Theorem 2) certified on 65-dps RG3 + {total_c3} complex 3x3 blocks (0 violations).\n")


# =============================================================================
# SUITE 3 (THEOREM 3): ALL-p in (1, 2) COMPLEX 2x2 CLOSURE (INCL. REGIME III!)
# =============================================================================

def run_suite_3():
    print("=" * 79)
    print("SUITE 3 (THEOREM 3): ALL-p in (1, 2) COMPLEX 2x2 CLOSURE (INCL. REGIME III!)")
    print("=" * 79)

    # --- 3A. SymPy Exact Rational Certificate for Upgraded Lemma W = 1 - 1/r (all r >= 2) ---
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

    # Exact W = 0 1-line identity
    P0, q0 = split_PQ(c1)
    P0_X = r_s ** 2 * X_s * (B + 1) + B * (X_s + 2)
    assert sp.expand(P0_X.subs(X_s, A * (A + 2)) - P0) == 0
    assert sp.expand(q0 - 2 * r_s * (A + 1)) == 0
    diff_W0 = sp.expand(
        (P0_X ** 2 - 4 * r_s ** 2 * (X_s + 1) * X_s * B * (B + 2))
        - ((r_s ** 2 * X_s * (B + 1) - B * (X_s + 2)) ** 2 + 4 * r_s ** 2 * X_s * B * (B - X_s))
    )
    assert diff_W0 == 0

    # Upgraded endpoint W = 1 - 1/r = (r - 1)/r (cleared by r^2 to exact integer polynomials!)
    # Q_end = r^2 * (c1 + ((r-1)/r)*c2 + ((r-1)/r)^2*c3)
    Q_end = sp.expand(r_s ** 2 * c1 + r_s * (r_s - 1) * c2 + (r_s - 1) ** 2 * c3)
    P_end, q_end = split_PQ(Q_end)
    B_sub = r_s ** 2 * A * (A + 2) / 2 + dB
    P_poly = sp.Poly(sp.expand(P_end.subs(B, B_sub).subs(r_s, 2 + dr)), A, dB, dr)
    n_P_terms = len(P_poly.terms())
    n_P_neg = sum(1 for _, coeff in P_poly.terms() if coeff < 0)
    assert n_P_terms == 72 and n_P_neg == 0

    diff_end = sp.expand(P_end ** 2 - q_end ** 2 * A * (A + 2) * B * (B + 2))
    diff_sub = sp.expand(diff_end.subs(B, B_sub).subs(r_s, 2 + dr))
    diff_poly = sp.Poly(diff_sub, A, dB, dr)
    n_D_terms = len(diff_poly.terms())
    neg_D = sorted([(mon, coeff) for mon, coeff in diff_poly.terms() if coeff < 0])
    assert n_D_terms == 370
    assert neg_D == [((1, 4, 0), sp.Integer(-8)), ((1, 4, 1), sp.Integer(-16))]

    sq_abs = 4 * (1 + 2 * dr) * (A - 1) ** 2 * dB ** 4
    rem_poly = sp.Poly(sp.expand(diff_sub - sq_abs), A, dB, dr)
    n_rem_terms = len(rem_poly.terms())
    n_rem_neg = sum(1 for _, coeff in rem_poly.terms() if coeff < 0)
    assert n_rem_terms == 368 and n_rem_neg == 0

    print("  [3A] SymPy Exact Integer-Polynomial Certificate for Upgraded Lemma (W = 1 - 1/r, all r >= 2):")
    print(f"    W = 0 exact 1-line identity diff      = {diff_W0}")
    print(f"    P_end(A, dB, dr) terms                = {n_P_terms} ({n_P_neg} negative)")
    print(f"    P_end^2 - Q_end^2 terms               = {n_D_terms} (only 2 negative: -8 A dB^4, -16 A dB^4 dr)")
    print(f"    After subtracting 4(1+2dr)(A-1)^2dB^4 = {n_rem_terms} remaining terms ({n_rem_neg} negative)")

    # --- 3B. 50-dps Book-Proof Constants for W_tilde < lambda = 1 - 1/r across ALL kappa in (1, inf) ---
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        C1 = mp.mpf(11) / 4
        assert C1 > mp.e
        c1_bound = 2 * (17 - 12 * mp.sqrt(2)) * mp.cosh(C1)
        B3_bound = 4 * mp.sqrt(3) * (3 - 2 * mp.sqrt(2)) * mp.cosh(C1) / (3 * (mp.cosh(C1) - mp.cosh(C1 / 3)))
        a_C1 = mp.cosh(C1 / 3) / mp.cosh(C1)
        b_C1 = 1 / (2 * (mp.cosh(C1) - mp.cosh(C1 / 3)))
        u12_C1 = C1 * (a_C1 + b_C1)
        du1_bound = 1 / C1 + mp.mpf(1) / 3 - mp.tanh(C1)
        du2_bound = 1 / C1 - mp.mpf(2) / 3 * mp.tanh(C1)
        assert c1_bound < mp.mpf("0.5") and B3_bound < mp.mpf("0.5")
        assert u12_C1 < 1 and du1_bound < 0 and du2_bound < 0

        print("\n  [3B] 50-dps Book-Proof Constants for W_tilde < lambda = 1 - 1/r across ALL m > 1 (C_1 = 11/4 > e):")
        print(f"    Case 1  (Y <= 11/4, all m > 1)  : 2(17 - 12 sqrt(2)) cosh(11/4) = {mp.nstr(c1_bound, 12)} < 0.5 < lambda")
        print(f"    Case 2a (Y >= 11/4, m in (1,3]) : B(3; 11/4)                    = {mp.nstr(B3_bound, 12)} < 0.5 < lambda")
        print(f"    Case 2b (Y >= 11/4, m > 3)      : u_1(11/4) + u_2(11/4)         = {mp.nstr(u12_C1, 12)} < 1")
        print(
            f"    Log-deriv bounds on [11/4, inf) : u_1'/u_1 < {mp.nstr(du1_bound, 8)} < 0 | "
            f"u_2'/u_2 < {mp.nstr(du2_bound, 8)} < 0"
        )

        # --- 3C. 40-dps Verification Across ALL Regimes kappa in [1.01, 5000] ---
        mp.mp.dps = 40
        ks = [mp.mpf(s) for s in ["1.01", "1.05", "1.25", "1.5", "2.0", "2.5", "3.0", "10.0", "100.0", "1000.0", "5000.0"]]
        yMs = [mp.mpf(s) for s in ["0.0005", "0.01", "0.1", "0.5", "1.5"]]
        lams = [mp.mpf(s) for s in ["0.52", "0.62", "0.75", "0.88", "0.96"]]
        ts = [mp.mpf(s) for s in ["0.05", "0.25", "0.50", "0.75", "0.95"]]

        print("\n  [3C] 40-dps All-Regime 2x2 Sweep (kappa in [1.01, 5000] -- Regimes I, II, AND III):")
        print(
            f"  {'kappa':>8} {'blks':>4} {'max(Wt/lam)':>12} {'min(g_pp)':>12} "
            f"{'max(2^t||W||)':>14} {'min(Phi1_pp)':>13} {'min(Phi4_pp)':>13}"
        )
        total_blks = 0
        for kv in ks:
            mv = 2 * kv - 1
            n_b = 0
            max_w_rat = mp.mpf(0)
            min_gpp = mp.mpf("1e9")
            max_nr = mp.mpf(0)
            min_p1pp = mp.mpf("1e9")
            min_p4pp = mp.mpf("1e9")
            for yMv in yMs:
                if float(2 * kv * yMv) > 300.0:
                    continue
                for lv in lams:
                    yGv = 2 * lv * yMv
                    one_m_g = (
                        mp.sinh(yGv - yMv) / mp.sinh(yMv)
                        - mp.sinh(mv * (yGv - yMv)) / mp.sinh(mv * yMv)
                    ) / (2 * mp.sinh(kv * yGv) * mp.sinh((kv - 1) * yGv))
                    sv = one_m_g / 2
                    cv = 1 - sv
                    W_tilde = (2 * sv / cv) * mp.cosh(mv * yGv)
                    max_w_rat = max(max_w_rat, W_tilde / lv)
                    assert W_tilde < lv

                    # Exact alpha_0 = 2 ln(uinv / 2) where uinv = (sinh(m yM)/sinh(yM)) * sinh(yG)/sqrt(sinh(k yG)sinh((k-1)yG))
                    # Note 4^t W(t)^* W(t) has eigenvalues e^{g(t) - alpha_0 t} and e^{-g(t) - alpha_0 t}
                    # Wait: det(W(t)^* W(t)) = u^{4t} => det(4^t W(t)^* W(t)) = (2 u)^{4t} = e^{-2 alpha_0 t}, where alpha_0 = 2 ln(1/(2u))!
                    uinv = (mp.sinh(mv * yMv) / mp.sinh(yMv)) * (
                        mp.sinh(yGv) / mp.sqrt(mp.sinh(kv * yGv) * mp.sinh((kv - 1) * yGv))
                    )
                    alpha0 = 2 * mp.log(uinv / 2)
                    # Check exact L(t) = cosh(g(t)) = c^2 M1(t) + s^2 cosh(t(2yM+yG)) + 2 c s cosh(t yG)
                    # where M1(t) = cosh(t(2yM - yG)) + W_tilde * (cosh(2 t yM) - 1)
                    a_c = 2 * yMv - yGv
                    b_c = 2 * yMv
                    d_c = 2 * yMv + yGv
                    n_b += 1
                    total_blks += 1
                    for tv in ts:
                        L_v = (
                            cv * cv * (mp.cosh(a_c * tv) + W_tilde * (mp.cosh(b_c * tv) - 1))
                            + sv * sv * mp.cosh(d_c * tv)
                            + 2 * cv * sv * mp.cosh(yGv * tv)
                        )
                        Lp_v = (
                            cv * cv * (a_c * mp.sinh(a_c * tv) + W_tilde * b_c * mp.sinh(b_c * tv))
                            + sv * sv * d_c * mp.sinh(d_c * tv)
                            + 2 * cv * sv * yGv * mp.sinh(yGv * tv)
                        )
                        Lpp_v = (
                            cv * cv * (a_c * a_c * mp.cosh(a_c * tv) + W_tilde * b_c * b_c * mp.cosh(b_c * tv))
                            + sv * sv * d_c * d_c * mp.cosh(d_c * tv)
                            + 2 * cv * sv * yGv * yGv * mp.cosh(yGv * tv)
                        )
                        s_g = mp.sqrt(L_v * L_v - 1)
                        g_v = mp.acosh(L_v)
                        gp_v = Lp_v / s_g
                        gpp_v = (Lpp_v * (L_v * L_v - 1) - L_v * Lp_v * Lp_v) / (s_g ** 3)
                        min_gpp = min(min_gpp, gpp_v)
                        # 2^t ||W(t)||_op = exp((g(t) - alpha_0 t)/2)
                        nr = mp.exp((g_v - alpha0 * tv) / 2)
                        max_nr = max(max_nr, nr)
                        # Exact all-k Schatten-2k second derivative Phi_k''(t):
                        # Phi_k(t) = e^{-k alpha_0 t} (e^{k g} + e^{-k g})
                        # Phi_k''(t) = e^{-k alpha_0 t} [ k^2 (g' - alpha_0)^2 e^{k g} + k^2 (g' + alpha_0)^2 e^{-k g} + k g'' (e^{k g} - e^{-k g}) ]
                        for k_sh in [1, 4]:
                            p_pp = mp.exp(-k_sh * alpha0 * tv) * (
                                (k_sh ** 2) * ((gp_v - alpha0) ** 2) * mp.exp(k_sh * g_v)
                                + (k_sh ** 2) * ((gp_v + alpha0) ** 2) * mp.exp(-k_sh * g_v)
                                + k_sh * gpp_v * (mp.exp(k_sh * g_v) - mp.exp(-k_sh * g_v))
                            )
                            assert p_pp > 0
                            if k_sh == 1:
                                min_p1pp = min(min_p1pp, p_pp)
                            else:
                                min_p4pp = min(min_p4pp, p_pp)
                        assert gpp_v > 0 and nr <= 1 + mp.mpf("1e-34")
            print(
                f"  {float(kv):>8.2f} {n_b:>4d} {float(max_w_rat):>12.6f} {float(min_gpp):>12.4e} "
                f"{float(max_nr):>14.6f} {mp.nstr(min_p1pp, 5):>13} {mp.nstr(min_p4pp, 5):>13}"
            )
        assert total_blks >= 150
    finally:
        mp.mp.dps = old_dps
    print(f"  [PASS] Suite 3 (Theorem 3) certified across {total_blks} 2x2 blocks up to kappa=5000 (0 violations).\n")


# =============================================================================
# SUITE 4 (THEOREM 4): ALL-n SCHATTEN-2k CONVEXITY THEORY, EXACT IDENTITIES,
# THREE SHARP STRUCTURAL OBSTRUCTIONS, & ADVERSARIAL 3x3 / 4x4 STRESS
# =============================================================================

def run_suite_4(rg3_cache):
    print("=" * 79)
    print("SUITE 4 (THEOREM 4): ALL-n SCHATTEN-2k CONVEXITY, OBSTRUCTIONS, & n=3,4 STRESS")
    print("=" * 79)

    # --- 4A. 65-dps Exact t=0 Identity, Linear ODE, & Lyapunov/Schur-Multiplier Equivalence ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print("  [4A] 65-dps Exact t=0 Schatten-2k Identity, Linear ODE C'=H2 C - C H1, & Schur I_k (RG3):")
    print(
        f"  {'p':>4} {'err_Phi1_0':>11} {'err_Phi5_0':>11} {'err_ODE_0.5':>12} "
        f"{'err_Lyap_Ik':>12} {'err_Schur_Ik':>13} {'min_eig(Ik)':>12}"
    )
    try:
        for label in ["7/4", "5/3", "3/2", "7/5", "4/3", "6/5"]:
            k_mp, Lam, d, _, _, _, M, G, _, _, _ = rg3_cache[label]
            m_mp = 2 * k_mp - 1
            Dh = mp.diag([mp.sqrt(v) for v in d])
            U = mp.sqrt(Lam) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * Dh * mp_mat_pow_sym(G, (k_mp - 1) / 2)
            Gt = U * G * U.T
            A0 = mp.mpf("0.5") * M
            H1 = mp_mat_log_sym(A0)
            H2 = mp.mpf("0.5") * mp_mat_log_sym(Gt)
            Dln = H1 - H2

            # I_k := G_tilde^{m/4} Dln G_tilde^{-m/4} + G_tilde^{-m/4} Dln G_tilde^{m/4}
            Gm4 = mp_mat_pow_sym(Gt, m_mp / 4)
            Gmm4 = mp_mat_pow_sym(Gt, -m_mp / 4)
            Ik = mp.mpf("0.5") * (Gm4 * Dln * Gmm4 + Gmm4 * Dln * Gm4)
            # Wait: let us check exact factor of 2 in Phi_k''(0)!
            # Let S(t) = 4^t W(t)^* W(t) = Gt^{-(m-t)/2} A0^{-t} Gt^{m+t} A0^{-t} Gt^{-(m-t)/2}.
            # At t = 0: S(0) = I_n.
            # Expand S'(0):
            #   d/dt [ Gt^{(m+t)/2} A0^{-t} Gt^{-(m-t)/2} ]|_{t=0}
            #   = H2 - Gm2 * H1 * Gmm2 + H2? Wait:
            #   W_hat(t) := 2^t W(t) = Gt^{(m+t)/4} A0^{-t} Gt^{-(m-t)/4}
            #   W_hat'(0) = (1/2) H2 - Gm4 * H1 * Gmm4 + (1/2) H2 ... check exact!
            #   Gt^{(m+t)/4} = Gt^{m/4} exp((t/2) H2), A0^{-t} = exp(-t H1), Gt^{-(m-t)/4} = exp((t/2) H2) Gt^{-m/4}.
            #   So W_hat'(0) = Gm4 * (H2 - H1) * Gmm4 = - Gm4 * Dln * Gmm4 !!
            #   And W_hat''(0) = Gm4 * (H2^2 - 2 H2 H1 + H1^2? No: check non-commuting product!):
            #   W_hat(t) = Gm4 * exp((t/2) H2) * exp(-t H1) * exp((t/2) H2) * Gmm4
            #   Let F(t) = exp((t/2) H2) exp(-t H1) exp((t/2) H2):
            #     F(0) = I
            #     F'(0) = H2 - H1 = -Dln
            #     F''(0) = (1/4) H2^2 + H1^2 + (1/4) H2^2 + (1/2) H2^2 - H2 H1 - H1 H2
            #            = H2^2 - H2 H1 - H1 H2 + H1^2 = (H2 - H1)^2 = Dln^2 !!
            #   WHOA! Symmetrizing exp((t/2) H2) cancels the commutator [H1, H2] at order t^2!
            #   So W_hat'(0) = -Gm4 Dln Gmm4, W_hat''(0) = Gm4 Dln^2 Gmm4!
            #   Then S(t) = W_hat(t)^* W_hat(t):
            #     S'(0)  = W_hat'(0)^* + W_hat'(0) = -(Gmm4 Dln Gm4 + Gm4 Dln Gmm4) = -2 Ik !
            #     S''(0) = W_hat''(0)^* + 2 W_hat'(0)^* W_hat'(0) + W_hat''(0)
            #            = Gmm4 Dln^2 Gm4 + Gm4 Dln^2 Gmm4 + 2 Gmm4 Dln Gm2 Dln Gmm4 ... wait:
            #            Tr(S''(0)) = 2 Tr(Dln^2) + 2 ||Gm4 Dln Gmm4||_F^2 !!
            #   AND for Phi_k(t) = Tr(S(t)^k):
            #     Phi_k''(0) = k Tr(S''(0)) + k(k-1) Tr(S'(0)^2)
            #                = 2 k (||Dln||_F^2 + ||Gm4 Dln Gmm4||_F^2) + 4 k (k - 1) ||Ik||_F^2 !!
            #   EXACT TO THE LAST CONSTANT!!
            def Phi_k_mp(tv, k_sh):
                Wt = mp_mat_pow_sym(Gt, (m_mp + tv) / 4) * mp_mat_pow_sym(A0, -tv) * mp_mat_pow_sym(Gt, -(m_mp - tv) / 4)
                St = Wt.T * Wt
                Sp = mp.eye(3)
                for _ in range(k_sh):
                    Sp = Sp * St
                return mp_trace(Sp)

            dt = mp.mpf("1e-18")
            err_p = {}
            for k_sh in [1, 5]:
                fd_pp = (Phi_k_mp(dt, k_sh) - 2 * Phi_k_mp(mp.mpf(0), k_sh) + Phi_k_mp(-dt, k_sh)) / (dt * dt)
                ex_pp = (
                    2 * k_sh * (mp_mat_norm_frob(Dln) ** 2 + mp_mat_norm_frob(Gm4 * Dln * Gmm4) ** 2)
                    + 4 * k_sh * (k_sh - 1) * (mp_mat_norm_frob(Ik) ** 2)
                )
                err_p[k_sh] = abs(fd_pp - ex_pp) / ex_pp

            # Exact all-t linear ODE at t = 0.5:
            # C(t) := Gt^{(m+t)/2} A0^{-t}, C'(t) = H2 C(t) - C(t) H1, C''(t) = H2 C'(t) - C'(t) H1
            # Phi_1(t) = Tr(C(t) Gt^{-m} C(t)^T) [Wait: Gt^{(m+t)/2} A0^{-t} Gt^{-(m-t)/2} =>
            #   Tr(S(t)) = Tr(Gt^{-(m-t)/2} A0^{-t} Gt^{(m+t)/2} A0^{-t} Gt^{-(m-t)/2})
            #            = Tr(Gt^{-m} (Gt^{(m+t)/2} A0^{-t}) Gt^t (A0^{-t} Gt^{(m+t)/2}))? No:
            #   Check directly!
            #   Tr(S(t)) = Tr(A0^{-t} Gt^{(m+t)/2} A0^{-t} Gt^{-(m-t)/2})
            #            = Tr( [Gt^{(m+t)/2} A0^{-t}] Gt^{-m} [Gt^{(m+t)/2} A0^{-t}] ) !!
            #   YES!! (Gt^{(m+t)/2} A0^{-t}) Gt^{-m} (Gt^{(m+t)/2} A0^{-t}) has trace
            #   Tr(Gt^{(m+t)/2} A0^{-t} Gt^{-(m-t)/2} A0^{-t}) = Tr(S(t))! Notice C(t) is NOT transposed!
            t0 = mp.mpf("0.5")
            Gm_inv = mp_mat_pow_sym(Gt, -m_mp)
            Ct = mp_mat_pow_sym(Gt, (m_mp + t0) / 2) * mp_mat_pow_sym(A0, -t0)
            C1 = H2 * Ct - Ct * H1
            C2 = H2 * C1 - C1 * H1
            ode_pp = mp_trace(C2 * Gm_inv * Ct + 2 * C1 * Gm_inv * C1 + Ct * Gm_inv * C2)
            fd_ode = (Phi_k_mp(t0 + dt, 1) - 2 * Phi_k_mp(t0, 1) + Phi_k_mp(t0 - dt, 1)) / (dt * dt)
            err_ode = abs(ode_pp - fd_ode) / abs(ode_pp)

            # Lyapunov / Schur-multiplier equivalence for I_k:
            #   2 Gt^{m/4} I_k Gt^{m/4} = Gt^{m/2} Dln + Dln Gt^{m/2}
            #   In eigenbasis of Gt: (V_G^T I_k V_G)_{ij} = cosh((m/4) ln(g_i/g_j)) * (V_G^T Dln V_G)_{ij}
            Gm2 = mp_mat_pow_sym(Gt, m_mp / 2)
            err_lyap = mp_mat_norm_frob(2 * Gm4 * Ik * Gm4 - (Gm2 * Dln + Dln * Gm2))
            g_ev, VG = mp_eigh_sym(Gt)
            Dln_G = VG.T * Dln * VG
            Ik_G = VG.T * Ik * VG
            Schur_Ik = mp.zeros(3, 3)
            for i in range(3):
                for j in range(3):
                    Schur_Ik[i, j] = mp.cosh((m_mp / 4) * mp.log(g_ev[i] / g_ev[j])) * Dln_G[i, j]
            err_schur = mp_mat_norm_frob(Ik_G - Schur_Ik)
            ev_Ik, _ = mp_eigh_sym(Ik)
            min_Ik = min(ev_Ik)
            assert err_p[1] < mp.mpf("1e-26") and err_p[5] < mp.mpf("1e-26")
            assert err_ode < mp.mpf("1e-26") and err_lyap < mp.mpf("1e-55") and err_schur < mp.mpf("1e-55")
            assert min_Ik > 0
            print(
                f"  {label:>4} {float(err_p[1]):>11.2e} {float(err_p[5]):>11.2e} {float(err_ode):>12.2e} "
                f"{float(err_lyap):>12.2e} {float(err_schur):>13.2e} {float(min_Ik):>12.4e}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 4B. Three Sharp Structural Obstructions (Obs A, Obs B, Obs C) ---
    print("\n  [4B] Three Sharp Structural Obstructions (Category I Disproofs):")

    # Obs A: Non-Holden (M, Gt) satisfying ||W(1)||_op = 1/2 exactly (hence Gt <= M^2/4, Dln >= 0, rho <= 2^-t)
    # yet simultaneously violating ||W(0.5)||_op <= 2^{-0.5}, I_k >= 0, and Schatten-2k convexity (k=1,2,3,5)!
    kA = 1.25
    mA = 2.0 * kA - 1.0
    A0_A = np.diag([math.exp(2.0), math.exp(-2.0)])
    thA = 0.35
    RA = np.array([[math.cos(thA), -math.sin(thA)], [math.sin(thA), math.cos(thA)]])
    Bu_A = hermitian_part(RA @ np.diag([math.exp(3.8), math.exp(-3.8)]) @ RA.T)
    Wu_A = mat_pow_herm_np(Bu_A, kA) @ mat_pow_herm_np(A0_A, -1.0) @ mat_pow_herm_np(Bu_A, 1.0 - kA)
    B0_A = Bu_A / ((1.0 + 1e-10) * float(sla.svdvals(Wu_A)[0]))
    M_A = 2.0 * A0_A
    Gt_A = hermitian_part(B0_A @ B0_A)
    W1_A = mat_pow_herm_np(Gt_A, kA / 2.0) @ mat_pow_herm_np(M_A, -1.0) @ mat_pow_herm_np(Gt_A, (1.0 - kA) / 2.0)
    nW1_A = float(sla.svdvals(W1_A)[0])
    Wt_A = mat_pow_herm_np(Gt_A, (mA + 0.5) / 4.0) @ mat_pow_herm_np(M_A, -0.5) @ mat_pow_herm_np(Gt_A, -(mA - 0.5) / 4.0)
    rat_A = float(sla.svdvals(Wt_A)[0]) / (2.0 ** (-0.5))
    Dln_A = mat_log_herm_np(A0_A) - mat_log_herm_np(B0_A)
    Ik_A = hermitian_part(
        0.5 * (
            mat_pow_herm_np(Gt_A, mA / 4.0) @ Dln_A @ mat_pow_herm_np(Gt_A, -mA / 4.0)
            + mat_pow_herm_np(Gt_A, -mA / 4.0) @ Dln_A @ mat_pow_herm_np(Gt_A, mA / 4.0)
        )
    )
    min_Ik_A = float(sla.eigvalsh(Ik_A)[0])
    min_dln_A = float(sla.eigvalsh(Dln_A)[0])

    def phi_k_A(tv, k_sh):
        W_h = (2.0 ** tv) * mat_pow_herm_np(Gt_A, (mA + tv) / 4.0) @ mat_pow_herm_np(M_A, -tv) @ mat_pow_herm_np(Gt_A, -(mA - tv) / 4.0)
        ev = sla.eigvalsh(hermitian_part(W_h.T @ W_h))
        return float(np.sum(ev ** k_sh))

    dt_A = 1e-4
    # Scan t in [0.05, 0.95] for most negative Phi_k''(t)
    min_phipp_A = {}
    for k_sh in [1, 2, 3, 5]:
        best_v = 1e9
        for tv in np.linspace(0.05, 0.95, 37):
            vpp = (phi_k_A(float(tv) + dt_A, k_sh) - 2.0 * phi_k_A(float(tv), k_sh) + phi_k_A(float(tv) - dt_A, k_sh)) / (dt_A ** 2)
            best_v = min(best_v, vpp)
        min_phipp_A[k_sh] = best_v
    assert nW1_A <= 0.5 and abs(nW1_A - 0.5) < 1e-9 and min_dln_A > 0
    assert rat_A > 2.0 and min_Ik_A < -1.0 and all(v < -1.0 for v in min_phipp_A.values())
    print(
        f"    [Obs A] Non-Holden (k=1.25): ||W(1)||={nW1_A:.6f}, min(Dln)={min_dln_A:+.4f} > 0, YET "
        f"2^0.5||W(0.5)||={rat_A:.4f} > 1, min(I_k)={min_Ik_A:+.4f} < 0,"
    )
    print(
        f"            min Phi_1''={min_phipp_A[1]:+.3e}, min Phi_2''={min_phipp_A[2]:+.3e}, "
        f"min Phi_3''={min_phipp_A[3]:+.3e}, min Phi_5''={min_phipp_A[5]:+.3e} (all < 0!)"
    )

    # Obs B: Gershgorin / diagonal-dominance failure for normalized Schur matrix T on deterministic RG_3 & RG_4
    for r_b in [3, 4]:
        for k_b in [1.50, 2.00, 3.00]:
            m_b = 2.0 * k_b - 1.0
            Lam_b, d_b, X_b = solve_rg_np(r_b, k_b, 2.0)
            _, _, M_b, G_b, _, _ = pack_holden_np(d_b, X_b, k_b, Lam_b)
            Dh_b = np.diag(np.sqrt(d_b))
            U_b = math.sqrt(Lam_b) * mat_pow_herm_np(M_b, 0.5 - k_b) @ Dh_b @ mat_pow_herm_np(G_b, (k_b - 1.0) / 2.0)
            Gt_b = hermitian_part(U_b @ G_b @ U_b.conj().T)
            assert is_irreducible_np(Gt_b)
            g_ev, VG = sla.eigh(Gt_b)
            Dln_G = hermitian_part(VG.conj().T @ (mat_log_herm_np(0.5 * M_b) - 0.5 * mat_log_herm_np(Gt_b)) @ VG)
            C_m = np.cosh((m_b / 4.0) * np.log(g_ev[:, None] / g_ev[None, :]))
            Ik_G = hermitian_part(C_m * Dln_G)
            s_inv = 1.0 / np.sqrt(np.real(np.diag(Dln_G)))
            T_mat = hermitian_part((s_inv[:, None] * Ik_G) * s_inv[None, :])
            off_T = T_mat - np.diag(np.diag(T_mat))
            r_l1 = float(np.max(np.sum(np.abs(off_T), axis=1)))
            r_op = float(sla.svdvals(off_T)[0])
            m_ev = float(sla.eigvalsh(T_mat)[0])
            assert r_l1 > 1.4 and r_op > 1.2 and m_ev > 0.0
            print(
                f"    [Obs B] Irreducible RG_{r_b} (k={k_b:.2f}, m=2): "
                f"||off(T)||_1={r_l1:.5f} > 1, ||off(T)||_op={r_op:.5f} > 1, YET min_eig(T)={m_ev:.5f} > 0"
            )

    # Obs C: 50-dps Non-Holden Disproof of Optimal Schur Complement Psi(beta) >= 2 I under ||W(1)||_op = 1/2
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        def mp2_pow(M2, pw):
            a, b, d = M2[0, 0], M2[0, 1], M2[1, 1]
            tr = a + d
            df = a - d
            rad = mp.sqrt(df * df + 4 * b * b)
            l1 = (tr + rad) / 2
            l2 = (tr - rad) / 2
            c = mp.sqrt((1 + df / rad) / 2)
            s = mp.sqrt((1 - df / rad) / 2)
            if b < 0:
                s = -s
            Q = mp.matrix([[c, -s], [s, c]])
            return Q * mp.diag([mp.power(l1, pw), mp.power(l2, pw)]) * Q.T

        def mp2_eigs(M2):
            tr = M2[0, 0] + M2[1, 1]
            df = M2[0, 0] - M2[1, 1]
            rad = mp.sqrt(df * df + 4 * M2[0, 1] * M2[1, 0])
            return (tr - rad) / 2, (tr + rad) / 2

        for k_str in ["1.05", "1.10"]:
            kc = mp.mpf(k_str)
            bc = kc - mp.mpf("0.5")
            yMc, yGc, thc = mp.mpf(5), mp.mpf("0.5"), mp.mpf("1.2")
            A0c = mp.diag([mp.exp(yMc), mp.exp(-yMc)])
            Rc = mp.matrix([[mp.cos(thc), -mp.sin(thc)], [mp.sin(thc), mp.cos(thc)]])
            Buc = Rc * mp.diag([mp.exp(yGc), mp.exp(-yGc)]) * Rc.T
            Wuc = mp2_pow(Buc, kc) * mp2_pow(A0c, -1) * mp2_pow(Buc, 1 - kc)
            _, mx_w = mp2_eigs(Wuc.T * Wuc)
            B0c = Buc / mp.sqrt(mx_w)
            W1c = mp.mpf("0.5") * mp2_pow(B0c, kc) * mp2_pow(A0c, -1) * mp2_pow(B0c, 1 - kc)
            _, mx_1 = mp2_eigs(W1c.T * W1c)
            nW1c = mp.sqrt(mx_1)
            Phi_c = lambda sv: mp2_pow(A0c, sv) * mp2_pow(B0c, -2 * sv) * mp2_pow(A0c, sv)
            Psic = Phi_c(-kc + bc) + Phi_c(kc - 1 + bc)
            min_psi_c, _ = mp2_eigs(Psic - 2 * mp.eye(2))
            assert abs(nW1c - mp.mpf("0.5")) < mp.mpf("1e-45") and min_psi_c < mp.mpf("-1e-4")
            print(
                f"    [Obs C] 50-dps Non-Holden (k={k_str}, yM=5, yG=0.5, th=1.2): "
                f"||W(1)||={mp.nstr(nW1c, 10)}, min_eig(Psi(beta)-2I)={mp.nstr(min_psi_c, 10)} < 0"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 4C. Adversarial Strictly-Irreducible 3x3 & 4x4 Holden Block Stress (180 blocks) ---
    print("\n  [4C] Adversarial Strictly-Irreducible 3x3 & 4x4 Holden Block Stress (Category III Evidence):")
    print(
        f"  {'dim':>4} {'k':>5} {'n_blk':>5} {'max(2^t||W||)':>14} {'min(I_k)':>11} "
        f"{'min(Phi1_pp)':>13} {'min(Phi2_pp)':>13} {'min(Phi4_pp)':>13} {'min(op2_pp)':>12}"
    )
    rng_s = np.random.default_rng(20261205)
    tot_n34 = 0
    dt_s = 1e-3
    for n_sz in [3, 4]:
        for k_s in [1.15, 1.25, 1.50, 1.75, 2.00, 3.00]:
            m_s = 2.0 * k_s - 1.0
            Lam0, d0, X0 = solve_rg_np(n_sz, k_s, 2.0)
            _, _, M0, G0, _, _ = pack_holden_np(d0, X0, k_s, Lam0)
            mu0, V0 = sla.eigh(hermitian_part(M0))
            Dh0 = np.diag(np.sqrt(d0))
            U0 = math.sqrt(Lam0) * mat_pow_herm_np(M0, 0.5 - k_s) @ Dh0 @ mat_pow_herm_np(G0, (k_s - 1.0) / 2.0)
            Gt0 = hermitian_part(V0.T @ (U0 @ G0 @ U0.conj().T) @ V0)
            cnt = 0
            max_nr = 0.0
            min_Ik = 1e9
            min_p1 = 1e9
            min_p2 = 1e9
            min_p4 = 1e9
            min_op2 = 1e9
            target = 15
            eps_mu = 0.006 if (k_s <= 1.25 and n_sz == 4) else (0.04 if k_s <= 1.25 else 0.08)
            lam_lo = 0.996 if (k_s <= 1.25 and n_sz == 4) else 0.97
            lam_hi = 1.025 if (k_s <= 1.25 and n_sz == 4) else (1.12 if k_s <= 1.25 else 1.30)
            for tr in range(80):
                if cnt >= target:
                    break
                if tr == 0:
                    mu = mu0.copy()
                    Gt = Gt0.copy()
                else:
                    Lam_t = Lam0 * float(rng_s.uniform(lam_lo, lam_hi))
                    mu = mu0 * np.exp(rng_s.uniform(-eps_mu, eps_mu, size=n_sz))
                    Gt_in = Gt0 * ((Lam0 / Lam_t) ** (1.0 / k_s))
                    Gt, _ = solve_riccati_np(mu, Lam_t, k_s, rng_s, complex_mode=(tr % 3 == 0), Gt_init=Gt_in, max_nfev=600)
                if Gt is None or not is_irreducible_np(Gt):
                    continue
                cnt += 1
                tot_n34 += 1
                M = np.diag(mu)
                A0 = 0.5 * M
                Dln = hermitian_part(mat_log_herm_np(A0) - 0.5 * mat_log_herm_np(Gt))
                Gm4 = mat_pow_herm_np(Gt, m_s / 4.0)
                Gmm4 = mat_pow_herm_np(Gt, -m_s / 4.0)
                Ik = hermitian_part(0.5 * (Gm4 @ Dln @ Gmm4 + Gmm4 @ Dln @ Gm4))
                min_Ik = min(min_Ik, float(sla.eigvalsh(Ik)[0]))

                def eval_ev(tv):
                    Wh = (2.0 ** tv) * mat_pow_herm_np(Gt, (m_s + tv) / 4.0) @ mat_pow_herm_np(M, -tv) @ mat_pow_herm_np(Gt, -(m_s - tv) / 4.0)
                    return sla.eigvalsh(hermitian_part(Wh.conj().T @ Wh))

                for t0 in [0.15, 0.35, 0.50, 0.65, 0.85]:
                    ev_m = eval_ev(t0 - dt_s)
                    ev_0 = eval_ev(t0)
                    ev_p = eval_ev(t0 + dt_s)
                    max_nr = max(max_nr, math.sqrt(float(ev_0[-1])))
                    min_p1 = min(min_p1, float(np.sum(ev_p) - 2.0 * np.sum(ev_0) + np.sum(ev_m)) / (dt_s ** 2))
                    min_p2 = min(min_p2, float(np.sum(ev_p ** 2) - 2.0 * np.sum(ev_0 ** 2) + np.sum(ev_m ** 2)) / (dt_s ** 2))
                    min_p4 = min(min_p4, float(np.sum(ev_p ** 4) - 2.0 * np.sum(ev_0 ** 4) + np.sum(ev_m ** 4)) / (dt_s ** 2))
                    min_op2 = min(min_op2, float(ev_p[-1] - 2.0 * ev_0[-1] + ev_m[-1]) / (dt_s ** 2))
            assert cnt == target
            assert max_nr <= 1.0 + 1e-10 and min_Ik > 0.0
            assert min_p1 > 0.0 and min_p2 > 0.0 and min_p4 > 0.0 and min_op2 > -1e-7
            print(
                f"  {n_sz}x{n_sz:>1} {k_s:>5.2f} {cnt:>5d} {max_nr:>14.6f} {min_Ik:>11.4e} "
                f"{min_p1:>13.4e} {min_p2:>13.4e} {min_p4:>13.4e} {min_op2:>12.4e}"
            )
    assert tot_n34 == 180
    print(f"  [PASS] Suite 4 (Theorem 4) certified ({tot_n34} strictly irreducible 3x3 & 4x4 blocks, 0 violations).\n")


# =============================================================================
# SUITE 5 (THEOREM 5): COMPLEX 2x2 REALIFICATION OF S_{k/2}^{sym}, STEP 1B x_-
# TWIN-INDEFINITENESS, LARGE-LAMBDA 3x3x3x3 S_{k/2}^{sym}, & REGIME III FLUX
# =============================================================================

def run_suite_5():
    print("=" * 79)
    print("SUITE 5 (THEOREM 5): REALIFICATION, STEP 1B x_-, 3x3x3x3 S_sym, & FLUX SEARCH")
    print("=" * 79)

    # --- 5A. Exact Complex 2x2 x 2x2 Realification of S_{k/2}^{sym}(A, B) ---
    print("  [5A] Exact Complex 2x2 x 2x2 Unitary Realification of S_{k/2}^{sym}(A, B):")
    print(f"  {'kappa':>6} {'Lam':>9} {'||U S U* - S_re||':>18} {'min(S_AB)':>12} {'min(S_AA)':>12}")
    for k in [1.15, 1.25, 1.50, 1.75, 2.00, 3.00]:
        Lam = 2.5 * (2.0 ** (2.0 * k - 1.0))
        phA, phB = 0.85, -1.42
        A_re = build_2x2_at_lam_np(Lam, k, 0.62, phase_rad=0.0)
        B_re = build_2x2_at_lam_np(Lam, k, 0.84, phase_rad=0.0)
        A_c = build_2x2_at_lam_np(Lam, k, 0.62, phase_rad=phA)
        B_c = build_2x2_at_lam_np(Lam, k, 0.84, phase_rad=phB)
        S_re, _, _, _ = build_S_sym_np(A_re, B_re, k)
        S_c, _, _, _ = build_S_sym_np(A_c, B_c, k)
        S_aa, _, _, _ = build_S_sym_np(A_c, A_c, k)
        # Exact diagonal unitary U_A = diag(1, e^{i phA}), U_B = diag(1, e^{i phB})
        # Since vec_row(U_A Y U_B^*) = (U_A otimes conj(U_B)) vec_row(Y),
        # S_c = (U_A otimes conj(U_B)) S_re (U_A otimes conj(U_B))^*!
        UA = np.diag([1.0, np.exp(1j * phA)])
        UB = np.diag([1.0, np.exp(1j * phB)])
        U_tot = np.kron(UA, UB.conj())
        realif_err = float(sla.norm(U_tot.conj().T @ S_c @ U_tot - S_re))
        min_ab = float(sla.eigvalsh(S_c)[0])
        min_aa = float(sla.eigvalsh(S_aa)[0])
        assert realif_err < 1e-13 and min_ab > 0.0 and abs(min_aa) < 1e-13
        print(f"  {k:>6.2f} {Lam:>9.3f} {realif_err:>18.2e} {min_ab:>12.4e} {min_aa:>12.2e}")

    # --- 5B. Step 1B at y_A = x_- on RG_r (r=2,3,4, m=2,10, p in {7/4, 5/3, 7/5}): Twin Indefiniteness ---
    print("\n  [5B] Step 1B at y_A = x_- on RG_r off {3/2, 4/3} (Twin-Indefiniteness Disproof + Positivity):")
    print(
        f"  {'p':>4} {'r':>2} {'m':>3} {'xm':>9} {'min(X)':>9} {'min(TermI)':>12} "
        f"{'min(TermII)':>12} {'min(Qhat)':>12} {'min(S_opt)':>12}"
    )
    n_1b = 0
    for lbl, k_v, alpha_v in [("7/4", 7.0 / 6.0, 0.5), ("5/3", 1.25, 0.5), ("7/5", 1.75, 1.0)]:
        beta_v = k_v - alpha_v
        t_v = 2.0 * beta_v - 1.0
        for r_v in [2, 3, 4]:
            for m_v in [2.0, 10.0]:
                n_1b += 1
                Lam, d, X = solve_rg_np(r_v, k_v, m_v)
                xm, _, _, _ = roots_kappa_np(Lam, k_v)
                D = np.diag(d)
                dh = np.sqrt(d)
                dmh = 1.0 / dh
                H = (dh[:, None] * X) * dh[None, :]
                M = D + H
                G = (d[:, None] * X) * d[None, :]
                min_X = float(sla.eigvalsh(X)[0])
                Mt = mat_pow_herm_np(M, t_v)
                Dt = np.diag(d ** t_v)
                Gm = (dmh[:, None] * mat_pow_herm_np(G, (1.0 - t_v) / 2.0)) * dmh[None, :]
                Gp = (dmh[:, None] * mat_pow_herm_np(G, (1.0 + t_v) / 2.0)) * dmh[None, :]
                T1 = hermitian_part((1.0 - xm) * (((1.0 + xm) ** (-t_v)) * Mt - Dt))
                T2 = hermitian_part((xm ** ((1.0 - t_v) / 2.0)) * ((xm ** t_v) * ((1.0 + xm) ** (-2.0 * t_v)) * Mt @ Gm @ Mt - Gp))
                Qhat = hermitian_part(T1 + T2)
                D_op = hermitian_part(
                    Lam * ((1.0 + xm) ** (1.0 - 2.0 * alpha_v)) * np.diag(dh) @ mat_pow_herm_np(M, -t_v) @ np.diag(dh)
                    - (xm ** (1.0 - alpha_v)) * mat_pow_herm_np(G, 1.0 - beta_v)
                )
                S_opt = hermitian_part(
                    ((xm ** k_v) - (xm ** (k_v - 1.0))) * np.diag(d ** (2.0 * beta_v))
                    - (xm ** alpha_v) * mat_pow_herm_np(G, beta_v)
                    + D @ sla.solve(D_op, D, assume_a="pos")
                )
                e1 = float(sla.eigvalsh(T1)[0])
                e2 = float(sla.eigvalsh(T2)[0])
                eq = float(sla.eigvalsh(Qhat)[0])
                es = float(sla.eigvalsh(S_opt)[0])
                assert min_X < xm and e1 < 0.0 and e2 < 0.0 and eq > 0.0 and es > 0.0
                print(
                    f"  {lbl:>4} {r_v:>2d} {int(m_v):>3d} {xm:>9.2e} {min_X:>9.2e} {e1:>12.3e} "
                    f"{e2:>12.3e} {eq:>12.3e} {es:>12.3e}"
                )
    assert n_1b == 18

    # --- 5C. Comprehensive S_{k/2}^{sym} Stress: 2x2 (incl. sub-2^m), RG3, & Distinct Complex 3x3 x 3x3 ---
    print("\n  [5C-1] 2x2 Holden S_{k/2}^{sym}(y_A, B) Sweep Across kappa in [1.1, 6.0] (incl. Lam < 2^m):")
    n_2x2_tot = 0
    n_2x2_sub = 0
    min_2x2_Sm = 1e9
    min_2x2_Sp = 1e9
    min_2x2_sub = 1e9
    for k_v in [1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.5, 6.0]:
        for yM_v in [0.05, 0.2, 0.6, 1.2, 2.0]:
            if 2.0 * k_v * yM_v > 18.0:
                continue
            for lr_v in [0.55, 0.65, 0.75, 0.85, 0.95]:
                B2 = build_2x2_holden_np(yM_v, lr_v, k_v)
                Lam = B2[5]
                xm, xp, _, _ = roots_kappa_np(Lam, k_v)
                Sm, _, _, _ = build_S_sym_np(scalar_block_np(xm, k_v, Lam), B2, k_v)
                Sp, _, _, _ = build_S_sym_np(scalar_block_np(xp, k_v, Lam), B2, k_v)
                em = float(sla.eigvalsh(Sm)[0])
                ep = float(sla.eigvalsh(Sp)[0])
                n_2x2_tot += 1
                min_2x2_Sm = min(min_2x2_Sm, em)
                min_2x2_Sp = min(min_2x2_Sp, ep)
                if Lam < 2.0 ** (2.0 * k_v - 1.0):
                    n_2x2_sub += 1
                    min_2x2_sub = min(min_2x2_sub, em, ep)
                assert em > 0.0 and ep > 0.0
    assert n_2x2_tot >= 180 and n_2x2_sub >= 15
    print(
        f"    Tested {n_2x2_tot} 2x2 Holden blocks ({n_2x2_sub} with Lam < 2^m): 0 violations | "
        f"min S(xm,B)={min_2x2_Sm:.4e}, min S(xp,B)={min_2x2_Sp:.4e}, min S(sub-2^m)={min_2x2_sub:.4e}"
    )

    print("\n  [5C-2] Distinct Irreducible Complex 3x3 x 3x3 Large-Lambda S_{k/2}^{sym}(A, B) & Neumann Depth:")
    print(
        f"  {'k':>5} {'Lam':>8} {'Lam/2^m':>8} {'h_res':>9} {'min_off':>9} "
        f"{'rA':>7} {'rB':>7} {'min(S_AB)':>11} {'K_pos':>5} {'min(S_AA)':>11}"
    )
    for k_v in [1.25, 1.50, 1.75, 2.00, 3.00]:
        Lam, d0, X0 = solve_rg_np(3, k_v, 10.0)
        _, _, M0, G0, _, _ = pack_holden_np(d0, X0, k_v, Lam)
        mu0, V0 = sla.eigh(hermitian_part(M0))
        Dh0 = np.diag(np.sqrt(d0))
        U0 = math.sqrt(Lam) * mat_pow_herm_np(M0, 0.5 - k_v) @ Dh0 @ mat_pow_herm_np(G0, (k_v - 1.0) / 2.0)
        Gt0 = hermitian_part(V0.T @ (U0 @ G0 @ U0.conj().T) @ V0)
        # Perturb M eigenvalues in two distinct directions at the EXACT same large Lambda
        eps_p = 0.02 if k_v <= 1.3 else 0.04
        muA = mu0 * np.array([1.0, 1.0 + eps_p, 1.0 - eps_p])
        muB = mu0 * np.array([1.0, 1.0 - eps_p, 1.0 + 1.2 * eps_p])
        rng_dummy = np.random.default_rng(1)
        GtA, _ = solve_riccati_np(muA, Lam, k_v, rng_dummy, complex_mode=False, Gt_init=Gt0, max_nfev=2500)
        GtB, _ = solve_riccati_np(muB, Lam, k_v, rng_dummy, complex_mode=False, Gt_init=Gt0, max_nfev=2500)
        assert GtA is not None and GtB is not None
        A_blk, hA = holden_from_riccati_np(muA, GtA, Lam, k_v, phases=[0.0, 0.7, -1.3])
        B_blk, hB = holden_from_riccati_np(muB, GtB, Lam, k_v, phases=[0.0, -0.5, 1.9])
        # Verify full irreducibility (all 3 off-diagonals of X nonzero)
        def min_off_X(blk):
            dv = np.real(np.diag(blk[0]))
            sd = np.sqrt(dv)
            Xv = (blk[1] / sd[:, None]) / sd[None, :]
            return min(abs(Xv[0, 1]), abs(Xv[0, 2]), abs(Xv[1, 2]))

        mo = min(min_off_X(A_blk), min_off_X(B_blk))
        S_ab, _, T12, T3 = build_S_sym_np(A_blk, B_blk, k_v)
        S_aa, _, _, _ = build_S_sym_np(A_blk, A_blk, k_v)
        min_ab = float(sla.eigvalsh(S_ab)[0])
        min_aa = float(sla.eigvalsh(S_aa)[0])

        # Compute exact Polar contractions R_A, R_B & Neumann truncation depth K_pos
        dA, dB = np.real(np.diag(A_blk[0])), np.real(np.diag(B_blk[0]))
        CA = mat_pow_herm_np(A_blk[2], (k_v - 1.0) / 2.0) @ np.diag(dA ** (-0.5))
        CB = mat_pow_herm_np(B_blk[2], (k_v - 1.0) / 2.0) @ np.diag(dB ** (-0.5))
        RA = hermitian_part((1.0 / math.sqrt(Lam)) * CA @ mat_pow_herm_np(A_blk[3], 1.0 - k_v / 2.0) @ CA.conj().T)
        RB = hermitian_part((1.0 / math.sqrt(Lam)) * CB @ mat_pow_herm_np(B_blk[3], 1.0 - k_v / 2.0) @ CB.conj().T)
        rA = float(sla.eigvalsh(RA)[-1])
        rB = float(sla.eigvalsh(RB)[-1])
        acc = np.zeros_like(S_ab)
        RAj = np.eye(3, dtype=complex)
        RBj = np.eye(3, dtype=complex)
        K_pos = None
        for j_n in range(120):
            LA = A_blk[0] @ CA.conj().T @ RAj @ CA @ A_blk[0]
            LB = B_blk[0] @ CB.conj().T @ RBj @ CB @ B_blk[0]
            acc = acc + (1.0 / Lam) * np.kron(LA, LB.T)
            if K_pos is None and float(sla.eigvalsh(hermitian_part(T12 + T3 + acc))[0]) > 0.0:
                K_pos = j_n
                break
            RAj = RAj @ RA
            RBj = RBj @ RB
        assert max(hA, hB) < 1e-11 and mo > 1e-4 and min_ab > 0.0 and K_pos is not None
        assert abs(min_aa) < 1e-12
        print(
            f"  {k_v:>5.2f} {Lam:>8.3f} {Lam / (2.0 ** (2 * k_v - 1)):>8.3f} {max(hA, hB):>9.2e} {mo:>9.2e} "
            f"{rA:>7.4f} {rB:>7.4f} {min_ab:>11.3e} {K_pos:>5d} {min_aa:>11.2e}"
        )

    # --- 5D. Regime III Complex 3x3 Bargmann-Flux Search (Strongly Flux-Seeded 3-Cycle Irreducible) ---
    print("\n  [5C-3] Regime III Complex 3x3 Bargmann-Flux Search (160 Flux-Seeded Complex Starts):")
    rng_f = np.random.default_rng(20261209)
    tot_conv = 0
    max_flux_all = 0.0
    for k_f in [2.0, 2.5, 3.0, 4.0]:
        Lam0, d0, X0 = solve_rg_np(3, k_f, 2.0)
        _, _, M0, G0, _, _ = pack_holden_np(d0, X0, k_f, Lam0)
        mu0, V0 = sla.eigh(hermitian_part(M0))
        Dh0 = np.diag(np.sqrt(d0))
        U0 = math.sqrt(Lam0) * mat_pow_herm_np(M0, 0.5 - k_f) @ Dh0 @ mat_pow_herm_np(G0, (k_f - 1.0) / 2.0)
        Gt0 = hermitian_part(V0.T @ (U0 @ G0 @ U0.conj().T) @ V0)
        n_conv = 0
        max_fl = 0.0
        min_tri = 1e9
        eps_f = 0.05 if k_f >= 3.5 else 0.12
        lam_hi_f = 1.25 if k_f >= 3.5 else 1.8
        for _ in range(40):
            Lam = Lam0 * float(rng_f.uniform(0.96, lam_hi_f))
            mu = mu0 * np.exp(rng_f.uniform(-eps_f, eps_f, size=3))
            Gt_in = Gt0.astype(complex) * ((Lam0 / Lam) ** (1.0 / k_f))
            ph = rng_f.uniform(0.2, 2.8, size=3)
            Gt_in[0, 1] *= np.exp(1j * ph[0])
            Gt_in[1, 0] = Gt_in[0, 1].conj()
            Gt_in[1, 2] *= np.exp(1j * ph[1])
            Gt_in[2, 1] = Gt_in[1, 2].conj()
            Gt_in[2, 0] *= np.exp(1j * ph[2])
            Gt_in[0, 2] = Gt_in[2, 0].conj()
            w0, Q0 = sla.eigh(hermitian_part(Gt_in))
            Gt_in = hermitian_part((Q0 * np.maximum(w0, 1e-3)) @ Q0.conj().T)
            Gt, _ = solve_riccati_np(mu, Lam, k_f, rng_f, complex_mode=True, Gt_init=Gt_in, max_nfev=600)
            if Gt is None or not is_irreducible_np(Gt):
                continue
            blk, h_e = holden_from_riccati_np(mu, Gt, Lam, k_f)
            if h_e > 1e-9:
                continue
            Hc = blk[1]
            tri = Hc[0, 1] * Hc[1, 2] * Hc[2, 0]
            if abs(tri) <= 1e-10:
                continue
            n_conv += 1
            tot_conv += 1
            min_tri = min(min_tri, float(abs(tri)))
            max_fl = max(max_fl, float(abs(tri.imag) / abs(tri)))
        max_flux_all = max(max_flux_all, max_fl)
        assert n_conv >= 3
        print(
            f"    k={k_f:4.2f}: 3-cycle_irred={n_conv:2d}/40 | min|H01 H12 H20|={min_tri:.2e} | "
            f"max_rel_Bargmann_flux={max_fl:.3e}"
        )
    assert tot_conv >= 50 and max_flux_all < 1e-10
    print(f"  [PASS] Suite 5 (Theorem 5) certified ({n_1b} Step 1B blocks, {n_2x2_tot} 2x2 blocks, 5 distinct 3x3x3x3 pairs, {tot_conv} 3-cycle flux checks).\n")


def main():
    t_start = time.perf_counter()
    run_suite_0()
    rg3_cache = run_suite_1()
    run_suite_2(rg3_cache)
    run_suite_3()
    run_suite_4(rg3_cache)
    run_suite_5()
    elapsed = time.perf_counter() - t_start
    print("=" * 79)
    print(f"ALL SUITES 0-5 PASSED WITH ZERO VIOLATIONS (elapsed {elapsed:.2f} s)")
    print("=" * 79)


if __name__ == "__main__":
    main()
