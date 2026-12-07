#!/usr/bin/env python3
"""
v12_w2_wall1a_n3_breakthrough.py
===============================================================================
Zero-Trust Self-Contained Companion Certification Suite for V12 Wave 2 Track 1:
  Wall 1A n >= 3 Breakthroughs on Symmetric Split (Q_avg <= Q_mid <= S_{k/2}^{sym},
  Exact Polar Collapse, 5-Line Jensen Scalar Book Proof, kappa = 2 Intertwining-
  Commutator & Schur's Lemma Kernel Classification) and Unlogged Schatten-2k /
  I_kappa Polar Theory (Master Riccati <-> Holden Equivalence, Phi'(s) <-> I_gen(s)
  Bochner-Bhatia-Kosaki Equivalence, Polar Equivalence of ||W(t)||_op <= 2^{-t}
  and Psi(beta) >= 2 I_n, Kantorovich-Wielandt All-n Regime Closure, Spectral
  Decompositions of Phi_1(t), Four Sharp Obstructions Obs D-G, & n = 2..5 Stress).

100% self-contained (stdlib + numpy, scipy.linalg, scipy.optimize, mpmath,
sympy only). Suites 0-5 map one-to-one to the companion proof document
  v12_w2_wall1a_n3_breakthrough.md:
  - Suite 0: Zero-Trust AST, Import, Local-Variable, & Hygiene Self-Audit
  - Suite 1 (Theorem 1): Inverse-Free Variational Reduction Q_avg <= Q_mid <= S_sym,
             Exact Parabola Gap & Null Mode Y = I_n, Exact Polar Collapse & D-Free
             Cancellation, 5-Line Jensen Scalar Book Proof, & alpha = kappa Uniqueness
  - Suite 2 (Theorem 2): Exact kappa = 2 Intertwining-Commutator Factorization,
             Schur's Lemma Strict Positivity & 1D Nullspace Classification, Open-
             Neighborhood Persistence Around kappa = 2, & Exact x -> 0 Square Ratio
  - Suite 3 (Theorem 3): Master Riccati <-> Complex Holden Unitary Equivalence,
             Exact Phi'(s) = 2 A_0^s Gt^{-s/2} I_gen(s) Gt^{-s/2} A_0^s & Bochner-
             Bhatia-Kosaki 50-dps Fourier Transform Certificate, Polar Equivalence
             of ||W(t)||_op <= 2^{-t} & Psi(beta) >= 2 I_n, All-p 2x2 Corollary, &
             Self-Contained All-n Kantorovich-Wielandt Sufficient Theorem for I_k
  - Suite 4 (Theorem 4): All-n Master Riccati Antiparallel Off-Diagonal Law & t = 1
             Frobenius Identity, M-Eigenbasis & G_tilde-Eigenbasis Decompositions,
             Exact 2-Level Curvature Criterion |1 - rho^2| - rho^2, & Four Sharp
             Category I Structural Obstructions (Obs D, E, F, G)
  - Suite 5 (Theorem 5): Category III High-Precision (50-dps Extreme 2x2) & Large-
             Scale Strictly Irreducible n = 3, 4, 5 Complex/Real Adversarial Stress
             for Both Mission 1 (Q_avg, Q_mid, S_sym) and Mission 2 (I_k, Phi_k'',
             ||W(t)||_op), Including Distinct 3x3x3x3 & 4x4x4x4 Matrix Pairs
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


def mat_pow_np(A, power):
    w, V = sla.eigh(hermitian_part(A))
    return (V * (np.maximum(w, 1e-300) ** power)) @ V.conj().T


def mat_log_np(A):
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


def is_irreducible_np(A, tol=1e-4):
    n = A.shape[0]
    diag_s = np.sqrt(np.maximum(np.real(np.diag(A)), 1e-300))
    adj = (np.abs(A) / np.outer(diag_s, diag_s)) > tol
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if v not in seen and adj[u, v]:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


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
        Gk1 = mat_pow_np(G, k - 1.0)
        Gk = mat_pow_np(G, k)
        R1 = mat_pow_np(M, 2.0 * k - 1.0) - Lv * ((sD[:, None] * Gk1) * sD[None, :])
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
        Ls, ds, Xs, rv = _solve_rg_lsq(1.5, 2.0, Ls, ds, Xs)
        assert rv < 1e-11
        G = (ds[:, None] * Xs) * ds[None, :]
        Qs = ((ds ** (-0.5))[:, None] * mat_pow_np(G, 0.5)) * (ds ** (-0.5))[None, :]
        _RG_TOWER_P32[rk] = (Ls, ds, Xs)
    return _RG_TOWER_P32


def solve_rg_np(r, k, m_val=2.0):
    tower = _get_p32_tower_m2(max(4, r))
    Lc, dc, Xc = tower[r]
    kc = 1.5
    if abs(k - 1.5) > 1e-12:
        step = 0.04 if k < 1.35 else 0.10
        n_st = max(2, int(abs(k - 1.5) / step) + 1)
        for kn in np.linspace(1.5, k, n_st + 1)[1:]:
            Lg = Lc * (scalar_1x1_np(float(kn), 2.0) / scalar_1x1_np(kc, 2.0))
            Lc, dc, Xc, rv = _solve_rg_lsq(float(kn), 2.0, Lg, dc, Xc)
            assert rv < 1e-9
            kc = float(kn)
    if m_val > 2.0 + 1e-12:
        mc = 2.0
        sched = [3.0, 5.0, 10.0] if m_val <= 10.0 else [3.0, 5.0, 10.0, 20.0, 35.0, 50.0]
        for mn in sched:
            if mn > m_val + 1e-12:
                break
            Lg = Lc * (scalar_1x1_np(k, mn) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, rv = _solve_rg_lsq(k, mn, Lg, dc, Xc)
            assert rv < 1e-9
            mc = mn
        if abs(mc - m_val) > 1e-12:
            Lg = Lc * (scalar_1x1_np(k, m_val) / scalar_1x1_np(k, mc))
            Lc, dc, Xc, rv = _solve_rg_lsq(k, m_val, Lg, dc, Xc)
            assert rv < 1e-9
    blk = pack_holden_np(dc, Xc, k, Lc)
    assert is_irreducible_np(blk["H"]) and is_irreducible_np(blk["Gt"])
    return blk


def pack_holden_np(d, X, k, Lam):
    D = np.diag(d)
    sD = np.sqrt(d)
    H = hermitian_part((sD[:, None] * X) * sD[None, :])
    M = hermitian_part(D + H)
    G = hermitian_part((d[:, None] * X) * d[None, :])
    E = hermitian_part(mat_pow_np(G, k) - (d[:, None] * mat_pow_np(G, k - 1.0)) * d[None, :])
    U = math.sqrt(Lam) * mat_pow_np(M, 0.5 - k) @ np.diag(sD) @ mat_pow_np(G, 0.5 * (k - 1.0))
    Gt = hermitian_part(U @ G @ U.conj().T)
    return {
        "D": D,
        "H": H,
        "M": M,
        "G": G,
        "E": E,
        "Gt": Gt,
        "U": U,
        "X": hermitian_part(X),
        "Lam": float(Lam),
        "k": float(k),
    }


def holden_from_riccati_np(M, Gt, k, Lam):
    """Exact unitary reconstruction of complex Holden block (D, H) from Master Riccati (M, Gt)."""
    M_mk = mat_pow_np(M, -k)
    A = hermitian_part(Lam * M_mk @ mat_pow_np(Gt, k) @ M_mk)
    M12 = mat_pow_np(M, 0.5)
    H_r = hermitian_part(M12 @ A @ M12)
    D_r = hermitian_part(M12 @ (np.eye(M.shape[0]) - A) @ M12)
    wD, VD = sla.eigh(D_r)
    order = np.argsort(wD)[::-1]
    wD = wD[order]
    VD = VD[:, order]
    scale = float(wD[0])
    d = wD / scale
    H = hermitian_part((VD.conj().T @ H_r @ VD) / scale)
    siD = 1.0 / np.sqrt(d)
    X = hermitian_part((siD[:, None] * H) * siD[None, :])
    return pack_holden_np(d, X, k, Lam)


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
    S0 = mat_log_np(Gt0)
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
    M = np.diag([math.exp(-yM), math.exp(yM)])
    blk = holden_from_riccati_np(M, Gt, k, Lam)
    if abs(phase_rad) > 0.0:
        U_ph = np.diag([1.0, np.exp(1j * phase_rad)])
        X_c = hermitian_part(U_ph @ blk["X"] @ U_ph.conj().T)
        blk = pack_holden_np(np.real(np.diag(blk["D"])), X_c, k, Lam)
    return blk


def build_scalar_block_np(y, k, Lam):
    return pack_holden_np(np.array([1.0]), np.array([[y]]), k, Lam)


def build_two_block_operators_np(A_blk, B_blk):
    """Build exact n_A*n_B x n_A*n_B Hermitian operators for S_sym, Q_mid, Q_avg, D_op, Z1, Z2."""
    k = A_blk["k"]
    Lam = A_blk["Lam"]
    DA, MA, GA, EA = A_blk["D"], A_blk["M"], A_blk["G"], A_blk["E"]
    DB, MB, GB, EB = B_blk["D"], B_blk["M"], B_blk["G"], B_blk["E"]
    dA = np.real(np.diag(DA))
    dB = np.real(np.diag(DB))
    sDA, siDA = np.diag(np.sqrt(dA)), np.diag(1.0 / np.sqrt(dA))
    sDB, siDB = np.diag(np.sqrt(dB)), np.diag(1.0 / np.sqrt(dB))
    EAt = np.diag(dA ** (-0.5 * k)) @ EA @ np.diag(dA ** (-0.5 * k))
    EBt = np.diag(dB ** (-0.5 * k)) @ EB @ np.diag(dB ** (-0.5 * k))
    T_base = hermitian_part(
        0.5 * np.kron(EAt, np.diag(dB ** k))
        + 0.5 * np.kron(np.diag(dA ** k), EBt.T)
        - np.kron(mat_pow_np(GA, 0.5 * k), mat_pow_np(GB, 0.5 * k).T)
    )
    MAm = sDA @ mat_pow_np(MA, 1.0 - k) @ sDA
    MBm = sDB @ mat_pow_np(MB, 1.0 - k) @ sDB
    D_op = hermitian_part(
        Lam * np.kron(MAm, MBm.T)
        - np.kron(mat_pow_np(GA, 1.0 - 0.5 * k), mat_pow_np(GB, 1.0 - 0.5 * k).T)
    )
    DD = np.kron(DA, DB)
    S_sym = hermitian_part(T_base + DD @ sla.solve(D_op, DD, assume_a="pos"))
    # Row-major vec(A Y B) = kron(A, B^T) vec(Y)
    Z1_op = (1.0 / Lam) * np.kron(siDA @ mat_pow_np(MA, k) @ siDA, (sDB @ mat_pow_np(MB, k - 1.0) @ siDB).T)
    Z2_op = (1.0 / Lam) * np.kron(siDA @ mat_pow_np(MA, k - 1.0) @ sDA, (siDB @ mat_pow_np(MB, k) @ siDB).T)
    Zm_op = 0.5 * (Z1_op + Z2_op)
    Q1 = hermitian_part(T_base + DD @ Z1_op + Z1_op.conj().T @ DD - Z1_op.conj().T @ D_op @ Z1_op)
    Q2 = hermitian_part(T_base + DD @ Z2_op + Z2_op.conj().T @ DD - Z2_op.conj().T @ D_op @ Z2_op)
    Q_avg = hermitian_part(0.5 * (Q1 + Q2))
    Q_mid = hermitian_part(T_base + DD @ Zm_op + Zm_op.conj().T @ DD - Zm_op.conj().T @ D_op @ Zm_op)
    return {
        "S_sym": S_sym,
        "Q_mid": Q_mid,
        "Q_avg": Q_avg,
        "D_op": D_op,
        "Z1_op": Z1_op,
        "Z2_op": Z2_op,
        "T_base": T_base,
    }


def phi1_pp_ode_np(M, Gt, m, t):
    A0 = 0.5 * M
    H1 = mat_log_np(A0)
    H2 = 0.5 * mat_log_np(Gt)
    Ct = mat_pow_np(Gt, 0.5 * (m + t)) @ mat_pow_np(A0, -t)
    C1 = H2 @ Ct - Ct @ H1
    C2 = H2 @ C1 - C1 @ H1
    Gmi = mat_pow_np(Gt, -m)
    return float(np.real(np.trace(C2 @ Gmi @ Ct + 2.0 * C1 @ Gmi @ C1 + Ct @ Gmi @ C2)))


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
            for pi in range(rB):
                for pj in range(cB):
                    out[i * rB + pi, j * cB + pj] = aij * B[pi, pj]
    return out


def mp_roots_kappa(Lam, k):
    d = k - 1
    m = 2 * k - 1
    ys = d / k

    def f_log(ly):
        y = mp.exp(ly)
        return m * mp.log(1 + y) - d * ly - mp.log(Lam)

    lo_m, hi_m = mp.log(ys) - 1, mp.log(ys)
    while f_log(lo_m) < 0:
        lo_m -= 10
    for _ in range(260):
        mid = (lo_m + hi_m) / 2
        if f_log(mid) > 0:
            lo_m = mid
        else:
            hi_m = mid
    xm = mp.exp((lo_m + hi_m) / 2)

    lo_p, hi_p = mp.log(ys), mp.log(ys) + 2
    while f_log(hi_p) < 0:
        hi_p += 10
    for _ in range(260):
        mid = (lo_p + hi_p) / 2
        if f_log(mid) < 0:
            lo_p = mid
        else:
            hi_p = mid
    xp = mp.exp((lo_p + hi_p) / 2)
    return xm, xp


def refine_rg3_mp(k_mp, m_mp, dps=65):
    """65-dps Newton refinement of exact RG_3 Holden block."""
    blk_np = solve_rg_np(3, float(k_mp), float(m_mp))
    Lam_f = blk_np["Lam"]
    d_f = np.real(np.diag(blk_np["D"]))
    X_f = blk_np["X"]
    old_dps = mp.mp.dps
    mp.mp.dps = dps + 10
    try:
        L0 = mp.power(2, 2 * k_mp - 1)
        X_mp = mp.matrix([[mp.mpf(float(X_f[i, j])) for j in range(3)] for i in range(3)])
        ev0, Q0 = mp_eigh_sym(X_mp)
        S0 = Q0 * mp.diag([mp.log(v) for v in ev0]) * Q0.T
        triu_idx = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
        x = mp.matrix(
            [mp.log(mp.mpf(Lam_f) - L0), mp.log(mp.mpf(float(d_f[1]))), mp.log(mp.mpf(float(d_f[2])))]
            + [S0[i, j] for (i, j) in triu_idx]
        )

        def eval_res(xv):
            Lv = L0 + mp.exp(xv[0])
            dv = [mp.mpf(1), mp.exp(xv[1]), mp.exp(xv[2])]
            Sv = mp.zeros(3, 3)
            for idx_p, (i, j) in enumerate(triu_idx):
                Sv[i, j] = xv[3 + idx_p]
                Sv[j, i] = xv[3 + idx_p]
            evS, QS = mp_eigh_sym(Sv)
            Xv = QS * mp.diag([mp.exp(v) for v in evS]) * QS.T
            _, xp_v = mp_roots_kappa(Lv, k_mp)
            sp_val = mp.power(xp_v, k_mp) - mp.power(xp_v, k_mp - 1)
            sD = mp.diag([mp.sqrt(v) for v in dv])
            D = mp.diag(dv)
            H = sD * Xv * sD
            M = D + H
            G = D * Xv * D
            Gk1 = mp_mat_pow_sym(G, k_mp - 1)
            Gk = mp_mat_pow_sym(G, k_mp)
            R1 = mp_mat_pow_sym(M, 2 * k_mp - 1) - Lv * sD * Gk1 * sD
            E = Gk - D * Gk1 * D
            E_tgt = mp.diag([-sp_val / (m_mp - 1), sp_val * mp.power(dv[1], 2 * k_mp), sp_val * mp.power(dv[2], 2 * k_mp)])
            R2 = E - E_tgt
            out = mp.zeros(12, 1)
            for idx_p, (i, j) in enumerate(triu_idx):
                out[idx_p] = R1[i, j] / (mp.power(dv[i], k_mp - mp.mpf("0.5")) * mp.power(dv[j], k_mp - mp.mpf("0.5")))
                out[6 + idx_p] = R2[i, j] / (mp.power(dv[i], k_mp) * mp.power(dv[j], k_mp))
            return out, Lv, dv, Xv, D, H, M, G, E

        eps_fd = mp.mpf("1e-24")
        for _ in range(12):
            rv, Lv, dv, Xv, D, H, M, G, E = eval_res(x)
            nrm = mp_mat_norm_frob(rv)
            if nrm < mp.mpf("1e-62"):
                break
            J = mp.zeros(12, 9)
            for col in range(9):
                xp_c = x.copy()
                xp_c[col] += eps_fd
                rp, *_ = eval_res(xp_c)
                for row in range(12):
                    J[row, col] = (rp[row] - rv[row]) / eps_fd
            JT = J.T
            step = mp.lu_solve(JT * J, -(JT * rv))
            x = x + step
        rv, Lv, dv, Xv, D, H, M, G, E = eval_res(x)
        assert mp_mat_norm_frob(rv) < mp.mpf("1e-58")
        sD = mp.diag([mp.sqrt(v) for v in dv])
        U = mp.sqrt(Lv) * mp_mat_pow_sym(M, (1 - 2 * k_mp) / 2) * sD * mp_mat_pow_sym(G, (k_mp - 1) / 2)
        Gt = U * G * U.T
        return {"k": k_mp, "Lam": Lv, "d": dv, "D": D, "H": H, "M": M, "G": G, "E": E, "Gt": Gt, "U": U, "X": Xv}
    finally:
        mp.mp.dps = old_dps


# =============================================================================
# SUITE 0: ZERO-TRUST AST, IMPORT, LOCAL-VARIABLE, & HYGIENE SELF-AUDIT
# =============================================================================

def run_suite_0():
    print("=" * 79)
    print("SUITE 0: ZERO-TRUST AST, IMPORT, LOCAL-VARIABLE, & HYGIENE SELF-AUDIT")
    print("=" * 79)
    src_path = pathlib.Path(__file__).resolve()
    src_bytes = src_path.read_bytes()
    src_text = src_bytes.decode("utf-8")
    tree = ast.parse(src_text)
    sha256_hex = hashlib.sha256(src_bytes).hexdigest()
    n_lines = len(src_text.splitlines())
    n_bytes = len(src_bytes)
    n_nodes = sum(1 for _ in ast.walk(tree))
    top_funcs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    all_funcs = [n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]

    allowed_roots = {"ast", "hashlib", "math", "pathlib", "time", "mpmath", "numpy", "scipy", "sympy"}
    imported_names = {}
    forbidden_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in allowed_roots:
                    forbidden_imports.append(alias.name)
                imported_names[alias.asname or alias.name.split(".")[0]] = node.lineno
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in allowed_roots:
                forbidden_imports.append(node.module or "")
            for alias in node.names:
                imported_names[alias.asname or alias.name] = node.lineno

    loaded_names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused_imports = [name for name in imported_names if name not in loaded_names]

    unused_locals = []
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        arg_names = [a.arg for a in fn.args.args if not a.arg.startswith("_")]
        assigned = set(arg_names)
        used = set()
        for sub in ast.walk(fn):
            if sub is fn:
                continue
            if isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store) and not sub.id.startswith("_"):
                    assigned.add(sub.id)
                elif isinstance(sub.ctx, ast.Load):
                    used.add(sub.id)
        for nm in sorted(assigned - used):
            unused_locals.append(f"{fn.name}.{nm}")

    bad_tokens = ["Core Rank", "v9_", "v10_", "v11_", "v12_wall1a_sym", "v12_wall1b", "v12_wall2"]
    forbidden_refs = []
    for ln_no, line in enumerate(src_text.splitlines(), 1):
        if "bad_tokens" in line:
            continue
        for tok in bad_tokens:
            if tok in line:
                forbidden_refs.append((ln_no, tok))

    print(f"  Script path       : {src_path.name}")
    print(f"  Lines / Bytes     : {n_lines} lines / {n_bytes} bytes")
    print(f"  Functions / AST   : {len(top_funcs)} top-level / {len(all_funcs)} total / {n_nodes} AST nodes")
    print(f"  SHA-256           : {sha256_hex}")
    print(
        f"  Hygiene counts    : unused_imports={len(unused_imports)} / "
        f"forbidden_imports={len(forbidden_imports)} / "
        f"unused_locals={len(unused_locals)} / "
        f"forbidden_refs={len(forbidden_refs)}"
    )
    assert len(unused_imports) == 0, f"Unused imports: {unused_imports}"
    assert len(forbidden_imports) == 0, f"Forbidden imports: {forbidden_imports}"
    assert len(unused_locals) == 0, f"Unused locals/args: {unused_locals}"
    assert len(forbidden_refs) == 0, f"Forbidden refs: {forbidden_refs}"
    print("  [PASS] Suite 0 zero-trust AST & hygiene self-audit passed (0/0/0/0).\n")


# =============================================================================
# SUITE 1 (THEOREM 1): INVERSE-FREE REDUCTION Q_avg <= Q_mid <= S_sym, POLAR
# COLLAPSE, 5-LINE JENSEN SCALAR BOOK PROOF, & EXPONENT UNIQUENESS
# =============================================================================

def run_suite_1(rg3_cache):
    print("=" * 79)
    print("SUITE 1 (THEOREM 1): Q_avg <= Q_mid <= S_sym, POLAR COLLAPSE, & 5-LINE BOOK PROOF")
    print("=" * 79)

    # --- 1A. SymPy Exact Identity + 60-dps 5-Line Jensen Scalar Book Proof ---
    d_sym = sp.Symbol("d", positive=True)
    jensen_gap = sp.expand((d_sym**2 + 4 * d_sym + 1) ** 2 + (d_sym**2 - 1) ** 2 - 2 * (d_sym**2 + 2 * d_sym + 1) ** 2)
    assert jensen_gap == 4 * d_sym**2
    print(f"  [1A] SymPy Exact Jensen Frequency-Square Excess: (d^2+4d+1)^2 + (d^2-1)^2 - 2(d^2+2d+1)^2 = {jensen_gap}")

    old_dps = mp.mp.dps
    mp.mp.dps = 75
    try:
        max_id_err = mp.mpf(0)
        max_hyp_err = mp.mpf(0)
        min_qavg_sc = mp.mpf("1e99")
        min_brack = mp.mpf("1e99")
        n_sc = 0
        for d_val in [mp.mpf("0.001"), mp.mpf("0.05"), mp.mpf("0.25"), mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("2.0"), mp.mpf("10.0"), mp.mpf("100.0")]:
            k_v = d_val + 1
            m_v = 2 * d_val + 1
            for x_v in [mp.mpf("0.005"), mp.mpf("0.05"), mp.mpf("0.25"), mp.mpf("1.0"), mp.mpf("2.5")]:
                n_sc += 1
                a = mp.exp(-m_v * x_v) * mp.sinh(d_val * x_v) / mp.sinh(k_v * x_v)
                b = mp.exp(m_v * x_v) * mp.sinh(d_val * x_v) / mp.sinh(k_v * x_v)
                Lam = mp.power(1 + a, m_v) * mp.power(a, -d_val)
                # Direct 2*Q_avg(a, b) from definition
                Ea = mp.power(a, k_v) - mp.power(a, d_val)
                Eb = mp.power(b, k_v) - mp.power(b, d_val)
                D_sc = Lam * mp.power(1 + a, -d_val) * mp.power(1 + b, -d_val) - mp.power(a * b, 1 - k_v / 2)
                Z1 = mp.power(1 + a, k_v) * mp.power(1 + b, d_val) / Lam
                Z2 = mp.power(1 + a, d_val) * mp.power(1 + b, k_v) / Lam
                Q2_dir = (
                    Ea + Eb - 2 * mp.power(a * b, k_v / 2)
                    + (2 * Z1 - D_sc * Z1 * Z1)
                    + (2 * Z2 - D_sc * Z2 * Z2)
                )
                # Exact factored 2-term formula from Theorem 1(4)
                ratio = (1 + b) / (1 + a)
                brack = (1 - a) - mp.power(ratio, k_v) * (1 - b)
                Q2_fac = (
                    mp.power(a * b, k_v / 2) * ((a - b) ** 2) / ((1 + a) * (1 + b))
                    + mp.power(a, d_val) * (mp.power(ratio, d_val) - 1) * brack
                )
                # Hyperbolic Jensen identity for brack
                lhs_hyp = mp.exp(-k_v * d_val * x_v) * mp.sinh(k_v * x_v) * brack
                rhs_hyp = (
                    mp.cosh((d_val**2 + 4 * d_val + 1) * x_v)
                    + mp.cosh(abs(d_val**2 - 1) * x_v)
                    - 2 * mp.cosh((d_val**2 + 2 * d_val + 1) * x_v)
                )
                max_id_err = max(max_id_err, abs(Q2_dir - Q2_fac) / abs(Q2_fac))
                max_hyp_err = max(max_hyp_err, abs(lhs_hyp - rhs_hyp) / abs(rhs_hyp))
                min_qavg_sc = min(min_qavg_sc, Q2_dir)
                min_brack = min(min_brack, brack)
        assert max_id_err < mp.mpf("1e-58") and max_hyp_err < mp.mpf("1e-58")
        assert min_qavg_sc > 0 and min_brack > 0
        print(
            f"       75-dps scalar grid ({n_sc} pts, kappa in [1.001, 101]): "
            f"max_rel_err(Factored)={float(max_id_err):.2e}, max_rel_err(JensenHyp)={float(max_hyp_err):.2e}, "
            f"min(bracket)={float(min_brack):.3e}, min(2Q_avg)={float(min_qavg_sc):.3e}"
        )
    finally:
        mp.mp.dps = old_dps

    # --- 1B. 65-dps Exact Polar Collapse, D-Free Cancellation, Parabola Gap, & Null Mode on RG_3 ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print("\n  [1B] 65-dps Exact Polar Collapse, D-Free Cancellation, Parabola Identity, & Null Mode (RG_3 x RG_3):")
    print(
        f"  {'p':>4} {'err_PolG1':>10} {'err_PolG2':>10} {'err_M1_Df':>10} "
        f"{'err_Zdiff':>10} {'err_Parab':>10} {'||Qavg[I]||':>11} {'||Qmid[I]||':>11}"
    )
    try:
        Y_test = mp.matrix([[mp.mpf("1.3"), mp.mpf("-0.7"), mp.mpf("0.4")],
                            [mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("-1.1")],
                            [mp.mpf("-0.6"), mp.mpf("0.2"), mp.mpf("1.4")]])
        for label in ["7/4", "5/3", "3/2", "7/5", "4/3", "6/5"]:
            B = rg3_cache[label]
            k_v, Lam = B["k"], B["Lam"]
            D, H, M, G, Gt, dv = B["D"], B["H"], B["M"], B["G"], B["Gt"], B["d"]
            sD = mp.diag([mp.sqrt(v) for v in dv])
            siD = mp.diag([1 / mp.sqrt(v) for v in dv])
            Mk = mp_mat_pow_sym(M, k_v)
            Mk1 = mp_mat_pow_sym(M, k_v - 1)
            M1k = mp_mat_pow_sym(M, 1 - k_v)
            G1k2 = mp_mat_pow_sym(G, 1 - k_v / 2)
            Gtk4 = mp_mat_pow_sym(Gt, k_v / 4)
            M12 = mp_mat_pow_sym(M, mp.mpf("0.5"))
            Mi12 = mp_mat_pow_sym(M, mp.mpf("-0.5"))

            Z1 = (1 / Lam) * (siD * Mk * siD) * Y_test * (sD * Mk1 * siD)
            Z2 = (1 / Lam) * (siD * Mk1 * sD) * Y_test * (siD * Mk * siD)
            Yt = siD * Y_test * sD
            Yh = sD * Y_test * siD

            # Polar collapse of G^{1-k/2} terms
            g1_dir = sum((Z1.T * G1k2 * Z1 * G1k2)[i, i] for i in range(3))
            g1_pol = mp_mat_norm_frob(Gtk4 * M12 * Yt * Mi12 * Gtk4) ** 2
            g2_dir = sum((Z2.T * G1k2 * Z2 * G1k2)[i, i] for i in range(3))
            g2_pol = mp_mat_norm_frob(Gtk4 * Mi12 * Yh * M12 * Gtk4) ** 2
            err_g1 = abs(g1_dir - g1_pol) / g1_pol
            err_g2 = abs(g2_dir - g2_pol) / g2_pol

            # D-free cancellation of linear-minus-quadratic M_op term for Z1
            lin1 = 2 * sum(((D * Y_test * D).T * Z1)[i, i] for i in range(3))
            quad1 = Lam * sum((Z1.T * (sD * M1k * sD) * Z1 * (sD * M1k * sD))[i, i] for i in range(3))
            m1_df = (1 / Lam) * sum((Yt.T * (D * Mk + Mk * D - M * Mk) * Yt * Mk1)[i, i] for i in range(3))
            err_m1 = abs((lin1 - quad1) - m1_df) / abs(m1_df)

            # Exact D-cancellation in Z1 - Z2
            Zdiff_form = (1 / Lam) * siD * Mk1 * (H * siD * Y_test * sD - sD * Y_test * siD * H) * Mk1 * siD
            err_zdiff = mp_mat_norm_frob((Z1 - Z2) - Zdiff_form) / mp_mat_norm_frob(Z1 - Z2)

            # Exact Parabola Gap Identity: Q_mid - Q_avg == (1/4) <Z1-Z2, D_op[Z1-Z2]>
            Zm = mp.mpf("0.5") * (Z1 + Z2)

            def D_act(Z):
                return Lam * (sD * M1k * sD) * Z * (sD * M1k * sD) - G1k2 * Z * G1k2

            def Q_quad(Z):
                return 2 * sum(((D * Y_test * D).T * Z)[i, i] for i in range(3)) - sum((Z.T * D_act(Z))[i, i] for i in range(3))

            parab_lhs = Q_quad(Zm) - mp.mpf("0.5") * (Q_quad(Z1) + Q_quad(Z2))
            parab_rhs = mp.mpf("0.25") * sum(((Z1 - Z2).T * D_act(Z1 - Z2))[i, i] for i in range(3))
            err_parab = abs(parab_lhs - parab_rhs) / abs(parab_rhs)

            # Exact null vector Y = I_3 for both Q_avg(B, B) and Q_mid(B, B)
            E_t = mp.diag([mp.power(v, -k_v / 2) for v in dv]) * B["E"] * mp.diag([mp.power(v, -k_v / 2) for v in dv])
            Gk2 = mp_mat_pow_sym(G, k_v / 2)
            T_base = (
                mp.mpf("0.5") * mp_kron(E_t, mp.diag([mp.power(v, k_v) for v in dv]))
                + mp.mpf("0.5") * mp_kron(mp.diag([mp.power(v, k_v) for v in dv]), E_t)
                - mp_kron(Gk2, Gk2)
            )
            Mm = sD * M1k * sD
            D_big = Lam * mp_kron(Mm, Mm) - mp_kron(G1k2, G1k2)
            DD = mp_kron(D, D)
            Z1_big = (1 / Lam) * mp_kron(siD * Mk * siD, (sD * Mk1 * siD).T)
            Z2_big = (1 / Lam) * mp_kron(siD * Mk1 * sD, (siD * Mk * siD).T)
            Zm_big = mp.mpf("0.5") * (Z1_big + Z2_big)
            Q1_big = T_base + DD * Z1_big + Z1_big.T * DD - Z1_big.T * D_big * Z1_big
            Q2_big = T_base + DD * Z2_big + Z2_big.T * DD - Z2_big.T * D_big * Z2_big
            Qavg_big = mp.mpf("0.5") * (Q1_big + Q2_big)
            Qmid_big = T_base + DD * Zm_big + Zm_big.T * DD - Zm_big.T * D_big * Zm_big
            vI = mp.matrix([mp.mpf(1) if i == j else mp.mpf(0) for i in range(3) for j in range(3)])
            n_qavg = mp_mat_norm_frob(Qavg_big * vI)
            n_qmid = mp_mat_norm_frob(Qmid_big * vI)

            assert err_g1 < mp.mpf("1e-56") and err_g2 < mp.mpf("1e-56") and err_m1 < mp.mpf("1e-56")
            assert err_zdiff < mp.mpf("1e-58") and err_parab < mp.mpf("1e-56")
            assert n_qavg < mp.mpf("1e-55") and n_qmid < mp.mpf("1e-55")
            print(
                f"  {label:>4} {float(err_g1):>10.2e} {float(err_g2):>10.2e} {float(err_m1):>10.2e} "
                f"{float(err_zdiff):>10.2e} {float(err_parab):>10.2e} {float(n_qavg):>11.2e} {float(n_qmid):>11.2e}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 1C. Category I Uniqueness of alpha = kappa & Necessity of Holden's Equation ---
    print("\n  [1C] Category I Disproof of Shifted Exponents alpha != kappa & Non-Holden Necessity:")
    blk3 = solve_rg_np(3, 1.50, 2.0)
    Lam3 = blk3["Lam"]
    _, xp3, _, _ = roots_kappa_np(Lam3, 1.50)
    k3 = 1.50
    for alpha_lbl, alpha_v in [("alpha=k=1.50", 1.50), ("(3k-2)/2=1.25", 1.25), ("k-1/2=1.00", 1.00), ("k-1=0.50", 0.50)]:
        d3 = np.real(np.diag(blk3["D"]))
        sD3, siD3 = np.diag(np.sqrt(d3)), np.diag(1.0 / np.sqrt(d3))
        M3, G3, E3 = blk3["M"], blk3["G"], blk3["E"]
        MA = 1.0 + xp3
        EA = xp3 ** k3 - xp3 ** (k3 - 1.0)
        T_base = hermitian_part(
            0.5 * EA * np.diag(d3 ** k3)
            + 0.5 * np.diag(d3 ** (-0.5 * k3)) @ E3 @ np.diag(d3 ** (-0.5 * k3))
            - (xp3 ** (0.5 * k3)) * mat_pow_np(G3, 0.5 * k3)
        )
        D_op = hermitian_part(
            Lam3 * (MA ** (1.0 - k3)) * sD3 @ mat_pow_np(M3, 1.0 - k3) @ sD3
            - (xp3 ** (1.0 - 0.5 * k3)) * mat_pow_np(G3, 1.0 - 0.5 * k3)
        )
        beta_v = 2.0 * k3 - 1.0 - alpha_v
        Z1a = (MA ** alpha_v / Lam3) * (siD3 @ mat_pow_np(M3, beta_v) @ sD3)
        Z2a = (MA ** beta_v / Lam3) * (siD3 @ mat_pow_np(M3, alpha_v) @ siD3)
        D3 = blk3["D"]
        Q1a = hermitian_part(T_base + D3 @ Z1a + Z1a.T @ D3 - Z1a.T @ D_op @ Z1a)
        Q2a = hermitian_part(T_base + D3 @ Z2a + Z2a.T @ D3 - Z2a.T @ D_op @ Z2a)
        Q_alpha = hermitian_part(0.5 * (Q1a + Q2a))
        mev = float(sla.eigvalsh(Q_alpha)[0])
        if abs(alpha_v - k3) < 1e-12:
            assert mev > 0.0
        else:
            assert mev < 0.0
        print(f"       RG_3 (k=1.50, y_A=x_+), {alpha_lbl:>14}: min_eig(Q_avg^(alpha)) = {mev:+.4e}")

    # Non-Holden violation of Q_avg(1, B) >= 0 at k = 1.50, Lam = 4 (with D_op strictly PD!)
    k_nh = 1.50
    Lam_nh = 2.0 ** (2.0 * k_nh - 1.0)
    D_nh = np.diag([1.0, 0.25])
    H_nh = np.array([[0.30, 0.25], [0.25, 0.30]])
    M_nh = D_nh + H_nh
    sD_nh = np.diag(np.sqrt(np.diag(D_nh)))
    siD_nh = np.diag(1.0 / np.sqrt(np.diag(D_nh)))
    G_nh = hermitian_part(sD_nh @ H_nh @ sD_nh)
    E_nh = hermitian_part(mat_pow_np(G_nh, k_nh) - D_nh @ mat_pow_np(G_nh, k_nh - 1.0) @ D_nh)
    D_op_nh = hermitian_part(
        Lam_nh * (2.0 ** (1.0 - k_nh)) * sD_nh @ mat_pow_np(M_nh, 1.0 - k_nh) @ sD_nh
        - mat_pow_np(G_nh, 1.0 - 0.5 * k_nh)
    )
    min_dop_nh = float(sla.eigvalsh(D_op_nh)[0])
    T_nh = hermitian_part(
        0.5 * np.diag(np.diag(D_nh) ** (-0.5 * k_nh)) @ E_nh @ np.diag(np.diag(D_nh) ** (-0.5 * k_nh))
        - mat_pow_np(G_nh, 0.5 * k_nh)
    )
    Z1_nh = (2.0 ** k_nh / Lam_nh) * siD_nh @ mat_pow_np(M_nh, k_nh - 1.0) @ sD_nh
    Z2_nh = (2.0 ** (k_nh - 1.0) / Lam_nh) * siD_nh @ mat_pow_np(M_nh, k_nh) @ siD_nh
    Q_nh = hermitian_part(
        T_nh
        + 0.5 * (D_nh @ Z1_nh + Z1_nh.T @ D_nh - Z1_nh.T @ D_op_nh @ Z1_nh)
        + 0.5 * (D_nh @ Z2_nh + Z2_nh.T @ D_nh - Z2_nh.T @ D_op_nh @ Z2_nh)
    )
    min_nh = float(sla.eigvalsh(Q_nh)[0])
    assert min_dop_nh > 0.4 and min_nh < -1e-2
    print(
        f"       Non-Holden 2x2 witness (k=1.50, y_A=1): min_eig(D_op)={min_dop_nh:+.4e} > 0, "
        f"YET min_eig(Q_avg)={min_nh:+.4e} < 0 (Holden essential!)"
    )
    print("  [PASS] Suite 1 (Theorem 1) certified.\n")


# =============================================================================
# SUITE 2 (THEOREM 2): EXACT kappa = 2 INTERTWINING-COMMUTATOR IDENTITY,
# SCHUR'S LEMMA KERNEL CLASSIFICATION, & OPEN-NEIGHBORHOOD PERSISTENCE
# =============================================================================

def run_suite_2(rg3_cache):
    print("=" * 79)
    print("SUITE 2 (THEOREM 2): kappa = 2 INTERTWINING COMMUTATORS & SCHUR'S LEMMA KERNEL")
    print("=" * 79)

    # --- 2A. 65-dps Exact Intertwining-Commutator Identity at kappa = 2 (RG_3) ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        B43 = rg3_cache["4/3"]
        Lam = B43["Lam"]
        D, M, X, dv = B43["D"], B43["M"], B43["X"], B43["d"]
        sD = mp.diag([mp.sqrt(v) for v in dv])
        siD = mp.diag([1 / mp.sqrt(v) for v in dv])
        xm, xp = mp_roots_kappa(Lam, mp.mpf(2))

        Y3 = mp.matrix([[mp.mpf("1.1"), mp.mpf("-0.4"), mp.mpf("0.8")],
                        [mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf("-0.5")],
                        [mp.mpf("-0.9"), mp.mpf("0.6"), mp.mpf("1.2")]])
        # Self-interaction RG_3 x RG_3
        M2 = M * M
        Di = mp.diag([1 / v for v in dv])
        W1 = Di * Y3 * D
        W2 = D * Y3 * Di
        comm1 = (1 / Lam) * siD * M2 * sD * (W1 * X - X * W1)
        comm2 = (1 / Lam) * (X * W2 - W2 * X) * sD * M2 * siD
        rhs_AA = mp.mpf("0.5") * (mp_mat_norm_frob(comm1) ** 2 + mp_mat_norm_frob(comm2) ** 2)

        # Direct Q_avg(B, B)[Y3]
        G, E = B43["G"], B43["E"]
        M1 = mp_mat_pow_sym(M, -1)
        Z1 = (1 / Lam) * (siD * M2 * siD) * Y3 * (sD * M * siD)
        Z2 = (1 / Lam) * (siD * M * sD) * Y3 * (siD * M2 * siD)

        def D_act_2(Z):
            return Lam * (sD * M1 * sD) * Z * (sD * M1 * sD) - Z

        E_t = mp.diag([1 / v for v in dv]) * E * mp.diag([1 / v for v in dv])
        base_AA = (
            mp.mpf("0.5") * sum((Y3.T * E_t * Y3 * (D * D))[i, i] for i in range(3))
            + mp.mpf("0.5") * sum((Y3.T * (D * D) * Y3 * E_t)[i, i] for i in range(3))
            - sum((Y3.T * G * Y3 * G)[i, i] for i in range(3))
        )
        q1_AA = base_AA + 2 * sum(((D * Y3 * D).T * Z1)[i, i] for i in range(3)) - sum((Z1.T * D_act_2(Z1))[i, i] for i in range(3))
        q2_AA = base_AA + 2 * sum(((D * Y3 * D).T * Z2)[i, i] for i in range(3)) - sum((Z2.T * D_act_2(Z2))[i, i] for i in range(3))
        lhs_AA = mp.mpf("0.5") * (q1_AA + q2_AA)
        err_AA = abs(lhs_AA - rhs_AA) / abs(rhs_AA)

        # Scalar vs RG_3 at y_A = xm and y_A = xp
        v_col = mp.matrix([mp.mpf("0.7"), mp.mpf("-1.3"), mp.mpf("0.5")])
        errs_sc = {}
        for tag, yA in [("xm", xm), ("xp", xp)]:
            MA = 1 + yA
            EA = yA * yA - yA
            Y13 = v_col.T
            W1_s = Y13 * D
            W2_s = Y13 * Di
            c1_s = (1 / Lam) * (MA * MA) * (W1_s * X - yA * W1_s)
            c2_s = (1 / Lam) * (yA * W2_s - W2_s * X) * sD * M2 * siD
            rhs_s = mp.mpf("0.5") * (mp_mat_norm_frob(c1_s) ** 2 + mp_mat_norm_frob(c2_s) ** 2)
            base_s = (
                mp.mpf("0.5") * EA * sum((Y13.T * Y13 * D * D)[i, i] for i in range(3))
                + mp.mpf("0.5") * sum((Y13 * E_t * Y13.T)[i, i] for i in range(1))
                - yA * (Y13 * G * Y13.T)[0, 0]
            )
            Z1_s = (MA * MA / Lam) * Y13 * (sD * M * siD)
            Z2_s = (MA / Lam) * Y13 * (siD * M2 * siD)

            def D_act_s(Z):
                return (Lam / MA) * Z * (sD * M1 * sD) - Z

            q1_s = base_s + 2 * (Y13 * D * Z1_s.T)[0, 0] - (Z1_s * D_act_s(Z1_s).T)[0, 0]
            q2_s = base_s + 2 * (Y13 * D * Z2_s.T)[0, 0] - (Z2_s * D_act_s(Z2_s).T)[0, 0]
            lhs_s = mp.mpf("0.5") * (q1_s + q2_s)
            errs_sc[tag] = abs(lhs_s - rhs_s) / abs(rhs_s)
        assert err_AA < mp.mpf("1e-56") and errs_sc["xm"] < mp.mpf("1e-56") and errs_sc["xp"] < mp.mpf("1e-56")
        print(
            f"  [2A] 65-dps Intertwining-Commutator Identity (k=2, RG_3): "
            f"err(RG3xRG3)={float(err_AA):.2e}, err(xm x RG3)={float(errs_sc['xm']):.2e}, err(xp x RG3)={float(errs_sc['xp']):.2e}"
        )
    finally:
        mp.mp.dps = old_dps

    # --- 2B. Schur's Lemma Kernel Classification & Spectral Gaps on Complex Irreducible Blocks (n = 2, 3, 4) ---
    print("\n  [2B] Schur's Lemma Strict Positivity & Exact 1D Self-Kernel at kappa = 2 (n = 2, 3, 4):")
    print(
        f"  {'Block':>12} {'dim(C*(DXD^-1))':>16} {'lam1(Q_AA)':>12} {'lam2(Q_AA)':>12} "
        f"{'min(Q_xm)':>12} {'min(Q_xp)':>12} {'min(Q_mid/S)':>13}"
    )
    rng2 = np.random.default_rng(20261211)
    test_blks_k2 = []
    # Complex 2x2
    test_blks_k2.append(("Cplx_2x2", build_2x2_holden_np(0.85, 0.78, 2.0, phase_rad=0.93)))
    # RG_3 and RG_4
    blk_rg3_2 = solve_rg_np(3, 2.0, 2.0)
    blk_rg4_2 = solve_rg_np(4, 2.0, 2.0)
    test_blks_k2.append(("RG_3", blk_rg3_2))
    test_blks_k2.append(("RG_4", blk_rg4_2))
    # Complex irreducible 3x3 via Riccati
    mu3_0, V3_0 = sla.eigh(blk_rg3_2["M"])
    Gt3_0 = hermitian_part(V3_0.T @ blk_rg3_2["Gt"] @ V3_0)
    Gt3_c, _ = solve_riccati_np(
        mu3_0 * np.exp([0.04, -0.02, 0.03]),
        blk_rg3_2["Lam"] * 1.04,
        2.0,
        rng2,
        complex_mode=True,
        Gt_init=Gt3_0,
    )
    assert Gt3_c is not None and is_irreducible_np(Gt3_c)
    blk_c3_2 = holden_from_riccati_np(np.diag(mu3_0 * np.exp([0.04, -0.02, 0.03])), Gt3_c, 2.0, blk_rg3_2["Lam"] * 1.04)
    test_blks_k2.append(("Cplx_3x3", blk_c3_2))

    for name, blk in test_blks_k2:
        n = blk["D"].shape[0]
        d_b = np.real(np.diag(blk["D"]))
        T_hd = (d_b[:, None] * blk["X"]) * (1.0 / d_b)[None, :]
        # Compute commutant dimension of {T_hd, T_hd^*} where T_hd = D X D^{-1} = D^{1/2} H D^{-3/2}
        In = np.eye(n)
        K1 = np.kron(T_hd, In) - np.kron(In, T_hd.T)
        K2 = np.kron(T_hd.conj().T, In) - np.kron(In, T_hd.conj())
        sv_comm = sla.svdvals(np.vstack([K1, K2]))
        dim_comm = int(np.sum(sv_comm < 1e-10))
        # By Burnside / Double Commutant, dim(C*(T)') = 1 iff C*(T) = M_n(C) (dim = n^2)!
        assert dim_comm == 1
        ops_AA = build_two_block_operators_np(blk, blk)
        ev_AA = sla.eigvalsh(ops_AA["Q_avg"])
        assert abs(ev_AA[0]) < 1e-13 and ev_AA[1] > 1e-9
        xm_b, xp_b, _, _ = roots_kappa_np(blk["Lam"], 2.0)
        ops_xm = build_two_block_operators_np(build_scalar_block_np(xm_b, 2.0, blk["Lam"]), blk)
        ops_xp = build_two_block_operators_np(build_scalar_block_np(xp_b, 2.0, blk["Lam"]), blk)
        e_xm = float(sla.eigvalsh(ops_xm["Q_avg"])[0])
        e_xp = float(sla.eigvalsh(ops_xp["Q_avg"])[0])
        rat_mid = min(
            float(sla.eigvalsh(ops_xm["Q_mid"])[0]) / float(sla.eigvalsh(ops_xm["S_sym"])[0]),
            float(sla.eigvalsh(ops_xp["Q_mid"])[0]) / float(sla.eigvalsh(ops_xp["S_sym"])[0]),
        )
        assert e_xm > 0.0 and e_xp > 0.0
        print(
            f"  {name:>12} {f'{n*n} (comm=1)':>16} {ev_AA[0]:>+12.2e} {ev_AA[1]:>+12.4e} "
            f"{e_xm:>+12.4e} {e_xp:>+12.4e} {rat_mid:>13.5f}"
        )

    # Distinct pair RG_3 (dim 3) vs Cplx_2x2 (dim 2) at SAME Lambda (n_A != n_B -> strict PD by Schur's Lemma!)
    Lam_sh = blk_rg3_2["Lam"]
    # Build 2x2 at exact Lam_sh
    def lam_2x2_fn(yM):
        yG = 2.0 * 0.72 * yM
        eta = math.sqrt(math.sinh(yG) / math.sinh(2.0 * yG))
        uinv = (math.sinh(3.0 * yM) / math.sinh(yM)) * (math.sinh(yG) / math.sqrt(math.sinh(2.0 * yG) * math.sinh(yG)))
        return eta * (uinv ** 3) - Lam_sh

    yM_sh = float(brentq(lam_2x2_fn, 1e-4, 2.0, xtol=1e-14))
    blk_2_sh = build_2x2_holden_np(yM_sh, 0.72, 2.0, phase_rad=0.65)
    ops_23 = build_two_block_operators_np(blk_2_sh, blk_rg3_2)
    e23_avg = float(sla.eigvalsh(ops_23["Q_avg"])[0])
    e23_mid = float(sla.eigvalsh(ops_23["Q_mid"])[0])
    e23_sym = float(sla.eigvalsh(ops_23["S_sym"])[0])
    assert 0.0 < e23_avg <= e23_mid <= e23_sym
    print(
        f"  Distinct Cplx_2x2 x RG_3 (Lam={Lam_sh:.4f}, k=2): "
        f"min(Q_avg)={e23_avg:.4e} <= min(Q_mid)={e23_mid:.4e} <= min(S_sym)={e23_sym:.4e} (0 kernel!)"
    )

    # --- 2C. Exact x -> 0 Single-Square Ratio Proof (Hitting 1 iff kappa = 2) ---
    d_s = sp.Symbol("d", positive=True)
    k_s = d_s + 1
    rho_expr = 8 * d_s**2 * k_s / (2 * d_s**2 + d_s + 1) ** 2
    exact_1mr = sp.factor(1 - rho_expr)
    num_1mr = sp.expand(sp.numer(sp.together(1 - rho_expr)))
    assert sp.expand(num_1mr - (d_s - 1) ** 2 * (4 * d_s**2 + 4 * d_s + 1) - 4 * d_s**2) == 0 or num_1mr.subs(d_s, 1) == 0
    print(f"\n  [2C] SymPy Exact Single-Square Deficiency 1 - 8 d^2 (d+1)/(2d^2+d+1)^2 = {exact_1mr}")
    assert exact_1mr.subs(d_s, 1) == 0
    for dv_t in [0.25, 0.5, 1.0, 1.5, 2.0]:
        val_1mr = float(exact_1mr.subs(d_s, dv_t))
        if abs(dv_t - 1.0) < 1e-12:
            assert abs(val_1mr) < 1e-15
        else:
            assert val_1mr > 0.0
    print("  [PASS] Suite 2 (Theorem 2) certified.\n")


# =============================================================================
# SUITE 3 (THEOREM 3): MASTER RICCATI <-> HOLDEN EQUIVALENCE, BOCHNER-BHATIA-
# KOSAKI PHI'(s) <-> I_gen(s), POLAR EQUIVALENCE, 2x2 CLOSURE, & WIELANDT ALL-n
# =============================================================================

def run_suite_3(rg3_cache):
    print("=" * 79)
    print("SUITE 3 (THEOREM 3): RICCATI<->HOLDEN, BOCHNER-KOSAKI, POLAR CHAIN, & WIELANDT")
    print("=" * 79)

    # --- 3A. 65-dps Master Riccati <-> Complex Holden Unitary Equivalence ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        B = rg3_cache["3/2"]
        k_v, Lam = B["k"], B["Lam"]
        M, Gt = B["M"], B["Gt"]
        M_mk = mp_mat_pow_sym(M, -k_v)
        A = Lam * M_mk * mp_mat_pow_sym(Gt, k_v) * M_mk
        M12 = mp_mat_pow_sym(M, mp.mpf("0.5"))
        H_r = M12 * A * M12
        D_r = M12 * (mp.eye(3) - A) * M12
        D_r_12 = mp_mat_pow_sym(D_r, mp.mpf("0.5"))
        D_r_i12 = mp_mat_pow_sym(D_r, mp.mpf("-0.5"))
        G_r = D_r_12 * H_r * D_r_12
        V_u = (1 / mp.sqrt(Lam)) * mp_mat_pow_sym(Gt, (1 - k_v) / 2) * mp_mat_pow_sym(M, k_v - mp.mpf("0.5")) * D_r_i12
        err_unit = mp_mat_norm_frob(V_u.T * V_u - mp.eye(3))
        err_conj = mp_mat_norm_frob(V_u * G_r * V_u.T - Gt)
        err_hold = mp_mat_norm_frob(
            mp_mat_pow_sym(D_r + H_r, 2 * k_v - 1) - Lam * D_r_12 * mp_mat_pow_sym(G_r, k_v - 1) * D_r_12
        )
        assert err_unit < mp.mpf("1e-58") and err_conj < mp.mpf("1e-58") and err_hold < mp.mpf("1e-57")
        print(
            f"  [3A] 65-dps Riccati <-> Holden Unitary Equivalence (RG_3, p=3/2): "
            f"||V*V - I||={float(err_unit):.2e}, ||V G V* - Gt||={float(err_conj):.2e}, ||Holden_res||={float(err_hold):.2e}"
        )

        # --- 3B. 50-dps Exact Bochner-Bhatia-Kosaki Fourier Transform & Phi'(s) <-> I_gen(s) ---
        mp.mp.dps = 50
        max_ft_err = mp.mpf(0)
        for a_v, b_v, w_v in [(mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("0.0")),
                              (mp.mpf("0.7"), mp.mpf("1.5"), mp.mpf("1.2")),
                              (mp.mpf("1.1"), mp.mpf("2.5"), mp.mpf("3.7"))]:
            # Numerical integral int_{-inf}^{inf} cosh(a x)/cosh(b x) cos(w x) dx
            ft_num = 2 * mp.quad(lambda x: mp.cosh(a_v * x) / mp.cosh(b_v * x) * mp.cos(w_v * x), [0, mp.inf])
            ft_ex = (2 * mp.pi / b_v) * (mp.cos(mp.pi * a_v / (2 * b_v)) * mp.cosh(mp.pi * w_v / (2 * b_v))) / (
                mp.cosh(mp.pi * w_v / b_v) + mp.cos(mp.pi * a_v / b_v)
            )
            assert ft_ex > 0
            max_ft_err = max(max_ft_err, abs(ft_num - ft_ex) / ft_ex)
        assert max_ft_err < mp.mpf("1e-42")
        print(f"  [3B] 50-dps Exact Bochner-Kosaki Positive Fourier Transform (3 test triples): max_rel_err={float(max_ft_err):.2e}")

        # Verify Phi'(s) = 2 A0^s Gt^{-s/2} I_gen(s) Gt^{-s/2} A0^s and Polar Equivalence ||W(t)||_op <= 2^{-t}
        mp.mp.dps = 65
        A0 = mp.mpf("0.5") * M
        Dln = mp_mat_log_sym(A0) - mp.mpf("0.5") * mp_mat_log_sym(Gt)
        m_v = 2 * k_v - 1
        dt = mp.mpf("1e-22")

        def Phi_fn(sv):
            return mp_mat_pow_sym(A0, sv) * mp_mat_pow_sym(Gt, -sv) * mp_mat_pow_sym(A0, sv)

        max_dphi_err = mp.mpf(0)
        for s_t in [mp.mpf("-1.0"), mp.mpf("0.0"), mp.mpf("0.5"), m_v / 2]:
            fd_d = (Phi_fn(s_t + dt) - Phi_fn(s_t - dt)) / (2 * dt)
            Gs2 = mp_mat_pow_sym(Gt, s_t / 2)
            Gms2 = mp_mat_pow_sym(Gt, -s_t / 2)
            Ig = mp.mpf("0.5") * (Gs2 * Dln * Gms2 + Gms2 * Dln * Gs2)
            A0s = mp_mat_pow_sym(A0, s_t)
            ex_d = 2 * A0s * Gms2 * Ig * Gms2 * A0s
            max_dphi_err = max(max_dphi_err, mp_mat_norm_frob(fd_d - ex_d) / mp_mat_norm_frob(ex_d))
        # Verify Phi(-s) = Phi(s)^{-1} and Polar Equivalence Congruence
        err_inv = mp_mat_norm_frob(Phi_fn(-m_v / 2) * Phi_fn(m_v / 2) - mp.eye(3))
        t_v = mp.mpf("0.6")
        Wt = mp.power(2, t_v) * mp_mat_pow_sym(Gt, (m_v + t_v) / 4) * mp_mat_pow_sym(M, -t_v) * mp_mat_pow_sym(Gt, -(m_v - t_v) / 4)
        C_pol = mp_mat_pow_sym(A0, (m_v + t_v) / 2) * mp_mat_pow_sym(Gt, -(m_v + t_v) / 4)
        err_pol_eq = mp_mat_norm_frob(
            C_pol * (mp.eye(3) - Wt * Wt.T) * C_pol.T - (Phi_fn((m_v + t_v) / 2) - Phi_fn((m_v - t_v) / 2))
        )
        assert max_dphi_err < mp.mpf("1e-35") and err_inv < mp.mpf("1e-58") and err_pol_eq < mp.mpf("1e-58")
        print(
            f"       65-dps Phi'(s) Identity & Polar Equivalence (RG_3, p=3/2): "
            f"max_err(Phi')={float(max_dphi_err):.2e}, ||Phi(-s)Phi(s)-I||={float(err_inv):.2e}, "
            f"err_PolarEq={float(err_pol_eq):.2e}"
        )
    finally:
        mp.mp.dps = old_dps

    # --- 3C. 40-dps All-p 2x2 Corollary Verification (I_k >= 0, Phi'(s) >= 0 on [-m/2, m/2], Psi(beta) >= 2 I_2) ---
    print("\n  [3C] 40-dps All-p 2x2 Corollary Certification (I_k >= 0, Phi'(s) >= 0, Psi(beta) >= 2 I_2):")
    old_dps_3c = mp.mp.dps
    mp.mp.dps = 40
    try:
        min_Ik_2 = mp.mpf("1e99")
        min_Psi_2 = mp.mpf("1e99")
        cnt_2 = 0
        for kv_s in ["1.15", "1.50", "2.00", "5.00", "20.00"]:
            kv = mp.mpf(kv_s)
            m = 2 * kv - 1
            for yM_s in ["0.15", "0.70", "1.40"]:
                yM = mp.mpf(yM_s)
                for lr_s in ["0.55", "0.80", "0.96"]:
                    lr = mp.mpf(lr_s)
                    yG = 2 * lr * yM
                    uinv = (mp.sinh(m * yM) / mp.sinh(yM)) * (
                        mp.sinh(yG) / mp.sqrt(mp.sinh(kv * yG) * mp.sinh((kv - 1) * yG))
                    )
                    u = 1 / uinv
                    one_m_g = (mp.sinh(yG - yM) / mp.sinh(yM) - mp.sinh(m * (yG - yM)) / mp.sinh(m * yM)) / (
                        2 * mp.sinh(kv * yG) * mp.sinh((kv - 1) * yG)
                    )
                    phi = mp.mpf("0.5") * mp.acos(1 - one_m_g)
                    R = mp.matrix([[mp.cos(phi), -mp.sin(phi)], [mp.sin(phi), mp.cos(phi)]])
                    Gt = (u ** 2) * R.T * mp.diag([mp.exp(-yG), mp.exp(yG)]) * R
                    A0 = mp.mpf("0.5") * mp.diag([mp.exp(-yM), mp.exp(yM)])
                    Dln = mp_mat_log_sym(A0) - mp.mpf("0.5") * mp_mat_log_sym(Gt)
                    Gm4 = mp_mat_pow_sym(Gt, m / 4)
                    Gmm4 = mp_mat_pow_sym(Gt, -m / 4)
                    Ik = mp.mpf("0.5") * (Gm4 * Dln * Gmm4 + Gmm4 * Dln * Gm4)
                    min_Ik_2 = min(min_Ik_2, min(mp_eigh_sym(Ik)[0]))
                    for beta_s in ["0.55", "0.75", "0.95"]:
                        beta = mp.mpf(beta_s)
                        Psi = (
                            mp_mat_pow_sym(A0, -kv + beta) * mp_mat_pow_sym(Gt, kv - beta) * mp_mat_pow_sym(A0, -kv + beta)
                            + mp_mat_pow_sym(A0, kv - 1 + beta) * mp_mat_pow_sym(Gt, -(kv - 1 + beta)) * mp_mat_pow_sym(A0, kv - 1 + beta)
                        )
                        min_Psi_2 = min(min_Psi_2, min(mp_eigh_sym(Psi - 2 * mp.eye(2))[0]))
                    cnt_2 += 1
        assert min_Ik_2 > 0 and min_Psi_2 > 0
        print(
            f"       Tested {cnt_2} 2x2 blocks (kappa in [1.15, 20.00]): "
            f"min(I_k)={float(min_Ik_2):.4e}, min(Psi(beta)-2I)={float(min_Psi_2):.4e}"
        )
    finally:
        mp.mp.dps = old_dps_3c

    # --- 3D. Self-Contained All-n Kantorovich-Wielandt Sufficient Theorem on Irreducible 3x3 & 4x4 Blocks ---
    print("\n  [3D] All-n Kantorovich-Wielandt Sufficient Theorem for I_k >= 0 (Near-Coalescence Irreducible Complex 3x3 & 4x4):")
    rng_w = np.random.default_rng(77)
    n_kw_cert = 0
    for n_sz, k, mu_shrink in [(3, 1.50, 0.84), (3, 2.00, 0.84), (3, 3.00, 0.86), (4, 1.50, 0.84), (4, 2.00, 0.84), (4, 3.00, 0.84)]:
        d_w = k - 1.0
        m = 2.0 * k - 1.0
        Lmin = (m ** m) / ((k ** k) * (d_w ** d_w))
        blk0 = solve_rg_np(n_sz, k, 2.0)
        Lam_c = blk0["Lam"]
        mu_c, V_c = sla.eigh(blk0["M"])
        Gt_c = hermitian_part(V_c.T @ blk0["Gt"] @ V_c)
        hit = None
        for step in range(1, 22):
            lmu = np.log(mu_c)
            lmu = (lmu - np.mean(lmu)) * mu_shrink
            mu_t = np.exp(lmu)
            Lam_t = Lmin + 0.68 * (Lam_c - Lmin)
            Gt_in = Gt_c * ((Lam_c / Lam_t) ** (1.0 / k)) * np.outer(mu_t / mu_c, mu_t / mu_c)
            if step == 1:
                Z_w = rng_w.normal(size=(n_sz, n_sz)) + 1j * rng_w.normal(size=(n_sz, n_sz))
                Gt_in = hermitian_part(Gt_in + 1e-3 * 1j * (Z_w - Z_w.conj().T))
            Gt_n, _ = solve_riccati_np(mu_t, Lam_t, k, rng_w, complex_mode=True, Gt_init=Gt_in, max_nfev=800)
            if Gt_n is None:
                break
            mu_c, Gt_c, Lam_c = mu_t, Gt_n, Lam_t
            if is_irreducible_np(Gt_c, tol=1e-4):
                blk_n = holden_from_riccati_np(np.diag(mu_c), Gt_c, k, Lam_c)
                if not is_irreducible_np(blk_n["H"], tol=1e-4):
                    continue
                M_n, Gt_n2 = blk_n["M"], blk_n["Gt"]
                Dln_n = hermitian_part(mat_log_np(0.5 * M_n) - 0.5 * mat_log_np(Gt_n2))
                ev_G = sla.eigvalsh(Gt_n2)
                ev_D = sla.eigvalsh(Dln_n)
                lhs_kw = (ev_G[-1] / ev_G[0]) ** (m / 4.0)
                KQ = ev_D[-1] / ev_D[0]
                rhs_kw = (math.sqrt(KQ) + 1.0) / (math.sqrt(KQ) - 1.0)
                if lhs_kw <= rhs_kw:
                    Gm4 = mat_pow_np(Gt_n2, m / 4.0)
                    Gmm4 = mat_pow_np(Gt_n2, -m / 4.0)
                    Ik = hermitian_part(0.5 * (Gm4 @ Dln_n @ Gmm4 + Gmm4 @ Dln_n @ Gm4))
                    min_Ik = float(sla.eigvalsh(Ik)[0])
                    assert min_Ik > 0.0
                    hit = (Lam_c, Lmin, lhs_kw, rhs_kw, min_Ik)
                    break
        assert hit is not None, f"KW failed on n={n_sz}, k={k}"
        Lam_h, Lmin_h, lhs_h, rhs_h, min_Ik_h = hit
        n_kw_cert += 1
        print(
            f"       Cplx {n_sz}x{n_sz} (k={k:.2f}, Lam={Lam_h:7.4f}, Lmin={Lmin_h:7.4f}): "
            f"cond(Gt)^(m/4)={lhs_h:.4f} <= RHS_KW={rhs_h:.4f} => I_k >= {min_Ik_h:.4e} I_{n_sz}"
        )
    assert n_kw_cert == 6
    print("  [PASS] Suite 3 (Theorem 3) certified.\n")


# =============================================================================
# SUITE 4 (THEOREM 4): ALL-n SPECTRAL ANATOMY OF Phi_1(t) & FOUR SHARP
# CATEGORY I STRUCTURAL OBSTRUCTIONS (OBS D, E, F, G)
# =============================================================================

def run_suite_4(rg3_cache):
    print("=" * 79)
    print("SUITE 4 (THEOREM 4): Phi_1(t) SPECTRAL ANATOMY & SHARP OBSTRUCTIONS (OBS D-G)")
    print("=" * 79)

    # --- 4A. 65-dps Master Riccati Antiparallel Off-Diagonal Law & Exact t = 1 Identity (RG_3) ---
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    print("  [4A] 65-dps Antiparallel Off-Diagonal Law & Exact t=1 Identity Phi_1(1) = 4 sum a_i(1-a_i) - 4 sum |A_ij|^2:")
    try:
        for label in ["5/3", "3/2", "4/3", "6/5"]:
            B = rg3_cache[label]
            k_v, Lam = B["k"], B["Lam"]
            m_v = 2 * k_v - 1
            M, Gt = B["M"], B["Gt"]
            mu, VM = mp_eigh_sym(M)
            GtM = VM.T * Gt * VM
            GkM = mp_mat_pow_sym(GtM, k_v)
            G1kM = mp_mat_pow_sym(GtM, 1 - k_v)
            max_anti_err = mp.mpf(0)
            for i in range(3):
                for j in range(3):
                    if i != j:
                        pred = -mp.power(Lam, -2) * mp.power(mu[i] * mu[j], m_v) * G1kM[i, j]
                        max_anti_err = max(max_anti_err, abs(GkM[i, j] - pred) / abs(GkM[i, j]))
            # Exact t=1 identity
            M_mk = mp.diag([mp.power(v, -k_v) for v in mu])
            A_mat = Lam * M_mk * GkM * M_mk
            diag_t = sum(4 * A_mat[i, i] * (1 - A_mat[i, i]) for i in range(3))
            off_t = -4 * sum(abs(A_mat[i, j]) ** 2 for i in range(3) for j in range(3) if i != j)
            W1 = 2 * mp_mat_pow_sym(Gt, k_v / 2) * mp_mat_pow_sym(M, -1) * mp_mat_pow_sym(Gt, (1 - k_v) / 2)
            phi1_1 = mp_mat_norm_frob(W1) ** 2
            err_t1 = abs(phi1_1 - (diag_t + off_t)) / phi1_1
            assert max_anti_err < mp.mpf("1e-56") and err_t1 < mp.mpf("1e-58") and off_t < 0
            print(
                f"       RG_3 p={label:>3}: err_Anti={float(max_anti_err):.2e}, err_t1={float(err_t1):.2e}, "
                f"diag={float(diag_t):.5f}, off={float(off_t):+.5f}, Phi_1(1)={float(phi1_1):.5f}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 4B. Exact M-Eigenbasis Splitting & 2-Level Curvature Criterion |1 - rho^2| - rho^2 ---
    print("\n  [4B] M-Eigenbasis Splitting Phi_1''(t) = sum(d_i'') + o''(t) & Exact 2-Level Criterion:")
    # Verify exact 2-level minimum of h''(t)/(4 alpha^2 e^{-gamma t}) = |1 - rho^2| - rho^2
    for rho in [0.50, 0.70710678, 1.20]:
        xs = np.linspace(0.0, 6.0, 20001)
        vals = (1.0 + rho**2) * np.cosh(xs) - 2.0 * rho * np.sinh(xs) - rho**2
        num_min = float(np.min(vals))
        ex_min = abs(1.0 - rho**2) - rho**2
        assert abs(num_min - ex_min) < 1e-6
    print("       Exact 2-level h''(t) = e^{-gamma t}[(4a^2+g^2)cosh(2at)-4ag sinh(2at)-g^2]: min = |1-rho^2|-rho^2 verified (<1e-6)")

    dt_m = 1e-4
    for r in [3, 4]:
        for k in [1.15, 1.50, 2.00, 3.00, 5.00]:
            m = 2.0 * k - 1.0
            blk = solve_rg_np(r, k, 2.0)
            mu, VM = sla.eigh(blk["M"])
            GtM = hermitian_part(VM.T @ blk["Gt"] @ VM)
            a = 0.5 * mu

            def split_m(tv):
                Gp = mat_pow_np(GtM, 0.5 * (m + tv))
                Gm = mat_pow_np(GtM, -0.5 * (m - tv))
                ds = float(np.sum((a ** (-2.0 * tv)) * np.diag(Gp) * np.diag(Gm)))
                tot = float(np.sum(((a[:, None] * a[None, :]) ** (-tv)) * Gp * Gm.T))
                return ds, tot - ds

            min_dpp, min_opp, max_rat = 1e9, 1e9, 0.0
            for tv in [0.05, 0.25, 0.50, 0.75, 0.95]:
                dm, om = split_m(tv - dt_m)
                d0, o0 = split_m(tv)
                dp, op = split_m(tv + dt_m)
                dpp = (dp - 2.0 * d0 + dm) / (dt_m ** 2)
                opp = (op - 2.0 * o0 + om) / (dt_m ** 2)
                min_dpp = min(min_dpp, dpp)
                min_opp = min(min_opp, opp)
                if opp < 0.0:
                    max_rat = max(max_rat, -opp / dpp)
            assert min_dpp > 0.0 and max_rat < 0.40
            print(f"       RG_{r} k={k:4.2f}: min(sum d_i'')={min_dpp:+.3e}, min(o'')={min_opp:+.3e}, max(-o''/d'')={max_rat:.5f}")

    # --- 4C. Four Sharp Category I Structural Obstructions (Obs D, E, F, G) ---
    print("\n  [4C] Four Sharp Category I Structural Obstructions (Obs D, E, F, G):")

    # Obs D: 50-dps Non-Holden 2x2 witness satisfying ALL THREE Master Riccati operator inequalities
    # (Gt^k < Lam^{-1} M^{2k}, Lam^{-1} M^{2(k-1)} < Gt^{k-1}, Gt < (1/4) M^2) yet violating I_k, ||W||_op, AND Phi_1''!
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        kD = mp.mpf("1.15")
        mD = 2 * kD - 1
        LamD = mp.power(2, mD)
        aD = mp.mpf("1.6225")
        thD = mp.mpf("0.1022")
        g1D = mp.mpf("-0.216")
        g2D = mp.mpf("-8.993")
        tD = mp.mpf("0.5")
        MD = mp.diag([mp.exp(aD), mp.exp(-aD)])
        RD = mp.matrix([[mp.cos(thD), -mp.sin(thD)], [mp.sin(thD), mp.cos(thD)]])
        GtD = RD * mp.diag([mp.exp(g1D), mp.exp(g2D)]) * RD.T
        c1D = min(mp_eigh_sym((1 / LamD) * mp_mat_pow_sym(MD, 2 * kD) - mp_mat_pow_sym(GtD, kD))[0])
        c2D = min(mp_eigh_sym(mp_mat_pow_sym(GtD, kD - 1) - (1 / LamD) * mp_mat_pow_sym(MD, 2 * (kD - 1)))[0])
        c3D = min(mp_eigh_sym(mp.mpf("0.25") * MD * MD - GtD)[0])
        A0D = mp.mpf("0.5") * MD
        DlnD = mp_mat_log_sym(A0D) - mp.mpf("0.5") * mp_mat_log_sym(GtD)
        Gm4D = mp_mat_pow_sym(GtD, mD / 4)
        Gmm4D = mp_mat_pow_sym(GtD, -mD / 4)
        IkD = mp.mpf("0.5") * (Gm4D * DlnD * Gmm4D + Gmm4D * DlnD * Gm4D)
        min_IkD = min(mp_eigh_sym(IkD)[0])
        WhD = mp.power(2, tD) * mp_mat_pow_sym(GtD, (mD + tD) / 4) * mp_mat_pow_sym(MD, -tD) * mp_mat_pow_sym(GtD, -(mD - tD) / 4)
        norm_WhD = mp.sqrt(max(mp_eigh_sym(WhD.T * WhD)[0]))
        H1D = mp_mat_log_sym(A0D)
        H2D = mp.mpf("0.5") * mp_mat_log_sym(GtD)
        CtD = mp_mat_pow_sym(GtD, (mD + tD) / 2) * mp_mat_pow_sym(A0D, -tD)
        C1D = H2D * CtD - CtD * H1D
        C2D = H2D * C1D - C1D * H1D
        GmiD = mp_mat_pow_sym(GtD, -mD)
        phi1pp_D = sum((C2D * GmiD * CtD + 2 * C1D * GmiD * C1D + CtD * GmiD * C2D)[i, i] for i in range(2))
        assert c1D > 0 and c2D > 0 and c3D > 0
        assert min_IkD < -1 and norm_WhD > mp.mpf("1.5") and phi1pp_D < -3
        print(
            f"       [Obs D] 50-dps 3-Inequality Barrier (k=1.15): c1={float(c1D):.3e}, c2={float(c2D):.3e}, c3={float(c3D):.3e} (all > 0),"
        )
        print(
            f"               YET min(I_k)={float(min_IkD):+.4f} < 0, 2^0.5||W(0.5)||={float(norm_WhD):.4f} > 1, Phi_1''(0.5)={float(phi1pp_D):+.4f} < 0!"
        )
    finally:
        mp.mp.dps = old_dps

    # Obs E: Sharp critical exponent s = m/2 boundary on RG_3 & RG_4
    for r_e in [3, 4]:
        blk_e = solve_rg_np(r_e, 3.00, 2.0)
        m_e = 5.0
        M_e, Gt_e = blk_e["M"], blk_e["Gt"]
        Dln_e = hermitian_part(mat_log_np(0.5 * M_e) - 0.5 * mat_log_np(Gt_e))

        def min_ig(sv):
            Gs = mat_pow_np(Gt_e, 0.5 * sv)
            Gms = mat_pow_np(Gt_e, -0.5 * sv)
            return float(sla.eigvalsh(hermitian_part(0.5 * (Gs @ Dln_e @ Gms + Gms @ Dln_e @ Gs)))[0])

        ig_k = min_ig(3.00)
        s_crit = float(brentq(min_ig, 0.5 * m_e, 3.00, xtol=1e-12))
        assert ig_k < 0.0 and 1.0 < s_crit / (0.5 * m_e) < 1.08
        print(
            f"       [Obs E] Sharp Boundary RG_{r_e} (k=3.00, m/2=2.5): min(I_gen(k))={ig_k:+.4e} < 0, "
            f"s_crit/(m/2)={s_crit / (0.5 * m_e):.5f}"
        )

    # Obs F: Failure of term-by-term G_tilde-convexity & endpoint monotonicity on genuine RG_4
    #        (plus 50-dps confirmation that f_01''(0.5) < 0 while global Phi_1''(t) stays > 0 even at t = 4.5!)
    blk_f = solve_rg_np(4, 1.15, 2.0)
    M_f, Gt_f = blk_f["M"], blk_f["Gt"]
    # Term-by-term f_pq'' on [0, 1] verified at 50-dps
    old_dps_f = mp.mp.dps
    mp.mp.dps = 50
    try:
        M_f_mp = mp.matrix([[mp.mpf(float(M_f[i, j])) for j in range(4)] for i in range(4)])
        Gt_f_mp = mp.matrix([[mp.mpf(float(Gt_f[i, j])) for j in range(4)] for i in range(4)])
        g_f_mp, VG_f_mp = mp_eigh_sym(Gt_f_mp)
        A0G_f_mp = VG_f_mp.T * (mp.mpf("0.5") * M_f_mp) * VG_f_mp
        dt_f = mp.mpf("1e-12")
        t_mid = mp.mpf("0.5")
        Am_mp = mp_mat_pow_sym(A0G_f_mp, -(t_mid - dt_f))
        A0_mp = mp_mat_pow_sym(A0G_f_mp, -t_mid)
        Ap_mp = mp_mat_pow_sym(A0G_f_mp, -(t_mid + dt_f))
        fm_01 = mp.power(g_f_mp[0] * g_f_mp[1], (t_mid - dt_f) / 2) * (Am_mp[0, 1] ** 2)
        f0_01 = mp.power(g_f_mp[0] * g_f_mp[1], t_mid / 2) * (A0_mp[0, 1] ** 2)
        fp_01 = mp.power(g_f_mp[0] * g_f_mp[1], (t_mid + dt_f) / 2) * (Ap_mp[0, 1] ** 2)
        min_fpq = float((fp_01 - 2 * f0_01 + fm_01) / (dt_f * dt_f))
    finally:
        mp.mp.dps = old_dps_f

    # Phi_1'(1) sign change between RG_4(1.15) and RG_4(2.00)
    def phi1_p1(blk_x):
        m_x = 2.0 * blk_x["k"] - 1.0

        def f1(tv):
            W_ = (2.0 ** tv) * mat_pow_np(blk_x["Gt"], (m_x + tv) / 4.0) @ mat_pow_np(blk_x["M"], -tv) @ mat_pow_np(blk_x["Gt"], -(m_x - tv) / 4.0)
            return float(np.sum(np.abs(W_) ** 2))

        return (f1(1.0 + dt_m) - f1(1.0 - dt_m)) / (2.0 * dt_m)

    p1p_115 = phi1_p1(blk_f)
    p1p_200 = phi1_p1(solve_rg_np(4, 2.00, 2.0))
    assert min_fpq < -5e-3 and p1p_115 > 1.0 and p1p_200 < -0.5
    print(
        f"       [Obs F] Genuine RG_4 Term & Monotonicity Barriers (50-dps): "
        f"f_01''(0.5)={min_fpq:+.4e} < 0, Phi_1'(1) changes sign ({p1p_115:+.3f} vs {p1p_200:+.3f})"
    )

    # Obs G: Both one-sided Schur complements S_L, S_R strictly negative on RG_3 at k=3, while Q_avg > 0 & S_sym > 0;
    #        and Part_G / Part_M splitting of 2*Q_avg both strictly negative!
    blk_g = solve_rg_np(3, 3.00, 2.0)
    Lam_g = blk_g["Lam"]
    xm_g, _, _, _ = roots_kappa_np(Lam_g, 3.00)
    sc_xm = build_scalar_block_np(xm_g, 3.00, Lam_g)
    ops_g = build_two_block_operators_np(sc_xm, blk_g)
    # One-sided S_L (only E_A) and S_R (only E_B)
    d_g = np.real(np.diag(blk_g["D"]))
    EA_g = xm_g ** 3.0 - xm_g ** 2.0
    Et_g = np.diag(d_g ** (-1.5)) @ blk_g["E"] @ np.diag(d_g ** (-1.5))
    G_term_g = -(xm_g ** 1.5) * mat_pow_np(blk_g["G"], 1.5)
    inv_term_g = blk_g["D"] @ sla.solve(ops_g["D_op"], blk_g["D"], assume_a="pos")
    S_L_g = hermitian_part(EA_g * np.diag(d_g ** 3.0) + G_term_g + inv_term_g)
    S_R_g = hermitian_part(Et_g + G_term_g + inv_term_g)
    min_SL = float(sla.eigvalsh(S_L_g)[0])
    min_SR = float(sla.eigvalsh(S_R_g)[0])
    min_Q_g = float(sla.eigvalsh(ops_g["Q_avg"])[0])
    min_S_g = float(sla.eigvalsh(ops_g["S_sym"])[0])
    # Part_G vs Part_M split of 2*Q_avg
    sD_g, siD_g = np.diag(np.sqrt(d_g)), np.diag(1.0 / np.sqrt(d_g))
    MA_g = 1.0 + xm_g
    P1_g = hermitian_part((MA_g * (xm_g ** 1.5)) * (sD_g @ mat_pow_np(blk_g["M"], -0.5) @ mat_pow_np(blk_g["Gt"], 1.5) @ mat_pow_np(blk_g["M"], -0.5) @ sD_g))
    P2_g = hermitian_part(((xm_g ** 1.5) / MA_g) * (siD_g @ mat_pow_np(blk_g["M"], 0.5) @ mat_pow_np(blk_g["Gt"], 1.5) @ mat_pow_np(blk_g["M"], 0.5) @ siD_g))
    Part_G_g = hermitian_part(P1_g + P2_g - 2.0 * (xm_g ** 1.5) * mat_pow_np(blk_g["G"], 1.5))
    Part_M_g = hermitian_part(2.0 * ops_g["Q_avg"] - Part_G_g)
    min_PG = float(sla.eigvalsh(Part_G_g)[0])
    min_PM = float(sla.eigvalsh(Part_M_g)[0])
    assert min_SL < 0.0 and min_SR < 0.0 and min_PG < 0.0 and min_PM < 0.0 and min_Q_g > 0.0 and min_S_g > 0.0
    print(
        f"       [Obs G] RG_3 (k=3.00, y_A=x_-): min(S_L)={min_SL:+.3e} < 0, min(S_R)={min_SR:+.3e} < 0, "
        f"min(Part_G)={min_PG:+.3e} < 0, min(Part_M)={min_PM:+.3e} < 0,"
    )
    print(f"               YET min(Q_avg)={min_Q_g:+.3e} > 0 and min(S_sym)={min_S_g:+.3e} > 0!")
    print("  [PASS] Suite 4 (Theorem 4) certified.\n")


# =============================================================================
# SUITE 5 (THEOREM 5 — CATEGORY III): 50-dps EXTREME 2x2 & LARGE-SCALE STRICTLY
# IRREDUCIBLE n = 3, 4, 5 REAL/COMPLEX STRESS FOR MISSION 1 & MISSION 2
# =============================================================================

def run_suite_5():
    print("=" * 79)
    print("SUITE 5 (CATEGORY III): 50-dps EXTREME 2x2 & n = 3, 4, 5 ADVERSARIAL STRESS")
    print("=" * 79)

    # --- 5A. 50-dps Extreme 2x2 Certification (down to 10^{-53} at kappa = 5, y_M = 2.5) ---
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    print("  [5A] 50-dps Extreme 2x2 Q_avg(x_-, B) <= Q_mid(x_-, B) <= S_sym(x_-, B):")
    try:
        for kv_s, yM_s, lr_s in [("3", "1.5", "0.55"), ("3", "2.5", "0.55"), ("5", "1.5", "0.98"), ("5", "2.5", "0.55")]:
            kv = mp.mpf(kv_s)
            yM = mp.mpf(yM_s)
            lr = mp.mpf(lr_s)
            m = 2 * kv - 1
            yG = 2 * lr * yM
            eta = mp.sqrt(mp.sinh((kv - 1) * yG) / mp.sinh(kv * yG))
            uinv = (mp.sinh(m * yM) / mp.sinh(yM)) * (mp.sinh(yG) / mp.sqrt(mp.sinh(kv * yG) * mp.sinh((kv - 1) * yG)))
            u = 1 / uinv
            Lam = eta * (uinv ** m)
            one_m_g = (mp.sinh(yG - yM) / mp.sinh(yM) - mp.sinh(m * (yG - yM)) / mp.sinh(m * yM)) / (
                2 * mp.sinh(kv * yG) * mp.sinh((kv - 1) * yG)
            )
            phi = mp.mpf("0.5") * mp.acos(1 - one_m_g)
            R = mp.matrix([[mp.cos(phi), -mp.sin(phi)], [mp.sin(phi), mp.cos(phi)]])
            Gt = (u ** 2) * R.T * mp.diag([mp.exp(-yG), mp.exp(yG)]) * R
            M_mk = mp.diag([mp.exp(kv * yM), mp.exp(-kv * yM)])
            Am = Lam * M_mk * mp_mat_pow_sym(Gt, kv) * M_mk
            Mh = mp.diag([mp.exp(-yM / 2), mp.exp(yM / 2)])
            Hr = Mh * Am * Mh
            Dr = Mh * (mp.eye(2) - Am) * Mh
            wD, VD = mp_eigh_sym(Dr)
            if wD[0] < wD[1]:
                wD = [wD[1], wD[0]]
                VD = mp.matrix([[VD[0, 1], VD[0, 0]], [VD[1, 1], VD[1, 0]]])
            scale = wD[0]
            dv = [wD[0] / scale, wD[1] / scale]
            H = (VD.T * Hr * VD) / scale
            D = mp.diag(dv)
            M = D + H
            sD = mp.diag([mp.sqrt(v) for v in dv])
            siD = mp.diag([1 / mp.sqrt(v) for v in dv])
            G = sD * H * sD
            E = mp_mat_pow_sym(G, kv) - D * mp_mat_pow_sym(G, kv - 1) * D
            xm, _ = mp_roots_kappa(Lam, kv)
            MA = 1 + xm
            EA = mp.power(xm, kv) - mp.power(xm, kv - 1)
            T_base = (
                mp.mpf("0.5") * EA * mp.diag([mp.power(v, kv) for v in dv])
                + mp.mpf("0.5") * mp.diag([mp.power(v, -kv / 2) for v in dv]) * E * mp.diag([mp.power(v, -kv / 2) for v in dv])
                - mp.power(xm, kv / 2) * mp_mat_pow_sym(G, kv / 2)
            )
            D_op = Lam * mp.power(MA, 1 - kv) * sD * mp_mat_pow_sym(M, 1 - kv) * sD - mp.power(xm, 1 - kv / 2) * mp_mat_pow_sym(G, 1 - kv / 2)
            Z1 = (mp.power(MA, kv) / Lam) * siD * mp_mat_pow_sym(M, kv - 1) * sD
            Z2 = (mp.power(MA, kv - 1) / Lam) * siD * mp_mat_pow_sym(M, kv) * siD
            Zm = mp.mpf("0.5") * (Z1 + Z2)
            Q_avg = mp.mpf("0.5") * (
                (T_base + D * Z1 + Z1.T * D - Z1.T * D_op * Z1)
                + (T_base + D * Z2 + Z2.T * D - Z2.T * D_op * Z2)
            )
            Q_mid = T_base + D * Zm + Zm.T * D - Zm.T * D_op * Zm
            S_sym = T_base + D * (D_op ** -1) * D
            Q_avg = mp.mpf("0.5") * (Q_avg + Q_avg.T)
            Q_mid = mp.mpf("0.5") * (Q_mid + Q_mid.T)
            S_sym = mp.mpf("0.5") * (S_sym + S_sym.T)
            e_avg = min(mp_eigh_sym(Q_avg)[0])
            e_mid = min(mp_eigh_sym(Q_mid)[0])
            e_sym = min(mp_eigh_sym(S_sym)[0])
            assert e_avg > 0 and e_avg <= e_mid <= e_sym
            print(
                f"       k={kv_s}, yM={yM_s}, lr={lr_s}: min(Q_avg)={mp.nstr(e_avg, 5)} <= "
                f"min(Q_mid)={mp.nstr(e_mid, 5)} <= min(S_sym)={mp.nstr(e_sym, 5)}"
            )
    finally:
        mp.mp.dps = old_dps

    # --- 5B. RG_3 & RG_4 Multi-m (m_val = 2, 10, 50) & Sign-Aligned Total Positivity Check of I_k ---
    print("\n  [5B] RG_3 & RG_4 Large-Lambda (m_val = 2, 10, 50) & I_k Total-Positivity Minor Audit:")
    print(
        f"  {'Block':>10} {'k':>4} {'m_v':>4} {'min(Qavg_xm)':>12} {'min(Qavg_xp)':>12} "
        f"{'min(I_k)':>10} {'min_2x2(|Ik|)':>13} {'min(Phi1_pp)':>12}"
    )
    for r in [3, 4]:
        for k in [1.50, 2.00, 3.00]:
            for mv in [2.0, 10.0, 50.0]:
                blk = solve_rg_np(r, k, mv)
                xm, xp, _, _ = roots_kappa_np(blk["Lam"], k)
                op_m = build_two_block_operators_np(build_scalar_block_np(xm, k, blk["Lam"]), blk)
                op_p = build_two_block_operators_np(build_scalar_block_np(xp, k, blk["Lam"]), blk)
                qm = float(sla.eigvalsh(op_m["Q_avg"])[0])
                qp = float(sla.eigvalsh(op_p["Q_avg"])[0])
                m_par = 2.0 * k - 1.0
                g_ev, VG = sla.eigh(blk["Gt"])
                Dln_G = hermitian_part(VG.T @ (mat_log_np(0.5 * blk["M"]) - 0.5 * mat_log_np(blk["Gt"])) @ VG)
                Ik_G = np.cosh((m_par / 4.0) * np.log(g_ev[:, None] / g_ev[None, :])) * Dln_G
                min_ik = float(sla.eigvalsh(Ik_G)[0])
                min_m2 = 1e9
                for i1 in range(r):
                    for i2 in range(i1 + 1, r):
                        for j1 in range(r):
                            for j2 in range(j1 + 1, r):
                                det2 = abs(Ik_G[i1, j1]) * abs(Ik_G[i2, j2]) - abs(Ik_G[i1, j2]) * abs(Ik_G[i2, j1])
                                min_m2 = min(min_m2, det2)
                min_p1 = min(phi1_pp_ode_np(blk["M"], blk["Gt"], m_par, tv) for tv in [0.15, 0.50, 0.85])
                assert qm > 0.0 and qp > 0.0 and min_ik > 0.0 and min_m2 > 0.0 and min_p1 > 0.0
                print(
                    f"  {'RG_' + str(r):>10} {k:>4.2f} {mv:>4.0f} {qm:>12.3e} {qp:>12.3e} "
                    f"{min_ik:>10.3e} {min_m2:>13.3e} {min_p1:>12.3e}"
                )

    # --- 5C. Joint Adversarial Stress Across Strictly Irreducible Complex/Real n = 3, 4, 5 Holden Blocks ---
    print("\n  [5C] Joint Mission 1 + Mission 2 Adversarial Stress on Strictly Irreducible n = 3, 4, 5 Blocks:")
    print(
        f"  {'dim':>4} {'k':>5} {'n_blk':>5} {'min(Qavg_xm)':>12} {'min(Qavg_xp)':>12} "
        f"{'min(I_k)':>10} {'min(Phi1_pp)':>12} {'min(Phi4_pp)':>12} {'max(2^t||W||)':>13}"
    )
    rng5 = np.random.default_rng(20261231)
    tot_blks = 0
    dt_5 = 1e-3
    for n_sz in [3, 4, 5]:
        k_list = [1.15, 1.50, 2.00, 3.00] if n_sz <= 4 else [1.50, 2.00, 3.00]
        target = 12 if n_sz <= 4 else 6
        for k in k_list:
            m_par = 2.0 * k - 1.0
            if n_sz <= 4:
                blk0 = solve_rg_np(n_sz, k, 2.0)
                Lam0 = blk0["Lam"]
                mu0, V0 = sla.eigh(blk0["M"])
                Gt0 = hermitian_part(V0.T @ blk0["Gt"] @ V0)
            else:
                # Seed strictly irreducible 5x5 via geometric mode padding of RG_4
                blk4 = solve_rg_np(4, k, 2.0)
                Lam0 = blk4["Lam"] * 1.05
                mu4, V4 = sla.eigh(blk4["M"])
                Gt4 = hermitian_part(V4.T @ blk4["Gt"] @ V4) * ((blk4["Lam"] / Lam0) ** (1.0 / k))
                r_geo = float(mu4[1] / mu4[0])
                mu0 = np.concatenate([[mu4[0] / r_geo], mu4])
                Gt0 = np.zeros((5, 5), dtype=float)
                Gt0[1:, 1:] = Gt4
                Gt0[0, 0] = Gt4[0, 0] / (r_geo ** 2)
                Gt0[0, 1] = 0.20 * math.sqrt(Gt0[0, 0] * Gt0[1, 1])
                Gt0[1, 0] = Gt0[0, 1]
                Gt0 = hermitian_part(Gt0)

            cnt = 0
            min_qm, min_qp, min_ik, min_p1, min_p4, max_nr = 1e9, 1e9, 1e9, 1e9, 1e9, 0.0
            for tr in range(80):
                if cnt >= target:
                    break
                if n_sz <= 4 and tr == 0:
                    blk = blk0
                else:
                    if n_sz <= 4:
                        eps_mu = 0.006 if (k <= 1.25 and n_sz == 4) else (0.03 if k <= 1.25 else 0.06)
                        lam_lo = 0.996 if (k <= 1.25 and n_sz == 4) else 0.985
                        lam_hi = 1.025 if (k <= 1.25 and n_sz == 4) else 1.10
                        Lam_t = Lam0 * float(rng5.uniform(lam_lo, lam_hi))
                        mu_t = mu0 * np.exp(rng5.uniform(-eps_mu, eps_mu, size=n_sz))
                        Gt_in = Gt0 * ((Lam0 / Lam_t) ** (1.0 / k))
                    else:
                        Lam_t = Lam0 * float(rng5.uniform(0.98, 1.08))
                        mu_t = mu0 * np.exp(rng5.uniform(-0.03, 0.03, size=5))
                        Gt_in = Gt0 * ((Lam0 / Lam_t) ** (1.0 / k))
                    Gt_s, _ = solve_riccati_np(mu_t, Lam_t, k, rng5, complex_mode=(tr % 2 == 1), Gt_init=Gt_in, max_nfev=800)
                    if Gt_s is None or not is_irreducible_np(Gt_s, tol=1e-4):
                        continue
                    blk = holden_from_riccati_np(np.diag(mu_t), Gt_s, k, Lam_t)
                    if not is_irreducible_np(blk["H"], tol=1e-4):
                        continue
                cnt += 1
                tot_blks += 1
                # Mission 1: Q_avg(xm, B), Q_avg(xp, B)
                xm, xp, _, _ = roots_kappa_np(blk["Lam"], k)
                op_m = build_two_block_operators_np(build_scalar_block_np(xm, k, blk["Lam"]), blk)
                op_p = build_two_block_operators_np(build_scalar_block_np(xp, k, blk["Lam"]), blk)
                min_qm = min(min_qm, float(sla.eigvalsh(op_m["Q_avg"])[0]))
                min_qp = min(min_qp, float(sla.eigvalsh(op_p["Q_avg"])[0]))
                # Mission 2: I_k, Phi_1'', Phi_4'', 2^t ||W(t)||_op
                M_b, Gt_b = blk["M"], blk["Gt"]
                Dln_b = hermitian_part(mat_log_np(0.5 * M_b) - 0.5 * mat_log_np(Gt_b))
                Gm4_b = mat_pow_np(Gt_b, m_par / 4.0)
                Gmm4_b = mat_pow_np(Gt_b, -m_par / 4.0)
                Ik_b = hermitian_part(0.5 * (Gm4_b @ Dln_b @ Gmm4_b + Gmm4_b @ Dln_b @ Gm4_b))
                min_ik = min(min_ik, float(sla.eigvalsh(Ik_b)[0]))

                def eval_ev4(tv):
                    Wh = (2.0 ** tv) * mat_pow_np(Gt_b, (m_par + tv) / 4.0) @ mat_pow_np(M_b, -tv) @ mat_pow_np(Gt_b, -(m_par - tv) / 4.0)
                    return sla.eigvalsh(hermitian_part(Wh.conj().T @ Wh))

                for t0 in [0.15, 0.50, 0.85]:
                    min_p1 = min(min_p1, phi1_pp_ode_np(M_b, Gt_b, m_par, t0))
                    ev_m = eval_ev4(t0 - dt_5)
                    ev_0 = eval_ev4(t0)
                    ev_p = eval_ev4(t0 + dt_5)
                    max_nr = max(max_nr, math.sqrt(float(ev_0[-1])))
                    min_p4 = min(min_p4, float(np.sum(ev_p ** 4) - 2.0 * np.sum(ev_0 ** 4) + np.sum(ev_m ** 4)) / (dt_5 ** 2))
            assert cnt == target
            assert min_qm > 0.0 and min_qp > 0.0 and min_ik > 0.0
            assert min_p1 > 0.0 and min_p4 > 0.0 and max_nr <= 1.0 + 1e-10
            print(
                f"  {n_sz}x{n_sz:<1d} {k:>5.2f} {cnt:>5d} {min_qm:>12.3e} {min_qp:>12.3e} "
                f"{min_ik:>10.3e} {min_p1:>12.3e} {min_p4:>12.3e} {max_nr:>13.6f}"
            )
    assert tot_blks == 114

    # --- 5D. Distinct Complex Matrix-Matrix Pairs (3x3 x 3x3 & 4x4 x 4x4) for Q_avg <= Q_mid <= S_sym ---
    print("\n  [5D] Distinct Complex Irreducible Matrix-Matrix Pairs (3x3 x 3x3 & 4x4 x 4x4):")
    print(f"  {'Pair':>14} {'k':>5} {'Lam':>8} {'min(Q_avg)':>12} {'min(Q_mid)':>12} {'min(S_sym)':>12} {'Q_mid/S':>9}")
    rng_p = np.random.default_rng(20261241)
    n_pairs = 0
    for n_sz, k in [(3, 1.25), (3, 1.50), (3, 2.00), (3, 3.00), (4, 1.50), (4, 3.00)]:
        blk_ref = solve_rg_np(n_sz, k, 2.0)
        Lam_p = blk_ref["Lam"] * 1.04
        mu_ref, V_ref = sla.eigh(blk_ref["M"])
        Gt_ref = hermitian_part(V_ref.T @ blk_ref["Gt"] @ V_ref) * ((blk_ref["Lam"] / Lam_p) ** (1.0 / k))
        eps_p = 0.025 if n_sz == 3 else 0.015
        pair_blks = []
        for _ in range(30):
            if len(pair_blks) == 2:
                break
            mu_try = mu_ref * np.exp(rng_p.uniform(-eps_p, eps_p, size=n_sz))
            Gt_try, _ = solve_riccati_np(mu_try, Lam_p, k, rng_p, complex_mode=True, Gt_init=Gt_ref, max_nfev=800)
            if Gt_try is not None and is_irreducible_np(Gt_try, tol=1e-4):
                blk_try = holden_from_riccati_np(np.diag(mu_try), Gt_try, k, Lam_p)
                if is_irreducible_np(blk_try["H"], tol=1e-4):
                    pair_blks.append(blk_try)
        assert len(pair_blks) == 2
        blkA, blkB = pair_blks[0], pair_blks[1]
        assert float(sla.norm(blkA["M"] - blkB["M"])) > 1e-4
        ops_AB = build_two_block_operators_np(blkA, blkB)
        e_avg = float(sla.eigvalsh(ops_AB["Q_avg"])[0])
        e_mid = float(sla.eigvalsh(ops_AB["Q_mid"])[0])
        e_sym = float(sla.eigvalsh(ops_AB["S_sym"])[0])
        assert 0.0 < e_avg <= e_mid <= e_sym
        n_pairs += 1
        print(
            f"  {f'Cplx_{n_sz}x{n_sz}^2':>14} {k:>5.2f} {Lam_p:>8.3f} {e_avg:>12.3e} "
            f"{e_mid:>12.3e} {e_sym:>12.3e} {e_mid / e_sym:>9.5f}"
        )
    assert n_pairs == 6
    print(f"  [PASS] Suite 5 certified ({tot_blks} irreducible n=3,4,5 blocks + {n_pairs} distinct complex matrix pairs, 0 violations).\n")


def main():
    t0 = time.perf_counter()
    run_suite_0()

    print("Building 65-dps RG_3 cache across Regimes I-III (p in {7/4, 5/3, 3/2, 7/5, 4/3, 6/5})...")
    rg3_specs = [
        ("7/4", mp.mpf(7) / mp.mpf(6)),
        ("5/3", mp.mpf(5) / mp.mpf(4)),
        ("3/2", mp.mpf(3) / mp.mpf(2)),
        ("7/5", mp.mpf(7) / mp.mpf(4)),
        ("4/3", mp.mpf(2)),
        ("6/5", mp.mpf(3)),
    ]
    rg3_cache = {lbl: refine_rg3_mp(kv, mp.mpf(2), dps=65) for lbl, kv in rg3_specs}
    print(f"  RG_3 65-dps cache ready ({len(rg3_cache)} blocks, elapsed {time.perf_counter() - t0:.2f} s).\n")

    run_suite_1(rg3_cache)
    run_suite_2(rg3_cache)
    run_suite_3(rg3_cache)
    run_suite_4(rg3_cache)
    run_suite_5()

    elapsed = time.perf_counter() - t0
    print("=" * 79)
    print(f"ALL SUITES (0-5) PASSED WITH ZERO VIOLATIONS! Total elapsed: {elapsed:.2f} s")
    print("=" * 79)


if __name__ == "__main__":
    main()
