#!/usr/bin/env python3
"""
v10_dual_half_kappa_proof.py — Self-contained verification and zero-float mpmath.iv
certification suite for Step-2 Dual Half p in (1, 3/2] (kappa in [3/2, infty)) of
Open Problem MI-20:

  "The Dual Half p in (1, 3/2] of Open Problem MI-20:
   Hadamard Three-Lines Log-Convexity, Universal Kubo-Ando Polar Domain Positivity,
   Furuta Cubic Barrier, P0-Eigenbasis Loewner Decomposition, L-Block Tensor No-Go
   Obstruction for Regime III, and L4-Lifted Outward kappa-Continuation"

Suites (100% self-contained: stdlib + numpy + scipy + mpmath + sympy only):
  Suite 0 — AST Self-Audit (0 unused locals, 0 float literals in _iv_* functions,
            0 forbidden workspace references) + 8 Exact SymPy Symbolic Certifications.
  Suite 1 — Theorem 1: 6-Line Hadamard Three-Lines Exact Log-Convexity of C_p^C(m)
            in 1/p + 4-Line Proof of C_2^C(m) = sqrt((1 + sqrt(m))/2) + 100% Zero-Float
            Pure mpmath.iv 2D All-delta Certification of C_{3/2}(m), C_{4/3}(m), and
            Certified All-n Upper Bounds Across the Entire Dual Half p in (1, 3/2]
            (and Regime I cross-check) vs C_{1x1} and C_{NLH}.
  Suite 2 — Theorems 2 & 3: 3-Line Kubo-Ando Universal All-p Polar Domain Positivity
            (G_tilde <= x_+/(1+x_+)^2 M^2 and Q_tilde <= sqrt(x_+)/(1+x_+) M, with
            uniform spectral gap 1/(1+x_+)) + 1-Line kappa-Free Polar Complete Square +
            3-Line Furuta Cubic Barrier M^3 <= (1+x_+)^3 D^3 on ALL kappa >= 2
            (extending W_1 <= (1+x_+)^{2k-2} I and C_{NLH} to all p in [5/4, 3/2]) +
            Explicit Sharpness Counterexamples (Y fails at kap=2.5, Lam=844.93;
            non-Holden fails M^3 <= (1+x_+)^3 D^3).
  Suite 3 — Theorem 4: Exact P0-Eigenbasis Loewner Representation of [E_kappa, D] = 0
            and M-Free Dual Core D^{1/2} J_D(s) D^{1/2} = (L_{1/k}/(p_i p_j)) o D + diag
            (universally PSD Hadamard kernel for all kappa > 1; exact Cauchy kernel at
            kappa = 2), Exact n = 2 Determinant Law, Exact All-kappa Free-Energy Identity
            MASTER-1, and Non-Holden [E_kappa, D] = 0 Counterexample.
  Suite 4 — Theorem 5: Exact 3-Line L-Block Tensor No-Go Theorem for Regime III
            (kappa > 2), Exact beta in {1/2, 1} Complete Squares & Holden-Eliminated
            Q_beta Identity, 2-Line Scalar Q_beta(x_-, x_+) >= 0 Proof, Sharp Lam < 2^{2k-1}
            Failure Anatomy at kappa in (1, 1.15), Compressed F_4(Q_A)/G_4(X_A) Sharpness,
            and Continuous beta-Interpolation Flow I_beta between Dual and Primal.
  Suite 5 — Discovery 6: L4 (d_min-Scaled D(kappa)) Outward kappa-Continuation Lift
            (FULL-OPERATOR D_{L4} > 0 and forward-invariance d/dk(Ehat/sp) < 0 on
            delta_req = 0 arches and complex C^3 blocks across kappa = 1.75..3.0, plus
            honest RG4 & delta_req > 0 failure boundaries), Exact Term-by-Term
            Decomposition (meas + op_exp + dH_holden), and kappa = 2 Rosetta Stone
            Spectrum + Pushforward-Measure Disproof.

Run: python3 -B -u -W default v10_dual_half_kappa_proof.py
"""
import ast
import hashlib
import math
import time
import numpy as np
import scipy.linalg as la
from scipy.optimize import brentq, least_squares, linprog
import mpmath as mp
import sympy as sp


# ==============================================================================
# SHARED FLOAT64 LINEAR ALGEBRA & HOLDEN / RG HELPERS (OUTSIDE _iv_* ZONE)
# ==============================================================================
def matpow(A, alpha):
    Ah = 0.5 * (A + A.conj().T)
    w, V = la.eigh(Ah)
    if float(np.min(w)) <= 1e-300:
        raise ValueError(f"non-PD matrix in matpow: min eig = {float(np.min(w))}")
    return (V * (w ** alpha)) @ V.conj().T


def roots_kappa(Lam, kappa):
    t_min = math.log((kappa - 1.0) / kappa)
    logL = math.log(Lam)

    def fns(t):
        l1e = t + math.log1p(math.exp(-t)) if t > 0.0 else math.log1p(math.exp(t))
        return (2.0 * kappa - 1.0) * l1e - (kappa - 1.0) * t - logL

    lo, hi = t_min - 1.0, t_min + 1.0
    while fns(lo) < 0.0:
        lo -= 20.0
    while fns(hi) < 0.0:
        hi += 20.0
    xm = math.exp(brentq(fns, lo, t_min, xtol=1e-15))
    xp = math.exp(brentq(fns, t_min, hi, xtol=1e-15))
    sm = (xm ** (kappa - 1.0)) * (xm - 1.0)
    sp_v = (xp ** (kappa - 1.0)) * (xp - 1.0)
    return xm, xp, sm, sp_v


def scalar_1x1(kappa, m_val=2.0):
    L0 = 2.0 ** (2.0 * kappa - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while roots_kappa(hi, kappa)[3] + (m_val - 1.0) * roots_kappa(hi, kappa)[2] < 0.0:
        hi *= 2.0
    return float(
        brentq(
            lambda L: roots_kappa(L, kappa)[3] + (m_val - 1.0) * roots_kappa(L, kappa)[2],
            L0 + 1e-12,
            hi,
            xtol=1e-15,
        )
    )


def d_min_exact(Lam, kappa):
    xm = roots_kappa(Lam, kappa)[0]
    rhs = xm / (1.0 + xm)

    def f_dm(d):
        return d * (1.0 - d ** (2.0 * kappa - 2.0)) / ((1.0 + d) * (1.0 - d ** (2.0 * kappa - 1.0))) - rhs

    return float(brentq(f_dm, 1e-12, 1.0 - 1e-12, xtol=1e-15))


def eval_Ehat(dd, XX, kap):
    G = (dd[:, None] * XX) * dd[None, :]
    E = matpow(G, kap) - (dd[:, None] * matpow(G, kap - 1.0)) * dd[None, :]
    Eh = ((dd ** (-kap))[:, None] * E) * (dd ** (-kap))[None, :]
    return 0.5 * (Eh + Eh.conj().T)


def solve_holden(kappa, Lam, dd, X_init):
    n = len(dd)
    triu = np.triu_indices(n)
    off = np.triu_indices(n, 1)
    is_cplx = np.iscomplexobj(X_init)
    w0, V0 = la.eigh(0.5 * (X_init + X_init.conj().T))
    S0 = (V0 * np.log(np.maximum(w0, 1e-20))) @ V0.conj().T
    k1 = len(triu[0])
    x0 = np.concatenate([np.real(S0[triu]), np.imag(S0[off])]) if is_cplx else np.real(S0[triu])
    sD = np.sqrt(dd)
    D = np.diag(dd)
    w_sc = 1.0 / np.outer(dd ** (kappa - 0.5), dd ** (kappa - 0.5))

    def unpack(x):
        if is_cplx:
            S = np.zeros((n, n), dtype=complex)
            S[triu] = x[:k1]
            S = S + S.T - np.diag(np.diag(S))
            S[off] += 1j * x[k1:]
            S[(off[1], off[0])] -= 1j * x[k1:]
        else:
            S = np.zeros((n, n))
            S[triu] = x
            S = S + S.T - np.diag(np.diag(S))
        w, V = la.eigh(S)
        return (V * np.exp(np.clip(w, -22.0, 22.0))) @ V.conj().T

    def res(x):
        X = unpack(x)
        H = (sD[:, None] * X) * sD[None, :]
        M = D + H
        G = 0.5 * ((dd[:, None] * X) * dd[None, :] + ((dd[:, None] * X) * dd[None, :]).conj().T)
        if float(np.min(la.eigvalsh(G))) <= 1e-28 or float(np.min(la.eigvalsh(M))) <= 1e-28:
            return np.full(len(x0), 1e6)
        R = (matpow(M, 2.0 * kappa - 1.0) - Lam * ((sD[:, None] * matpow(G, kappa - 1.0)) * sD[None, :])) * w_sc
        return np.concatenate([np.real(R[triu]), np.imag(R[off])]) if is_cplx else np.real(R[triu])

    sol = least_squares(res, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
    return unpack(sol.x), float(np.linalg.norm(sol.fun))


def build_rg_p32(r_target=4):
    L1 = scalar_1x1(1.5, 2.0)
    xm, xp, _, _ = roots_kappa(L1, 1.5)
    qm, qp = math.sqrt(xm), math.sqrt(xp)
    ds = np.array([1.0, 0.075])
    Qs = np.array([[qm, -0.15], [-0.15, 0.50 * qp]])
    Ls = L1 * 1.003
    for rk in range(2, r_target + 1):
        if rk >= 3:
            ratio = ds[-1] / ds[-2] if rk > 3 else 0.25
            ds = np.concatenate([ds, [ds[-1] * max(0.15, min(0.8, ratio * 0.9))]])
            Qn = np.zeros((rk, rk))
            Qn[: rk - 1, : rk - 1] = Qs
            Qn[rk - 1, rk - 1] = min(0.96 * qp, Qs[-1, -1] + 0.25 * (qp - Qs[-1, -1]))
            Qn[: rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            Qn[rk - 1, : rk - 1] = Qn[: rk - 1, rk - 1]
            Qs = Qn
        triu = np.triu_indices(rk)
        x0 = np.concatenate([[Ls], np.log(ds[1:]), Qs[triu]])

        def rq(x):
            Lv = x[0]
            dd = np.concatenate([[1.0], np.exp(x[1:rk])])
            QQ = np.zeros((rk, rk))
            QQ[triu] = x[rk:]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            sp_v = roots_kappa(Lv, 1.5)[3]
            D = np.diag(dd)
            H = QQ @ D @ QQ
            R1 = (D + H) @ (D + H) - Lv * D @ QQ @ D
            F = QQ @ D @ QQ @ D @ QQ - D @ QQ @ D
            R2 = F - np.diag(np.concatenate([[-sp_v], sp_v * (dd[1:] ** 2)]))
            w = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * w)[triu], (R2 * w)[triu]])

        sol = least_squares(rq, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=10000)
        Ls = float(sol.x[0])
        ds = np.concatenate([[1.0], np.exp(sol.x[1:rk])])
        Qs = np.zeros((rk, rk))
        Qs[triu] = sol.x[rk:]
        Qs = Qs + Qs.T - np.diag(np.diag(Qs))
    sD = np.sqrt(ds)
    H = Qs @ np.diag(ds) @ Qs
    X = ((1.0 / sD)[:, None] * H) * (1.0 / sD)[None, :]
    return Ls, ds, 0.5 * (X + X.T)


def solve_rg_real(kappa, m_val, Lam_init, d_init, X_init):
    r = len(d_init)
    triu = np.triu_indices(r)
    w0, V0 = la.eigh(0.5 * (X_init + X_init.T))
    S0 = (V0 * np.log(np.maximum(w0, 1e-12))) @ V0.T
    L0 = 2.0 ** (2.0 * kappa - 1.0)
    x0 = np.concatenate([[math.log(max(Lam_init - L0, 1e-6))], np.log(d_init[1:]), S0[triu]])

    def unpack(x):
        Lv = L0 + math.exp(min(x[0], 30.0))
        dd = np.concatenate([[1.0], np.exp(np.clip(x[1:r], -35.0, -1e-6))])
        S = np.zeros((r, r))
        S[triu] = x[r:]
        S = S + S.T - np.diag(np.diag(S))
        w, V = la.eigh(S)
        return Lv, dd, (V * np.exp(np.clip(w, -40.0, 40.0))) @ V.T

    def res(x):
        Lv, dd, X = unpack(x)
        sp_v = roots_kappa(Lv, kappa)[3]
        sD = np.sqrt(dd)
        D = np.diag(dd)
        H = (sD[:, None] * X) * sD[None, :]
        M = D + H
        G = (dd[:, None] * X) * dd[None, :]
        R1 = (matpow(M, 2.0 * kappa - 1.0) - Lv * ((sD[:, None] * matpow(G, kappa - 1.0)) * sD[None, :])) / np.outer(
            dd ** (kappa - 0.5), dd ** (kappa - 0.5)
        )
        Eh = eval_Ehat(dd, X, kappa)
        r_e = [(Eh[i, i] - sp_v) / sp_v for i in range(1, r)]
        r_e.append((Eh[0, 0] + sp_v / (m_val - 1.0)) / sp_v)
        return np.concatenate([R1[triu], r_e])

    sol = least_squares(res, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=5000)
    Lv, dd, X = unpack(sol.x)
    return Lv, dd, X, float(np.linalg.norm(sol.fun))


def dual_measure(dd, XX):
    G = (dd[:, None] * XX) * dd[None, :]
    Q = ((dd ** (-0.5))[:, None] * matpow(G, 0.5)) * (dd ** (-0.5))[None, :]
    wq, Vq = la.eigh(0.5 * (Q + Q.conj().T))
    return wq, np.abs(Vq[0, :]) ** 2


def pri_measure(XX):
    wx, Vx = la.eigh(0.5 * (XX + XX.conj().T))
    return wx, np.abs(Vx[0, :]) ** 2


def eval_cI_dual(dd, XX, Lv, sp_v, delta, kap, m_val, atoms, wts):
    n = len(dd)
    sD = np.sqrt(dd)
    H = (sD[:, None] * XX) * sD[None, :]
    G = (dd[:, None] * XX) * dd[None, :]
    M = np.diag(dd) + H
    Y = ((dd ** (0.5 - kap))[:, None] * matpow(G, kap - 0.5)) * (dd ** (0.5 - kap))[None, :]
    W1i = ((dd ** (kap - 1.0))[:, None] * matpow(M, 2.0 - 2.0 * kap)) * (dd ** (kap - 1.0))[None, :]
    P = ((dd ** (kap - 1.5))[:, None] * matpow(G, 1.5 - kap)) * (dd ** (kap - 1.5))[None, :]
    acc = np.zeros((n, n), dtype=XX.dtype)
    for s_v, w_v in zip(atoms, wts):
        K = (sp_v + delta) * np.eye(n) - s_v * Y + la.inv(Lv * W1i - s_v * P)
        acc += w_v * la.inv(0.5 * (K + K.conj().T))
    c_val = (m_val / (m_val - 1.0)) * (sp_v + delta)
    return c_val * 0.5 * (acc + acc.conj().T)


def eval_cI_pri(dd, XX, Lv, sp_v, delta, kap, m_val, atoms, wts):
    n = len(dd)
    sD = np.sqrt(dd)
    H = (sD[:, None] * XX) * sD[None, :]
    G = (dd[:, None] * XX) * dd[None, :]
    M = np.diag(dd) + H
    Z = ((dd ** (1.0 - kap))[:, None] * matpow(G, kap - 1.0)) * (dd ** (1.0 - kap))[None, :]
    T1 = ((dd ** (kap - 1.5))[:, None] * matpow(M, 3.0 - 2.0 * kap)) * (dd ** (kap - 1.5))[None, :]
    T2 = ((dd ** (kap - 2.0))[:, None] * matpow(G, 2.0 - kap)) * (dd ** (kap - 2.0))[None, :]
    acc = np.zeros((n, n), dtype=XX.dtype)
    for x_v, w_v in zip(atoms, wts):
        g = (1.0 + x_v) / Lv
        K = (sp_v + delta) * np.eye(n) - x_v * Z + g * la.inv(T1 - g * T2)
        acc += w_v * la.inv(0.5 * (K + K.conj().T))
    c_val = (m_val / (m_val - 1.0)) * (sp_v + delta)
    return c_val * 0.5 * (acc + acc.conj().T)


def get_sparse_rational_measure(kap, Lv_cert, m_val, rg_atoms=None):
    """Float64 LP heuristic producing an exact integer-rational candidate probability measure
    for zero-float mpmath.iv certification at p = 3/2 (kap = 3/2) or p = 4/3 (kap = 2)."""
    _, xp, _, sp_v = roots_kappa(Lv_cert, kap)
    xs = np.unique(np.concatenate([[0.0], np.geomspace(1e-5, xp, 80), np.linspace(0.0, xp, 180)]))
    if kap == 1.5:
        a = math.sqrt(xp)
        base_grid = np.unique(np.concatenate([[0.0], np.geomspace(1e-4, a * 0.985, 35), np.linspace(0.0, a * 0.985, 50)]))
        if rg_atoms is not None:
            safe_rg = rg_atoms[rg_atoms < a * 0.992]
            grid = np.unique(np.concatenate([base_grid, safe_rg]))
        else:
            grid = base_grid
        M = np.zeros((len(xs), len(grid)))
        for i, xv in enumerate(xs):
            for j, qv in enumerate(grid):
                M[i, j] = 1.0 / (sp_v - xv * qv + (1.0 + xv) / (Lv_cert - qv * (1.0 + xv)))
    else:
        base_grid = np.unique(np.concatenate([[0.0], np.geomspace(1e-4, xp * 0.98, 35), np.linspace(0.0, xp * 0.98, 50)]))
        if rg_atoms is not None:
            safe_rg = rg_atoms[rg_atoms < xp * 0.988]
            grid = np.unique(np.concatenate([base_grid, safe_rg]))
        else:
            grid = base_grid
        M = np.zeros((len(xs), len(grid)))
        for i, xv in enumerate(xs):
            for j, yv in enumerate(grid):
                M[i, j] = 1.0 / (sp_v - xv * yv + ((1.0 + xv) * (1.0 + yv)) / (Lv_cert - (1.0 + xv) * (1.0 + yv)))
    res = linprog(np.ones(len(grid)), A_ub=-M, b_ub=-np.ones(len(xs)), bounds=(0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed at kap={kap}, m={m_val}")
    supp = np.where(res.x > 1e-6)[0]
    wts = res.x[supp] / float(np.sum(res.x[supp]))
    ats = grid[supp]
    a_den = 10 ** 7
    a_nums = [int(round(float(v) * a_den)) for v in ats]
    w_nums = [max(1, int(round(float(v) * a_den))) for v in wts]
    w_den = sum(w_nums)
    return a_nums, a_den, w_nums, w_den


# ==============================================================================
# ZERO-FLOAT PURE MPMATH.IV CERTIFICATION ZONE (AST-AUDITED: ZERO FLOAT LITERALS)
# ==============================================================================
def _iv_rat(num, den):
    return mp.iv.mpf(num) / mp.iv.mpf(den)


def _iv_eval_holden_log(t_iv, kappa_iv, logL_iv):
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    l1e = mp.iv.log(one + mp.iv.exp(t_iv))
    return (two * kappa_iv - one) * l1e - (kappa_iv - one) * t_iv - logL_iv


def _iv_bisect_monotone(fn_iv, lo_mpf, hi_mpf, n_iter):
    two = mp.iv.mpf(2)
    a = mp.iv.mpf(lo_mpf)
    b = mp.iv.mpf(hi_mpf)
    fa = fn_iv(a)
    fb = fn_iv(b)
    if not ((fa.b < 0 and fb.a > 0) or (fa.a > 0 and fb.b < 0)):
        raise ValueError("Invalid IVT bracket in _iv_bisect_monotone")
    inc = fa.b < 0
    for _ in range(n_iter):
        mid_pt = mp.iv.mpf(((a + b) / two).mid)
        fm = fn_iv(mid_pt)
        if fm.a > 0:
            if inc:
                b = mid_pt
            else:
                a = mid_pt
        elif fm.b < 0:
            if inc:
                a = mid_pt
            else:
                b = mid_pt
        else:
            break
    return mp.iv.mpf([a.a, b.b])


def _iv_roots_at_Lam(L_iv, kappa_iv):
    one = mp.iv.mpf(1)
    logL_iv = mp.iv.log(L_iv)
    t_min_iv = mp.iv.log((kappa_iv - one) / kappa_iv)
    lo_m = t_min_iv.a - mp.mpf(1)
    while _iv_eval_holden_log(mp.iv.mpf(lo_m), kappa_iv, logL_iv).a <= 0:
        lo_m = lo_m - mp.mpf(15)
    hi_p = t_min_iv.b + mp.mpf(1)
    while _iv_eval_holden_log(mp.iv.mpf(hi_p), kappa_iv, logL_iv).a <= 0:
        hi_p = hi_p + mp.mpf(15)
    tm_iv = _iv_bisect_monotone(lambda t: _iv_eval_holden_log(t, kappa_iv, logL_iv), lo_m, t_min_iv.a, 120)
    tp_iv = _iv_bisect_monotone(lambda t: _iv_eval_holden_log(t, kappa_iv, logL_iv), t_min_iv.b, hi_p, 120)
    xm_iv = mp.iv.exp(tm_iv)
    xp_iv = mp.iv.exp(tp_iv)
    sm_iv = (xm_iv ** (kappa_iv - one)) * (xm_iv - one)
    sp_iv = (xp_iv ** (kappa_iv - one)) * (xp_iv - one)
    return xm_iv, xp_iv, sm_iv, sp_iv


def _iv_C_from_Lam(L_iv, kappa_iv):
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    return (L_iv / (two ** (two * kappa_iv - one))) ** (one / (two * kappa_iv))


def _iv_certify_C1x1(kappa_iv, m_int):
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    m_iv = mp.iv.mpf(m_int)
    L0_iv = two ** (two * kappa_iv - one)

    def g_1x1(Lv):
        _, _, sm, sp_iv = _iv_roots_at_Lam(Lv, kappa_iv)
        return sp_iv + (m_iv - one) * sm

    lo = L0_iv.b + _iv_rat(1, 10 ** 14).b
    hi = (L0_iv * two + m_iv).b
    while g_1x1(mp.iv.mpf(hi)).a <= 0:
        hi = hi * mp.mpf(2)
    L1_iv = _iv_bisect_monotone(g_1x1, lo, hi, 110)
    return _iv_C_from_Lam(L1_iv, kappa_iv)


def _iv_certify_anchor_balayage(is_p32, L_num, L_den, m_int, a_nums, a_den, w_nums, w_den):
    """100% zero-float pure mpmath.iv 2D branch-and-bound proof of the all-delta >= 0
    1-variable balayage inequality at p = 3/2 or p = 4/3 on (x, u) in [0, x_+] x [0, 1]
    (u = 1/(1 + delta)), certifying C_p^C(m) <= (L / 2^{2k-1})^{1/(2k)} unconditionally."""
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    L_iv = _iv_rat(L_num, L_den)
    if is_p32:
        kap_iv = _iv_rat(3, 2)
        a_iv = _iv_bisect_monotone(lambda a: (one + a * a) ** 2 - L_iv * a, mp.mpf(1), L_iv.b, 110)
        xp_iv = a_iv * a_iv
        sp_iv = a_iv * (xp_iv - one)
    else:
        kap_iv = mp.iv.mpf(2)
        xp_iv = _iv_bisect_monotone(lambda x: (one + x) ** 3 - L_iv * x, mp.mpf(1), L_iv.b, 110)
        sp_iv = xp_iv * (xp_iv - one)

    ats_iv = [_iv_rat(n, a_den) for n in a_nums]
    wts_iv = [_iv_rat(n, w_den) for n in w_nums]
    # Verify exact probability normalization sum(w_j) == 1
    if sum(w_nums) != w_den:
        raise AssertionError("Weights do not sum to 1 exactly")
    thresh = _iv_rat(m_int - 1, m_int)
    sp_lo = mp.iv.mpf(sp_iv.a)

    def eval_K(x_pt, at):
        if is_p32:
            den_k = L_iv - at * (one + x_pt)
            if den_k.a <= 0:
                return None
            return sp_iv - x_pt * at + (one + x_pt) / den_k
        den_k = L_iv - (one + x_pt) * (one + at)
        if den_k.a <= 0:
            return None
        return sp_iv - x_pt * at + ((one + x_pt) * (one + at)) / den_k

    # Step 1 (1D): Rigorously certify den_k > 0 and K_at(x) > 0 on ALL x in [0, xp_iv.b] for every atom!
    for at in ats_iv:
        if eval_K(mp.iv.mpf(xp_iv.b), at) is None:
            raise AssertionError("Denominator positivity failed at x_+ in _iv_certify_anchor_balayage")
        stk1 = [(mp.iv.mpf(0), mp.iv.mpf(xp_iv.b), 0)]
        while stk1:
            a0, a1, dep1 = stk1.pop()
            K1_iv = eval_K(mp.iv.mpf([a0.a, a1.b]), at)
            if K1_iv is not None and K1_iv.a > 0:
                continue
            if dep1 > 26:
                raise AssertionError("1D K > 0 certification failed in _iv_certify_anchor_balayage")
            am = mp.iv.mpf(((a0 + a1) / two).mid)
            stk1.append((a0, am, dep1 + 1))
            stk1.append((am, a1, dep1 + 1))

    # Step 2 (2D): Since K_at(x) > 0 and K_at''(x) > 0 (strictly convex!) on [0, x_+],
    # max_{x in [x0, x1]} K_at(x) <= max(K_at(x0).b, K_at(x1).b) with ZERO x-wrapping!
    def eval_box(x0_iv, x1_iv, u0_iv, u1_iv):
        s_acc = mp.iv.mpf(0)
        for at, wt in zip(ats_iv, wts_iv):
            K0 = eval_K(x0_iv, at)
            K1 = eval_K(x1_iv, at)
            if K0 is None or K1 is None:
                return None
            K_hi_mpf = K0.b if K0.b > K1.b else K1.b
            K_hi = mp.iv.mpf(K_hi_mpf)
            # Monotone in K (K <= K_hi) and in u on [u0, u1]: min achieved at u0 or u1!
            v0 = ((one - u0_iv) + u0_iv * sp_lo) / ((one - u0_iv) + u0_iv * K_hi)
            v1 = ((one - u1_iv) + u1_iv * sp_lo) / ((one - u1_iv) + u1_iv * K_hi)
            low_v = v0.a if v0.a < v1.a else v1.a
            s_acc = s_acc + wt * mp.iv.mpf(low_v)
        return s_acc - thresh

    stack = [(mp.iv.mpf(0), mp.iv.mpf(xp_iv.b), mp.iv.mpf(0), one, 0)]
    boxes = 0
    min_gap = mp.mpf(10)
    xp_span = xp_iv.b
    while stack:
        x0, x1, u0, u1, depth = stack.pop()
        boxes = boxes + 1
        if boxes > 25000:
            raise AssertionError("Box limit exceeded in _iv_certify_anchor_balayage")
        val = eval_box(x0, x1, u0, u1)
        if val is not None and val.a > 0:
            if val.a < min_gap:
                min_gap = val.a
            continue
        if depth > 26:
            raise AssertionError("Depth limit exceeded in _iv_certify_anchor_balayage")
        if (x1.b - x0.a) >= (u1.b - u0.a) * xp_span:
            xm = mp.iv.mpf(((x0 + x1) / two).mid)
            stack.append((x0, xm, u0, u1, depth + 1))
            stack.append((xm, x1, u0, u1, depth + 1))
        else:
            um = mp.iv.mpf(((u0 + u1) / two).mid)
            stack.append((x0, x1, u0, um, depth + 1))
            stack.append((x0, x1, um, u1, depth + 1))
    C_cert_iv = _iv_C_from_Lam(L_iv, kap_iv)
    return C_cert_iv, boxes, min_gap


def _iv_hadamard_and_nlh_bounds(p_num, p_den, is_sqrt2, m_int, C43_hi_iv, C32_hi_iv):
    """Zero-float mpmath.iv certification of Theorem 1 (Hadamard Three-Lines interpolation
    across all 3 regimes anchored at p in {1, 4/3, 3/2, 2}) and Theorem 3 (Furuta/NLH bound)."""
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    three = mp.iv.mpf(3)
    four = mp.iv.mpf(4)
    six = mp.iv.mpf(6)
    eight = mp.iv.mpf(8)
    nine = mp.iv.mpf(9)
    twelve = mp.iv.mpf(12)
    p_iv = mp.iv.sqrt(two) if is_sqrt2 else _iv_rat(p_num, p_den)
    kap_iv = p_iv / (two * (p_iv - one))
    m_iv = mp.iv.mpf(m_int)
    inv_p = one / p_iv

    # Certified lower bound C_{1x1}
    C1_iv = _iv_certify_C1x1(kap_iv, m_int)

    # Certified Hadamard Three-Lines upper bound using exact 1/p convexity:
    #   Regime III (1 < p <= 4/3):  C_p <= C_{4/3}^{4*(1 - 1/p)}
    #   Regime II  (4/3 <= p <= 3/2): C_p <= C_{4/3}^{12/p - 8} * C_{3/2}^{9 - 12/p}
    #   Regime I   (3/2 <= p <= 2):   C_p <= C_{3/2}^{6/p - 3} * C_2^{4 - 6/p}, C_2 = sqrt((1+sqrt(m))/2)
    C2_iv = mp.iv.sqrt((one + mp.iv.sqrt(m_iv)) / two)
    if p_iv.b <= _iv_rat(4, 3).a + _iv_rat(1, 10 ** 30).a:
        th = four * (one - inv_p)
        C_had_iv = C43_hi_iv ** th
    elif p_iv.a >= _iv_rat(3, 2).b - _iv_rat(1, 10 ** 30).a:
        w32 = six * inv_p - three
        w2 = four - six * inv_p
        C_had_iv = (C32_hi_iv ** w32) * (C2_iv ** w2)
    else:
        w43 = twelve * inv_p - eight
        w32 = nine - twelve * inv_p
        C_had_iv = (C43_hi_iv ** w43) * (C32_hi_iv ** w32)

    # Certified Theorem 3 NLH bound on p in [5/4, 3/2] (kap in [3/2, 5/2]):
    #   C_NLH(p, m) = ((1 + sqrt(m))/2)^{1/p} * m^{-(2 - p)/(4p)}
    C_nlh_iv = None
    if p_iv.a >= _iv_rat(5, 4).b - _iv_rat(1, 10 ** 30).a and p_iv.b <= _iv_rat(3, 2).a + _iv_rat(1, 10 ** 30).a:
        L_nlh = ((one + mp.iv.sqrt(m_iv)) ** (two * kap_iv - one)) / (m_iv ** ((kap_iv - one) / two))
        C_nlh_iv = _iv_C_from_Lam(L_nlh, kap_iv)
        # Verify exact algebraic identity x_+(L_nlh) = sqrt(m) => ratio sp / ((1+x+)^{2k-2}/L) == m - 1
        _, xp_n, _, sp_n = _iv_roots_at_Lam(L_nlh, kap_iv)
        ratio_n = sp_n / (((one + xp_n) ** (two * kap_iv - two)) / L_nlh)
        if not (ratio_n.a >= (m_iv - one).b - _iv_rat(1, 10 ** 25).b):
            raise AssertionError("NLH algebraic identity failed in _iv_hadamard_and_nlh_bounds")
    return C1_iv, C_had_iv, C_nlh_iv


# ==============================================================================
# SUITE 0: AST SELF-AUDIT & 8 EXACT SYMPY SYMBOLIC CERTIFICATIONS
# ==============================================================================
def run_suite_0_ast_and_sympy():
    print("=" * 108)
    print("SUITE 0: AST SELF-AUDIT (0 UNUSED LOCALS, 0 FLOATS IN _iv_*) & 8 SYMPY EXACT CERTIFICATIONS")
    print("=" * 108)
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_nodes = sum(1 for _ in ast.walk(tree))
    funcs = [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]
    n_lines = len(src.splitlines())
    n_bytes = len(src.encode("utf-8"))
    sha = hashlib.sha256(src.encode("utf-8")).hexdigest()

    # 1) Check 0 AST unused locals across ALL functions (strict local scope check)
    unused_locals = []
    for fn in funcs:
        assigned = set()
        loaded = set()
        for node in ast.walk(fn):
            if isinstance(node, ast.Name):
                if isinstance(node.ctx, ast.Store) and node.id != "_":
                    assigned.add(node.id)
                elif isinstance(node.ctx, ast.Load):
                    loaded.add(node.id)
        for name in sorted(assigned - loaded):
            unused_locals.append((fn.name, name))

    # 2) Check 0 Python float literals inside any _iv_* function
    iv_float_lits = []
    iv_funcs = [fn for fn in funcs if fn.name.startswith("_iv_")]
    for fn in iv_funcs:
        for node in ast.walk(fn):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                iv_float_lits.append((fn.name, node.value))

    assert len(unused_locals) == 0, f"AST unused locals found: {unused_locals}"
    assert len(iv_float_lits) == 0, f"Float literals found in _iv_* functions: {iv_float_lits}"
    print(f"  Script metrics: {n_lines} lines, {n_bytes} bytes, {len(funcs)} functions, {n_nodes} AST nodes")
    print(f"  SHA-256       : {sha}")
    print(f"  AST audit     : {len(unused_locals)} unused locals | {len(iv_funcs)} _iv_* funcs with {len(iv_float_lits)} float literals -> PASS")

    # 3) 8 Exact SymPy Symbolic Certifications (all must simplify == 0!)
    k, p_s, m_s, t_s, x_s, p1, p2, b_s = sp.symbols(
        "k p m t x p1 p2 b", positive=True
    )
    checks = []

    # S1: Exact C_2^C(m) square identity: (1 + sqrt(m))(1 + t^2) - 2(1 + sqrt(m-1)*t) == (sqrt(sqrt(m)+1)*t - sqrt(sqrt(m)-1))^2
    lhs1 = (1 + sp.sqrt(m_s)) * (1 + t_s ** 2) - 2 * (1 + sp.sqrt(m_s - 1) * t_s)
    rhs1 = (sp.sqrt(sp.sqrt(m_s) + 1) * t_s - sp.sqrt(sp.sqrt(m_s) - 1)) ** 2
    d1 = sp.simplify(sp.expand(lhs1 - rhs1))
    checks.append(("S1: C_2(m) exact square identity", d1))

    # S2: Hadamard Three-Lines 1/p interpolation weights across all 3 regimes
    # Regime III: (1 - th)*1 + th*(3/4) = 1/p with th = 4*(1 - 1/p)
    d2a = sp.simplify((1 - 4 * (1 - 1 / p_s)) * 1 + 4 * (1 - 1 / p_s) * sp.Rational(3, 4) - 1 / p_s)
    # Regime II: (12/p - 8)*(3/4) + (9 - 12/p)*(2/3) = 1/p
    d2b = sp.simplify((12 / p_s - 8) * sp.Rational(3, 4) + (9 - 12 / p_s) * sp.Rational(2, 3) - 1 / p_s)
    # Regime I: (6/p - 3)*(2/3) + (4 - 6/p)*(1/2) = 1/p
    d2c = sp.simplify((6 / p_s - 3) * sp.Rational(2, 3) + (4 - 6 / p_s) * sp.Rational(1, 2) - 1 / p_s)
    checks.append(("S2: Hadamard 1/p weights (Regimes I, II, III)", sp.simplify(abs(d2a) + abs(d2b) + abs(d2c))))

    # S3: Kubo-Ando Polar Domain Positivity exponents & scalar constants (theta = 1/k and 1/(2k))
    Lam_sym = (1 + x_s) ** (2 * k - 1) / x_s ** (k - 1)
    # theta = 1/k: M^{1-2k} #_{1/k} M = M^{3-2k}, G^{1-k} #_{1/k} G = G^{2-k}
    eM_p = sp.simplify((1 - 1 / k) * (1 - 2 * k) + (1 / k) * 1 - (3 - 2 * k))
    eG_p = sp.simplify((1 - 1 / k) * (1 - k) + (1 / k) * 1 - (2 - k))
    c_p = sp.simplify(
        sp.powsimp(
            Lam_sym ** (-(1 - 1 / k)) * ((1 + x_s) / x_s) ** (1 / k) - (1 + x_s) ** 2 / (Lam_sym * x_s),
            force=True,
        )
    )
    # theta = 1/(2k): M^{1-2k} #_{1/(2k)} M = M^{2-2k}, G^{1-k} #_{1/(2k)} G = G^{3/2 - k}
    eM_d = sp.simplify((1 - 1 / (2 * k)) * (1 - 2 * k) + (1 / (2 * k)) * 1 - (2 - 2 * k))
    eG_d = sp.simplify((1 - 1 / (2 * k)) * (1 - k) + (1 / (2 * k)) * 1 - (sp.Rational(3, 2) - k))
    c_d = sp.simplify(
        sp.powsimp(
            Lam_sym ** (-(1 - 1 / (2 * k))) * ((1 + x_s) / x_s) ** (1 / (2 * k))
            - (1 + x_s) / (Lam_sym * sp.sqrt(x_s)),
            force=True,
        )
    )
    checks.append(("S3: Kubo-Ando Polar exponents & constants (all k > 1)", sp.simplify(abs(eM_p) + abs(eG_p) + abs(c_p) + abs(eM_d) + abs(eG_d) + abs(c_d))))

    # S4: Furuta Cubic Barrier (r = 1/4, p_F = k - 1, q_F = (2k - 1)/3) -> M^3 <= (1+x_+)^3 D^3
    rF = sp.Rational(1, 4)
    pF = k - 1
    qF = (2 * k - 1) / 3
    d4a = sp.simplify((1 + 2 * rF) * qF - (pF + 2 * rF))
    d4b = sp.simplify((2 * k - 1) / qF - 3)
    d4c = sp.simplify(sp.powsimp(Lam_sym ** (1 / qF) * x_s ** (sp.Rational(3, 2) - sp.Rational(1, 2) / qF) - (1 + x_s) ** 3, force=True))
    checks.append(("S4: Furuta Cubic Barrier M^3 <= (1+x+)^3 D^3", sp.simplify(abs(d4a) + abs(d4b) + abs(d4c))))

    # S5: NLH closed-form identity: ((1+sqrt(m))^{2k-1}/(2^{2k-1} m^{(k-1)/2}))^{1/(2k)} == ((1+sqrt(m))/2)^{1/p} m^{-(2-p)/(4p)}
    k_of_p = p_s / (2 * (p_s - 1))
    nlh_k = ((1 + sp.sqrt(m_s)) ** (2 * k_of_p - 1) / (2 ** (2 * k_of_p - 1) * m_s ** ((k_of_p - 1) / 2))) ** (1 / (2 * k_of_p))
    nlh_p = ((1 + sp.sqrt(m_s)) / 2) ** (1 / p_s) * m_s ** (-(2 - p_s) / (4 * p_s))
    d5 = sp.simplify(sp.expand_log(sp.log(nlh_k) - sp.log(nlh_p), force=True))
    checks.append(("S5: C_NLH(p, m) exact exponent identity", d5))

    # S6: L-Block Tensor No-Go asymptotic exponent gaps (u0 = 1 and u0 = 1/2)
    # u0=1: (-1/(k-1) + (k-1)/k) - (k-3)/k == (k-2)/(k*(k-1))
    d6a = sp.simplify((-1 / (k - 1) + (k - 1) / k) - (k - 3) / k - (k - 2) / (k * (k - 1)))
    # u0=1/2: (-1/(2(k-1)) + (k-1/2)/k) - (k-2)/k == (2k-3)/(2k(k-1))
    d6b = sp.simplify((-1 / (2 * (k - 1)) + (k - sp.Rational(1, 2)) / k) - (k - 2) / k - (2 * k - 3) / (2 * k * (k - 1)))
    checks.append(("S6: L-Block Tensor No-Go asymptotic exponent gaps", sp.simplify(abs(d6a) + abs(d6b))))

    # S7: P0-Eigenbasis Loewner off-diagonal kernel & kappa = 2 exact Cauchy kernel
    d7a = sp.simplify((p1 ** 2 - p2 ** 2) / (p1 * p2 * (p1 ** 4 - p2 ** 4)) - 1 / (p1 * p2 * (p1 ** 2 + p2 ** 2)))
    # 2x2 [E_k, D] = 0: (D^{-1})_{01} = -D_{01}/det(D) == -((p1^{2k-2}-p2^{2k-2})/(p1^{2k}-p2^{2k})) D_{01} => det(D) == (p1^{2k}-p2^{2k})/(p1^{2k-2}-p2^{2k-2})
    d7b = sp.simplify(1 / ((p1 ** (2 * k) - p2 ** (2 * k)) / (p1 ** (2 * k - 2) - p2 ** (2 * k - 2))) - (p1 ** (2 * k - 2) - p2 ** (2 * k - 2)) / (p1 ** (2 * k) - p2 ** (2 * k)))
    checks.append(("S7: P0-Loewner kappa=2 Cauchy kernel & n=2 det(D) law", sp.simplify(abs(d7a) + abs(d7b))))

    # S8: Holden-eliminated Q_beta exponents & exact scalar t=1 square identity
    # With t = 2*b - 1, a = k - b: (1-a)/2 + (k-1) == k/2 - (1-t)/4, and (1-a)/2+(k-1) + (1-b)/2 == k/2
    t_b = 2 * b_s - 1
    a_b = k - b_s
    d8a = sp.simplify((1 - a_b) / 2 + (k - 1) - (k / 2 - (1 - t_b) / 4))
    # Scalar t = 1: (1 - xA)(r - 1) + xA(r^2 - s) with r = (1 + xB)/(1 + xA), s = xB/xA -> xA*(xB - xA)^2 / (1 + xA)^2
    xA_s, xB_s = sp.symbols("xA xB", positive=True)
    r_s = (1 + xB_s) / (1 + xA_s)
    s_s = xB_s / xA_s
    d8b = sp.simplify((1 - xA_s) * (r_s - 1) + xA_s * (r_s ** 2 - s_s) - xA_s * (xB_s - xA_s) ** 2 / (1 + xA_s) ** 2)
    checks.append(("S8: Holden-eliminated Q_beta exponents & t=1 square", sp.simplify(abs(d8a) + abs(d8b))))

    for label, expr in checks:
        assert expr == 0, f"SymPy check failed: {label} -> {expr}"
        print(f"  [SYMPY == 0] {label}")


# ==============================================================================
# SUITE 1: HADAMARD THREE-LINES LOG-CONVEXITY & ZERO-FLOAT MPMATH.IV CERTIFICATION
# ==============================================================================
def run_suite_1_hadamard_and_iv():
    print("\n" + "=" * 108)
    print("SUITE 1: THEOREM 1 — HADAMARD THREE-LINES LOG-CONVEXITY, C_2(m) = sqrt((1+sqrt(m))/2), & ZERO-FLOAT IV")
    print("=" * 108)

    # 1A: Direct verification of the holomorphic strip function F(z) on random complex 4x4 matrices
    print("\n--- 1A: Direct Complex Matrix Verification of Hadamard Strip Function F(z) (incl. p_0 = 1 Singular |V|) ---")
    rng = np.random.default_rng(20261129)
    for m_cnt in [2, 3, 5]:
        N = 4
        As = [rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N)) for _ in range(m_cnt)]
        Bs = [matpow(A.conj().T @ A, 0.5) for A in As]
        Us = [A @ la.inv(B) for A, B in zip(As, Bs)]
        Y = sum(Bs)
        # Interior case: p0 = 4/3, p1 = 3/2, theta = 3/7 -> p = 7/5
        p0, p1, th = 4.0 / 3.0, 3.0 / 2.0, 3.0 / 7.0
        p = 1.0 / ((1.0 - th) / p0 + th / p1)
        pp = p / (p - 1.0)
        nY = float(np.sum(la.eigvalsh(0.5 * (Y + Y.conj().T)) ** p)) ** (1.0 / p)
        Yn = Y / nY
        Asn = [A / nY for A in As]
        Bsn = [B / nY for B in Bs]
        Yih = matpow(Yn, -0.5)
        Ps = [0.5 * (Yih @ B @ Yih + (Yih @ B @ Yih).conj().T) for B in Bsn]
        u_s, s_s, vh_s = la.svd(sum(Asn))
        norm_p = float(np.sum(s_s ** p)) ** (1.0 / p)
        V = (u_s * ((s_s ** (p - 1.0)) / (norm_p ** (p - 1.0)))) @ vh_s
        u_v, s_v, vh_v = la.svd(V)
        W = u_v @ vh_v
        absV = (vh_v.conj().T * s_v) @ vh_v
        p0p, p1p = p0 / (p0 - 1.0), p1 / (p1 - 1.0)
        wV, VV = la.eigh(0.5 * (absV + absV.conj().T))
        wY, VY = la.eigh(0.5 * (Yn + Yn.conj().T))

        def eval_F_int(z):
            az = (1.0 - z) / p0 + z / p1
            bz = (1.0 - z) / p0p + z / p1p
            Vpow = (VV * (np.maximum(wV, 1e-30) ** (pp * bz))) @ VV.conj().T
            Ypow = (VY * (wY ** (0.5 * p * az))) @ VY.conj().T
            tot = sum(U @ Ypow @ P @ Ypow for U, P in zip(Us, Ps))
            return complex(np.trace(Vpow @ W.conj().T @ tot))

        F_th = eval_F_int(th)
        err_th = abs(F_th - norm_p)
        # Check boundary identity & domination at z = 1.73j and z = 1 + 1.73j
        max_norm_err = 0.0
        max_bnd_viol = -1e9
        gam = 1.0 / p1 - 1.0 / p0
        for p_end, z_val in [(p0, 1.73j), (p1, 1.0 + 1.73j)]:
            tv = z_val.imag
            Om = (VY * (wY ** (1j * 0.5 * p * gam * tv))) @ VY.conj().T
            Yp = (VY * (wY ** (0.5 * p / p_end))) @ VY.conj().T
            Atil = [U @ Om @ (0.5 * (Yp @ P @ Yp + (Yp @ P @ Yp).conj().T)) for U, P in zip(Us, Ps)]
            sum_abs = sum(matpow(At.conj().T @ At, 0.5) for At in Atil)
            n_abs = float(np.sum(la.eigvalsh(0.5 * (sum_abs + sum_abs.conj().T)) ** p_end)) ** (1.0 / p_end)
            n_sum = float(np.sum(la.svdvals(sum(Atil)) ** p_end)) ** (1.0 / p_end)
            max_norm_err = max(max_norm_err, abs(n_abs - 1.0))
            max_bnd_viol = max(max_bnd_viol, abs(eval_F_int(z_val)) - n_sum)

        # Boundary p0 = 1 with rank-2 singular |V| (testing partial-isometry support projection!)
        p_b = 6.0 / 5.0
        pp_b = p_b / (p_b - 1.0)
        th_b = 2.0 / 3.0
        nY_b = float(np.sum(la.eigvalsh(0.5 * (Y + Y.conj().T)) ** p_b)) ** (1.0 / p_b)
        Yb = Y / nY_b
        wYb, VYb = la.eigh(0.5 * (Yb + Yb.conj().T))
        # Rank-2 test dual matrix V_sing with ||V_sing||_{p'} = 1
        sv_sing = np.array([0.8, 0.6, 0.0, 0.0])
        sv_sing = sv_sing / (float(np.sum(sv_sing ** pp_b)) ** (1.0 / pp_b))
        Vs_mat = (VV * sv_sing) @ VV.conj().T
        p1p_b = (4.0 / 3.0) / (4.0 / 3.0 - 1.0)

        def eval_F_p0_1(z):
            az = (1.0 - z) * 1.0 + z * (3.0 / 4.0)
            bz = z / p1p_b
            ev_v = np.array([v ** (pp_b * bz) if v > 0.0 else 0.0 for v in sv_sing], dtype=complex)
            Vpow = (VV * ev_v) @ VV.conj().T
            Ypow = (VYb * (wYb ** (0.5 * p_b * az))) @ VYb.conj().T
            tot = sum(U @ Ypow @ P @ Ypow for U, P in zip(Us, Ps))
            return complex(np.trace(Vpow @ W.conj().T @ tot))

        val_sing = abs(eval_F_p0_1(th_b) - complex(np.trace(Vs_mat @ W.conj().T @ sum(A / nY_b for A in As))))
        max_p01 = max(abs(eval_F_p0_1(1j * tv)) for tv in np.linspace(-4.0, 4.0, 33))
        assert err_th < 1e-13 and max_norm_err < 1e-13 and max_bnd_viol <= 1e-13 and val_sing < 1e-13 and max_p01 <= 1.0 + 1e-13
        print(
            f"  m={m_cnt} (N=4 cplx): |F(th)-||S||_p|={err_th:.2e}, | ||sum|Atil|||-1 |={max_norm_err:.2e}, "
            f"bnd_viol={max_bnd_viol:+.2e} | p0=1 rank-2 |V|: err={val_sing:.2e}, max|F(it)|={max_p01:.6f} <= 1"
        )

    # 1B: Exact rank-1 attainment verification of C_2^C(m) = sqrt((1 + sqrt(m))/2)
    print("\n--- 1B: Exact Attainment & Random Complex Stress of C_2^C(m) = sqrt((1 + sqrt(m))/2) ---")
    for m_int in [2, 3, 4, 10, 50]:
        c_opt = 1.0 / (math.sqrt(m_int) + 1.0)
        # Gram matrix G_v = (1 - c) I_m + c 1 1^T (PSD since 0 < c < 1)
        Gv = (1.0 - c_opt) * np.eye(m_int) + c_opt * np.ones((m_int, m_int))
        Lv_ch = la.cholesky(Gv, lower=True)  # rows are unit vectors v_j in R^m with <v_i, v_j> = c_opt
        # Rank-1 matrices A_j = e_0 v_j^T -> |A_j| = v_j v_j^T
        sum_A = np.zeros((m_int, m_int))
        sum_B = np.zeros((m_int, m_int))
        for j in range(m_int):
            vj = Lv_ch[j, :]
            sum_A[0, :] += vj
            sum_B += np.outer(vj, vj)
        ratio = la.norm(sum_A, "fro") / la.norm(sum_B, "fro")
        exact = math.sqrt((1.0 + math.sqrt(m_int)) / 2.0)
        err_c2 = abs(ratio - exact)
        assert err_c2 < 1e-14
        print(f"  m={m_int:2d}: rank-1 ratio = {ratio:.12f} vs sqrt((1+sqrt(m))/2) = {exact:.12f} (err={err_c2:.2e})")

    # 1C: 100% Zero-Float mpmath.iv Certification of Anchor Bounds C_{3/2}(m), C_{4/3}(m) & All-p Hadamard Bounds!
    print("\n--- 1C: 100% Zero-Float Pure mpmath.iv 2D All-delta Anchor Certification at p = 3/2 and p = 4/3 ---")
    mp.mp.dps = 40
    mp.iv.dps = 40
    # Build float64 RG4 anchors across m = 2, 3, 4, 10, 50 (ONLY to generate integer-rational candidates!)
    L32_cur, d32_cur, X32_cur = build_rg_p32(4)
    L43_cur, d43_cur, X43_cur = L32_cur, d32_cur.copy(), X32_cur.copy()
    kc = 1.5
    for ks in np.linspace(1.5, 2.0, 6)[1:]:
        L43_cur, d43_cur, X43_cur, _ = solve_rg_real(
            float(ks), 2.0, L43_cur * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d43_cur, X43_cur
        )
        kc = float(ks)

    anchor_certs = {}
    m_list = [2, 3, 4, 10, 50]
    m_prev = 2.0
    print(f"  {'m':>3s} | {'p=3/2 C_cert (iv.b)':>19s} {'boxes':>6s} {'min_gap':>10s} | {'p=4/3 C_cert (iv.b)':>19s} {'boxes':>6s} {'min_gap':>10s}")
    print("  " + "-" * 86)
    for m_int in m_list:
        if m_int > 2:
            steps = np.geomspace(m_prev, float(m_int), 4)[1:]
            for mv in steps:
                L32_cur, d32_cur, X32_cur, _ = solve_rg_real(
                    1.5, float(mv), L32_cur * (scalar_1x1(1.5, float(mv)) / scalar_1x1(1.5, m_prev)), d32_cur, X32_cur
                )
                L43_cur, d43_cur, X43_cur, _ = solve_rg_real(
                    2.0, float(mv), L43_cur * (scalar_1x1(2.0, float(mv)) / scalar_1x1(2.0, m_prev)), d43_cur, X43_cur
                )
                m_prev = float(mv)
        # Choose tight rational L_cert just above L_RG4 (margin 0.002 for fast all-m certification)
        L_den = 10 ** 6
        L32_num = int(math.ceil(L32_cur * 1.002 * L_den))
        L43_num = int(math.ceil(L43_cur * 1.002 * L_den))
        rg32_at, _ = dual_measure(d32_cur, X32_cur)
        rg43_at, _ = pri_measure(X43_cur)
        a32, ad32, w32, wd32 = get_sparse_rational_measure(1.5, L32_num / L_den, float(m_int), rg32_at)
        a43, ad43, w43, wd43 = get_sparse_rational_measure(2.0, L43_num / L_den, float(m_int), rg43_at)
        C32_iv, b32, g32 = _iv_certify_anchor_balayage(True, L32_num, L_den, m_int, a32, ad32, w32, wd32)
        C43_iv, b43, g43 = _iv_certify_anchor_balayage(False, L43_num, L_den, m_int, a43, ad43, w43, wd43)
        anchor_certs[m_int] = (C43_iv, C32_iv)
        print(
            f"  {m_int:3d} | {mp.nstr(mp.mpf(C32_iv.b), 12):>19s} {b32:6d} {mp.nstr(mp.mpf(g32.a), 4):>10s} | "
            f"{mp.nstr(mp.mpf(C43_iv.b), 12):>19s} {b43:6d} {mp.nstr(mp.mpf(g43.a), 4):>10s}"
        )

    print("\n--- 1D: Zero-Float Pure mpmath.iv Certified Hadamard Three-Lines Upper Bounds vs C_1x1 & C_NLH ---")
    print(f"  {'p':>7s} {'m':>3s} | {'C_1x1 (iv.a)':>14s} | {'C_Had (iv.b)':>14s} | {'Had/1x1-1':>10s} | {'C_NLH (iv.b)':>14s} | {'NLH/1x1-1':>10s}")
    print("  " + "-" * 88)
    p_grid = [
        ("10/9", 10, 9, False),
        ("6/5", 6, 5, False),
        ("5/4", 5, 4, False),
        ("4/3", 4, 3, False),
        ("7/5", 7, 5, False),
        ("sqrt(2)", 0, 0, True),
        ("3/2", 3, 2, False),
        ("5/3", 5, 3, False),
        ("7/4", 7, 4, False),
    ]
    for label, pn, pd, is_sq2 in p_grid:
        for m_int in [2, 10, 50]:
            C43_iv, C32_iv = anchor_certs[m_int]
            C1_iv, Chad_iv, Cnlh_iv = _iv_hadamard_and_nlh_bounds(pn, pd, is_sq2, m_int, C43_iv, C32_iv)
            gap_had = mp.mpf(Chad_iv.b) / mp.mpf(C1_iv.a) - mp.mpf(1)
            assert gap_had > 0
            if Cnlh_iv is not None:
                gap_nlh = mp.mpf(Cnlh_iv.b) / mp.mpf(C1_iv.a) - mp.mpf(1)
                assert gap_nlh > gap_had
                nlh_s = mp.nstr(mp.mpf(Cnlh_iv.b), 10)
                gn_s = mp.nstr(gap_nlh, 4)
            else:
                nlh_s = "—"
                gn_s = "—"
            print(
                f"  {label:>7s} {m_int:3d} | {mp.nstr(mp.mpf(C1_iv.a), 10):>14s} | {mp.nstr(mp.mpf(Chad_iv.b), 10):>14s} | "
                f"{mp.nstr(gap_had, 4):>10s} | {nlh_s:>14s} | {gn_s:>10s}"
            )


# ==============================================================================
# SUITE 2: THEOREMS 2 & 3 — KUBO-ANDO POLAR DOMAIN POSITIVITY & FURUTA M^3 BARRIER
# ==============================================================================
def run_suite_2_polar_and_furuta():
    print("\n" + "=" * 108)
    print("SUITE 2: THEOREMS 2 & 3 — KUBO-ANDO POLAR DOMAIN POSITIVITY, 1-LINE POLAR SQUARE, & FURUTA M^3 BARRIER")
    print("=" * 108)
    rng = np.random.default_rng(13579)

    Lv4, d4, X4 = build_rg_p32(4)
    Lv2, d2, X2 = build_rg_p32(2)
    kc = 1.5
    # Include both Regime I (kap=1.25) and Dual Half (kap=1.5..4.0)!
    L125, d4_125, X4_125 = Lv4, d4.copy(), X4.copy()
    for ks in np.linspace(1.5, 1.25, 4)[1:]:
        L125, d4_125, X4_125, _ = solve_rg_real(float(ks), 2.0, L125 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d4_125, X4_125)
        kc = float(ks)

    kc = 1.5
    kappas = [1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0]
    print(f"  {'kap':>5s} {'blks':>4s} | {'||pol_id||':>10s} | {'min(Gt_gap)':>11s} | {'min(Qt_gap)':>11s} | {'||sq_id||':>10s} | {'min(M3_F)':>11s} | {'min(W1_B)':>11s}")
    print("  " + "-" * 96)
    for kap in kappas:
        if kap == 1.25:
            Lv, drg, Xrg = L125, d4_125, X4_125
        else:
            if kap > kc:
                for ks in np.linspace(kc, kap, max(2, int(math.ceil((kap - kc) / 0.1))) + 1)[1:]:
                    Lv4, d4, X4, _ = solve_rg_real(float(ks), 2.0, Lv4 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d4, X4)
                    Lv2, d2, X2, _ = solve_rg_real(float(ks), 2.0, Lv2 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d2, X2)
                    kc = float(ks)
            Lv, drg, Xrg = Lv4, d4, X4
        _, xp, _, sp_v = roots_kappa(Lv, kap)
        # Collect RG4 + complex 3x3 + 2x2 Holden test blocks
        blocks = [(drg, Xrg.astype(complex))]
        for _ in range(8):
            dd3 = np.array([1.0, drg[1] * rng.uniform(0.7, 1.4), drg[2] * rng.uniform(0.6, 1.6)])
            P = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
            P = 0.5 * (P + P.conj().T)
            X3, er = solve_holden(kap, Lv, dd3, Xrg[:3, :3].astype(complex) + 0.08 * P)
            if er < 1e-10:
                blocks.append((dd3, X3))

        max_pol = 0.0
        min_Gt_gap = 1e9
        min_Qt_gap = 1e9
        max_sq = 0.0
        min_M3 = 1e9
        min_W1 = 1e9
        for dd, XX in blocks:
            n = len(dd)
            sD = np.sqrt(dd)
            D = np.diag(dd)
            H = (sD[:, None] * XX) * sD[None, :]
            G = (dd[:, None] * XX) * dd[None, :]
            M = D + H
            Eh = eval_Ehat(dd, XX, kap)
            # Polar unitary U = Lam^{1/2} G^{(k-1)/2} D^{1/2} M^{1/2-k}
            U = math.sqrt(Lv) * matpow(G, 0.5 * (kap - 1.0)) @ np.diag(sD) @ matpow(M, 0.5 - kap)
            Gt = 0.5 * (U.conj().T @ G @ U + (U.conj().T @ G @ U).conj().T)
            Qt = 0.5 * (U.conj().T @ matpow(G, 0.5) @ U + (U.conj().T @ matpow(G, 0.5) @ U).conj().T)
            # Check exact polar identity for Dual kernel at s = 0.5 * sqrt(xp)
            s_t = 0.5 * math.sqrt(xp)
            A_pol = (dd ** (-kap))[:, None] * matpow(M, kap - 0.5)
            B_pol = (dd ** (1.0 - kap))[:, None] * matpow(M, kap - 0.5)
            K_pol = (Lv * sp_v * np.eye(n) - s_t * A_pol @ Qt @ A_pol.conj().T + B_pol @ la.inv(M - s_t * Qt) @ B_pol.conj().T) / Lv
            Y_op = ((dd ** (0.5 - kap))[:, None] * matpow(G, kap - 0.5)) * (dd ** (0.5 - kap))[None, :]
            W1i = ((dd ** (kap - 1.0))[:, None] * matpow(M, 2.0 - 2.0 * kap)) * (dd ** (kap - 1.0))[None, :]
            P_op = ((dd ** (kap - 1.5))[:, None] * matpow(G, 1.5 - kap)) * (dd ** (kap - 1.5))[None, :]
            K_v7 = sp_v * np.eye(n) - s_t * Y_op + la.inv(Lv * W1i - s_t * P_op)
            max_pol = max(max_pol, float(la.norm(K_pol - K_v7)))

            # Check Theorem 2 uniform spectral gaps at the RIGHT EDGE x = x_+, s = sqrt(x_+):
            # M^2 - (1 + x_+) G_tilde >= (1 / (1 + x_+)) M^2
            gap_Gt = (M @ M) - (1.0 + xp) * Gt - (1.0 / (1.0 + xp)) * (M @ M)
            min_Gt_gap = min(min_Gt_gap, float(np.min(la.eigvalsh(0.5 * (gap_Gt + gap_Gt.conj().T)))))
            # M - sqrt(x_+) Q_tilde >= (1 / (1 + x_+)) M
            gap_Qt = M - math.sqrt(xp) * Qt - (1.0 / (1.0 + xp)) * M
            min_Qt_gap = min(min_Qt_gap, float(np.min(la.eigvalsh(0.5 * (gap_Qt + gap_Qt.conj().T)))))

            # Check 1-line polar complete square:
            # Lv*(K_dual(s) - (sp*I - Eh)) == R_sq @ R_sq^*, R_sq = A*(M - s*Qt)^{1/2} - B*(M - s*Qt)^{-1/2}
            R_sq = A_pol @ matpow(M - s_t * Qt, 0.5) - B_pol @ matpow(M - s_t * Qt, -0.5)
            sq_diff = Lv * (K_v7 - (sp_v * np.eye(n) - Eh)) - (R_sq @ R_sq.conj().T)
            max_sq = max(max_sq, float(la.norm(sq_diff)))

            # Check Theorem 3 Furuta M^3 <= (1+x+)^3 D^3 and W_1 <= (1+x+)^{2k-2} I
            M3_n = ((dd ** (-1.5))[:, None] * matpow(M, 3.0)) * (dd ** (-1.5))[None, :]
            W1_op = ((dd ** (1.0 - kap))[:, None] * matpow(M, 2.0 * kap - 2.0)) * (dd ** (1.0 - kap))[None, :]
            min_M3 = min(min_M3, float(np.min(la.eigvalsh(((1.0 + xp) ** 3) * np.eye(n) - 0.5 * (M3_n + M3_n.conj().T)))))
            min_W1 = min(min_W1, float(np.min(la.eigvalsh(((1.0 + xp) ** (2.0 * kap - 2.0)) * np.eye(n) - 0.5 * (W1_op + W1_op.conj().T)))))

        assert max_pol < 1e-10 and max_sq < 1e-10 and min_Gt_gap >= -1e-11 and min_Qt_gap >= -1e-11
        if kap >= 2.0:
            assert min_M3 >= -1e-10
        if 1.5 <= kap <= 2.5:
            assert min_W1 >= -1e-10
        print(
            f"  {kap:5.2f} {len(blocks):4d} | {max_pol:10.2e} | {min_Gt_gap:+11.3e} | {min_Qt_gap:+11.3e} | "
            f"{max_sq:10.2e} | {min_M3:+11.3e} | {min_W1:+11.3e}"
        )

    # Explicit Sharpness Counterexamples:
    # (a) Y = D^{1/2-k} G^{k-1/2} D^{1/2-k} <= x_+^{k-1/2} I FAILS on a valid Holden block at kap=2.5, Lam=844.93!
    Lam_sh = scalar_1x1(2.5, 2.0) * 50.0
    xm_s, xp_s, _, _ = roots_kappa(Lam_sh, 2.5)
    dmin_s = d_min_exact(Lam_sh, 2.5)
    dd_s = np.array([1.0, dmin_s * 1.02])
    X_init_s = np.array([[xm_s * 1.2, 0.5 * math.sqrt(xm_s * xp_s)], [0.5 * math.sqrt(xm_s * xp_s), xp_s * 0.8]])
    X_sh, er_sh = solve_holden(2.5, Lam_sh, dd_s, X_init_s)
    G_sh = (dd_s[:, None] * X_sh) * dd_s[None, :]
    M_sh = np.diag(dd_s) + (np.sqrt(dd_s)[:, None] * X_sh) * np.sqrt(dd_s)[None, :]
    Y_sh = ((dd_s ** (-2.0))[:, None] * matpow(G_sh, 2.0)) * (dd_s ** (-2.0))[None, :]
    W1_sh = ((dd_s ** (-1.5))[:, None] * matpow(M_sh, 3.0)) * (dd_s ** (-1.5))[None, :]
    ev_Y_sh = float(np.min(la.eigvalsh((xp_s ** 2.0) * np.eye(2) - Y_sh)))
    ev_W1_sh = float(np.min(la.eigvalsh(((1.0 + xp_s) ** 3.0) * np.eye(2) - W1_sh)))
    assert er_sh < 1e-11 and ev_Y_sh < -20.0 and ev_W1_sh > 0.0
    print(
        f"\n  Sharpness Counterexample (Holden, kap=2.5, Lam={Lam_sh:.2f}, res={er_sh:.1e}): "
        f"min(xp^2 I - Y) = {ev_Y_sh:+.4f} < 0 (FAILS!), while Furuta min((1+xp)^3 I - W1) = {ev_W1_sh:+.2f} > 0!"
    )

    # (b) Non-Holden counterexample at kap=2.5 proving Holden's equation is strictly necessary for M^3 <= (1+x_+)^3 D^3!
    L25 = scalar_1x1(2.5, 2.0) * 1.05
    _, xp25, _, _ = roots_kappa(L25, 2.5)
    n_viol = 0
    worst_nh = 1e9
    for _ in range(300):
        d_nh = np.exp(rng.uniform(-4.0, 0.0, 3))
        Z_nh = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        U_nh, _ = la.qr(Z_nh)
        xe = np.exp(rng.uniform(math.log(1e-4), math.log(xp25), 3))
        X_nh = (U_nh * xe) @ U_nh.conj().T
        sD = np.sqrt(d_nh)
        M_nh = np.diag(d_nh) + (sD[:, None] * X_nh) * sD[None, :]
        M3_nh = ((d_nh ** (-1.5))[:, None] * matpow(M_nh, 3.0)) * (d_nh ** (-1.5))[None, :]
        ev_nh = float(np.min(la.eigvalsh(((1.0 + xp25) ** 3) * np.eye(3) - 0.5 * (M3_nh + M3_nh.conj().T))))
        if ev_nh < -1e-9:
            n_viol += 1
        worst_nh = min(worst_nh, ev_nh)
    assert n_viol > 20 and worst_nh < -10.0
    print(f"  Non-Holden Counterexample (kap=2.5, X <= xp I): {n_viol}/300 violations of M^3 <= (1+xp)^3 D^3, worst = {worst_nh:+.4f}")


# ==============================================================================
# SUITE 3: THEOREM 4 — P0-EIGENBASIS LOEWNER DECOMPOSITION & MASTER-1 FREE ENERGY
# ==============================================================================
def run_suite_3_p0_loewner_and_master1():
    print("\n" + "=" * 108)
    print("SUITE 3: THEOREM 4 — P0-EIGENBASIS LOEWNER REPRESENTATION OF [E_k, D] = 0 & J_D(s), & MASTER-1")
    print("=" * 108)
    Lv4, d4, X4 = build_rg_p32(4)
    Lv2, d2, X2 = build_rg_p32(2)
    kc = 1.5

    print(f"  {'kap':>5s} | {'rel_Dinv':>9s} | {'err_det2':>9s} | {'rel_Kmf':>9s} | {'rel_offL':>9s} | {'min(Loew)':>10s} | {'min(B_JD)':>10s} | {'err_M1':>9s}")
    print("  " + "-" * 94)
    for kap in [1.5, 1.75, 2.0, 2.5, 3.0, 3.5]:
        if kap > kc:
            for ks in np.linspace(kc, kap, max(2, int(math.ceil((kap - kc) / 0.1))) + 1)[1:]:
                Lv4, d4, X4, _ = solve_rg_real(float(ks), 2.0, Lv4 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d4, X4)
                Lv2, d2, X2, _ = solve_rg_real(float(ks), 2.0, Lv2 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d2, X2)
                kc = float(ks)
        _, xp, _, sp_v = roots_kappa(Lv4, kap)

        # Complex phase-rotated 2x2 arch block (for n=2 det(D) law) AND 4x4 RG4 (for general n Loewner + MASTER-1)
        ph2 = np.diag([1.0, np.exp(1j * 0.85)])
        X2c = ph2 @ X2 @ ph2.conj().T
        G2 = (d2[:, None] * X2c) * d2[None, :]
        P0_2 = matpow(G2, 0.5)
        p2_ev, _ = la.eigh(0.5 * (P0_2 + P0_2.conj().T))
        det_pred = (p2_ev[0] ** (2.0 * kap) - p2_ev[1] ** (2.0 * kap)) / (p2_ev[0] ** (2.0 * kap - 2.0) - p2_ev[1] ** (2.0 * kap - 2.0))
        err_det2 = abs(float(d2[0] * d2[1]) - float(det_pred))

        # On RG4 (complex phase-rotated!)
        ph4 = np.diag([1.0, np.exp(1j * 0.4), np.exp(-1j * 0.7), np.exp(1j * 1.1)])
        X4c = ph4 @ X4 @ ph4.conj().T
        n = 4
        sD = np.sqrt(d4)
        D = np.diag(d4)
        H = (sD[:, None] * X4c) * sD[None, :]
        G = (d4[:, None] * X4c) * d4[None, :]
        M = D + H
        Eh = eval_Ehat(d4, X4c, kap)
        P0 = matpow(G, 0.5)
        p_ev, U = la.eigh(0.5 * (P0 + P0.conj().T))
        D_p = U.conj().T @ D @ U
        Dinv_p = la.inv(D_p)

        # (i) Off-diagonal [E_k, D] = 0 Loewner identity: (D^{-1})_{ij} = -((p_i^{2k-2}-p_j^{2k-2})/(p_i^{2k}-p_j^{2k})) D_{ij}
        err_Dinv = 0.0
        for i in range(n):
            for j in range(n):
                if i != j:
                    rhs_ij = -((p_ev[i] ** (2.0 * kap - 2.0) - p_ev[j] ** (2.0 * kap - 2.0)) / (p_ev[i] ** (2.0 * kap) - p_ev[j] ** (2.0 * kap))) * D_p[i, j]
                    err_Dinv = max(err_Dinv, abs(Dinv_p[i, j] - rhs_ij))

        # (ii) M-free Dual kernel vs V7 Dual kernel & P0-Loewner decomposition at right edge s = sqrt(xp)
        s_v = math.sqrt(xp)
        Q_op = ((d4 ** (-0.5))[:, None] * P0) * (d4 ** (-0.5))[None, :]
        Dis = np.diag(1.0 / sD)
        Ds = np.diag(sD)
        JD = Dis @ (matpow(P0, -1.0) @ D + P0 @ la.inv(D) - s_v * np.eye(n)) @ matpow(P0, 1.0 - 2.0 * kap) @ Dis
        JD = 0.5 * (JD + JD.conj().T)
        K_mf = (sp_v * np.eye(n) - Eh) + ((d4 ** (-kap))[:, None] * ((Q_op - s_v * np.eye(n)) @ la.inv(JD) @ (Q_op - s_v * np.eye(n)))) * (d4 ** (-kap))[None, :]
        Y_op = ((d4 ** (0.5 - kap))[:, None] * matpow(G, kap - 0.5)) * (d4 ** (0.5 - kap))[None, :]
        W1i = ((d4 ** (kap - 1.0))[:, None] * matpow(M, 2.0 - 2.0 * kap)) * (d4 ** (kap - 1.0))[None, :]
        P_op = ((d4 ** (kap - 1.5))[:, None] * matpow(G, 1.5 - kap)) * (d4 ** (kap - 1.5))[None, :]
        K_v7 = sp_v * np.eye(n) - s_v * Y_op + la.inv(Lv4 * W1i - s_v * P_op)
        err_Kmf = float(la.norm(K_mf - K_v7))

        B_JD = 0.5 * (U.conj().T @ Ds @ JD @ Ds @ U + (U.conj().T @ Ds @ JD @ Ds @ U).conj().T)
        x_p = p_ev ** (2.0 * kap)
        L_mat = np.zeros((n, n))
        for i in range(n):
            for j in range(n):
                if i == j:
                    L_mat[i, j] = (1.0 / kap) * (p_ev[i] ** (-2.0 * kap))
                else:
                    L_mat[i, j] = (p_ev[i] ** 2 - p_ev[j] ** 2) / (p_ev[i] * p_ev[j] * (x_p[i] - x_p[j]))
        Loew_part = 0.5 * ((L_mat * D_p) + (L_mat * D_p).conj().T)
        Diag_rem = B_JD - Loew_part
        err_offL = float(np.max(np.abs(Diag_rem - np.diag(np.diag(Diag_rem)))))
        min_loew = float(np.min(la.eigvalsh(Loew_part)))
        min_bjd = float(np.min(la.eigvalsh(B_JD)))

        # (iii) MASTER-1 exact free-energy identity at delta = 0.15:
        delta = 0.15
        J_lhs = (sp_v + delta) * float(np.sum(d4 ** (2.0 * kap))) + float(np.real(np.trace(matpow(M, 2.0 * kap)))) / Lv4 - 2.0 * float(np.real(np.trace(matpow(G, kap))))
        J_rhs = float(np.sum((d4 ** (2.0 * kap)) * ((sp_v + delta) - np.real(np.diag(Eh)))))
        err_M1 = abs(J_lhs - J_rhs)

        rel_Dinv = err_Dinv / float(la.norm(Dinv_p))
        rel_Kmf = err_Kmf / float(la.norm(K_v7))
        rel_offL = err_offL / float(la.norm(B_JD))
        assert rel_Dinv < 1e-11 and err_det2 < 1e-11 and rel_Kmf < 1e-11 and rel_offL < 1e-11 and min_loew > 0.0 and min_bjd > 0.0 and err_M1 < 1e-11
        print(
            f"  {kap:5.2f} | {rel_Dinv:9.2e} | {err_det2:9.2e} | {rel_Kmf:9.2e} | {rel_offL:9.2e} | "
            f"{min_loew:10.3e} | {min_bjd:10.3e} | {err_M1:9.2e}"
        )

    # (iv) Explicit Non-Holden [E_2, D] = 0 feasible counterexample at kappa = 2.0 (p = 4/3):
    # Construct exact 2x2 pair in P0-eigenbasis with P0 = diag(p1, p2), det(D) = p1^2 + p2^2
    # (so [E_2, D] == 0, Ehat <= sp2*I, Q < sqrt(xp2)*I, J_D(s) > 0, yet Holden fails!)
    Lv_k2, d4_k2, X4_k2 = build_rg_p32(4)
    kc2 = 1.5
    for ks in np.linspace(1.5, 2.0, 6)[1:]:
        Lv_k2, d4_k2, X4_k2, _ = solve_rg_real(float(ks), 2.0, Lv_k2 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc2, 2.0)), d4_k2, X4_k2)
        kc2 = float(ks)
    _, xp2, _, sp2 = roots_kappa(Lv_k2, 2.0)
    q_at2, q_wt2 = dual_measure(d4_k2, X4_k2)
    x_at2, x_wt2 = pri_measure(X4_k2)
    rng_nh = np.random.default_rng(777)
    worst_d = 1e9
    worst_ros = 1e9
    worst_comm = 0.0
    n_nh_valid = 0
    for _ in range(4000):
        p1_nh = float(np.exp(rng_nh.uniform(-2.5, 0.5)))
        p2_nh = p1_nh * float(np.exp(rng_nh.uniform(0.1, 2.5)))
        Delta_nh = p1_nh ** 2 + p2_nh ** 2
        a_d = math.sqrt(Delta_nh) * float(np.exp(rng_nh.uniform(-1.5, 1.5)))
        c_d = (Delta_nh / a_d) * float(np.exp(rng_nh.uniform(0.05, 2.0)))
        b_d = math.sqrt(a_d * c_d - Delta_nh)
        D_nh = np.array([[a_d, b_d], [b_d, c_d]])
        P0_nh = np.diag([p1_nh, p2_nh])
        sDi_nh = matpow(D_nh, -0.5)
        Q_nh = 0.5 * (sDi_nh @ P0_nh @ sDi_nh + (sDi_nh @ P0_nh @ sDi_nh).T)
        if float(np.max(la.eigvalsh(Q_nh))) >= math.sqrt(xp2) * 0.995:
            continue
        G_nh = P0_nh @ P0_nh
        E_nh = G_nh @ G_nh - D_nh @ G_nh @ D_nh
        D2i = matpow(D_nh, -2.0)
        Eh_nh = 0.5 * (D2i @ E_nh @ D2i + (D2i @ E_nh @ D2i).T)
        if float(np.max(la.eigvalsh(Eh_nh))) > sp2 - 1e-8:
            continue
        acc_d = np.zeros((2, 2))
        ok_d = True
        for sv, wv in zip(q_at2, q_wt2):
            JD_nh = sDi_nh @ (matpow(P0_nh, -1.0) @ D_nh + P0_nh @ la.inv(D_nh) - sv * np.eye(2)) @ matpow(P0_nh, -3.0) @ sDi_nh
            JD_nh = 0.5 * (JD_nh + JD_nh.T)
            if float(np.min(la.eigvalsh(JD_nh))) <= 1e-9:
                ok_d = False
                break
            K_nh = (sp2 * np.eye(2) - Eh_nh) + D2i @ (Q_nh - sv * np.eye(2)) @ la.inv(JD_nh) @ (Q_nh - sv * np.eye(2)) @ D2i
            K_nh = 0.5 * (K_nh + K_nh.T)
            if float(np.min(la.eigvalsh(K_nh))) <= 1e-9:
                ok_d = False
                break
            acc_d += wv * la.inv(K_nh)
        if not ok_d:
            continue
        cId_nh = 2.0 * sp2 * acc_d
        Di_nh = la.inv(D_nh)
        X_nh = 0.5 * (Di_nh @ G_nh @ Di_nh + (Di_nh @ G_nh @ Di_nh).T)
        acc_p = np.zeros((2, 2))
        ok_p = True
        for xv, wv in zip(x_at2, x_wt2):
            den_p = Lv_k2 * np.eye(2) - (1.0 + xv) * (np.eye(2) + X_nh)
            if float(np.min(la.eigvalsh(0.5 * (den_p + den_p.T)))) <= 1e-9:
                ok_p = False
                break
            Kp_nh = sp2 * np.eye(2) - xv * X_nh + (1.0 + xv) * (np.eye(2) + X_nh) @ la.inv(den_p)
            Kp_nh = 0.5 * (Kp_nh + Kp_nh.T)
            if float(np.min(la.eigvalsh(Kp_nh))) <= 1e-9:
                ok_p = False
                break
            acc_p += wv * la.inv(Kp_nh)
        if not ok_p:
            continue
        cIp_nh = 2.0 * sp2 * acc_p
        n_nh_valid += 1
        ev_d_v = float(np.min(la.eigvalsh(cId_nh)))
        ev_r_v = float(np.min(la.eigvalsh(cId_nh - cIp_nh)))
        comm_v = float(la.norm(E_nh @ D_nh - D_nh @ E_nh))
        if ev_d_v < worst_d:
            worst_d = ev_d_v
            worst_comm = comm_v
        if ev_r_v < worst_ros:
            worst_ros = ev_r_v
    assert n_nh_valid >= 5 and worst_comm < 1e-12 and worst_d < 0.86 and worst_ros < -0.10
    print(
        f"\n  Non-Holden [E_2, D]=0 Feasible Counterexamples ({n_nh_valid} pairs, ||[E,D]||={worst_comm:.1e}): "
        f"min lmin(c*I_dual^mfree) = {worst_d:.6f} < 1, min lmin(Rosetta) = {worst_ros:+.6f} < 0 (Holden ESSENTIAL!)"
    )


# ==============================================================================
# SUITE 4: THEOREM 5 — L-BLOCK TENSOR NO-GO, Q_beta ANATOMY, & COMPRESSED SHARPNESS
# ==============================================================================
def run_suite_4_nogo_and_qbeta():
    print("\n" + "=" * 108)
    print("SUITE 4: THEOREM 5 — L-BLOCK TENSOR NO-GO (REGIME III), Q_beta BOUNDARY ANATOMY, & beta-FLOW")
    print("=" * 108)

    # 4A: Verify exact 3-line L-Block Tensor No-Go asymptotic ratio at corner (x_-, x_+, ..., x_+)
    print("\n--- 4A: Exact L-Block Tensor No-Go Theorem at (x_-, x_+, ..., x_+) (u0 = 1 and u0 = 1/2) ---")
    print(f"  {'kap':>5s} {'Lam':>9s} | {'u0=1: S_corner':>14s} {'neg/(1/D)':>11s} {'Lam^gap1':>11s} | {'u0=1/2: S_corn':>14s} {'neg/(1/D)':>11s} {'Lam^gap2':>11s}")
    print("  " + "-" * 100)
    for kap in [2.25, 2.5, 3.0, 4.0]:
        for Lam in [1e3, 1e6]:
            xm, xp, sm, _ = roots_kappa(Lam, kap)
            # u0=1: v0=-1, w0=0 -> diag-B sum: uB=k-1, vB=3-2k, wB=2-k
            den1 = Lam * ((1.0 + xm) ** (-1.0)) * ((1.0 + xp) ** (3.0 - 2.0 * kap)) - (xp ** (2.0 - kap))
            neg1 = xm * (xp ** (kap - 1.0))
            S1 = sm - neg1 + 1.0 / den1
            rat1 = neg1 * den1
            pred1 = Lam ** ((kap - 2.0) / (kap * (kap - 1.0)))
            # u0=1/2: v0=0, w0=1/2 -> diag-B sum: uB=k-1/2, vB=2-2k, wB=3/2-k
            den2 = Lam * ((1.0 + xp) ** (2.0 - 2.0 * kap)) - (xm ** 0.5) * (xp ** (1.5 - kap))
            neg2 = (xm ** 0.5) * (xp ** (kap - 0.5))
            S2 = sm - neg2 + 1.0 / den2
            rat2 = neg2 * den2
            pred2 = Lam ** ((2.0 * kap - 3.0) / (2.0 * kap * (kap - 1.0)))
            assert S1 < 0.0 and S2 < 0.0 and rat1 > 1.0 and rat2 > 1.0
            print(
                f"  {kap:5.2f} {Lam:9.0e} | {S1:+14.4e} {rat1:11.4f} {pred1:11.4f} | "
                f"{S2:+14.4e} {rat2:11.4f} {pred2:11.4f}"
            )

    # 4B: Sharp Lam < 2^{2k-1} failure anatomy for Q_beta and S_beta at kappa in (1, 1.15) vs all-Lam >= 0 on kappa >= 1.15
    print("\n--- 4B: Sharp Lambda >= 2^{2k-1} Threshold of Scalar Q_beta & S_beta + Exact 2-Line T2/T3 >= 1 Bound ---")
    for kap in [1.01, 1.05, 1.15, 1.50, 2.00, 3.00]:
        x0 = (kap - 1.0) / kap
        L0 = ((1.0 + x0) ** (2.0 * kap - 1.0)) / (x0 ** (kap - 1.0))
        Lphys = 2.0 ** (2.0 * kap - 1.0)
        # Test sub-physical Lam strictly in (L0(kap), 2^{2k-1}) and physical Lam = 1.05 * 2^{2k-1}
        Lam_sub = min(1.05 * L0, 0.5 * (L0 + Lphys))
        for tag, Lam_t in [("sub-phys", Lam_sub), ("phys", 1.05 * Lphys)]:
            xm, xp, _, _ = roots_kappa(Lam_t, kap)
            beta = 0.75
            t = 0.5
            alpha = kap - beta
            # Check (xp, xm) and (xm, xp)
            vals_Q = []
            vals_S = []
            for xA, xB in [(xm, xp), (xp, xm)]:
                mA, mB = 1.0 + xA, 1.0 + xB
                Q_v = (
                    (xA ** kap - xA ** (kap - 1.0))
                    - (xA ** alpha) * (xB ** beta)
                    + ((2.0 * mA ** (2.0 * alpha) - mA ** (2.0 * alpha + 1.0)) / Lam_t) * (mB ** t)
                    + ((mA ** (4.0 * alpha) * xA ** (1.0 - alpha)) / (Lam_t ** 2)) * (mB ** (2.0 * t) * xB ** (1.0 - beta))
                )
                den_v = Lam_t * (mA ** (1.0 - 2.0 * alpha)) * (mB ** (1.0 - 2.0 * beta)) - (xA ** (1.0 - alpha)) * (xB ** (1.0 - beta))
                S_v = (xA ** kap - xA ** (kap - 1.0)) - (xA ** alpha) * (xB ** beta) + 1.0 / den_v
                vals_Q.append(Q_v)
                vals_S.append(S_v)
            # Also check 2-line T2/T3 >= 1 factor at (xm, xp) where r = (1+xp)/(1+xm) > 1
            u_v = math.log((1.0 + xp) / (1.0 + xm))
            c_v = 1.0 / (kap - 1.0)
            fac1 = (1.0 - math.exp(-t * u_v)) / (t * (1.0 - math.exp(-u_v)))
            fac2 = (t * math.sinh(0.5 * c_v * u_v)) / math.sinh(0.5 * c_v * t * u_v)
            assert fac1 >= 1.0 and fac2 >= 1.0 and vals_Q[0] > 0.0
            if tag == "phys":
                assert min(vals_Q) > 0.0 and min(vals_S) > 0.0
            if kap in (1.01, 1.05) and tag == "sub-phys":
                assert min(vals_Q) < -1e-3 and min(vals_S) < -1e-3
            print(
                f"  kap={kap:4.2f} {tag:8s} (Lam={Lam_t:7.3f}, xp={xp:6.4f}): "
                f"Q(xm,xp)={vals_Q[0]:+.3e} [T2/T3={fac1*fac2:.3f}] | Q(xp,xm)={vals_Q[1]:+.3e} | S(xp,xm)={vals_S[1]:+.3e}"
            )

    # 4C: Compressed 1-var sharpness F_4(Q_A), G_4(X_A) & continuous beta-flow I_beta on Regimes II & III
    print("\n--- 4C: Compressed 1-Var Sharpness (F_4(Q_A) fails kap>=1.75; G_4(X_A) fails kap=4.0) & beta-Flow ---")
    Lv4, d4, X4 = build_rg_p32(4)
    Lv2, d2, X2 = build_rg_p32(2)
    kc = 1.5
    rng = np.random.default_rng(777)

    def eval_Fr_Gr(dd_r, X_r, kap_v, Lv_v, sp_v, t_val, kind, delta_v):
        r = len(dd_r)
        sD = np.sqrt(dd_r)
        H = (sD[:, None] * X_r) * sD[None, :]
        G = (dd_r[:, None] * X_r) * dd_r[None, :]
        M = np.diag(dd_r) + H
        e0 = np.zeros(r)
        e0[0] = 1.0
        if kind == "dual":
            Y_r = ((dd_r ** (0.5 - kap_v))[:, None] * matpow(G, kap_v - 0.5)) * (dd_r ** (0.5 - kap_v))[None, :]
            W1i = ((dd_r ** (kap_v - 1.0))[:, None] * matpow(M, 2.0 - 2.0 * kap_v)) * (dd_r ** (kap_v - 1.0))[None, :]
            P_r = ((dd_r ** (kap_v - 1.5))[:, None] * matpow(G, 1.5 - kap_v)) * (dd_r ** (kap_v - 1.5))[None, :]
            K = (sp_v + delta_v) * np.eye(r) - t_val * Y_r + la.inv(Lv_v * W1i - t_val * P_r)
        else:
            Z_r = ((dd_r ** (1.0 - kap_v))[:, None] * matpow(G, kap_v - 1.0)) * (dd_r ** (1.0 - kap_v))[None, :]
            T1 = ((dd_r ** (kap_v - 1.5))[:, None] * matpow(M, 3.0 - 2.0 * kap_v)) * (dd_r ** (kap_v - 1.5))[None, :]
            T2 = ((dd_r ** (kap_v - 2.0))[:, None] * matpow(G, 2.0 - kap_v)) * (dd_r ** (kap_v - 2.0))[None, :]
            g = (1.0 + t_val) / Lv_v
            K = (sp_v + delta_v) * np.eye(r) - t_val * Z_r + g * la.inv(T1 - g * T2)
        return float(e0 @ la.solve(0.5 * (K + K.T), e0))

    def eval_I_beta(ddA, XA, ddB, XB, kap_v, Lv_v, sp_v, beta_v, delta_v):
        alpha_v = kap_v - beta_v

        def uvw(dd, XX, g):
            sD = np.sqrt(dd)
            H = (sD[:, None] * XX) * sD[None, :]
            G = (dd[:, None] * XX) * dd[None, :]
            M = np.diag(dd) + H
            U = ((dd ** (-g))[:, None] * matpow(G, g)) * (dd ** (-g))[None, :]
            V = ((dd ** (g - 0.5))[:, None] * matpow(M, 1.0 - 2.0 * g)) * (dd ** (g - 0.5))[None, :]
            W = ((dd ** (g - 1.0))[:, None] * matpow(G, 1.0 - g)) * (dd ** (g - 1.0))[None, :]
            return 0.5 * (U + U.conj().T), 0.5 * (V + V.conj().T), 0.5 * (W + W.conj().T)

        UA, VA, WA = uvw(ddA, XA, alpha_v)
        UB, VB, WB = uvw(ddB, XB, beta_v)
        nA, nB = len(ddA), len(ddB)
        den = Lv_v * np.kron(VA, VB) - np.kron(WA, WB)
        K = (sp_v + delta_v) * np.eye(nA * nB) - np.kron(UA, UB) + la.inv(0.5 * (den + den.conj().T))
        e0 = np.zeros((nB, 1))
        e0[0, 0] = 1.0
        P = np.kron(np.eye(nA), e0)
        Ib = P.conj().T @ la.solve(0.5 * (K + K.conj().T), P)
        return 0.5 * (Ib + Ib.conj().T)

    def apply_scalar(M_in, fn):
        w, V = la.eigh(0.5 * (M_in + M_in.conj().T))
        return (V * np.array([fn(float(wi)) for wi in w])) @ V.conj().T

    for kap in [1.75, 2.0, 2.5, 3.0, 4.0]:
        for ks in np.linspace(kc, kap, max(2, int(math.ceil((kap - kc) / 0.1))) + 1)[1:]:
            Lv4, d4, X4, _ = solve_rg_real(float(ks), 2.0, Lv4 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d4, X4)
            Lv2, d2, X2, _ = solve_rg_real(float(ks), 2.0, Lv2 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d2, X2)
            kc = float(ks)
        sp_v = roots_kappa(Lv4, kap)[3]
        min_F, min_G, min_bf = 1e9, 1e9, 1e9
        test_4c = []
        # Deterministic 2x2 delta_req > 0 arch tail (exposes sharp beta > 1 failure of F_4 & G_4!)
        X_a = X2.copy()
        for d1_a in np.linspace(d2[1], min(0.82, d2[1] * 3.5), 10):
            dd_a = np.array([1.0, float(d1_a)])
            X_a, era = solve_holden(kap, Lv4, dd_a, X_a)
            if era < 1e-10 and abs(X_a[0, 1]) > 1e-5:
                test_4c.append((dd_a.copy(), X_a.astype(complex).copy()))
            else:
                break
        n_c3 = 0
        for _ in range(8):
            dd3 = np.array([1.0, d4[1] * rng.uniform(0.8, 1.5), d4[2] * rng.uniform(0.7, 1.8)])
            P = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
            P = 0.5 * (P + P.conj().T)
            X3, er = solve_holden(kap, Lv4, dd3, X4[:3, :3].astype(complex) + 0.08 * P)
            if er < 1e-10:
                n_c3 += 1
                test_4c.append((dd3, X3))
        for dd_t, X_t in test_4c:
            nt = len(dd_t)
            Eh = eval_Ehat(dd_t, X_t, kap)
            d_req = max(0.0, float(np.max(la.eigvalsh(Eh)) - sp_v))
            delta = d_req + 1e-4
            RHS = la.inv((sp_v + delta) * np.eye(nt) - Eh)
            Gt = (dd_t[:, None] * X_t) * dd_t[None, :]
            Qt = ((dd_t ** (-0.5))[:, None] * matpow(Gt, 0.5)) * (dd_t ** (-0.5))[None, :]
            Fq = apply_scalar(Qt, lambda q: eval_Fr_Gr(d4, X4, kap, Lv4, sp_v, q, "dual", delta))
            Gx = apply_scalar(X_t, lambda x: eval_Fr_Gr(d4, X4, kap, Lv4, sp_v, x, "pri", delta))
            min_F = min(min_F, float(np.min(la.eigvalsh(0.5 * ((RHS - Fq) + (RHS - Fq).conj().T)))))
            min_G = min(min_G, float(np.min(la.eigvalsh(0.5 * ((RHS - Gx) + (RHS - Gx).conj().T)))))
            if nt == 3:
                I05 = eval_I_beta(dd_t, X_t, d4, X4, kap, Lv4, sp_v, 0.5, delta)
                I75 = eval_I_beta(dd_t, X_t, d4, X4, kap, Lv4, sp_v, 0.75, delta)
                I10 = eval_I_beta(dd_t, X_t, d4, X4, kap, Lv4, sp_v, 1.0, delta)
                min_bf = min(min_bf, float(np.min(la.eigvalsh(I05 - I75))), float(np.min(la.eigvalsh(I75 - I10))))
        if kap == 4.0:
            assert min_F < -1e-3 and min_G < -1e-4
        print(f"  kap={kap:4.2f} (n={len(test_4c):2d}, C^3={n_c3}): min_op(RHS-F_4(Q))={min_F:+.3e} | min_op(RHS-G_4(X))={min_G:+.3e} | C^3 min(beta-flow)={min_bf:+.3e}")


# ==============================================================================
# SUITE 5: DISCOVERY 6 — L4 OUTWARD KAPPA-CONTINUATION, DECOMPOSITION, & ROSETTA STONE
# ==============================================================================
def run_suite_5_l4_and_rosetta():
    print("\n" + "=" * 108)
    print("SUITE 5: DISCOVERY 6 — L4 d_min-SCALED OUTWARD kappa-CONTINUATION, TERM DECOMPOSITION, & ROSETTA STONE")
    print("=" * 108)
    eps = 1e-5
    Lv4, d4, X4 = build_rg_p32(4)
    Lv2, d2, X2 = build_rg_p32(2)
    kc = 1.5
    rng = np.random.default_rng(4242)

    print("\n--- 5A: Fixed-D (L1) vs d_min-Scaled Lift (L4) on delta_req = 0 Arch, C^3, & RG4 (m=2 & m=50 Counterexamples!) ---")
    print(f"  {'kap':>5s} | {'L1 arch op':>11s} | {'L4 arch op':>11s} {'L4 C^3 op':>11s} {'L4 d(lm)':>11s} | {'RG4 m2 op':>11s} {'RG4 d_right':>11s} | {'RG4 m50 op':>11s}")
    print("  " + "-" * 102)
    decomp_rows = []
    rosetta_data = None
    # Also prepare m = 50 RG4 trajectory to verify the #382 large-m negative-operator counterexample!
    L4_50, d4_50, X4_50 = build_rg_p32(4)
    mp_c = 2.0
    for mv in [5.0, 15.0, 50.0]:
        L4_50, d4_50, X4_50, _ = solve_rg_real(1.5, mv, L4_50 * (scalar_1x1(1.5, mv) / scalar_1x1(1.5, mp_c)), d4_50, X4_50)
        mp_c = mv
    kc50 = 1.5

    for kap in [1.75, 2.0, 2.5, 3.0]:
        for ks in np.linspace(kc, kap, max(2, int(math.ceil((kap - kc) / 0.1))) + 1)[1:]:
            Lv4, d4, X4, _ = solve_rg_real(float(ks), 2.0, Lv4 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d4, X4)
            Lv2, d2, X2, _ = solve_rg_real(float(ks), 2.0, Lv2 * (scalar_1x1(float(ks), 2.0) / scalar_1x1(kc, 2.0)), d2, X2)
            kc = float(ks)
        for ks in np.linspace(kc50, kap, max(2, int(math.ceil((kap - kc50) / 0.1))) + 1)[1:]:
            L4_50, d4_50, X4_50, _ = solve_rg_real(float(ks), 50.0, L4_50 * (scalar_1x1(float(ks), 50.0) / scalar_1x1(kc50, 50.0)), d4_50, X4_50)
            kc50 = float(ks)
        Lvp, dp, Xp, _ = solve_rg_real(kap + eps, 2.0, Lv4 * (scalar_1x1(kap + eps, 2.0) / scalar_1x1(kap, 2.0)), d4, X4)
        Lvm, dm, Xm, _ = solve_rg_real(kap - eps, 2.0, Lv4 * (scalar_1x1(kap - eps, 2.0) / scalar_1x1(kap, 2.0)), d4, X4)
        sp0, spp, spm = roots_kappa(Lv4, kap)[3], roots_kappa(Lvp, kap + eps)[3], roots_kappa(Lvm, kap - eps)[3]
        mu0, mup, mum = dual_measure(d4, X4), dual_measure(dp, Xp), dual_measure(dm, Xm)
        dmin0, dminp, dminm = d_min_exact(Lv4, kap), d_min_exact(Lvp, kap + eps), d_min_exact(Lvm, kap - eps)
        al_p = math.log(dminp) / math.log(dmin0)
        al_m = math.log(dminm) / math.log(dmin0)

        def eval_lift_deriv(dd0, X0, lift_mode):
            ddp = dd0 ** al_p if lift_mode == "L4" else dd0.copy()
            ddm = dd0 ** al_m if lift_mode == "L4" else dd0.copy()
            Xp_b, erp = solve_holden(kap + eps, Lvp, ddp, X0)
            Xm_b, erm = solve_holden(kap - eps, Lvm, ddm, X0)
            assert erp < 1e-10 and erm < 1e-10
            Mp = eval_cI_dual(ddp, Xp_b, Lvp, spp, 0.0, kap + eps, 2.0, mup[0], mup[1])
            Mm = eval_cI_dual(ddm, Xm_b, Lvm, spm, 0.0, kap - eps, 2.0, mum[0], mum[1])
            D_op = (Mp - Mm) / (2.0 * eps)
            min_op = float(np.min(la.eigvalsh(0.5 * (D_op + D_op.conj().T))))
            dlmin = (float(np.min(la.eigvalsh(Mp))) - float(np.min(la.eigvalsh(Mm)))) / (2.0 * eps)
            e0_max = float(np.max(la.eigvalsh(eval_Ehat(dd0, X0, kap)))) / sp0
            ep_max = float(np.max(la.eigvalsh(eval_Ehat(ddp, Xp_b, kap + eps)))) / spp
            d_right = (ep_max - e0_max) / eps
            return min_op, dlmin, d_right

        # Sweep delta_req = 0 half of 2x2 arch (d_RG2 down to d_min * 1.05)
        X_cur = X2.copy()
        arch_pts = []
        for d1 in np.linspace(d2[1], dmin0 * 1.05, 7):
            dd = np.array([1.0, float(d1)])
            X_cur, er = solve_holden(kap, Lv4, dd, X_cur)
            if er < 1e-11 and abs(X_cur[0, 1]) > 1e-5:
                if float(np.max(la.eigvalsh(eval_Ehat(dd, X_cur, kap)))) <= sp0 + 1e-8:
                    arch_pts.append((dd.copy(), X_cur.copy()))

        l1_arch = min(eval_lift_deriv(dd, XX, "L1")[0] for dd, XX in arch_pts)
        l4_res = [eval_lift_deriv(dd, XX, "L4") for dd, XX in arch_pts]
        l4_arch = min(r[0] for r in l4_res)
        l4_dlm = min(r[1] for r in l4_res)

        # Complex C^3 delta_req = 0 blocks (strictly interior to Ehat <= sp0 I)
        l4_c3_op = []
        l4_c3_dlm = []
        for _ in range(8):
            dd3 = np.array([1.0, d4[1] * rng.uniform(0.65, 0.92), d4[2] * rng.uniform(0.55, 0.88)])
            P = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
            P = 0.5 * (P + P.conj().T)
            X3, er = solve_holden(kap, Lv4, dd3, X4[:3, :3].astype(complex) + 0.03 * P)
            if er < 1e-10 and float(np.max(la.eigvalsh(eval_Ehat(dd3, X3, kap)))) <= sp0 + 1e-8:
                ro, rlm, _ = eval_lift_deriv(dd3, X3, "L4")
                l4_c3_op.append(ro)
                l4_c3_dlm.append(rlm)
        l4_c3 = min(l4_c3_op)
        l4_dlm = min(l4_dlm, min(l4_c3_dlm))
        l4_rg4_op, l4_rg4_dlm, l4_rg4_dr = eval_lift_deriv(d4, X4, "L4")

        # m = 50 RG4 L4 counterexample (#382): full-operator D_L4 is strongly negative while dlmin == 0!
        Lp50, dp50, Xp50, _ = solve_rg_real(kap + eps, 50.0, L4_50 * (scalar_1x1(kap + eps, 50.0) / scalar_1x1(kap, 50.0)), d4_50, X4_50)
        Lm50, dm50, Xm50, _ = solve_rg_real(kap - eps, 50.0, L4_50 * (scalar_1x1(kap - eps, 50.0) / scalar_1x1(kap, 50.0)), d4_50, X4_50)
        sp50p, sp50m = roots_kappa(Lp50, kap + eps)[3], roots_kappa(Lm50, kap - eps)[3]
        mu50p, mu50m = dual_measure(dp50, Xp50), dual_measure(dm50, Xm50)
        dm50_0, dm50_p, dm50_m = d_min_exact(L4_50, kap), d_min_exact(Lp50, kap + eps), d_min_exact(Lm50, kap - eps)
        dd50p = d4_50 ** (math.log(dm50_p) / math.log(dm50_0))
        dd50m = d4_50 ** (math.log(dm50_m) / math.log(dm50_0))
        X50_p, e50p = solve_holden(kap + eps, Lp50, dd50p, X4_50)
        X50_m, e50m = solve_holden(kap - eps, Lm50, dd50m, X4_50)
        assert e50p < 1e-10 and e50m < 1e-10
        M50p = eval_cI_dual(dd50p, X50_p, Lp50, sp50p, 0.0, kap + eps, 50.0, mu50p[0], mu50p[1])
        M50m = eval_cI_dual(dd50m, X50_m, Lm50, sp50m, 0.0, kap - eps, 50.0, mu50m[0], mu50m[1])
        l4_rg4_m50_op = float(np.min(la.eigvalsh((M50p - M50m) / (2.0 * eps))))
        l4_rg4_m50_dlm = (float(np.min(la.eigvalsh(M50p))) - float(np.min(la.eigvalsh(M50m)))) / (2.0 * eps)

        assert l1_arch < -1.0 and l4_arch > 0.0 and l4_c3 > 0.0 and l4_dlm > 0.0
        assert abs(l4_rg4_dlm) < 1e-6 and abs(l4_rg4_m50_dlm) < 1e-5
        assert l4_rg4_op < 0.0 and l4_rg4_dr > 0.1 and l4_rg4_m50_op < -0.5
        print(
            f"  {kap:5.2f} | {l1_arch:+11.3e} | {l4_arch:+11.3e} {l4_c3:+11.3e} {l4_dlm:+11.3e} | "
            f"{l4_rg4_op:+11.3e} {l4_rg4_dr:+11.3e} | {l4_rg4_m50_op:+11.3e}"
        )

        # Exact term-by-term decomposition on midpoint of 2x2 arch at fixed D (L1)
        dd_m, X_m = arch_pts[len(arch_pts) // 2]
        M0 = eval_cI_dual(dd_m, X_m, Lv4, sp0, 0.0, kap, 2.0, mu0[0], mu0[1])
        w0, V0 = la.eigh(M0)
        vmin = V0[:, 0]
        Xp_m, _ = solve_holden(kap + eps, Lvp, dd_m, X_m)
        Xm_m, _ = solve_holden(kap - eps, Lvm, dd_m, X_m)
        # (a) meas/scalar only (hold kap_op and X_m fixed!)
        M_mp = eval_cI_dual(dd_m, X_m, Lvp, spp, 0.0, kap, 2.0, mup[0], mup[1])
        M_mm = eval_cI_dual(dd_m, X_m, Lvm, spm, 0.0, kap, 2.0, mum[0], mum[1])
        t_meas = float(np.real(vmin.conj() @ ((M_mp - M_mm) / (2.0 * eps)) @ vmin))
        # (b) operator exponent only (hold Lv4, sp0, mu0, X_m fixed!)
        M_op = eval_cI_dual(dd_m, X_m, Lv4, sp0, 0.0, kap + eps, 2.0, mu0[0], mu0[1])
        M_om = eval_cI_dual(dd_m, X_m, Lv4, sp0, 0.0, kap - eps, 2.0, mu0[0], mu0[1])
        t_op = float(np.real(vmin.conj() @ ((M_op - M_om) / (2.0 * eps)) @ vmin))
        # (c) Holden manifold dH/dk response only (hold Lv4, sp0, kap, mu0 fixed!)
        M_hp = eval_cI_dual(dd_m, Xp_m, Lv4, sp0, 0.0, kap, 2.0, mu0[0], mu0[1])
        M_hm = eval_cI_dual(dd_m, Xm_m, Lv4, sp0, 0.0, kap, 2.0, mu0[0], mu0[1])
        t_h = float(np.real(vmin.conj() @ ((M_hp - M_hm) / (2.0 * eps)) @ vmin))
        # Total exact
        M_tp = eval_cI_dual(dd_m, Xp_m, Lvp, spp, 0.0, kap + eps, 2.0, mup[0], mup[1])
        M_tm = eval_cI_dual(dd_m, Xm_m, Lvm, spm, 0.0, kap - eps, 2.0, mum[0], mum[1])
        t_tot = float(np.real(vmin.conj() @ ((M_tp - M_tm) / (2.0 * eps)) @ vmin))
        assert abs((t_meas + t_op + t_h) - t_tot) < 1e-6 and t_h > 0.0 and t_tot > 0.0
        decomp_rows.append((kap, float(w0[0]), t_meas, t_op, t_meas + t_op, t_h, t_tot))

        # Capture kappa = 2 Rosetta Stone + pushforward-measure disproof!
        if kap == 2.0:
            nu_at, nu_wt = pri_measure(X4)
            cIp_rg4 = eval_cI_pri(d4, X4, Lv4, sp0, 0.0, 2.0, 2.0, nu_at, nu_wt)
            cId_rg4 = eval_cI_dual(d4, X4, Lv4, sp0, 0.0, 2.0, 2.0, mu0[0], mu0[1])
            cId_push_rg4 = eval_cI_dual(d4, X4, Lv4, sp0, 0.0, 2.0, 2.0, np.sqrt(nu_at), nu_wt)
            cId_push_arch = eval_cI_dual(dd_m, X_m, Lv4, sp0, 0.0, 2.0, 2.0, np.sqrt(nu_at), nu_wt)
            cId_true_arch = eval_cI_dual(dd_m, X_m, Lv4, sp0, 0.0, 2.0, 2.0, mu0[0], mu0[1])
            rosetta_data = (
                la.eigvalsh(cIp_rg4),
                la.eigvalsh(cId_rg4),
                la.eigvalsh(cId_rg4 - cIp_rg4),
                float(np.min(la.eigvalsh(cId_push_rg4))),
                float(np.min(la.eigvalsh(cId_push_arch))),
                float(np.min(la.eigvalsh(cId_true_arch))),
            )

    print("\n--- 5B: Exact Fixed-D Term-by-Term Decomposition of d(lambda_min)/dk on 2x2 Arch Midpoint ---")
    print(f"  {'kap':>5s} {'lmin':>9s} | {'meas':>11s} {'op_exp':>11s} {'meas+op':>11s} | {'dH_holden':>11s} | {'total':>11s}")
    print("  " + "-" * 80)
    for kap, lm, tm, to, tmo, th, tt in decomp_rows:
        print(f"  {kap:5.2f} {lm:9.6f} | {tm:+11.4e} {to:+11.4e} {tmo:+11.4e} | {th:+11.4e} | {tt:+11.4e}")

    print("\n--- 5C: kappa = 2 (p = 4/3) Rosetta Stone Spectrum & Pushforward-Measure Disproof ---")
    ev_p, ev_d, ev_ros, push_rg4, push_arch, true_arch = rosetta_data
    assert float(np.min(ev_ros)) >= -1e-10 and push_rg4 < 0.9999 and push_arch < 0.9999 and true_arch > 1.0
    print(f"  RG4 eig(c*I_pri)       = {[round(float(v), 6) for v in ev_p]}")
    print(f"  RG4 eig(c*I_dual)      = {[round(float(v), 6) for v in ev_d]}")
    print(f"  RG4 eig(cId - cIp)     = {[round(float(v), 6) for v in ev_ros]}")
    print(f"  Pushforward sqrt(nu_*) : RG4 lmin = {push_rg4:.6f} < 1, 2x2 arch lmin = {push_arch:.6f} < 1 (vs true mu_* = {true_arch:.6f} > 1)")


def main():
    t0 = time.time()
    run_suite_0_ast_and_sympy()
    run_suite_1_hadamard_and_iv()
    run_suite_2_polar_and_furuta()
    run_suite_3_p0_loewner_and_master1()
    run_suite_4_nogo_and_qbeta()
    run_suite_5_l4_and_rosetta()
    print("\n" + "=" * 108)
    print(f"ALL 6 SUITES (0-5) PASSED WITH ZERO VIOLATIONS IN {time.time() - t0:.2f}s")
    print("=" * 108)


if __name__ == "__main__":
    main()
