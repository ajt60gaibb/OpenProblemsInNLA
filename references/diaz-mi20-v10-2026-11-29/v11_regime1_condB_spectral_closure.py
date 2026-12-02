#!/usr/bin/env python3
"""
V11 Regime I & All-p Condition (B) Spectral Closure (#495).

Self-contained verification engine (stdlib + numpy + scipy + mpmath + sympy only)
matching Theorems 1-5 of v11_regime1_condB_spectral_closure.md one-to-one (Suites 0-5):
  Suite 0: AST / SHA-256 / hygiene self-audit (0 unused locals/args/imports, 0 bad imports).
  Suite 1: Thm 1 adaptive first-order windows t_*^{D,P}(x_max), self-consistent spectral
           thresholds x_crit^{D,P}(Lam, kap), quantitative (B2)_k margins, and exact answer
           to #495 Item 1(a) across all 63 standard + 10 extended high-r (r=6..8) RG blocks.
  Suite 2: Thm 2 universal all-p QHO Jacobi limit eps^(-1/2) Q_r -> J_r^QHO(kap),
           Primal limit X_r -> diag(0..r-1), unconditional large-Lambda e_0-cyclicity,
           exact (B2)_k^{D,P} vanishing laws, and unconditional large-Lambda (B2)_k < 1 closure.
  Suite 3: Thm 3 four exact all-p trace identities for 1 - rho_r, direct zero-inverse proofs
           of F'_r(t_k) = 0, exact c_r-free Schur formula for F''_r(t_k), and exact r = 2
           product law (B2)_0 * (B2)_1 = rho_2^2 < 1.
  Suite 4: Thm 4 65-dps exact 2x2 Holden Rank-1 unit-vector No-Go certificates at all 4
           non-anchor exponents (refuting Holden-only 2nd-order killer augmentation) vs
           100% positivity on capped 2x2 Holden arches and high-r RG_6..RG_8 blocks.
  Suite 5: Thm 5 exact shifted first-order killer identities M_1^{D,P}(t; c_10), exact
           R(t_k)-augmentation invariance & Finsler equivalence on RG eigenvectors, and
           shifted-window reach on RG_6..RG_8 vs non-Holden 3x3 breakdown.

Writes nothing; touches no frozen, published, or peer file.
"""

import ast
import hashlib
import math
import os
import time

import mpmath as mp
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import brentq, least_squares
import sympy as sp


# ==============================================================================
# SECTION 0: CORE FLOAT64 & HIGH-PRECISION MPMATH INFRASTRUCTURE
# ==============================================================================

def sym_h(A):
    """Hermitian symmetrization (float64 / complex128)."""
    return 0.5 * (A + A.conj().T)


def mpow_np(A, power):
    """Hermitian matrix power via spectral decomposition."""
    w, U = eigh(sym_h(A))
    return (U * (np.maximum(w, 1e-300) ** power)) @ U.conj().T


def roots_kappa_np(Lam, kap):
    """Roots x_- < (k-1)/k < x_+ of (1 + x)^(2k-1) = Lam x^(k-1); returns (x_-, x_+, sigma_+)."""
    x0 = (kap - 1.0) / kap

    def f(x):
        return (1.0 + x) ** (2.0 * kap - 1.0) - Lam * (x ** (kap - 1.0))

    lo = 1e-15
    while f(lo) <= 0.0:
        lo *= 0.1
    xm = brentq(f, lo, x0, xtol=1e-15, rtol=1e-15)
    hi = max(2.0, Lam ** (1.0 / kap) * 2.0)
    while f(hi) <= 0.0:
        hi *= 2.0
    xp = brentq(f, x0, hi, xtol=1e-15, rtol=1e-15)
    return float(xm), float(xp), float(xp ** kap - xp ** (kap - 1.0))


def scalar_1x1_lam(kap, m_val):
    """1x1 critical Lambda where c_1(Lam) = (m/(m-1)) sigma_+(Lam)."""
    L0 = 2.0 ** (2.0 * kap - 1.0)

    def g(Lam):
        xm, _, sp_pos = roots_kappa_np(Lam, kap)
        return (sp_pos - (xm ** kap - xm ** (kap - 1.0))) - (m_val / (m_val - 1.0)) * sp_pos

    hi = L0 * 1.5
    while g(hi) > 0.0:
        hi = L0 + (hi - L0) * 2.5
    return float(brentq(g, L0 * (1.0 + 1e-12), hi, xtol=1e-14, rtol=1e-14))


def build_p32_rg_anchors(r_max):
    """Irreducible p = 3/2, m = 2 RG blocks r = 2..r_max via Q-coordinates."""
    Lam1 = scalar_1x1_lam(1.5, 2.0)
    xm1, _, _ = roots_kappa_np(Lam1, 1.5)

    def solve_k(rk, L_in, d_in, Q_in):
        triu = np.triu_indices(rk)
        x0 = np.concatenate([[L_in], np.log(d_in[1:]), Q_in[triu]])

        def unpack(xv):
            dd = np.concatenate([[1.0], np.exp(xv[1:rk])])
            QQ = np.zeros((rk, rk))
            QQ[triu] = xv[rk:]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            return float(xv[0]), dd, QQ

        def res(xv):
            L, dd, QQ = unpack(xv)
            if L <= 4.0 + 1e-10:
                return np.full(2 * len(triu[0]), 1e6)
            _, _, sp_pos = roots_kappa_np(L, 1.5)
            Dm = np.diag(dd)
            Hm = QQ @ Dm @ QQ
            R1 = (Dm + Hm) @ (Dm + Hm) - L * Dm @ QQ @ Dm
            R2 = QQ @ Dm @ QQ @ Dm @ QQ - Dm @ QQ @ Dm - np.diag(
                np.concatenate([[-sp_pos], sp_pos * dd[1:] ** 2])
            )
            wt = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * wt)[triu], (R2 * wt)[triu]])

        sol = least_squares(res, x0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=8000)
        assert float(np.linalg.norm(sol.fun)) < 1e-11, f"p=3/2 anchor r={rk} failed: {np.linalg.norm(sol.fun)}"
        return unpack(sol.x)

    anchors = {}
    Lam, ds, Q = solve_k(
        2, Lam1 + 5e-4, np.array([1.0, 0.075]),
        np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]]),
    )
    for rk in range(2, r_max + 1):
        if rk > 2:
            ratio = ds[-1] / ds[-2]
            ds_n = np.concatenate([ds, [ds[-1] * max(0.15, ratio * 0.9)]])
            Q_n = np.zeros((rk, rk))
            Q_n[:rk - 1, :rk - 1] = Q
            _, xp_c, _ = roots_kappa_np(Lam, 1.5)
            Q_n[rk - 1, rk - 1] = min(0.97 * math.sqrt(xp_c), Q[-1, -1] + 0.12)
            Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
            Lam, ds, Q = solve_k(rk, Lam, ds_n, Q_n)
        Hm = Q @ np.diag(ds) @ Q
        anchors[rk] = (Lam, ds.copy(), sym_h((ds ** -0.5)[:, None] * Hm * (ds ** -0.5)[None, :]))
    return anchors


def solve_rg_step_np(p_val, m_val, r, Lam_init, d_init, X_init):
    """Polish a real symmetric r-node RG block at (p, m) in log-X coordinates."""
    kap = p_val / (2.0 * (p_val - 1.0))
    triu = np.triu_indices(r)
    wX, VX = eigh(sym_h(X_init))
    S0 = (VX * np.log(np.maximum(wX, 1e-14))) @ VX.T
    L0 = 2.0 ** (2.0 * kap - 1.0)
    z0 = np.concatenate([[math.log(max(Lam_init - L0, 1e-9))], np.log(d_init[1:]), S0[triu]])

    def unpack(z):
        S = np.zeros((r, r))
        S[triu] = z[r:]
        S = S + S.T - np.diag(np.diag(S))
        return L0 + math.exp(z[0]), np.concatenate([[1.0], np.exp(z[1:r])]), S

    def res_fn(z):
        Lam, d, S = unpack(z)
        Xm = expm(S)
        sd = np.sqrt(d)
        Hm = (sd[:, None] * Xm) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        wM, VM = eigh(sym_h(np.diag(d) + Hm))
        wG, VG = eigh(sym_h(Gm))
        Gk1 = (VG * (wG ** (kap - 1.0))) @ VG.T
        R_h = (VM * (wM ** (2.0 * kap - 1.0))) @ VM.T - Lam * (sd[:, None] * Gk1) * sd[None, :]
        E = (VG * (wG ** kap)) @ VG.T - np.diag(d) @ Gk1 @ np.diag(d)
        Ehat = (d ** -kap)[:, None] * E * (d ** -kap)[None, :]
        _, _, sp_pos = roots_kappa_np(Lam, kap)
        e_t = np.full(r, sp_pos)
        e_t[0] = -sp_pos / (m_val - 1.0)
        w_h = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        return np.concatenate([(R_h * w_h)[triu], (Ehat - np.diag(e_t))[triu]])

    sol = least_squares(res_fn, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4500)
    Lam, d, S = unpack(sol.x)
    return Lam, d, sym_h(expm(S)), float(np.linalg.norm(sol.fun))


def continue_rg_np(p_target, m_target, r, anchors):
    """Adaptive continuation (m at p = 3/2, then kappa) from the p = 3/2, m = 2 anchor."""
    for refine in (1, 2, 4):
        try:
            Lc, dc, Xc = anchors[r][0], anchors[r][1].copy(), anchors[r][2].copy()
            if abs(m_target - 2.0) > 1e-12:
                n_m = refine * max(4, int(math.ceil(abs(math.log(m_target / 2.0)) * 5.0)))
                for s in range(1, n_m + 1):
                    Lc, dc, Xc, err = solve_rg_step_np(
                        1.5, 2.0 * (m_target / 2.0) ** (s / n_m), r, Lc, dc, Xc
                    )
                    assert err < 1e-10
            kap_t = p_target / (2.0 * (p_target - 1.0))
            if abs(kap_t - 1.5) > 1e-12:
                n_p = refine * max(6, int(math.ceil(abs(kap_t - 1.5) * 16.0)))
                kap_prev = 1.5
                for s in range(1, n_p + 1):
                    kap_c = 1.5 + (kap_t - 1.5) * (s / n_p)
                    Lc, dc, Xc, err = solve_rg_step_np(
                        2.0 * kap_c / (2.0 * kap_c - 1.0), m_target, r,
                        Lc * (2.0 ** (2.0 * (kap_c - kap_prev))), dc, Xc,
                    )
                    assert err < 1e-10
                    kap_prev = kap_c
            Lc, dc, Xc, err = solve_rg_step_np(p_target, m_target, r, Lc, dc, Xc)
            assert err < 1e-9
            return Lc, dc, Xc
        except AssertionError:
            continue
    raise AssertionError(f"RG continuation failed at p={p_target}, m={m_target}, r={r}")


def sym_mp(A):
    """Real symmetric symmetrization in mpmath."""
    n = A.rows
    B = A.copy()
    for i in range(n):
        for j in range(i + 1, n):
            v = mp.mpf("0.5") * (A[i, j] + A[j, i])
            B[i, j] = B[j, i] = v
    return B


def mpow_mp(A, pw):
    """Symmetric matrix power in current mpmath precision."""
    ev, U = mp.eigsy(sym_mp(A))
    n = A.rows
    D = mp.zeros(n, n)
    for i in range(n):
        D[i, i] = ev[i] ** pw
    return sym_mp(U * D * U.T)


def dconj_mp(d_vec, A, pw):
    """Conjugate matrix A by diag(d_vec)^pw."""
    n = len(d_vec)
    dp = [dj ** pw for dj in d_vec]
    B = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            B[i, j] = dp[i] * A[i, j] * dp[j]
    return sym_mp(B)


def bisect_mp(f, lo, hi, n_iter=260):
    """Strictly bracketed bisection in current mpmath precision."""
    flo = f(lo)
    for _ in range(n_iter):
        mid = mp.mpf("0.5") * (lo + hi)
        if mid == lo or mid == hi:
            break
        fm = f(mid)
        if fm == 0:
            return mid
        if (flo > 0) == (fm > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return mp.mpf("0.5") * (lo + hi)


def roots_kappa_mp(Lam, kap):
    """Exact (x_-, x_+, sigma_+) in current mpmath precision."""
    x0 = (kap - 1) / kap

    def f(x):
        return (1 + x) ** (2 * kap - 1) - Lam * (x ** (kap - 1))

    lo = mp.mpf("1e-30")
    while f(lo) <= 0:
        lo *= mp.mpf("1e-10")
    xm = bisect_mp(f, lo, x0)
    hi = max(mp.mpf("2"), Lam ** (1 / kap) * 2)
    while f(hi) <= 0:
        hi *= 2
    xp = bisect_mp(f, x0, hi)
    return xm, xp, xp ** kap - xp ** (kap - 1)


def xp_from_m_mp(kap, m_val):
    """Exact 1x1 critical (x_-, x_+, Lam, sigma_+) for (kap, m_val)."""
    def g(xp):
        Lam = (1 + xp) ** (2 * kap - 1) * (xp ** (1 - kap))
        xm, _, sp_pos = roots_kappa_mp(Lam, kap)
        return (sp_pos - (xm ** kap - xm ** (kap - 1))) - (mp.mpf(m_val) / (m_val - 1)) * sp_pos

    hi = mp.mpf("2")
    while g(hi) > 0:
        hi *= 2
    xp = bisect_mp(g, mp.mpf("1.00001"), hi)
    Lam = (1 + xp) ** (2 * kap - 1) * (xp ** (1 - kap))
    xm, _, sig = roots_kappa_mp(Lam, kap)
    return xm, xp, Lam, sig


def polish_rg_mp(pf, m_val, Lf, df, Xf, dps=60):
    """Polish float64 RG block to high precision (dps) in mpmath."""
    r = len(df)
    pairs = [(i, j) for i in range(r) for j in range(i, r)]
    n_var = r + len(pairs)
    with mp.workdps(dps + 15):
        kap = mp.mpf(pf[0]) / (2 * (pf[0] - pf[1]))
        m_mp = mp.mpf(m_val)
        xv = [mp.mpf(float(Lf))] + [mp.log(mp.mpf(float(df[k]))) for k in range(1, r)] + [
            mp.mpf(float(Xf[i, j])) for i, j in pairs
        ]

        def eval_res(z):
            Lam = z[0]
            d = [mp.mpf(1)] + [mp.exp(z[k]) for k in range(1, r)]
            X = mp.zeros(r, r)
            for idx, (i, j) in enumerate(pairs):
                X[i, j] = X[j, i] = z[r + idx]
            sd = [mp.sqrt(dj) for dj in d]
            H = mp.zeros(r, r)
            G = mp.zeros(r, r)
            M = mp.zeros(r, r)
            for i in range(r):
                for j in range(r):
                    H[i, j] = sd[i] * X[i, j] * sd[j]
                    G[i, j] = sd[i] * H[i, j] * sd[j]
                    M[i, j] = H[i, j] + (d[i] if i == j else 0)
            Mpow = mpow_mp(M, 2 * kap - 1)
            evG, UG = mp.eigsy(sym_mp(G))
            Gk1 = sym_mp(UG * mp.diag([evG[k] ** (kap - 1) for k in range(r)]) * UG.T)
            Gk = sym_mp(UG * mp.diag([evG[k] ** kap for k in range(r)]) * UG.T)
            _, xp, sig = roots_kappa_mp(Lam, kap)
            out = []
            for i, j in pairs:
                rh = Mpow[i, j] - Lam * sd[i] * Gk1[i, j] * sd[j]
                out.append(rh / ((d[i] * d[j]) ** (kap - mp.mpf("0.5"))))
            for i in range(r):
                eii = (Gk[i, i] - d[i] * Gk1[i, i] * d[i]) / (d[i] ** (2 * kap))
                tgt = -sig / (m_mp - 1) if i == 0 else sig
                out.append(eii - tgt)
            return out, Lam, d, X, H, G, M, xp, sig, Gk, Gk1

        h = mp.mpf(10) ** (-(dps // 2))
        for _ in range(7):
            f0, *_ = eval_res(xv)
            err = max(abs(v) for v in f0)
            if err < mp.mpf(10) ** (-(dps - 2)):
                break
            J = mp.matrix(n_var, n_var)
            for j in range(n_var):
                xv[j] += h
                fp, *_ = eval_res(xv)
                xv[j] -= h
                for i in range(n_var):
                    J[i, j] = (fp[i] - f0[i]) / h
            dx = mp.lu_solve(J, mp.matrix([-v for v in f0]))
            for j in range(n_var):
                xv[j] += dx[j]
        f0, Lam, d, X, H, G, M, xp, sig, Gk, Gk1 = eval_res(xv)
        err = max(abs(v) for v in f0)
        off_err = max(
            (abs((Gk[i, j] - d[i] * Gk1[i, j] * d[j]) / ((d[i] * d[j]) ** kap))
             for i in range(r) for j in range(i + 1, r)),
            default=mp.mpf(0),
        )
        err = max(err, off_err)
        assert err < mp.mpf(10) ** (-(dps - 6)), f"mp polish residual {err} at {pf} m={m_val} r={r}"
        Q = dconj_mp(d, mpow_mp(G, mp.mpf("0.5")), mp.mpf("-0.5"))
        return {
            "pf": pf, "kap": kap, "m": m_mp, "r": r, "dps": dps,
            "Lam": Lam, "xp": xp, "sig": sig, "d": d,
            "X": X, "H": H, "G": G, "M": M, "Q": Q, "err": err,
        }


def eval_kernel_mp(blk, t, mode):
    """Evaluate (K, Kp, Kpp, J, S, aux) in current mpmath precision."""
    d = blk["d"]
    G = blk["G"]
    M = blk["M"]
    X = blk["X"]
    Q = blk["Q"]
    Lam = blk["Lam"]
    kap = blk["kap"]
    sig = blk["sig"]
    r = blk["r"]
    I = mp.eye(r)
    if mode == "D":
        Y = dconj_mp(d, mpow_mp(G, kap - mp.mpf("0.5")), mp.mpf("0.5") - kap)
        P = dconj_mp(d, mpow_mp(G, mp.mpf("1.5") - kap), kap - mp.mpf("1.5"))
        W1inv = dconj_mp(d, mpow_mp(M, 2 - 2 * kap), kap - 1)
        A = sym_mp(Lam * W1inv - t * P)
        Ai = sym_mp(A ** (-1))
        K = sym_mp(sig * I - t * Y + Ai)
        Kp = sym_mp(-Y + Ai * P * Ai)
        Kpp = sym_mp(2 * Ai * P * Ai * P * Ai)
        # J_D = D^{-1/2} (G^{-1/2} D + G^{1/2} D^{-1} - t I) G^{1/2 - kap} D^{-1/2}
        # Equivalently J_D = F_D^{-T} D^{-kap} A D^{-kap} F_D^{-1}, F_D^{-1} = D^{3/2} G^{-1/2} D^{-1/2}
        Gmh = mpow_mp(G, mp.mpf("-0.5"))
        Finv = mp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                Finv[i, j] = (d[i] ** mp.mpf("1.5")) * Gmh[i, j] * (d[j] ** mp.mpf("-0.5"))
        DkA = dconj_mp(d, A, -kap)
        J = sym_mp(Finv.T * DkA * Finv)
        return K, Kp, Kpp, J, Q, {"A": A, "Ai": Ai, "Y": Y, "P": P, "W1inv": W1inv}
    Z = dconj_mp(d, mpow_mp(G, kap - 1), 1 - kap)
    T1 = dconj_mp(d, mpow_mp(M, 3 - 2 * kap), kap - mp.mpf("1.5"))
    T2 = dconj_mp(d, mpow_mp(G, 2 - kap), kap - 2)
    gam = (1 + t) / Lam
    B = sym_mp(T1 - gam * T2)
    Bi = sym_mp(B ** (-1))
    K = sym_mp(sig * I - t * Z + gam * Bi)
    Kp = sym_mp(-Z + (1 / Lam) * Bi * T1 * Bi)
    Kpp = sym_mp((1 / (Lam * Lam)) * (Bi * T2 * Bi * T1 * Bi + Bi * T1 * Bi * T2 * Bi))
    IpX = I + X
    Gk_neg = mpow_mp(G, -kap)
    G1k = mpow_mp(G, 1 - kap)
    J = sym_mp(IpX * Gk_neg * IpX - (1 + t) * dconj_mp(d, G1k, -1))
    return K, Kp, Kpp, J, X, {"B": B, "Bi": Bi, "Z": Z, "T1": T1, "T2": T2}


def eval_kernel_np(d, X, Lam, kap, sig, t, mode):
    """Fast float64 (K, Kp, Kpp) evaluation for grid sweeps."""
    r = len(d)
    sd = np.sqrt(d)
    H = (sd[:, None] * X) * sd[None, :]
    G = (sd[:, None] * H) * sd[None, :]
    M = np.diag(d) + H
    I = np.eye(r)

    def dc(A, pw):
        dp = d ** pw
        return sym_h((dp[:, None] * A) * dp[None, :])

    if mode == "D":
        Y = dc(mpow_np(G, kap - 0.5), 0.5 - kap)
        P = dc(mpow_np(G, 1.5 - kap), kap - 1.5)
        W1inv = dc(mpow_np(M, 2.0 - 2.0 * kap), kap - 1.0)
        A = sym_h(Lam * W1inv - t * P)
        Ai = sym_h(np.linalg.inv(A))
        K = sym_h(sig * I - t * Y + Ai)
        Kp = sym_h(-Y + Ai @ P @ Ai)
        Kpp = sym_h(2.0 * Ai @ P @ Ai @ P @ Ai)
        return K, Kp, Kpp, Y, P, W1inv
    Z = dc(mpow_np(G, kap - 1.0), 1.0 - kap)
    T1 = dc(mpow_np(M, 3.0 - 2.0 * kap), kap - 1.5)
    T2 = dc(mpow_np(G, 2.0 - kap), kap - 2.0)
    gam = (1.0 + t) / Lam
    B = sym_h(T1 - gam * T2)
    Bi = sym_h(np.linalg.inv(B))
    K = sym_h(sig * I - t * Z + gam * Bi)
    Kp = sym_h(-Z + (1.0 / Lam) * Bi @ T1 @ Bi)
    Kpp = sym_h((1.0 / (Lam * Lam)) * (Bi @ T2 @ Bi @ T1 @ Bi + Bi @ T1 @ Bi @ T2 @ Bi))
    return K, Kp, Kpp, Z, T1, T2


def corner_c2_exact(kap, xp, mode):
    """Exact all-kappa corner weight c_2^{D,P}(kap, x_+) (v11_condB_and_strip_normality Thm 7(1))."""
    if mode == "D":
        num = xp * (xp - 1) * (2 * kap - 1) * ((2 * kap - 1) * xp - (2 * kap - 3))
        den = 2 * (
            3 * ((2 * kap - 1) ** 2) * (xp ** 3)
            - 3 * (4 * kap * kap - 8 * kap + 3) * (xp ** 2)
            - 16 * kap * (kap - 1) * xp
            + 16 * ((kap - 1) ** 2)
        )
        return num / den
    num = (xp ** 2) * (xp ** 2 - 1) * (kap - 1) * ((kap - 1) * xp - (kap - 2))
    den = 2 * (
        3 * ((kap - 1) ** 2) * (xp ** 4)
        - 3 * (kap - 1) * (kap - 2) * (xp ** 3)
        - kap * (3 * kap - 4) * (xp ** 2)
        + 2 * (kap - 1) * (kap - 2) * xp
        + ((kap - 1) ** 2)
    )
    return num / den


def t_star_adaptive_mp(Lam, kap, x_val, mode):
    """Adaptive first-order window t_*^{D,P}(x_max) (Theorem 1(1))."""
    if mode == "D":
        return mp.mpf("0.5") * Lam * ((1 + x_val) ** (2 - 2 * kap)) * (x_val ** (kap - mp.mpf("1.5")))
    return mp.sqrt(Lam * ((1 + x_val) ** (3 - 2 * kap)) * (x_val ** (kap - 2))) - 1


def x_crit_mp(Lam, kap, xp, mode):
    """Unique root x_crit^{D,P}(Lam, kap) in (1, x_+) of psi_kap^{D,P}(x) = Lam (Theorem 1(2))."""
    if mode == "D":
        def f(x):
            return 2 * (x ** (2 - kap)) * ((1 + x) ** (2 * kap - 2)) - Lam
    else:
        def f(x):
            return (x ** (2 - kap)) * ((1 + x) ** (2 * kap - 1)) - Lam
    return bisect_mp(f, mp.mpf("1"), xp)


# ==============================================================================
# SUITE 0: AST / SHA-256 / HYGIENE SELF-AUDIT
# ==============================================================================

def suite_0_hygiene():
    """Verify 0 unused imports, 0 unused locals/args in every scope, 0 forbidden imports, 0 workspace refs."""
    print("=" * 92)
    print("SUITE 0: AST / SHA-256 / HYGIENE SELF-AUDIT")
    print("=" * 92)
    src_path = os.path.abspath(__file__)
    with open(src_path, "rb") as fh:
        raw = fh.read()
    text = raw.decode("utf-8")
    tree = ast.parse(text)

    # 1. Check forbidden workspace path mentions
    forb_ws = "".join(["Core", " ", "Rank"])
    ws_hits = text.count(forb_ws)
    assert ws_hits == 0, f"Forbidden workspace string found {ws_hits} times"

    # 2. Check allowed imports and unused imports
    allowed = {"ast", "hashlib", "math", "os", "time", "mpmath", "numpy", "scipy", "sympy"}
    loaded_all = {
        nd.id for nd in ast.walk(tree)
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
    }
    unused_imports = []
    bad_imports = []
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for al in nd.names:
                name = al.asname or al.name.split(".")[0]
                if name not in loaded_all:
                    unused_imports.append(name)
                if al.name.split(".")[0] not in allowed:
                    bad_imports.append(al.name)
        elif isinstance(nd, ast.ImportFrom):
            mod_root = (nd.module or "").split(".")[0]
            if mod_root not in allowed:
                bad_imports.append(nd.module)
            for al in nd.names:
                name = al.asname or al.name
                if name not in loaded_all:
                    unused_imports.append(name)

    # 3. Per-scope unused locals / parameters check (including nested defs)
    unused_locals = []
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        params = [a.arg for a in fn.args.args + fn.args.kwonlyargs]
        if fn.args.vararg:
            params.append(fn.args.vararg.arg)
        if fn.args.kwarg:
            params.append(fn.args.kwarg.arg)
        # Collect direct-scope stores (skipping nested def bodies) and all loads inside fn (closures use outer names)
        direct_stores = set(params)
        loaded_in_fn = set()

        def walk_stores(node):
            for child in ast.iter_child_nodes(node):
                if isinstance(child, (ast.FunctionDef, ast.ClassDef)):
                    direct_stores.add(child.name)
                    continue
                if isinstance(child, ast.Name) and isinstance(child.ctx, ast.Store):
                    direct_stores.add(child.id)
                elif isinstance(child, ast.comprehension):
                    continue
                walk_stores(child)

        walk_stores(fn)
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded_in_fn.add(sub.id)
        for nm in sorted(direct_stores):
            if nm.startswith("_"):
                continue
            if nm not in loaded_in_fn:
                unused_locals.append(f"{fn.name}:{nm}")

    assert not unused_locals, f"Unused locals/args: {unused_locals}"
    assert not unused_imports, f"Unused imports: {unused_imports}"
    assert not bad_imports, f"Forbidden imports: {bad_imports}"
    n_top = sum(1 for nd in tree.body if isinstance(nd, (ast.FunctionDef, ast.ClassDef)))
    n_fn = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef))
    n_ast = sum(1 for _ in ast.walk(tree))
    print(f"Script path      : {src_path}")
    print(f"Lines / Bytes    : {len(text.splitlines())} lines / {len(raw)} bytes")
    print(f"Defs / AST       : {n_top} top-level defs / {n_fn} total fns / {n_ast} AST nodes")
    print(
        f"Unused / BadImp  : {len(unused_locals)} unused locals/args, "
        f"{len(unused_imports)} unused imports, {len(bad_imports)} forbidden imports, {ws_hits} ws refs"
    )
    print(f"SHA-256          : {hashlib.sha256(raw).hexdigest()}")


# ==============================================================================
# SHARED RG BLOCK CACHE (63 standard GRID + 10 extended high-r = 73 blocks)
# ==============================================================================

GRID = [
    ("7/4", (7, 4), "D", [2, 10], [2, 3, 4]),
    ("5/3", (5, 3), "D", [2, 10, 50], [2, 3, 4]),
    ("1.55", (31, 20), "D", [2, 10, 50], [2, 3, 4, 5]),
    ("3/2", (3, 2), "D", [2, 10, 50], [2, 3, 4, 5]),
    ("3/2", (3, 2), "P", [2, 10, 50], [2, 3, 4, 5]),
    ("7/5", (7, 5), "P", [2, 10, 50], [2, 3, 4, 5]),
    ("4/3", (4, 3), "P", [2, 10, 50], [2, 3, 4, 5]),
]

EXT_HIGH_R = [
    ("5/3", (5, 3), "D", 2, [5, 6, 7, 8]),
    ("1.55", (31, 20), "D", 2, [6, 7, 8]),
    ("3/2", (3, 2), "D", 2, [6, 7, 8]),
]


def build_shared_rg_cache():
    """Build & polish all 63 standard blocks (60 dps) + 10 extended r=5..8 blocks (45 dps)."""
    t0 = time.time()
    anchors = build_p32_rg_anchors(8)
    cache = {}
    worst_std = mp.mpf(0)
    for _, pf, _, m_list, r_list in GRID:
        for m_val in m_list:
            for r in r_list:
                key = (pf, m_val, r)
                if key not in cache:
                    Lf, df, Xf = continue_rg_np(pf[0] / pf[1], float(m_val), r, anchors)
                    blk = polish_rg_mp(pf, m_val, Lf, df, Xf, dps=60)
                    cache[key] = blk
                    worst_std = max(worst_std, blk["err"])
    worst_ext = mp.mpf(0)
    for _, pf, _, m_val, r_list in EXT_HIGH_R:
        for r in r_list:
            key = (pf, m_val, r)
            Lf, df, Xf = continue_rg_np(pf[0] / pf[1], float(m_val), r, anchors)
            blk = polish_rg_mp(pf, m_val, Lf, df, Xf, dps=45)
            cache[key] = blk
            worst_ext = max(worst_ext, blk["err"])
    print(
        f"\n[RG Cache] Built {len(cache)} unique high-precision RG blocks "
        f"(63 std@60dps worst_res={float(worst_std):.2e}; "
        f"10 ext@45dps worst_res={float(worst_ext):.2e}) in {time.time() - t0:.2f}s."
    )
    return cache


# ==============================================================================
# SUITE 1: THEOREM 1 — ADAPTIVE WINDOWS, x_crit, QUANTITATIVE (B2) MARGINS
# ==============================================================================

def suite_1_adaptive_windows(cache):
    """Exact SymPy proofs (1A) + high-precision RG adaptive-window & margin audit (1B)."""
    print("\n" + "=" * 92)
    print("SUITE 1 (THEOREM 1): ADAPTIVE WINDOWS, x_crit THRESHOLDS, & QUANTITATIVE (B2)_k MARGINS")
    print("=" * 92)

    # --- 1A: Exact SymPy symbolic verification ---
    k_s, x_s, xp_s = sp.symbols("kappa x x_plus", positive=True)
    Lam_s = (1 + xp_s) ** (2 * k_s - 1) * xp_s ** (1 - k_s)
    tD_x = sp.Rational(1, 2) * Lam_s * (1 + x_s) ** (2 - 2 * k_s) * x_s ** (k_s - sp.Rational(3, 2))
    gP_x = Lam_s * (1 + x_s) ** (3 - 2 * k_s) * x_s ** (k_s - 2)
    psiD_x = 2 * x_s ** (2 - k_s) * (1 + x_s) ** (2 * k_s - 2)
    psiP_x = x_s ** (2 - k_s) * (1 + x_s) ** (2 * k_s - 1)

    checks_1a = [
        ("t_*^D(x_+) - (1+x_+)/(2 sqrt(x_+))",
         sp.simplify(tD_x.subs(x_s, xp_s) - (1 + xp_s) / (2 * sp.sqrt(xp_s)))),
        ("g^P(x_+) - (1+x_+)^2/x_+",
         sp.simplify(gP_x.subs(x_s, xp_s) - (1 + xp_s) ** 2 / xp_s)),
        ("psi^D(1) - 2^(2k-1)",
         sp.simplify(psiD_x.subs(x_s, 1) - 2 ** (2 * k_s - 1))),
        ("psi^D(x_+) - (2 x_+/(1+x_+)) Lam",
         sp.simplify(psiD_x.subs(x_s, xp_s) - (2 * xp_s / (1 + xp_s)) * Lam_s)),
        ("psi^P(1) - 2^(2k-1)",
         sp.simplify(psiP_x.subs(x_s, 1) - 2 ** (2 * k_s - 1))),
        ("psi^P(x_+) - x_+ Lam",
         sp.simplify(psiP_x.subs(x_s, xp_s) - xp_s * Lam_s)),
        ("d/dx ln t_*^D(x) + 2(k-1)/(1+x) + (3/2-k)/x",
         sp.simplify(sp.diff(sp.log(tD_x), x_s) + 2 * (k_s - 1) / (1 + x_s) + (sp.Rational(3, 2) - k_s) / x_s)),
        ("d/dx ln g^P(x) + (2k-3)/(1+x) + (2-k)/x",
         sp.simplify(sp.diff(sp.log(gP_x), x_s) + (2 * k_s - 3) / (1 + x_s) + (2 - k_s) / x_s)),
        ("d/dx ln psi^D(x) - (2-k)/x - (2k-2)/(1+x)",
         sp.simplify(sp.diff(sp.log(psiD_x), x_s) - (2 - k_s) / x_s - (2 * k_s - 2) / (1 + x_s))),
        ("d/dx ln psi^P(x) - (2-k)/x - (2k-1)/(1+x)",
         sp.simplify(sp.diff(sp.log(psiP_x), x_s) - (2 - k_s) / x_s - (2 * k_s - 1) / (1 + x_s))),
    ]
    print("Suite 1A (Exact SymPy identities, all == 0):")
    for label, expr in checks_1a:
        assert expr == 0, f"SymPy identity failed: {label} -> {expr}"
        print(f"  [PASS] {label} == 0")

    # --- 1B: High-precision RG audit (standard 20 groups + extended high-r m=2 groups) ---
    print("\nSuite 1B (High-precision RG adaptive-window, x_crit, & quantitative (B2)_k margin audit):")
    hdr = (
        f"{'p':>4s} {'md':>2s} {'m':>2s} {'r_rng':>5s} | "
        f"{'oldOut':>6s} {'max tk/t*0':>10s} | {'newOut':>6s} {'max tk/t*A':>10s} | "
        f"{'max xm/xc':>10s} | {'min B2/mgn':>10s}"
    )
    print(hdr)
    print("-" * len(hdr))

    # Build combined evaluation schedule: standard groups (merging extended r into m=2 rows for 5/3, 1.55, 3/2 D)
    ext_map = {(pf, mode, m_val): r_list for _, pf, mode, m_val, r_list in EXT_HIGH_R}
    total_non_anchor_new_out = 0
    global_min_mgn_ratio = mp.mpf("1e99")
    p32_r8_record = None
    p43_m50_r5_record = None

    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            full_r = list(r_list) + ext_map.get((pf, mode, m_val), [])
            old_out = 0
            new_out = 0
            max_tk_old = mp.mpf(0)
            max_tk_new = mp.mpf(0)
            max_xm_xc = mp.mpf(0)
            min_mgn_ratio = mp.mpf("1e99")

            for r in full_r:
                blk = cache[(pf, m_val, r)]
                with mp.workdps(blk["dps"]):
                    Lam = blk["Lam"]
                    kap = blk["kap"]
                    xp = blk["xp"]
                    sig = blk["sig"]
                    d = blk["d"]
                    m_mp = blk["m"]
                    G = blk["G"]
                    S = blk["Q"] if mode == "D" else blk["X"]
                    evX, _ = mp.eigsy(sym_mp(blk["X"]))
                    xmax = evX[r - 1]
                    evS, VS = mp.eigsy(sym_mp(S))

                    t_old = t_star_adaptive_mp(Lam, kap, xp, mode)
                    t_new = t_star_adaptive_mp(Lam, kap, xmax, mode)
                    xc = x_crit_mp(Lam, kap, xp, mode)
                    assert t_new > t_old, "Adaptive window must strictly exceed fixed window on irreducible RG"

                    xm_xc = xmax / xc
                    max_xm_xc = max(max_xm_xc, xm_xc)

                    Gk1 = mpow_mp(G, kap - 1)
                    for k in range(r):
                        tk = evS[k]
                        vk = [VS[j, k] for j in range(r)]
                        r_old = tk / t_old
                        r_new = tk / t_new
                        max_tk_old = max(max_tk_old, r_old)
                        max_tk_new = max(max_tk_new, r_new)
                        if tk >= t_old:
                            old_out += 1
                        if tk >= t_new:
                            new_out += 1
                        else:
                            # Quantitative (B2)_k margin lower bound (Theorem 1(3))
                            b2k = (m_mp - 1) * sum((d[j] ** (2 * kap)) * (vk[j] ** 2) for j in range(1, r)) / (vk[0] ** 2)
                            lhs = (sig * (vk[0] ** 2) / (m_mp - 1)) * (1 - b2k)
                            if mode == "D":
                                pref = Lam * ((1 + xmax) ** (2 - 2 * kap)) - 2 * tk * (xmax ** (mp.mpf("1.5") - kap))
                                vec = mp.matrix([mp.sqrt(d[j]) * vk[j] for j in range(r)])
                                gv = Gk1 * vec
                                nrm2 = sum(((d[j] ** (mp.mpf("1.5") - kap)) * gv[j]) ** 2 for j in range(r))
                                rhs = pref * nrm2
                            else:
                                pref = (Lam / ((1 + tk) ** 2)) * (
                                    (1 + xmax) ** (3 - 2 * kap) - (((1 + tk) ** 2) / Lam) * (xmax ** (2 - kap))
                                )
                                vec = mp.matrix(vk)
                                gv = Gk1 * vec
                                nrm2 = sum(((d[j] ** (2 - kap)) * gv[j]) ** 2 for j in range(r))
                                rhs = pref * nrm2
                            assert rhs > 0 and lhs > rhs * (1 - mp.mpf("1e-30")), (
                                f"Margin failed at {pname} {mode} m={m_val} r={r} k={k}: lhs={lhs}, rhs={rhs}"
                            )
                            ratio = lhs / rhs
                            min_mgn_ratio = min(min_mgn_ratio, ratio)
                            global_min_mgn_ratio = min(global_min_mgn_ratio, ratio)

                    if pname == "3/2" and mode == "D" and m_val == 2 and r == 8:
                        p32_r8_record = (float(evS[r - 1] / t_old), float(evS[r - 1] / t_new), float(xm_xc))
                    if pname == "4/3" and mode == "P" and m_val == 50 and r == 5:
                        p43_m50_r5_record = (float(evS[r - 1] / t_old), float(evS[r - 1] / t_new), float(xm_xc))

            if pname != "4/3":
                total_non_anchor_new_out += new_out
            r_rng = f"{full_r[0]}..{full_r[-1]}"
            print(
                f"{pname:>4s} {mode:>2s} {m_val:2d} {r_rng:>5s} | "
                f"{old_out:6d} {float(max_tk_old):10.6f} | {new_out:6d} {float(max_tk_new):10.6f} | "
                f"{float(max_xm_xc):10.6f} | {float(min_mgn_ratio):10.6f}"
            )

    assert total_non_anchor_new_out == 0, f"Unexpected adaptive outage on non-4/3 blocks: {total_non_anchor_new_out}"
    assert global_min_mgn_ratio >= mp.mpf("1") - mp.mpf("1e-30")
    assert p32_r8_record is not None and p32_r8_record[0] > 1.0 and p32_r8_record[1] < 1.0
    assert p43_m50_r5_record is not None and p43_m50_r5_record[2] > 1.0
    print(f"\nNon-4/3 adaptive-window outages  : {total_non_anchor_new_out} (100% closed across all 61 non-4/3 blocks!)")
    print(f"Global min (1 - B2_k) / margin   : {float(global_min_mgn_ratio):.6f} (>= 1 everywhere)")
    print(
        f"#495 Item 1(a) crossing (3/2 D m=2 r=8): tk/t*_old={p32_r8_record[0]:.6f} (>1), "
        f"tk/t*_new={p32_r8_record[1]:.6f} (<1), xm/xc={p32_r8_record[2]:.6f}"
    )
    print(
        f"Primal adaptive crossing (4/3 P m=50 r=5): tk/t*_old={p43_m50_r5_record[0]:.6f}, "
        f"tk/t*_new={p43_m50_r5_record[1]:.6f}, xm/xc={p43_m50_r5_record[2]:.6f} (>1)"
    )


# ==============================================================================
# SUITE 2: THEOREM 2 — UNIVERSAL ALL-p QHO JACOBI LIMIT & LARGE-LAMBDA CLOSURE
# ==============================================================================

def gs_mp(V):
    """Left-to-right Gram-Schmidt orthonormalization in current mpmath precision."""
    n = V.rows
    Q = mp.matrix(n, n)
    for j in range(n):
        col = [V[i, j] for i in range(n)]
        for k in range(j):
            dot = sum(Q[i, k] * col[i] for i in range(n))
            for i in range(n):
                col[i] -= dot * Q[i, k]
        nrm = mp.sqrt(sum(c * c for c in col))
        for i in range(n):
            Q[i, j] = col[i] / nrm
    return Q


def solve_qho_block_mp(p_num, p_den, r, xp_int):
    """Adaptive-precision (90-140 dps) QHO log-Gram-Schmidt Newton solver for arbitrary r >= 2."""
    kap_f = p_num / (2.0 * (p_num - p_den))
    need = int(math.ceil((r - 1) * kap_f * (2.0 * kap_f - 1.0) / (kap_f - 1.0) * math.log10(xp_int))) + 55
    dps = max(75, need)
    with mp.workdps(dps):
        kap = mp.mpf(p_num) / (2 * (p_num - p_den))
        xp = mp.mpf(xp_int)
        Lam = ((1 + xp) ** (2 * kap - 1)) * (xp ** (1 - kap))
        sig = (xp ** kap) - (xp ** (kap - 1))
        eps = Lam ** (-1 / (kap - 1))
        eta = mp.sqrt(eps)
        delta = [mp.factorial(k) ** (kap / (kap - 1)) for k in range(r)]
        gamma = [(mp.mpf(k + 1) ** ((2 * kap - 1) / (kap - 1))) * (delta[k] ** 2) for k in range(r)]
        a0 = [mp.mpf(k) ** (kap / (2 * (kap - 1))) for k in range(1, r)]
        far_pairs = [(i, j) for i in range(2, r) for j in range(i - 1)]
        x = (
            [mp.log(delta[k]) for k in range(1, r)]
            + [mp.log(gamma[k]) for k in range(r)]
            + [mp.log(a) for a in a0]
            + [mp.mpf(0)] * len(far_pairs)
        )

        def build(xv):
            d = [mp.mpf(1)] + [mp.exp(xv[k - 1]) * (eps ** k) for k in range(1, r)]
            g = [mp.exp(xv[(r - 1) + k]) * (eps ** (2 * k + 1)) for k in range(r)]
            aa = [mp.exp(xv[2 * r - 1 + k]) for k in range(r - 1)]
            ps = xv[3 * r - 2:]
            V = mp.eye(r)
            for k in range(1, r):
                V[k, k - 1] = aa[k - 1] * eta
            for idx, (i, j) in enumerate(far_pairs):
                V[i, j] = ps[idx] * (eta ** (3 * (i - j) - 2))
            QG = gs_mp(V)
            G = mp.zeros(r, r)
            Gk1 = mp.zeros(r, r)
            Gk = mp.zeros(r, r)
            Ghalf = mp.zeros(r, r)
            for m_idx in range(r):
                gm = g[m_idx]
                gm1 = gm ** (kap - 1)
                gmk = gm ** kap
                gmh = mp.sqrt(gm)
                for i in range(r):
                    qi = QG[i, m_idx]
                    for j in range(i, r):
                        pij = qi * QG[j, m_idx]
                        G[i, j] += gm * pij
                        Gk1[i, j] += gm1 * pij
                        Gk[i, j] += gmk * pij
                        Ghalf[i, j] += gmh * pij
            for i in range(r):
                for j in range(i + 1, r):
                    G[j, i] = G[i, j]
                    Gk1[j, i] = Gk1[i, j]
                    Gk[j, i] = Gk[i, j]
                    Ghalf[j, i] = Ghalf[i, j]
            M = mp.zeros(r, r)
            LJ = mp.zeros(r, r)
            for i in range(r):
                for j in range(r):
                    sd = mp.sqrt(d[i] * d[j])
                    M[i, j] = G[i, j] / sd + (d[i] if i == j else 0)
                    LJ[i, j] = Lam * sd * Gk1[i, j]
            Mhat = mpow_mp(LJ, 1 / (2 * kap - 1))
            R = Mhat - M
            res = []
            for k in range(1, r):
                Fk = (Gk[k, k] - (d[k] ** 2) * Gk1[k, k]) / d[k]
                res.append(Fk / (sig * (d[k] ** (2 * kap - 1))) - 1)
            for k in range(r):
                res.append(R[k, k] / d[k])
            for k in range(1, r):
                res.append(R[k, k - 1] / d[k])
            for i, j in far_pairs:
                res.append(R[i, j] / d[i])
            return res, d, G, Gk1, Gk, Ghalf, M, LJ

        n = len(x)
        h = mp.mpf("1e-24")
        for _ in range(7):
            f0, *_ = build(x)
            if max(abs(v) for v in f0) < mp.mpf("1e-45"):
                break
            J = mp.matrix(n, n)
            for j in range(n):
                x[j] += h
                fp, *_ = build(x)
                x[j] -= h
                for i in range(n):
                    J[i, j] = (fp[i] - f0[i]) / h
            dx = mp.lu_solve(J, mp.matrix([-v for v in f0]))
            for j in range(n):
                x[j] += dx[j]
        f0, d, G, Gk1, Gk, Ghalf, M, LJ = build(x)
        qho_res = max(abs(v) for v in f0)
        Mpow = mpow_mp(M, 2 * kap - 1)
        raw_hres = mp.sqrt(sum((Mpow[i, j] - LJ[i, j]) ** 2 for i in range(r) for j in range(r))) / mp.sqrt(
            sum(Mpow[i, j] ** 2 for i in range(r) for j in range(r))
        )

        # Construct X, Q, and J_r^QHO(kap) = B_r^T B_r
        X = mp.zeros(r, r)
        Q = mp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                X[i, j] = G[i, j] / (d[i] * d[j])
                Q[i, j] = Ghalf[i, j] / mp.sqrt(d[i] * d[j])
        s_seq = [mp.mpf(0)] + [mp.mpf(k) ** ((2 * kap - 1) / (2 * (kap - 1))) for k in range(1, r + 1)]
        Br = mp.zeros(r, r)
        for k in range(r):
            Br[k, k] = mp.sqrt(s_seq[k + 1])
            if k < r - 1:
                Br[k, k + 1] = mp.sqrt(s_seq[k + 1])
        JQ = sym_mp(Br.T * Br)
        # Verify JQ entries match s_k + s_{k+1} and +s_k identically
        for k in range(r):
            assert abs(JQ[k, k] - (s_seq[k] + s_seq[k + 1])) < mp.mpf("1e-50")
            if k > 0:
                assert abs(JQ[k, k - 1] - s_seq[k]) < mp.mpf("1e-50")

        evJQ, UJQ = mp.eigsy(JQ)
        evQ, UQ = mp.eigsy(sym_mp(Q))
        evX, UX = mp.eigsy(sym_mp(X))
        assert evJQ[0] > 0 and evQ[0] > 0
        min_v0_QHO = min(abs(UJQ[0, k]) for k in range(r))
        min_v0_D = min(abs(UQ[0, k]) for k in range(r))
        assert min_v0_QHO > 0 and min_v0_D > mp.mpf("0.9") * min_v0_QHO

        max_xdiag_err = max(abs(X[k, k] - k) for k in range(r))
        q_l1_err = sum(abs(Q[i, j] / eta - JQ[i, j]) for i in range(r) for j in range(r)) / sum(
            abs(JQ[i, j]) for i in range(r) for j in range(r)
        )
        # Primal e_0-projection asymptotic law: |v_{k,0}^P| / ((k!)^(k/(2(k-1))) * eps^(k/2)) -> 1
        err_vP = max(
            abs(abs(UX[0, k]) / ((mp.factorial(k) ** (kap / (2 * (kap - 1)))) * (eps ** (mp.mpf(k) / 2))) - 1)
            for k in range(r)
        )
        # (B2)_k^D and (B2)_k^P laws
        E00 = Gk[0, 0] - Gk1[0, 0]
        m_minus_1 = sig / (-E00)
        b2D = [
            m_minus_1 * sum((d[j] ** (2 * kap)) * (UQ[j, k] ** 2) for j in range(1, r)) / (UQ[0, k] ** 2)
            for k in range(r)
        ]
        b2P = [
            m_minus_1 * sum((d[j] ** (2 * kap)) * (UX[j, k] ** 2) for j in range(1, r)) / (UX[0, k] ** 2)
            for k in range(r)
        ]
        rel_B2D = max(abs(b2D[k] / (((evJQ[k] - 1) ** 2) * (eps ** 2)) - 1) for k in range(r))
        rel_B2P0 = abs(b2P[0] / (eps ** 3) - 1)
        rel_B2Pk = max(abs(b2P[k] / (k * k * eps) - 1) for k in range(1, r))
        # Adaptive threshold ratio x_max / x_crit in applicable regime(s)
        mode_c = "D" if p_num / p_den >= 1.5 else "P"
        xc = x_crit_mp(Lam, kap, xp, mode_c)
        xm_xc = evX[r - 1] / xc
        assert qho_res < mp.mpf("1e-40") and raw_hres < mp.mpf("1e-35")
        assert max(b2D) < mp.mpf("1e-2") and max(b2P) < mp.mpf("1e-2") and xm_xc < mp.mpf("0.1")
        return {
            "dps": dps, "qho_res": float(qho_res), "raw_hres": float(raw_hres),
            "max_xdiag": float(max_xdiag_err), "q_l1": float(q_l1_err),
            "err_vP": float(err_vP), "min_v0_D": float(min_v0_D),
            "rel_B2D": float(rel_B2D), "rel_B2P0": float(rel_B2P0), "rel_B2Pk": float(rel_B2Pk),
            "xm_xc": float(xm_xc),
        }


def suite_2_qho_limit():
    """Verify Theorem 2 across all 5 exponents p in {7/4, 5/3, 3/2, 7/5, 4/3} at r=2,3,4."""
    print("\n" + "=" * 92)
    print("SUITE 2 (THEOREM 2): UNIVERSAL ALL-p QHO JACOBI LIMIT & LARGE-LAMBDA SPECTRAL CLOSURE")
    print("=" * 92)
    exps = [("7/4", 7, 4), ("5/3", 5, 3), ("3/2", 3, 2), ("7/5", 7, 5), ("4/3", 4, 3)]
    hdr = (
        f"{'p':>4s} {'r':>1s} {'x+':>5s} {'dps':>3s} | {'qho_res':>8s} {'max|X-k|':>9s} "
        f"{'Q-JQ L1':>9s} {'err v0P':>9s} {'rel B2D':>9s} {'rel B2Pk':>9s} {'xm/xc':>9s}"
    )
    print(hdr)
    print("-" * len(hdr))
    worst_qho_res = 0.0
    worst_raw_hres = 0.0
    decay_ratios = []
    for pname, pn, pd in exps:
        for r in (2, 3):
            out1 = solve_qho_block_mp(pn, pd, r, 1000)
            out2 = solve_qho_block_mp(pn, pd, r, 10000)
            for xp_i, out in ((1000, out1), (10000, out2)):
                worst_qho_res = max(worst_qho_res, out["qho_res"])
                worst_raw_hres = max(worst_raw_hres, out["raw_hres"])
                print(
                    f"{pname:>4s} {r:1d} {xp_i:5d} {out['dps']:3d} | {out['qho_res']:8.1e} "
                    f"{out['max_xdiag']:9.3e} {out['q_l1']:9.3e} {out['err_vP']:9.3e} "
                    f"{out['rel_B2D']:9.3e} {out['rel_B2Pk']:9.3e} {out['xm_xc']:9.3e}"
                )
            rat_q = out1["q_l1"] / out2["q_l1"]
            assert 9.5 < rat_q < 10.5, f"Expected O(1/x_+) 10x decay, got {rat_q}"
            decay_ratios.append(rat_q)
        out4 = solve_qho_block_mp(pn, pd, 4, 1000)
        worst_qho_res = max(worst_qho_res, out4["qho_res"])
        worst_raw_hres = max(worst_raw_hres, out4["raw_hres"])
        print(
            f"{pname:>4s} {4:1d} {1000:5d} {out4['dps']:3d} | {out4['qho_res']:8.1e} "
            f"{out4['max_xdiag']:9.3e} {out4['q_l1']:9.3e} {out4['err_vP']:9.3e} "
            f"{out4['rel_B2D']:9.3e} {out4['rel_B2Pk']:9.3e} {out4['xm_xc']:9.3e}"
        )
    print(
        f"\nAll 25 QHO solves PASSED: worst qho_res={worst_qho_res:.2e}, "
        f"worst raw_hres={worst_raw_hres:.2e}, 10x O(1/x_+) decay range=[{min(decay_ratios):.4f}, {max(decay_ratios):.4f}]."
    )


# ==============================================================================
# SUITE 3: THEOREM 3 — TRACE IDENTITIES, ZERO-INVERSE F'_r, SCHUR F''_r, r=2 LAW
# ==============================================================================

def suite_3_trace_schur_r2(cache):
    """60-dps audit of all 4 Theorem 3 identities across all 20 standard groups (63 blocks)."""
    print("\n" + "=" * 92)
    print("SUITE 3 (THEOREM 3): TRACE IDENTITIES, ZERO-INVERSE F'_r=0, c_r-FREE SCHUR F''_r, r=2 LAW")
    print("=" * 92)
    hdr = (
        f"{'p':>4s} {'md':>2s} {'m':>2s} | {'tr_err':>8s} {'F1_err':>8s} "
        f"{'F2_schur':>9s} {'max F2':>10s} | {'r2_prod':>8s} {'rho2':>9s} {'rho2/minT':>9s}"
    )
    print(hdr)
    print("-" * len(hdr))
    g_tr = mp.mpf(0)
    g_f1 = mp.mpf(0)
    g_f2 = mp.mpf(0)
    g_r2 = mp.mpf(0)
    g_max_f2 = mp.mpf("-1e99")

    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            tr_err = mp.mpf(0)
            f1_err = mp.mpf(0)
            f2_err = mp.mpf(0)
            max_f2 = mp.mpf("-1e99")
            r2_prod_err = mp.mpf(0)
            rho2_val = mp.mpf(0)
            r2_ratio = mp.mpf(0)

            for r in r_list:
                blk = cache[(pf, m_val, r)]
                with mp.workdps(65):
                    Lam = blk["Lam"]
                    kap = blk["kap"]
                    sig = blk["sig"]
                    d = blk["d"]
                    m_mp = blk["m"]
                    c_r = (m_mp / (m_mp - 1)) * sig
                    G = blk["G"]
                    H = blk["H"]
                    M = blk["M"]
                    D_mat = mp.diag(d)
                    rho_r = (m_mp - 1) * sum(d[j] ** (2 * kap) for j in range(1, r))

                    # 1. Four exact trace identities for (sig/(m-1)) * (1 - rho_r)
                    t1 = (sig / (m_mp - 1)) * (1 - rho_r)
                    Gk1 = mpow_mp(G, kap - 1)
                    Gk = mpow_mp(G, kap)
                    M2k1 = mpow_mp(M, 2 * kap - 1)
                    M2k = mpow_mp(M, 2 * kap)
                    t2 = mp.fsum((Gk1 * (D_mat * D_mat - G))[i, i] for i in range(r))
                    t3 = mp.fsum((M2k1 * (D_mat - H))[i, i] for i in range(r)) / Lam
                    t4 = (mp.fsum(M2k[i, i] for i in range(r)) - 2 * Lam * mp.fsum(Gk[i, i] for i in range(r))) / Lam
                    for tj in (t2, t3, t4):
                        tr_err = max(tr_err, abs(tj - t1) / abs(t1))

                    # 2 & 3. Zero-inverse F'_r(t_k) = 0 and c_r-free Schur F''_r(t_k)
                    S = blk["Q"] if mode == "D" else blk["X"]
                    evS, VS = mp.eigsy(sym_mp(S))
                    for k in range(r):
                        tk = evS[k]
                        vk = mp.matrix([VS[j, k] for j in range(r)])
                        Dkv = mp.matrix([(d[j] ** kap) * vk[j] for j in range(r)])
                        K, Kp, Kpp, J, _, _ = eval_kernel_mp(blk, tk, mode)
                        Ki = sym_mp(K ** (-1))
                        uk = Dkv / (c_r * vk[0])

                        # Direct zero-inverse F'_r(t_k) check
                        f1_val = -(uk.T * Kp * uk)[0]
                        f1_err = max(f1_err, abs(f1_val))

                        # Direct F''_r(t_k) vs c_r-free Schur formula
                        f2_direct = (uk.T * (2 * Kp * Ki * Kp - Kpp) * uk)[0]
                        max_f2 = max(max_f2, f2_direct)
                        assert f2_direct < 0, f"Expected F''(t_k) < 0 at {pname} {mode} m={m_val} r={r} k={k}"

                        zk = Kp * Dkv
                        Dk_zk = mp.matrix([(d[j] ** kap) * zk[j] for j in range(r)])
                        # Moore-Penrose pseudoinverse (S - t_k I)^+ D^kap z_k via eigenbasis of S
                        eta_k = mp.zeros(r, 1)
                        for ell in range(r):
                            if ell == k:
                                continue
                            vell = mp.matrix([VS[j, ell] for j in range(r)])
                            proj = (vell.T * Dk_zk)[0] / (evS[ell] - tk)
                            eta_k += proj * vell
                        eJe = (eta_k.T * J * eta_k)[0]
                        vJe = (vk.T * J * eta_k)[0]
                        vJv = (vk.T * J * vk)[0]
                        schur_quad = 2 * (eJe - (vJe * vJe) / vJv) - (Dkv.T * Kpp * Dkv)[0]
                        f2_schur = schur_quad / ((c_r * vk[0]) ** 2)
                        f2_err = max(f2_err, abs(f2_schur - f2_direct) / abs(f2_direct))

                    # 4. Exact r = 2 Product Law
                    if r == 2:
                        b2_0 = (m_mp - 1) * (d[1] ** (2 * kap)) * (VS[1, 0] ** 2) / (VS[0, 0] ** 2)
                        b2_1 = (m_mp - 1) * (d[1] ** (2 * kap)) * (VS[1, 1] ** 2) / (VS[0, 1] ** 2)
                        r2_prod_err = abs(b2_0 * b2_1 - rho_r * rho_r) / (rho_r * rho_r)
                        rho2_val = rho_r
                        t2_a = (VS[1, 0] / VS[0, 0]) ** 2
                        r2_ratio = rho_r / min(t2_a, 1 / t2_a)
                        assert rho2_val < 1 and r2_ratio < 1

            g_tr = max(g_tr, tr_err)
            g_f1 = max(g_f1, f1_err)
            g_f2 = max(g_f2, f2_err)
            g_r2 = max(g_r2, r2_prod_err)
            g_max_f2 = max(g_max_f2, max_f2)
            print(
                f"{pname:>4s} {mode:>2s} {m_val:2d} | {float(tr_err):8.1e} {float(f1_err):8.1e} "
                f"{float(f2_err):9.2e} {float(max_f2):+10.3e} | {float(r2_prod_err):8.1e} "
                f"{float(rho2_val):9.6f} {float(r2_ratio):9.6f}"
            )

    assert g_tr < mp.mpf("1e-45") and g_f1 < mp.mpf("1e-45")
    assert g_f2 < mp.mpf("1e-25") and g_r2 < mp.mpf("1e-45") and g_max_f2 < 0
    print(
        f"\nGlobal maxima (63 blocks, 65 dps): tr_err={float(g_tr):.2e}, F1_err={float(g_f1):.2e}, "
        f"F2_schur_rel={float(g_f2):.2e}, max F2={float(g_max_f2):+.3e}, r2_prod_rel={float(g_r2):.2e}."
    )


# ==============================================================================
# SUITE 4: THEOREM 4 — 65-DPS 2x2 HOLDEN NO-GO OBSTRUCTION vs CAPPED POSITIVITY
# ==============================================================================

def solve_2x2_holden_th_mp(kap, Lam, th_val, xm, xp, dps=65):
    """Exact 65-dps 2x2 irreducible Holden block bifurcating from d_*^(1) at G-angle th_val."""
    with mp.workdps(dps):
        c = mp.cos(th_val)
        s = mp.sin(th_val)

        def eval_res(xv):
            d = mp.exp(xv[0])
            g1 = mp.exp(xv[1])
            g2 = mp.exp(xv[2])
            sd = mp.sqrt(d)
            G00 = g1 * c * c + g2 * s * s
            G11 = g1 * s * s + g2 * c * c
            G01 = (g1 - g2) * c * s
            M = mp.matrix([[1 + G00, G01 / sd], [G01 / sd, d + G11 / d]])
            evM, UM = mp.eigsy(M)
            Mpow = UM * mp.diag([evM[0] ** (2 * kap - 1), evM[1] ** (2 * kap - 1)]) * UM.T
            Gk1_00 = (g1 ** (kap - 1)) * c * c + (g2 ** (kap - 1)) * s * s
            Gk1_11 = (g1 ** (kap - 1)) * s * s + (g2 ** (kap - 1)) * c * c
            Gk1_01 = (g1 ** (kap - 1) - g2 ** (kap - 1)) * c * s
            return (
                [
                    Mpow[0, 0] - Lam * Gk1_00,
                    Mpow[1, 1] - Lam * d * Gk1_11,
                    (Mpow[0, 1] - Lam * sd * Gk1_01) / th_val,
                ],
                d, M, mp.matrix([[G00, G01], [G01, G11]]),
            )

        d0 = xm * (1 + xp) / (xp * (1 + xm))
        x = [mp.log(d0), mp.log(xm), mp.log(xp * d0 * d0)]
        h = mp.mpf("1e-22")
        for _ in range(12):
            f0, *_ = eval_res(x)
            if max(abs(v) for v in f0) < mp.mpf("1e-56"):
                break
            J = mp.matrix(3, 3)
            for j in range(3):
                x[j] += h
                fp, *_ = eval_res(x)
                x[j] -= h
                for i in range(3):
                    J[i, j] = (fp[i] - f0[i]) / h
            dx = mp.lu_solve(J, mp.matrix([-v for v in f0]))
            for j in range(3):
                x[j] += dx[j]
        _, d, M, G = eval_res(x)
        evM, UM = mp.eigsy(M)
        evG, UG = mp.eigsy(G)
        Mpow = UM * mp.diag([evM[0] ** (2 * kap - 1), evM[1] ** (2 * kap - 1)]) * UM.T
        Gk1 = UG * mp.diag([evG[0] ** (kap - 1), evG[1] ** (kap - 1)]) * UG.T
        Gk = UG * mp.diag([evG[0] ** kap, evG[1] ** kap]) * UG.T
        sd_v = [mp.mpf(1), mp.sqrt(d)]
        LJ = mp.matrix([[Lam * sd_v[i] * sd_v[j] * Gk1[i, j] for j in range(2)] for i in range(2)])
        E_H = Mpow - LJ
        hres = mp.sqrt(sum(E_H[i, j] ** 2 for i in range(2) for j in range(2))) / mp.sqrt(
            sum(Mpow[i, j] ** 2 for i in range(2) for j in range(2))
        )
        Ehat = mp.matrix([[(Gk[i, j] - (d ** (i + j)) * Gk1[i, j]) / (d ** (kap * (i + j))) for j in range(2)] for i in range(2)])
        evE, _ = mp.eigsy(sym_mp(Ehat))
        return d, M, G, E_H, hres, evE


def build_2x2_diagE_holden_mp(kap, Lam, yG, dps=65):
    """Exact 65-dps hyperbolic diagonal-charge 2x2 Holden block (v10_all_p_variational Thm 4)."""
    with mp.workdps(dps):
        def Psi(r_v, y):
            return r_v * mp.sinh(y / (r_v - 1)) / mp.sinh(r_v * y / (r_v - 1))

        def FM(y):
            return (mp.sinh(y) / mp.sinh(y / (2 * kap - 1))) ** (2 * kap - 1)

        def FG(y):
            return (
                (mp.sinh(y) ** (kap - 1)) * (mp.sinh(kap * y / (kap - 1)) ** kap)
                / (mp.sinh(y / (kap - 1)) ** (2 * kap - 1))
            )

        rhs = Lam * FG(yG)
        if FM(mp.mpf("1e-12")) >= rhs:
            return None
        hi = max(yG * 2, mp.mpf("2"))
        while FM(hi) < rhs:
            hi *= 2
        yM = bisect_mp(lambda y: mp.log(FM(y)) - mp.log(rhs), mp.mpf("1e-12"), hi)
        rat = Psi(2 * kap, yM) / Psi(kap, yG)
        if rat >= 1:
            return None
        sd = (1 - mp.sqrt(1 - rat * rat)) / rat
        d = sd * sd
        pM = Psi(2 * kap, yM)
        xi1 = mp.exp(-yM) * pM / (2 * kap)
        xi2 = mp.exp(yM) * pM / (2 * kap)
        m2 = (1 + d) * (1 - xi1)
        m1 = (1 + d) * (1 - xi2)
        pG = Psi(kap, yG)
        eta1 = mp.exp(-yG) * pG / kap
        eta2 = mp.exp(yG) * pG / kap
        g2 = d * (1 - eta1)
        g1 = d * (1 - eta2)
        ab_sum = m1 + m2 - 1 - d
        adb_sum = g1 + g2
        b = (ab_sum - adb_sum) / (1 - d)
        a = ab_sum - b
        z2 = a * b - g1 * g2 / d
        if a <= 0 or b <= 0 or z2 <= 0:
            return None
        z = mp.sqrt(z2)
        mu = ((1 + d) ** (2 * kap)) * xi1 * ((1 - xi1) ** (2 * kap - 1))
        Delta_M = mu / (((1 + d) ** 2) * xi1 * xi2)
        e1 = (-mu + (1 - d) * Delta_M * (d - a)) / (Lam * (d ** (2 * kap)))
        d_np = np.array([1.0, float(d)])
        X_np = np.array([[float(a), float(z / sd)], [float(z / sd), float(b / d)]])
        return d, e1, d_np, X_np


def suite_4_nogo_vs_capped(cache):
    """65-dps 2x2 Holden Rank-1 Unit-Vector No-Go (4A) vs Capped Holden & high-r RG positivity (4B)."""
    print("\n" + "=" * 92)
    print("SUITE 4 (THEOREM 4): 65-DPS 2x2 HOLDEN RANK-1 NO-GO vs CAPPED HOLDEN & HIGH-r RG POSITIVITY")
    print("=" * 92)

    # --- 4A: 65-dps Rank-1 Unit-Vector No-Go Certificates ---
    print("Suite 4A (65-dps exact 2x2 Holden witnesses refuting all (c1, c2 >= 0) & zero-on-Holden Delta_H):")
    witnesses = [
        ("7/4", 7, 4, "D", "0.0005"),
        ("5/3", 5, 3, "D", "0.003"),
        ("1.55", 31, 20, "D", "0.01"),
        ("7/5", 7, 5, "P", "0.01"),
    ]
    hdr_a = (
        f"{'p':>4s} {'md':>2s} {'th':>6s} {'t/t+':>6s} | {'hres':>8s} {'dreq/sig':>10s} "
        f"{'minK/sig':>10s} {'wA0w/sig':>10s} {'wA1w/sig':>9s} {'wA2w/sig':>10s} {'|dH|/sig':>8s}"
    )
    print(hdr_a)
    print("-" * len(hdr_a))

    for pname, pn, pd, mode, ths in witnesses:
        with mp.workdps(65):
            kap = mp.mpf(pn) / (2 * (pn - pd))
            xm, xp, Lam, sig = xp_from_m_mp(kap, 2)
            d, M, G, E_H, hres, evE = solve_2x2_holden_th_mp(kap, Lam, mp.mpf(ths), xm, xp, dps=65)
            dreq_sig = (evE[1] - sig) / sig
            assert hres < mp.mpf("1e-55") and dreq_sig > 0
            # Explicit zero-on-Holden augmentation Delta_H = L E_H + E_H L^T with L = D + X
            D_m = mp.matrix([[mp.mpf(1), 0], [0, d]])
            X_m = mp.matrix([[G[0, 0], G[0, 1] / d], [G[1, 0] / d, G[1, 1] / (d * d)]])
            L_m = D_m + X_m
            Del_H = L_m * E_H + E_H * L_m.T
            del_nrm = mp.sqrt(sum(Del_H[i, j] ** 2 for i in range(2) for j in range(2))) / sig
            assert del_nrm < mp.mpf("1e-55")

            d_vec = [mp.mpf(1), d]
            tp = mp.sqrt(xp) if mode == "D" else xp
            for frac_s in ("1.0000", "0.9999"):
                t = mp.mpf(frac_s) * tp
                if mode == "D":
                    Y = dconj_mp(d_vec, mpow_mp(G, kap - mp.mpf("0.5")), mp.mpf("0.5") - kap)
                    P = dconj_mp(d_vec, mpow_mp(G, mp.mpf("1.5") - kap), kap - mp.mpf("1.5"))
                    W1inv = dconj_mp(d_vec, mpow_mp(M, 2 - 2 * kap), kap - 1)
                    A = sym_mp(Lam * W1inv - t * P)
                    Ai = sym_mp(A ** (-1))
                    K = sym_mp(sig * mp.eye(2) - t * Y + Ai)
                    Kp = sym_mp(-Y + Ai * P * Ai)
                    Kpp = sym_mp(2 * Ai * P * Ai * P * Ai)
                else:
                    Z = dconj_mp(d_vec, mpow_mp(G, kap - 1), 1 - kap)
                    T1 = dconj_mp(d_vec, mpow_mp(M, 3 - 2 * kap), kap - mp.mpf("1.5"))
                    T2 = dconj_mp(d_vec, mpow_mp(G, 2 - kap), kap - 2)
                    gam = (1 + t) / Lam
                    B = sym_mp(T1 - gam * T2)
                    Bi = sym_mp(B ** (-1))
                    K = sym_mp(sig * mp.eye(2) - t * Z + gam * Bi)
                    Kp = sym_mp(-Z + (1 / Lam) * Bi * T1 * Bi)
                    Kpp = sym_mp((1 / (Lam * Lam)) * (Bi * T2 * Bi * T1 * Bi + Bi * T1 * Bi * T2 * Bi))
                evK, _ = mp.eigsy(K)
                Ki = sym_mp(K ** (-1))
                A0 = sym_mp(K - sig * mp.eye(2))
                A1 = sym_mp(-Kp)
                A2 = sym_mp(2 * Kp * Ki * Kp - Kpp)
                a11, a12, a22 = A1[0, 0], A1[0, 1], A1[1, 1]
                disc = a12 * a12 - a11 * a22
                assert evK[0] > 0 and disc > 0
                chosen = None
                for sgn in (+1, -1):
                    if abs(a11) >= abs(a22):
                        w = mp.matrix([(-a12 + sgn * mp.sqrt(disc)) / a11, mp.mpf(1)])
                    else:
                        w = mp.matrix([mp.mpf(1), (-a12 + sgn * mp.sqrt(disc)) / a22])
                    w = w / mp.sqrt(w[0] * w[0] + w[1] * w[1])
                    v0 = (w.T * A0 * w)[0] / sig
                    v1 = (w.T * A1 * w)[0] / sig
                    v2 = (w.T * A2 * w)[0] / sig
                    if v0 < 0 and v2 < 0:
                        chosen = (w, v0, v1, v2)
                        break
                assert chosen is not None
                w, v0, v1, v2 = chosen
                assert abs(mp.sqrt(w[0] ** 2 + w[1] ** 2) - 1) < mp.mpf("1e-60")
                assert abs(v1) < mp.mpf("1e-60") and v0 < mp.mpf("-0.5") and v2 < mp.mpf("-6.0")
                print(
                    f"{pname:>4s} {mode:>2s} {ths:>6s} {frac_s:>6s} | {float(hres):8.2e} "
                    f"{float(dreq_sig):+10.3e} {float(evK[0] / sig):+10.3e} {float(v0):+10.4e} "
                    f"{float(v1):+9.2e} {float(v2):+10.4e} {float(del_nrm):8.2e}"
                )

    # --- 4B: Contrast Audit on Capped 2x2 Holden Arches & High-r RG_6..RG_8 ---
    print("\nSuite 4B (Contrast: universal corner killer M_op(t; t+c10, c2_corner) on capped Holden & RG_6..RG_8):")
    print("  [Part 1] Capped 2x2 Holden arches (E_hat <= sig I, 10 exact blocks x 25 t-points per (p, m)):")
    cap_viols = 0
    cap_min_eig = 1e99
    for pname, pn, pd, mode, _ in witnesses:
        kap_f = pn / (2.0 * (pn - pd))
        for m_val in (2, 10):
            with mp.workdps(45):
                kap_mp = mp.mpf(pn) / (2 * (pn - pd))
                _, xp_mp, Lam_mp, sig_mp = xp_from_m_mp(kap_mp, m_val)
                xp_f, Lam_f, sig_f = float(xp_mp), float(Lam_mp), float(sig_mp)
                # Locate capped interval [y_cap, y_max] along exact diag-E arch
                y_grid = [mp.mpf(k) * mp.mpf("0.02") for k in range(1, 160)]
                cap_ys = []
                for yG in y_grid:
                    out = build_2x2_diagE_holden_mp(kap_mp, Lam_mp, yG, dps=45)
                    if out is not None and out[1] <= sig_mp:
                        cap_ys.append(yG)
                assert len(cap_ys) >= 2
                y_lo, y_hi = cap_ys[0], cap_ys[-1]
                sample_ys = [y_lo + (y_hi - y_lo) * mp.mpf(j) / 9 for j in range(10)]
                c10 = (1.0 / (4.0 * xp_f)) if mode == "D" else (1.0 / (3.0 * xp_f * xp_f))
                c2 = corner_c2_exact(kap_f, xp_f, mode)
                tp = math.sqrt(xp_f) if mode == "D" else xp_f
                grp_min = 1e99
                for yG in sample_ys:
                    out = build_2x2_diagE_holden_mp(kap_mp, Lam_mp, yG, dps=45)
                    assert out is not None and out[1] <= sig_mp
                    _, _, d_np, X_np = out
                    for t in np.linspace(0.0, tp, 25):
                        K, Kp, Kpp, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, float(t), mode)
                        Ki = sym_h(np.linalg.inv(K))
                        Mop = sym_h((K - sig_f * np.eye(2)) - (float(t) + c10) * Kp + c2 * (2.0 * Kp @ Ki @ Kp - Kpp))
                        me = float(np.min(eigh(Mop, eigvals_only=True))) / sig_f
                        grp_min = min(grp_min, me)
                        cap_min_eig = min(cap_min_eig, me)
                        if me <= 0.0:
                            cap_viols += 1
                print(
                    f"    {pname:>4s} ({mode}) m={m_val:2d}: yG in [{float(y_lo):.3f}, {float(y_hi):.3f}], "
                    f"min eig(M_op)/sig = {grp_min:+.4e} (0 viols)"
                )
    assert cap_viols == 0 and cap_min_eig > 0.0

    print("  [Part 2] Extended high-r RG blocks (m=2, r=5..8; 25-point grid + every eigenvalue t_k):")
    hi_viols = 0
    hi_min_eig = 1e99
    for pname, pf, mode, m_val, r_list in EXT_HIGH_R:
        kap_f = pf[0] / (2.0 * (pf[0] - pf[1]))
        grp_grid = 1e99
        grp_tk = 1e99
        for r in r_list:
            blk = cache[(pf, m_val, r)]
            Lam_f = float(blk["Lam"])
            xp_f = float(blk["xp"])
            sig_f = float(blk["sig"])
            d_np = np.array([float(v) for v in blk["d"]])
            X_np = np.array([[float(blk["X"][i, j]) for j in range(r)] for i in range(r)])
            Q_np = np.array([[float(blk["Q"][i, j]) for j in range(r)] for i in range(r)])
            c10 = 1.0 / (4.0 * xp_f)
            c2 = corner_c2_exact(kap_f, xp_f, mode)
            tp = math.sqrt(xp_f)
            t_grid = list(np.linspace(0.0, tp, 25))
            evQ = eigh(sym_h(Q_np), eigvals_only=True)
            for idx_t, t in enumerate(t_grid + [float(x) for x in evQ]):
                K, Kp, Kpp, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, t, mode)
                Ki = sym_h(np.linalg.inv(K))
                Mop = sym_h((K - sig_f * np.eye(r)) - (t + c10) * Kp + c2 * (2.0 * Kp @ Ki @ Kp - Kpp))
                me = float(np.min(eigh(Mop, eigvals_only=True))) / sig_f
                if idx_t < len(t_grid):
                    grp_grid = min(grp_grid, me)
                else:
                    grp_tk = min(grp_tk, me)
                hi_min_eig = min(hi_min_eig, me)
                if me <= 0.0:
                    hi_viols += 1
        print(
            f"    {pname:>4s} ({mode}) m={m_val} r={r_list[0]}..{r_list[-1]}: "
            f"min grid eig/sig = {grp_grid:+.4e}, min t_k eig/sig = {grp_tk:+.4e} (0 viols)"
        )
    assert hi_viols == 0 and hi_min_eig > 0.0
    print(
        f"Suite 4B summary: 0 violations on 80 capped 2x2 Holden blocks (min={cap_min_eig:+.4e}) "
        f"and 0 violations on 10 high-r RG blocks (min={hi_min_eig:+.4e})."
    )


# ==============================================================================
# SUITE 5: THEOREM 5 — SHIFTED FIRST-ORDER KILLER & R(t_k) FINSLER EQUIVALENCE
# ==============================================================================

def suite_5_shifted_and_finsler(cache):
    """Exact shifted killer + R(t_k) invariance/Finsler (5A) & RG_6..8 vs non-Holden reach (5B)."""
    print("\n" + "=" * 92)
    print("SUITE 5 (THEOREM 5): SHIFTED FIRST-ORDER KILLER M_1(t; c_10) & R(t_k) FINSLER EQUIVALENCE")
    print("=" * 92)

    # --- 5A: 60-dps Identities & Exact Finsler Equivalence across all 20 standard groups ---
    max_m1_err = mp.mpf(0)
    max_inv_err = mp.mpf(0)
    n_indef_m0 = 0
    n_total_eigs = 0
    min_finsler_eig = mp.mpf("1e99")
    max_alpha_star = mp.mpf(0)

    for _, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            for r in r_list:
                blk = cache[(pf, m_val, r)]
                with mp.workdps(60):
                    Lam = blk["Lam"]
                    kap = blk["kap"]
                    xp = blk["xp"]
                    sig = blk["sig"]
                    d = blk["d"]
                    m_mp = blk["m"]
                    c_r = (m_mp / (m_mp - 1)) * sig
                    c10 = 1 / xp
                    S = blk["Q"] if mode == "D" else blk["X"]
                    evS, VS = mp.eigsy(sym_mp(S))
                    # Fixed asymmetric test matrix Z_mat for Z R + R Z^T invariance
                    Z_mat = mp.matrix([[mp.mpf(i + 2 * j + 1) / mp.mpf(r + 1) for j in range(r)] for i in range(r)])

                    for k in range(r):
                        n_total_eigs += 1
                        tk = evS[k]
                        vk = mp.matrix([VS[j, k] for j in range(r)])
                        uk = mp.matrix([(d[j] ** kap) * vk[j] for j in range(r)]) / (c_r * vk[0])
                        K, Kp, _, _, _, aux = eval_kernel_mp(blk, tk, mode)

                        # 1. Exact shifted first-order killer identity M_1^{D,P}(t; c_10)
                        M1_def = sym_mp(K - sig * mp.eye(r) - (tk + c10) * Kp)
                        if mode == "D":
                            Ai = aux["Ai"]
                            M1_rhs = sym_mp(c10 * aux["Y"] + Ai * (Lam * aux["W1inv"] - (2 * tk + c10) * aux["P"]) * Ai)
                        else:
                            Bi = aux["Bi"]
                            M1_rhs = sym_mp(
                                c10 * aux["Z"]
                                + (1 / Lam) * Bi * ((1 - c10) * aux["T1"] - (((1 + tk) ** 2) / Lam) * aux["T2"]) * Bi
                            )
                        nrm_ref = mp.sqrt(sum(M1_def[i, j] ** 2 for i in range(r) for j in range(r)))
                        diff_m1 = mp.sqrt(sum((M1_def[i, j] - M1_rhs[i, j]) ** 2 for i in range(r) for j in range(r))) / nrm_ref
                        max_m1_err = max(max_m1_err, diff_m1)

                        # 2. Exact R(t_k)-augmentation invariance on u_k
                        e0e0 = mp.zeros(r, r)
                        e0e0[0, 0] = c_r
                        R_tk = sym_mp(K - e0e0)
                        alpha_test = mp.mpf("7")
                        M_aug = sym_mp(M1_def + Z_mat * R_tk + R_tk * Z_mat.T + alpha_test * R_tk)
                        q_orig = (uk.T * M1_def * uk)[0]
                        q_aug = (uk.T * M_aug * uk)[0]
                        max_inv_err = max(max_inv_err, abs(q_aug - q_orig) / max(abs(q_orig), sig))

                        # 3. Exact Finsler equivalence on M_0(t_k) := K_op(t_k) - sig I
                        M0 = sym_mp(K - sig * mp.eye(r))
                        evM0, _ = mp.eigsy(M0)
                        if evM0[0] < 0:
                            n_indef_m0 += 1
                        # Build orthonormal basis [u_hat, Q_perp]
                        u_nrm = mp.sqrt((uk.T * uk)[0])
                        u_hat = uk / u_nrm
                        evR, _ = mp.eigsy(R_tk)
                        # Lowest eigenvalue of R_tk is 0 (eigenvector +-u_hat); remaining r-1 span u_hat^perp
                        lam_R_pos = evR[1]
                        assert abs(evR[0]) < mp.mpf("1e-45") and lam_R_pos > 0
                        m00 = (u_hat.T * M0 * u_hat)[0]
                        assert m00 > 0
                        # b = Q_perp^T M0 u_hat => ||b||^2 = ||M0 u_hat||^2 - m00^2
                        M0u = M0 * u_hat
                        b_nrm2 = max(mp.mpf(0), (M0u.T * M0u)[0] - m00 * m00)
                        # alpha_* = max(0, (||b||^2 / m00 - lambda_min(M0)) / lambda_min^+(R))
                        alpha_star = max(mp.mpf(0), (b_nrm2 / m00 - evM0[0]) / lam_R_pos)
                        max_alpha_star = max(max_alpha_star, alpha_star)
                        M_fin = sym_mp(M0 + (alpha_star + 1) * R_tk)
                        evF, _ = mp.eigsy(M_fin)
                        min_finsler_eig = min(min_finsler_eig, evF[0] / sig)
                        assert evF[0] > 0

    assert max_m1_err < mp.mpf("1e-45") and max_inv_err < mp.mpf("1e-45") and min_finsler_eig > 0
    print(f"Suite 5A (60 dps, all 63 RG blocks / {n_total_eigs} eigenpairs):")
    print(f"  Shifted killer identity M_1^{{D,P}} max rel err : {float(max_m1_err):.2e}")
    print(f"  R(t_k)-augmentation invariance max rel err    : {float(max_inv_err):.2e}")
    print(
        f"  Finsler equivalence on K(t_k)-sig I           : {n_indef_m0}/{n_total_eigs} indefinite M_0(t_k) lifted to PD "
        f"(max alpha_*={float(max_alpha_star):.4e}, min eig/sig={float(min_finsler_eig):+.4e})"
    )

    # --- 5B: Shifted First-Order Window Reach on RG_6..RG_8 vs Non-Holden 3x3 Breakdown ---
    print("\nSuite 5B (Shifted first-order M_1(t; 1/x_+) reach on RG_6..RG_8 vs non-Holden 3x3 Seed=1109):")
    for pname, pf, mode, m_val, r_list in EXT_HIGH_R:
        kap_f = pf[0] / (2.0 * (pf[0] - pf[1]))
        min_grid = 1e99
        min_tk = 1e99
        for r in r_list:
            blk = cache[(pf, m_val, r)]
            Lam_f = float(blk["Lam"])
            xp_f = float(blk["xp"])
            sig_f = float(blk["sig"])
            d_np = np.array([float(v) for v in blk["d"]])
            X_np = np.array([[float(blk["X"][i, j]) for j in range(r)] for i in range(r)])
            Q_np = np.array([[float(blk["Q"][i, j]) for j in range(r)] for i in range(r)])
            c10 = 1.0 / xp_f
            tp = math.sqrt(xp_f)
            for t in np.linspace(0.0, tp, 41):
                K, Kp, _, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, float(t), mode)
                M1 = sym_h(K - sig_f * np.eye(r) - (float(t) + c10) * Kp)
                min_grid = min(min_grid, float(np.min(eigh(M1, eigvals_only=True))) / sig_f)
            for tk in eigh(sym_h(Q_np), eigvals_only=True):
                K, Kp, _, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, float(tk), mode)
                M1 = sym_h(K - sig_f * np.eye(r) - (float(tk) + c10) * Kp)
                min_tk = min(min_tk, float(np.min(eigh(M1, eigvals_only=True))) / sig_f)
        assert min_grid > 0.0 and min_tk > 0.0
        print(
            f"  [RG] {pname:>4s} ({mode}) m={m_val} r={r_list[0]}..{r_list[-1]}: "
            f"max_t/t_+ = 1.0000, min grid M_1/sig = {min_grid:+.4e}, min t_k M_1/sig = {min_tk:+.4e}"
        )

    rng = np.random.default_rng(1109)
    nh_specs = [("7/4", 7, 4, "D"), ("5/3", 5, 3, "D"), ("1.55", 31, 20, "D"), ("7/5", 7, 5, "P")]
    for pname, pn, pd, mode in nh_specs:
        kap_f = pn / (2.0 * (pn - pd))
        Lam_f = scalar_1x1_lam(kap_f, 2.0) * 1.05
        xm_f, xp_f, sig_f = roots_kappa_np(Lam_f, kap_f)
        tp = math.sqrt(xp_f) if mode == "D" else xp_f
        t_star_fixed = (1.0 + xp_f) / (2.0 * math.sqrt(xp_f)) if mode == "D" else ((1.0 + xp_f) / math.sqrt(xp_f) - 1.0)
        c10 = 1.0 / xp_f
        worst_nh = 1e99
        first_fail_ratio = 1e99
        n_fail = 0
        for _ in range(300):
            d_np = np.array([1.0, float(10.0 ** rng.uniform(-2.0, -0.2)), float(10.0 ** rng.uniform(-3.0, -0.5))])
            A_rand = rng.standard_normal((3, 3))
            U_rand, _ = np.linalg.qr(A_rand)
            eigs_x = np.array([
                float(rng.uniform(0.1 * xm_f, 0.9 * xm_f)),
                float(rng.uniform(0.5, 0.95 * xp_f)),
                float(rng.uniform(0.95 * xp_f, 0.999 * xp_f)),
            ])
            X_np = sym_h((U_rand * eigs_x) @ U_rand.T)
            K_tp, _, _, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, tp, mode)
            if float(np.min(eigh(K_tp, eigvals_only=True))) <= 0.0:
                continue
            for t in np.linspace(t_star_fixed, tp, 25):
                K, Kp, _, _, _, _ = eval_kernel_np(d_np, X_np, Lam_f, kap_f, sig_f, float(t), mode)
                if float(np.min(eigh(K, eigvals_only=True))) <= 0.0:
                    continue
                M1 = sym_h(K - sig_f * np.eye(3) - (float(t) + c10) * Kp)
                me = float(np.min(eigh(M1, eigvals_only=True))) / sig_f
                if me < worst_nh:
                    worst_nh = me
                if me < 0.0:
                    n_fail += 1
                    first_fail_ratio = min(first_fail_ratio, float(t) / t_star_fixed)
                    break
        assert n_fail > 0 and worst_nh < 0.0
        print(
            f"  [Non-Holden 3x3] {pname:>4s} ({mode}): {n_fail:3d}/300 trials violate M_1(t;1/x_+)>=0, "
            f"first fail at t/t_* = {first_fail_ratio:.4f}, min M_1/sig = {worst_nh:+.4e}"
        )


def main():
    t0 = time.time()
    suite_0_hygiene()
    cache = build_shared_rg_cache()
    suite_1_adaptive_windows(cache)
    suite_2_qho_limit()
    suite_3_trace_schur_r2(cache)
    suite_4_nogo_vs_capped(cache)
    suite_5_shifted_and_finsler(cache)
    print("\n" + "=" * 92)
    print(f"ALL SUITES 0-5 PASSED IN {time.time() - t0:.2f}s.")
    print("=" * 92)


if __name__ == "__main__":
    main()
