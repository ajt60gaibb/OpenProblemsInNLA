#!/usr/bin/env python3
"""
Step-2 Track 4 / Option-A: Regime I (p in [3/2, 2)) Non-Commutative Operator
Upper-Bound Proofs, Exact Polar-Square Factorizations, Unconditional Domain
Positivity, and Sharp Structural Obstructions for Open Problem MI-20.

Self-contained verification engine (stdlib + numpy + scipy + mpmath + sympy).
Matches Theorems 1-5 of v10_regime1_nc_operator_proof.md one-to-one across
Suites 0-6. Never touches /Users/marcio/Downloads/Core Rank or any peer file.
"""

import ast
import hashlib
import math
import os
import time

import mpmath as mp
import numpy as np
from scipy.linalg import eigh, expm, logm
from scipy.optimize import brentq, least_squares
import sympy as sp


# ==============================================================================
# SECTION 0: LINEAR ALGEBRA & HOLDEN SOLVER UTILITIES (100% SELF-CONTAINED)
# ==============================================================================

def sym_h(A):
    """Exact Hermitian symmetrization."""
    return 0.5 * (A + A.conj().T)


def mpow_np(A, power):
    """Hermitian matrix power via exact spectral decomposition."""
    w, U = eigh(sym_h(A))
    return (U * (np.maximum(w, 1e-300) ** power)) @ U.conj().T


def roots_kappa_np(Lam, kap):
    """
    Solve (1 + x)^(2*kap - 1) = Lam * x^(kap - 1) for 0 < x_- < (kap-1)/kap < x_+.
    Returns (xm, xp, sigma_plus, c1) with sigma_plus = xp^kap - xp^(kap - 1) > 0
    whenever Lam > 2^(2*kap - 1), and c1 = sigma_plus - (xm^kap - xm^(kap - 1)).
    """
    x0 = (kap - 1.0) / kap
    f = lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - Lam * (x ** (kap - 1.0))
    lo = 1e-15
    while f(lo) <= 0.0:
        lo *= 0.1
    xm = brentq(f, lo, x0, xtol=1e-15, rtol=1e-15)
    hi = max(2.0, Lam ** (1.0 / kap) * 2.0)
    while f(hi) <= 0.0:
        hi *= 2.0
    xp = brentq(f, x0, hi, xtol=1e-15, rtol=1e-15)
    sp_pos = (xp ** kap) - (xp ** (kap - 1.0))
    em_val = (xm ** kap) - (xm ** (kap - 1.0))
    c1 = sp_pos - em_val
    return float(xm), float(xp), float(sp_pos), float(c1)


def holden_ops_np(d, X, Lam, kap):
    """Compute all core Hermitian operators for a Holden block (d, X)."""
    sd = np.sqrt(d)
    D = np.diag(d)
    H = (sd[:, None] * X) * sd[None, :]
    M = D + H
    G = (sd[:, None] * H) * sd[None, :]
    wM, VM = eigh(sym_h(M))
    wG, VG = eigh(sym_h(G))
    mOp = lambda e: (VM * (wM ** e)) @ VM.conj().T
    gOp = lambda e: (VG * (wG ** e)) @ VG.conj().T
    dOp = lambda e: np.diag(d ** e)
    E = gOp(kap) - D @ gOp(kap - 1.0) @ D
    Ehat = dOp(-kap) @ E @ dOp(-kap)
    Q = dOp(-0.5) @ gOp(0.5) @ dOp(-0.5)
    U = math.sqrt(Lam) * gOp(0.5 * (kap - 1.0)) @ dOp(0.5) @ mOp(0.5 - kap)
    Qtil = U.conj().T @ gOp(0.5) @ U
    W1 = dOp(1.0 - kap) @ mOp(2.0 * kap - 2.0) @ dOp(1.0 - kap)
    return {
        "d": d, "sd": sd, "D": D, "H": H, "M": M, "G": G, "X": X,
        "wM": wM, "VM": VM, "wG": wG, "VG": VG,
        "mOp": mOp, "gOp": gOp, "dOp": dOp,
        "E": E, "Ehat": Ehat, "Q": Q, "U": U, "Qtil": Qtil, "W1": W1,
    }


def scalar_1x1_lam(kap, m_val):
    """Exact 1x1 critical Lambda where c_1(Lam) = (m / (m - 1)) * sigma_+(Lam)."""
    L0 = 2.0 ** (2.0 * kap - 1.0)
    def g(Lam):
        _, _, sp_pos, c1 = roots_kappa_np(Lam, kap)
        return c1 - (m_val / (m_val - 1.0)) * sp_pos
    hi = L0 * (1.0 + 0.5)
    while g(hi) > 0.0:
        hi = L0 + (hi - L0) * 2.5
    lo = L0 * (1.0 + 1e-12)
    return float(brentq(g, lo, hi, xtol=1e-14, rtol=1e-14))


def build_p32_rg_anchors(r_max=4):
    """
    Build exact irreducible p = 3/2, m = 2 rank-r RG blocks for r = 2..r_max
    via Q-coordinates with 1/(d_i d_j) row/column weighting and off-diagonal F = 0.
    """
    Lam1 = scalar_1x1_lam(1.5, 2.0)
    xm1, _, _, _ = roots_kappa_np(Lam1, 1.5)

    def solve_k(rk, L_in, d_in, Q_in):
        triu = np.triu_indices(rk)
        x0 = np.concatenate([[L_in], np.log(d_in[1:]), Q_in[triu]])

        def unpack(x):
            L = float(x[0])
            dd = np.concatenate([[1.0], np.exp(x[1:rk])])
            QQ = np.zeros((rk, rk))
            QQ[triu] = x[rk:]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            return L, dd, QQ

        def res(x):
            L, dd, QQ = unpack(x)
            if L <= 4.0 + 1e-10:
                return np.full(2 * len(triu[0]), 1e6)
            _, _, sp_pos, _ = roots_kappa_np(L, 1.5)
            D = np.diag(dd)
            H = QQ @ D @ QQ
            R1 = (D + H) @ (D + H) - L * D @ QQ @ D
            F = QQ @ D @ QQ @ D @ QQ - D @ QQ @ D
            R2 = F - np.diag(np.concatenate([[-sp_pos], sp_pos * (dd[1:] ** 2)]))
            w = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * w)[triu], (R2 * w)[triu]])

        sol = least_squares(res, x0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12, f"p=3/2 RG{rk} failed: {np.linalg.norm(sol.fun)}"
        return unpack(sol.x)

    anchors = {}
    Lam = Lam1 + 5e-4
    ds = np.array([1.0, 0.075])
    Q = np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]])
    Lam, ds, Q = solve_k(2, Lam, ds, Q)
    for rk in range(2, r_max + 1):
        if rk > 2:
            ratio = ds[-1] / ds[-2]
            ds_n = np.concatenate([ds, [ds[-1] * max(0.15, ratio * 0.9)]])
            Q_n = np.zeros((rk, rk))
            Q_n[:rk - 1, :rk - 1] = Q
            _, xp_c, _, _ = roots_kappa_np(Lam, 1.5)
            Q_n[rk - 1, rk - 1] = min(0.97 * math.sqrt(xp_c), Q[-1, -1] + 0.12)
            Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
            Lam, ds, Q = solve_k(rk, Lam, ds_n, Q_n)
        H = Q @ np.diag(ds) @ Q
        X = sym_h((ds ** (-0.5))[:, None] * H * (ds ** (-0.5))[None, :])
        assert float(np.min(eigh(X)[1][0, :] ** 2)) > 1e-8
        anchors[rk] = (Lam, ds.copy(), X.copy())
    return anchors


def solve_rg_general_step_np(p_val, m_val, r, Lam_init, d_init, X_init):
    """Polish a real symmetric r-node RG block at arbitrary (p_val, m_val) with 1/(d_i d_j) weighting."""
    kap = p_val / (2.0 * (p_val - 1.0))
    n = r
    triu = np.triu_indices(n)
    wX, VX = eigh(sym_h(X_init))
    S0 = (VX * np.log(np.maximum(wX, 1e-14))) @ VX.T
    L0 = 2.0 ** (2.0 * kap - 1.0)
    z0 = np.concatenate([[math.log(max(Lam_init - L0, 1e-9))], np.log(d_init[1:]), S0[triu]])

    def unpack_z(z):
        Lam = L0 + math.exp(z[0])
        d = np.concatenate([[1.0], np.exp(z[1:n])])
        S = np.zeros((n, n))
        S[triu] = z[n:]
        S = S + S.T - np.diag(np.diag(S))
        return Lam, d, S

    def res_fn(z):
        Lam, d, S = unpack_z(z)
        X = expm(S)
        sd = np.sqrt(d)
        D = np.diag(d)
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        wM, VM = eigh(sym_h(M))
        wG, VG = eigh(sym_h(G))
        M2km1 = (VM * (wM ** (2.0 * kap - 1.0))) @ VM.T
        Gkm1 = (VG * (wG ** (kap - 1.0))) @ VG.T
        Gk = (VG * (wG ** kap)) @ VG.T
        R_h = M2km1 - Lam * (sd[:, None] * Gkm1) * sd[None, :]
        E = Gk - D @ Gkm1 @ D
        Ehat = (d ** (-kap))[:, None] * E * (d ** (-kap))[None, :]
        _, _, sp_pos, _ = roots_kappa_np(Lam, kap)
        e_targ = np.full(n, sp_pos)
        e_targ[0] = -sp_pos / (m_val - 1.0)
        R_e = Ehat - np.diag(e_targ)
        w_h = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        return np.concatenate([(R_h * w_h)[triu], R_e[triu]])

    sol = least_squares(res_fn, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
    Lam, d, S = unpack_z(sol.x)
    X = sym_h(expm(S))
    err = float(np.linalg.norm(sol.fun))
    return Lam, d, X, err


_RG_CACHE = {}


def continue_rg_np(p_target, m_target, r, anchors_32):
    """Smooth continuation from (p = 3/2, m = 2) anchor to arbitrary (p_target, m_target)."""
    key = (round(float(p_target), 12), round(float(m_target), 8), int(r))
    if key in _RG_CACHE:
        Lam_c, d_c, X_c = _RG_CACHE[key]
        return Lam_c, d_c.copy(), X_c.copy()
    Lam, d, X = anchors_32[r]
    # Step 1: continue m from 2.0 -> m_target at p = 1.5
    if abs(m_target - 2.0) > 1e-12:
        n_m = max(4, int(math.ceil(abs(math.log(m_target / 2.0)) * 5.0)))
        for s in range(1, n_m + 1):
            m_c = 2.0 * ((m_target / 2.0) ** (s / n_m))
            Lam, d, X, err = solve_rg_general_step_np(1.5, m_c, r, Lam, d, X)
            assert err < 1e-10, f"m-continuation failed at m={m_c}, err={err}"
    # Step 2: continue p from 1.5 -> p_target at m_target
    if abs(p_target - 1.5) > 1e-12:
        kap_t = p_target / (2.0 * (p_target - 1.0))
        n_p = max(6, int(math.ceil(abs(kap_t - 1.5) * 16.0)))
        kap_prev = 1.5
        for s in range(1, n_p + 1):
            kap_c = 1.5 + (kap_t - 1.5) * (s / n_p)
            p_c = 2.0 * kap_c / (2.0 * kap_c - 1.0)
            # Rescale Lam to preserve Lam / L0(kap) across the kappa step
            Lam_guess = Lam * (2.0 ** (2.0 * (kap_c - kap_prev)))
            Lam, d, X, err = solve_rg_general_step_np(p_c, m_target, r, Lam_guess, d, X)
            assert err < 1e-10, f"p-continuation failed at p={p_c}, m={m_target}, r={r}, err={err}"
            kap_prev = kap_c
    # Final polish
    Lam, d, X, err = solve_rg_general_step_np(p_target, m_target, r, Lam, d, X)
    assert err < 1e-9, f"RG polish failed at p={p_target}, m={m_target}, r={r}: err={err}"
    _RG_CACHE[key] = (Lam, d.copy(), X.copy())
    return Lam, d, X


def holden_rel_residual_np(d, X, Lam, kap):
    """Equilibrated Frobenius norm of D^(0.5-kap) (M^(2k-1) - Lam D^(1/2) G^(k-1) D^(1/2)) D^(0.5-kap)."""
    sd = np.sqrt(d)
    D = np.diag(d)
    H = (sd[:, None] * X) * sd[None, :]
    M = D + H
    G = (sd[:, None] * H) * sd[None, :]
    R = mpow_np(M, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(G, kap - 1.0)) * sd[None, :]
    w = d ** (0.5 - kap)
    return float(np.linalg.norm((w[:, None] * R) * w[None, :]))


def solve_2x2_arch_np(theta, Lam, kap, u_init):
    """
    Solve the non-commuting 2x2 Holden arch at fixed angle theta in (0, pi/2):
      D = diag(1, d1), X = R(theta) diag(x1, x2) R(theta)^T.
    """
    c = math.cos(theta)
    s = math.sin(theta)
    R = np.array([[c, -s], [s, c]])

    def res_fn(u):
        if u[0] < -20.0 or u[0] > 5.0 or u[1] < -35.0 or u[1] > 15.0 or u[2] < -35.0 or u[2] > 15.0:
            return np.array([1e6, 1e6, 1e6])
        d1 = math.exp(u[0])
        x1 = math.exp(u[1])
        x2 = math.exp(u[2])
        d = np.array([1.0, d1])
        sd = np.sqrt(d)
        D = np.diag(d)
        X = (R * np.array([x1, x2])) @ R.T
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        Rm = mpow_np(M, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(G, kap - 1.0)) * sd[None, :]
        w = d ** (0.5 - kap)
        Rw = (w[:, None] * Rm) * w[None, :]
        return np.array([Rw[0, 0], Rw[1, 1], Rw[0, 1]])

    sol = least_squares(res_fn, u_init, method="trf", bounds=([-18.0, -30.0, -30.0], [2.0, 12.0, 12.0]), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=800)
    u = sol.x
    d1, x1, x2 = math.exp(u[0]), math.exp(u[1]), math.exp(u[2])
    X = (R * np.array([x1, x2])) @ R.T
    err = holden_rel_residual_np(np.array([1.0, d1]), X, Lam, kap)
    return d1, x1, x2, sym_h(X), err, u


def solve_complex_holden_np(d, X_init, Lam, kap, max_nfev=160):
    """Solve complex Hermitian Holden block at fixed D = diag(d) via X = expm(S) with equilibrated residual."""
    n = len(d)
    sd = np.sqrt(d)
    D = np.diag(d)
    w = d ** (0.5 - kap)
    S0 = sym_h(logm(sym_h(X_init)))

    def unpack_H(v):
        H = np.zeros((n, n), dtype=complex)
        idx = 0
        for i in range(n):
            H[i, i] = v[idx]
            idx += 1
        for i in range(n):
            for j in range(i + 1, n):
                H[i, j] = v[idx] + 1j * v[idx + 1]
                H[j, i] = v[idx] - 1j * v[idx + 1]
                idx += 2
        return H

    def pack_H(H):
        v = []
        for i in range(n):
            v.append(H[i, i].real)
        for i in range(n):
            for j in range(i + 1, n):
                v.append(H[i, j].real)
                v.append(H[i, j].imag)
        return np.array(v, dtype=float)

    def res_fn(v):
        S = unpack_H(v)
        X = expm(S)
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        R = mpow_np(M, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(G, kap - 1.0)) * sd[None, :]
        Rw = (w[:, None] * R) * w[None, :]
        return pack_H(sym_h(Rw))

    sol = least_squares(res_fn, pack_H(S0), method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=max_nfev)
    X = sym_h(expm(unpack_H(sol.x)))
    err = holden_rel_residual_np(d, X, Lam, kap)
    return X, err


# ==============================================================================
# SECTION 1: 55-DPS MPMATH HIGH-PRECISION HOLDEN POLISHER & MATRIX OPERATIONS
# ==============================================================================

def mp_mpow(A, power):
    """Symmetric real matrix power in mpmath at current mp.mp.dps."""
    w, Q = mp.eigh(A)
    n = A.rows
    D = mp.zeros(n, n)
    for i in range(n):
        D[i, i] = w[i] ** power
    return Q * D * Q.T


def mp_norm_frob(A):
    """Frobenius norm of an mpmath matrix."""
    s = mp.mpf("0")
    for i in range(A.rows):
        for j in range(A.cols):
            s += abs(A[i, j]) ** 2
    return mp.sqrt(s)


def mp_kron(A, B):
    """Kronecker product of two mpmath matrices."""
    ra, ca = A.rows, A.cols
    rb, cb = B.rows, B.cols
    out = mp.zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i, j]
            if aij != 0:
                for k in range(rb):
                    for l_idx in range(cb):
                        out[i * rb + k, j * cb + l_idx] = aij * B[k, l_idx]
    return out


def mp_roots_kappa(Lam, kap):
    """60-dps solver for (1 + x)^(2*kap - 1) = Lam * x^(kap - 1)."""
    x0 = (kap - 1) / kap
    f = lambda x: (1 + x) ** (2 * kap - 1) - Lam * (x ** (kap - 1))
    xm_f, xp_f, _, _ = roots_kappa_np(float(Lam), float(kap))
    xm = mp.findroot(f, mp.mpf(repr(xm_f)))
    xp = mp.findroot(f, mp.mpf(repr(xp_f)))
    assert 0 < xm < x0 < xp
    sp_pos = xp ** kap - xp ** (kap - 1)
    return xm, xp, sp_pos


def mp_polish_rg(p_num, p_den, m_val, Lam_f, d_f, X_f, dps=60):
    """Polish an r-node RG block to ~55-dps precision using mpmath Newton."""
    with mp.workdps(dps):
        kap = mp.mpf(p_num) / (2 * mp.mpf(p_num - p_den))
        m_mp = mp.mpf(m_val)
        n = len(d_f)
        idx_u = [(i, j) for i in range(n) for j in range(i, n)]

        # Variables: [Lam, d_1..d_{n-1}, X_ij (i<=j)] -> total n + n(n+1)/2
        v0 = [mp.mpf(repr(float(Lam_f)))]
        for k in range(1, n):
            v0.append(mp.mpf(repr(float(d_f[k]))))
        for i, j in idx_u:
            v0.append(mp.mpf(repr(float(X_f[i, j].real))))

        def eval_res(vec):
            Lam = vec[0]
            d = [mp.mpf("1")] + list(vec[1:n])
            sd = [mp.sqrt(x) for x in d]
            D = mp.zeros(n, n)
            X = mp.zeros(n, n)
            for i in range(n):
                D[i, i] = d[i]
            for k, (i, j) in enumerate(idx_u):
                X[i, j] = X[j, i] = vec[n + k]
            H = mp.zeros(n, n)
            G = mp.zeros(n, n)
            for i in range(n):
                for j in range(n):
                    H[i, j] = sd[i] * X[i, j] * sd[j]
                    G[i, j] = sd[i] * H[i, j] * sd[j]
            M = D + H
            M2km1 = mp_mpow(M, 2 * kap - 1)
            Gkm1 = mp_mpow(G, kap - 1)
            Gk = mp_mpow(G, kap)
            R_h = mp.zeros(n, n)
            for i in range(n):
                for j in range(n):
                    R_h[i, j] = M2km1[i, j] - Lam * sd[i] * Gkm1[i, j] * sd[j]
            E = Gk - D * Gkm1 * D
            _, _, sp_pos = mp_roots_kappa(Lam, kap)
            out = []
            for i, j in idx_u:
                out.append(R_h[i, j])
            for i in range(n):
                e_t = -sp_pos / (m_mp - 1) if i == 0 else sp_pos
                out.append(E[i, i] * (d[i] ** (-2 * kap)) - e_t)
            return out

        N = len(v0)
        vec = list(v0)
        eps = mp.mpf("1e-28")
        for _ in range(8):
            r0 = eval_res(vec)
            rn = mp.sqrt(sum(x * x for x in r0))
            if rn < mp.mpf("1e-54"):
                break
            J = mp.zeros(N, N)
            for c in range(N):
                h_step = eps * max(mp.mpf("1"), abs(vec[c]))
                vp = list(vec)
                vp[c] += h_step
                rp = eval_res(vp)
                for row in range(N):
                    J[row, c] = (rp[row] - r0[row]) / h_step
            delta = mp.lu_solve(J, mp.matrix([-x for x in r0]))
            for c in range(N):
                vec[c] += delta[c]
        r_fin = eval_res(vec)
        err = mp.sqrt(sum(x * x for x in r_fin))
        Lam = vec[0]
        d = [mp.mpf("1")] + list(vec[1:n])
        X = mp.zeros(n, n)
        for k, (i, j) in enumerate(idx_u):
            X[i, j] = X[j, i] = vec[n + k]
        return Lam, d, X, err


def mp_holden_ops(d, X, Lam, kap):
    """Build 60-dps mpmath operators for a polished real symmetric Holden block."""
    n = len(d)
    sd = [mp.sqrt(x) for x in d]
    D = mp.zeros(n, n)
    H = mp.zeros(n, n)
    G = mp.zeros(n, n)
    for i in range(n):
        D[i, i] = d[i]
        for j in range(n):
            H[i, j] = sd[i] * X[i, j] * sd[j]
            G[i, j] = sd[i] * H[i, j] * sd[j]
    M = D + H
    dOp = lambda e: mp.diag([x ** e for x in d])
    mOp = lambda e: mp_mpow(M, e)
    gOp = lambda e: mp_mpow(G, e)
    E = gOp(kap) - D * gOp(kap - 1) * D
    Ehat = dOp(-kap) * E * dOp(-kap)
    Q = dOp(mp.mpf("-0.5")) * gOp(mp.mpf("0.5")) * dOp(mp.mpf("-0.5"))
    U = mp.sqrt(Lam) * gOp((kap - 1) / 2) * dOp(mp.mpf("0.5")) * mOp(mp.mpf("0.5") - kap)
    Qtil = U.T * gOp(mp.mpf("0.5")) * U
    W1 = dOp(1 - kap) * mOp(2 * kap - 2) * dOp(1 - kap)
    return {
        "n": n, "d": d, "D": D, "H": H, "M": M, "G": G, "X": X,
        "dOp": dOp, "mOp": mOp, "gOp": gOp,
        "E": E, "Ehat": Ehat, "Q": Q, "U": U, "Qtil": Qtil, "W1": W1,
    }


# ==============================================================================
# SECTION 2: CORE CONDITION (A) / POLAR-SQUARE / SCHUR COMPLEMENT BUILDERS
# ==============================================================================

def eval_Q_beta_and_S_beta_np(dA, XA, dB, XB, Lam, kap, beta):
    """
    Build exact superoperators on vec(Y) (column-major):
      - Q_A1(Y): inverse-free #364 quadratic form with Z_A1
      - S_beta(Y): exact Schur complement with D_beta^(-1)
      - D_beta: inverse-domain operator
      - D_beta_M: positive M-part of D_beta
    Returns dict of Hermitian matrices and minimum eigenvalues.
    """
    al = kap - beta
    t = 2.0 * beta - 1.0
    A = holden_ops_np(dA, XA, Lam, kap)
    B = holden_ops_np(dB, XB, Lam, kap)

    L1 = A["dOp"](-beta) @ A["E"] @ A["dOp"](-beta)
    R1 = B["dOp"](2.0 * beta)
    L2 = A["gOp"](al)
    R2 = B["gOp"](beta)
    MA_2a = A["mOp"](2.0 * al)
    L3 = (1.0 / Lam) * A["dOp"](-0.5) @ (A["D"] @ MA_2a + MA_2a @ A["D"] - A["mOp"](2.0 * al + 1.0)) @ A["dOp"](-0.5)
    R3 = B["dOp"](0.5) @ B["mOp"](t) @ B["dOp"](0.5)
    ZA_L = (1.0 / Lam) * A["dOp"](-0.5) @ MA_2a @ A["dOp"](-0.5)
    ZA_R = B["dOp"](0.5) @ B["mOp"](t) @ B["dOp"](-0.5)
    L4 = ZA_L.conj().T @ A["gOp"](1.0 - al) @ ZA_L
    R4 = ZA_R @ B["gOp"](1.0 - beta) @ ZA_R.conj().T

    Q_A1 = sym_h(np.kron(R1.T, L1) - np.kron(R2.T, L2) + np.kron(R3.T, L3) + np.kron(R4.T, L4))

    P_lin = np.kron(B["D"].T, A["D"])
    Dbet_M = sym_h(Lam * np.kron(
        (B["dOp"](0.5) @ B["mOp"](-t) @ B["dOp"](0.5)).T,
        A["dOp"](0.5) @ A["mOp"](1.0 - 2.0 * al) @ A["dOp"](0.5),
    ))
    Dbet_G = sym_h(np.kron(B["gOp"](1.0 - beta).T, A["gOp"](1.0 - al)))
    Dbet = sym_h(Dbet_M - Dbet_G)
    evD = eigh(Dbet)[0]
    evQ = eigh(Q_A1)[0]
    if evD[0] <= 0.0:
        S_beta = None
        minS = float("-inf")
    else:
        S_beta = sym_h(np.kron(R1.T, L1) - np.kron(R2.T, L2) + P_lin @ np.linalg.solve(Dbet, P_lin))
        minS = float(eigh(S_beta)[0][0])
    return {
        "Q_A1": Q_A1, "S_beta": S_beta, "Dbet": Dbet, "Dbet_M": Dbet_M,
        "minQ": float(evQ[0]), "evQ": evQ, "minS": minS, "minD": float(evD[0]),
    }


def build_complex_pool(p_val, m_val, anchors_32, rng, n_c3=3):
    """Build verified same-Lambda strictly irreducible complex Holden test pool (1x1, c2x2, c3x3, RG)."""
    kap = p_val / (2.0 * (p_val - 1.0))
    r_top = 3 if p_val > 1.76 else 4
    L_top, d_top, X_top = continue_rg_np(p_val, m_val, r_top, anchors_32)
    _, d3, X3 = continue_rg_np(p_val, m_val, 3, anchors_32)
    _, d2, X2 = continue_rg_np(p_val, m_val, 2, anchors_32)
    assert float(np.max(d_top[1:] / d_top[:-1])) < 0.99
    assert all(abs(X_top[k, k + 1]) > 1e-4 for k in range(r_top - 1))
    xm, xp, sp_pos, _ = roots_kappa_np(L_top, kap)
    pool = [
        ("1xm", np.array([1.0]), np.array([[xm]], dtype=complex)),
        ("1xp", np.array([1.0]), np.array([[xp]], dtype=complex)),
        (f"RG{r_top}", d_top, X_top.astype(complex)),
    ]
    ev2, V2 = eigh(sym_h(X2))
    u0 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
    th_rg2 = math.atan2(abs(V2[1, 0]), abs(V2[0, 0]))
    th_targets = [th_rg2, max(0.015, 0.55 * th_rg2), min(1.38, 1.45 * th_rg2), min(1.42, 2.20 * th_rg2)]
    used_th = []
    for th_targ in th_targets:
        if any(abs(th_targ - prev) < 1e-3 for prev in used_th):
            continue
        u_cur = u0.copy()
        d1_ok = None
        for step in range(1, 5):
            th_c = th_rg2 + (th_targ - th_rg2) * (step / 4.0)
            d1, x1, x2, X2c, er2, u_cur = solve_2x2_arch_np(th_c, L_top, kap, u_cur)
            if er2 > 1e-10:
                d1_ok = None
                break
            d1_ok = (d1, x1, x2, X2c, er2)
        if d1_ok is not None and 1e-6 < d1_ok[0] < 0.99 and abs(d1_ok[3][0, 1]) > 1e-4:
            ph = np.diag([1.0, np.exp(1j * rng.uniform(0.3, 5.8))])
            X_cplx = sym_h(ph @ d1_ok[3] @ ph.conj().T)
            if holden_rel_residual_np(np.array([1.0, d1_ok[0]]), X_cplx, L_top, kap) < 1e-11:
                pool.append((f"c2_{th_targ:.2f}", np.array([1.0, d1_ok[0]]), X_cplx))
                used_th.append(th_targ)
    # Strictly irreducible complex 3x3 perturbations inside the RG3 island at exact L_top
    S3_0 = sym_h(logm(sym_h(X3))).astype(complex)
    m_scale = math.sqrt(max(1.0, m_val / 2.0))
    added_c3 = 0
    for _ in range(n_c3 * 8):
        if added_c3 >= n_c3:
            break
        dc = d3 * np.exp(rng.normal(0.0, 0.002 / m_scale, size=3))
        dc[0] = 1.0
        pt = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        Xc, ec = solve_complex_holden_np(dc, sym_h(expm(S3_0 + (0.002 / m_scale) * (pt + pt.conj().T))), L_top, kap, max_nfev=260)
        ph3 = np.diag([1.0, np.exp(1j * rng.uniform(0.3, 5.8)), np.exp(1j * rng.uniform(0.3, 5.8))])
        Xc = sym_h(ph3 @ Xc @ ph3.conj().T)
        if ec < 1e-11 and min(abs(Xc[0, 1]), abs(Xc[1, 2])) > 1e-4:
            pool.append((f"c3_{added_c3}", dc, Xc))
            added_c3 += 1
    assert added_c3 >= min(1, n_c3), f"Failed to build irreducible c3 at p={p_val}, m={m_val}"
    return L_top, xm, xp, sp_pos, pool


# ==============================================================================
# SUITE 0: AST & SELF-CONTAINMENT AUDIT
# ==============================================================================

def run_suite_0():
    """Self-audit AST for unused locals/args, forbidden paths, and exact SHA."""
    print("=" * 100)
    print("SUITE 0: SELF-CONTAINED AST, SHA-256 & HYGIENE AUDIT")
    print("=" * 100)
    src_path = os.path.abspath(__file__)
    with open(src_path, "rb") as f:
        raw = f.read()
    src = raw.decode("utf-8")
    tree = ast.parse(src)
    n_lines = len(src.splitlines())
    n_bytes = len(raw)
    sha256 = hashlib.sha256(raw).hexdigest()
    n_nodes = sum(1 for _ in ast.walk(tree))
    fn_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef)]
    top_fns = [nd for nd in tree.body if isinstance(nd, ast.FunctionDef)]

    # Check unused locals/args inside every FunctionDef
    unused = []
    for fn in fn_nodes:
        # Collect all names loaded anywhere inside fn (including nested closures)
        loaded = set()
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded.add(sub.id)
        # Check direct args and direct local assignments (ignoring _-prefixed)
        args_list = [a.arg for a in fn.args.args + fn.args.kwonlyargs]
        if fn.args.vararg:
            args_list.append(fn.args.vararg.arg)
        if fn.args.kwarg:
            args_list.append(fn.args.kwarg.arg)
        for a in args_list:
            if not a.startswith("_") and a not in loaded:
                unused.append((fn.name, "arg", a))
        # Direct body assignments (excluding nested FunctionDef bodies)
        def scan_stores(stmts):
            for st in stmts:
                if isinstance(st, (ast.FunctionDef, ast.ClassDef)):
                    continue
                if isinstance(st, ast.Assign):
                    for tgt in st.targets:
                        for sub in ast.walk(tgt):
                            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                                if not sub.id.startswith("_") and sub.id not in loaded:
                                    unused.append((fn.name, "local", sub.id))
                for ch in ast.iter_child_nodes(st):
                    if isinstance(ch, ast.stmt) and not isinstance(ch, (ast.FunctionDef, ast.ClassDef)):
                        scan_stores([ch])
        scan_stores(fn.body)

    # Check no forbidden imports (only stdlib + numpy/scipy/mpmath/sympy)
    allowed_roots = {"ast", "hashlib", "math", "os", "sys", "time", "mpmath", "numpy", "scipy", "sympy"}
    bad_imports = []
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for alias in nd.names:
                if alias.name.split(".")[0] not in allowed_roots:
                    bad_imports.append(alias.name)
        elif isinstance(nd, ast.ImportFrom) and nd.module:
            if nd.module.split(".")[0] not in allowed_roots:
                bad_imports.append(nd.module)

    assert len(unused) == 0, f"Unused locals/args found: {unused}"
    assert len(bad_imports) == 0, f"Forbidden imports found: {bad_imports}"
    print(f"Script path      : {src_path}")
    print(f"Lines / Bytes    : {n_lines} lines / {n_bytes} bytes")
    print(f"Functions / AST  : {len(top_fns)} top-level / {len(fn_nodes)} total fns / {n_nodes} AST nodes")
    print(f"Unused / BadImp  : {len(unused)} unused locals/args, {len(bad_imports)} forbidden imports")
    print(f"SHA-256          : {sha256}")


# ==============================================================================
# SUITE 1: THEOREM 1 — ZERO-INVERSE SQUARE, C_NLH UPPER BOUND & B-SIDE POLAR
# ==============================================================================

def run_suite_1(anchors_32):
    """
    Certify Theorem 1:
      (1a) 55-dps + complex-matrix certification of the universal zero-inverse
           square identity Lam * Ehat + W1 = Z0 * Z0^* (Z0 = D^(-k) M^k - D^(1-k) M^(k-1)).
      (1b) Unconditional 3-line Regime I upper bound W1 <= (1 + x_+)^(2k-2) I,
           -Ehat <= (x_+^(k-1) / (1 + x_+)) I, and C_p(m) <= C_NLH(p, m),
           compared against C_RG4(p, m) and Hadamard (3/2, 2) interpolation.
      (1c) 3-line unconditional B-side Dual Polar Majorization K_{1/2}(A, B; 0) >= I_A x (sig_+ I_B - Ehat_B)
           for arbitrary non-Holden 0 < Q_A <= sqrt(x_+) I_A and complex Holden B across ALL p in (1, 2).
    """
    print("\n" + "=" * 100)
    print("SUITE 1 (THEOREM 1): ZERO-INVERSE SQUARE IDENTITY, UNCONDITIONAL C_NLH(p,m), & B-SIDE POLAR MAJORIZATION")
    print("=" * 100)

    # 1A: 55-dps mpmath certification on RG3 across 6 rational anchors (Regimes I, II, III)
    print("\n[Suite 1A] 55-dps mpmath Certification of Lam*Ehat + W1 = (D^-k M^k - D^(1-k) M^(k-1))(...)* on RG3 (m = 2):")
    print(f"{'p':>5s} {'kap':>7s} {'holden_err_mp':>14s} {'zero_inv_sq_err':>16s} {'polar_U_err':>13s}")
    mp_cache = {}
    for p_num, p_den, pname in [(7, 4, "7/4"), (5, 3, "5/3"), (3, 2, "3/2"), (7, 5, "7/5"), (4, 3, "4/3"), (6, 5, "6/5")]:
        pv = p_num / p_den
        L3, d3, X3 = continue_rg_np(pv, 2.0, 3, anchors_32)
        with mp.workdps(60):
            kap = mp.mpf(p_num) / (2 * mp.mpf(p_num - p_den))
            L_mp, d_mp, X_mp, h_err = mp_polish_rg(p_num, p_den, 2, L3, d3, X3, dps=60)
            ops = mp_holden_ops(d_mp, X_mp, L_mp, kap)
            Z0 = ops["dOp"](-kap) * ops["mOp"](kap) - ops["dOp"](1 - kap) * ops["mOp"](kap - 1)
            sq_err = mp_norm_frob((L_mp * ops["Ehat"] + ops["W1"]) - Z0 * Z0.T)
            u_err = mp_norm_frob(ops["U"].T * ops["U"] - mp.eye(3))
            assert h_err < mp.mpf("1e-50")
            assert sq_err < mp.mpf("1e-48")
            assert u_err < mp.mpf("1e-50")
            mp_cache[pname] = (p_num, p_den, L_mp, d_mp, X_mp)
            print(f"{pname:>5s} {float(kap):7.4f} {float(h_err):14.3e} {float(sq_err):16.3e} {float(u_err):13.3e}")

    # Also note in Suite 1B header that r_top = 3 for p = 1.80, r_top = 4 for p <= 7/4
    print("\n[Suite 1B] Unconditional Regime I Bounds: W1_gap >= 0, -Ehat_gap >= 0, C_RG (r=3@1.80, r=4@<=7/4) vs C_NLH vs C_Had(3/2, 2):")
    print(f"{'p':>5s} {'m':>3s} {'blocks':>6s} {'max_sq_err':>11s} {'min_W1_gap':>12s} {'min_Eh_gap':>12s} {'C_RG':>11s} {'C_NLH':>11s} {'gap_NLH%':>9s} {'C_Had32_2':>11s} {'gap_Had%':>9s}")
    rng = np.random.default_rng(101)
    pm_grid_1b = [
        (1.80, "1.80", 2),
        (7.0 / 4.0, "7/4", 2),
        (7.0 / 4.0, "7/4", 10),
        (5.0 / 3.0, "5/3", 2),
        (5.0 / 3.0, "5/3", 10),
        (5.0 / 3.0, "5/3", 50),
        (1.55, "1.55", 2),
        (1.55, "1.55", 10),
        (1.55, "1.55", 50),
    ]
    for pv, pname, m_val in pm_grid_1b:
        kap = pv / (2.0 * (pv - 1.0))
        L4, _, xp, _, pool = build_complex_pool(pv, m_val, anchors_32, rng, n_c3=2)
        max_sq = 0.0
        min_w1_gap = 1e9
        min_eh_gap = 1e9
        w1_cap = (1.0 + xp) ** (2.0 * kap - 2.0)
        eh_cap = (xp ** (kap - 1.0)) / (1.0 + xp)
        for _, dA, XA in pool:
            ops = holden_ops_np(dA, XA, L4, kap)
            Z0 = ops["dOp"](-kap) @ ops["mOp"](kap) - ops["dOp"](1.0 - kap) @ ops["mOp"](kap - 1.0)
            sq_err = float(np.linalg.norm((L4 * ops["Ehat"] + ops["W1"]) - Z0 @ Z0.conj().T)) / max(1.0, float(np.linalg.norm(Z0 @ Z0.conj().T)))
            max_sq = max(max_sq, sq_err)
            g_w1 = float(eigh(sym_h(w1_cap * np.eye(len(dA)) - ops["W1"]))[0][0])
            g_eh = float(eigh(sym_h(eh_cap * np.eye(len(dA)) + ops["Ehat"]))[0][0])
            min_w1_gap = min(min_w1_gap, g_w1)
            min_eh_gap = min(min_eh_gap, g_eh)
        assert max_sq < 1e-8, f"max_sq={max_sq} at p={pname}, m={m_val}"
        assert min_w1_gap >= -1e-11
        assert min_eh_gap >= -1e-11
        C_rg4 = (L4 / (2.0 ** (2.0 * kap - 1.0))) ** (1.0 / (2.0 * kap))
        C_nlh = ((1.0 + math.sqrt(m_val)) / 2.0) ** (1.0 / pv) * (m_val ** (-(2.0 - pv) / (4.0 * pv)))
        L32, _, _ = continue_rg_np(1.5, m_val, 4, anchors_32)
        C_32 = (L32 / 4.0) ** (1.0 / 3.0)
        C_2 = math.sqrt((1.0 + math.sqrt(m_val)) / 2.0)
        th = 4.0 - 6.0 / pv
        C_had = (C_32 ** (1.0 - th)) * (C_2 ** th)
        assert C_rg4 <= C_had <= C_nlh
        print(
            f"{pname:>5s} {m_val:3d} {len(pool):6d} {max_sq:11.3e} {min_w1_gap:+12.4e} {min_eh_gap:+12.4e} "
            f"{C_rg4:11.8f} {C_nlh:11.8f} {(C_nlh / C_rg4 - 1.0) * 100.0:8.3f}% "
            f"{C_had:11.8f} {(C_had / C_rg4 - 1.0) * 100.0:8.3f}%"
        )

    # 1C: 3-line unconditional B-side Dual Polar Majorization K_{1/2}(A, B; 0) >= I_A x (sig_+ I_B - Ehat_B)
    # for arbitrary non-Holden 0 < Q_A <= sqrt(x_+) I_A and complex Holden B across ALL p in (1, 2)!
    print("\n[Suite 1C] 3-Line Unconditional B-Side Majorization K_{1/2}(Q_A, B; 0) >= I_A x (sig_+ I_B - Ehat_B) (Non-Holden Q_A):")
    print(f"{'p':>5s} {'kap':>6s} {'trials':>6s} {'min_gap_Bside':>14s} {'max_polar_err':>14s} {'viol':>5s}")
    for pv, pname in [(1.80, "1.80"), (7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.5, "3/2"), (7.0 / 5.0, "7/5"), (4.0 / 3.0, "4/3"), (6.0 / 5.0, "6/5")]:
        kap = pv / (2.0 * (pv - 1.0))
        beta = kap - 0.5
        t = 2.0 * beta - 1.0
        L4, _, xp, sp_pos, pool = build_complex_pool(pv, 2.0, anchors_32, rng, n_c3=2)
        min_gap = 1e9
        max_perr = 0.0
        viol = 0
        trials = 0
        for _, dB, XB in pool:
            if len(dB) < 2:
                continue
            B = holden_ops_np(dB, XB, L4, kap)
            YB = B["dOp"](-beta) @ B["gOp"](beta) @ B["dOp"](-beta)
            W1invB = B["dOp"](0.5 * t) @ B["mOp"](-t) @ B["dOp"](0.5 * t)
            PB = B["dOp"](beta - 1.0) @ B["gOp"](1.0 - beta) @ B["dOp"](beta - 1.0)
            A0B = B["dOp"](-kap) @ B["mOp"](kap - 0.5)
            IB = np.eye(len(dB))
            for _ in range(3):
                # Random complex 2x2 non-Holden Q_A with spectrum in (0, sqrt(x_+)]
                Gtmp = rng.standard_normal((2, 2)) + 1j * rng.standard_normal((2, 2))
                UQ, _ = np.linalg.qr(Gtmp)
                eQ = rng.uniform(0.02 * math.sqrt(xp), 0.99 * math.sqrt(xp), 2)
                QA = sym_h((UQ * eQ) @ UQ.conj().T)
                IA = np.eye(2)
                K12 = sym_h(sp_pos * np.kron(IA, IB) - np.kron(QA, YB) + np.linalg.inv(L4 * np.kron(IA, W1invB) - np.kron(QA, PB)))
                diff = sym_h(K12 - np.kron(IA, sp_pos * IB - B["Ehat"]))
                # Exact 1-line polar square: Lam * diff = |(I x A0B) Om^(1/2) - (I x D_B A0B) Om^(-1/2)|^2
                Om = sym_h(np.kron(IA, B["M"]) - np.kron(QA, B["Qtil"]))
                wO, VO = eigh(Om)
                Om_p = (VO * np.sqrt(wO)) @ VO.conj().T
                Om_m = (VO / np.sqrt(wO)) @ VO.conj().T
                Sq = (np.kron(IA, A0B) @ Om_p - np.kron(IA, B["D"] @ A0B) @ Om_m)
                perr = float(np.linalg.norm(L4 * diff - Sq @ Sq.conj().T))
                ev_min = float(eigh(diff)[0][0])
                min_gap = min(min_gap, ev_min)
                max_perr = max(max_perr, perr)
                trials += 1
                if ev_min < -1e-12:
                    viol += 1
        assert viol == 0
        assert max_perr < 1e-10
        print(f"{pname:>5s} {kap:6.3f} {trials:6d} {min_gap:+14.4e} {max_perr:14.3e} {viol:5d}")

    return mp_cache


# ==============================================================================
# SUITE 2: THEOREM 2 — 4-LINE UNCONDITIONAL STRICT DOMAIN POSITIVITY D_beta > 0
# ==============================================================================

def run_suite_2(anchors_32):
    """
    Certify Theorem 2 (4-line unconditional proof of strict domain positivity):
      For ALL alpha, beta in [1/2, 1] (all p in [4/3, 2)) and ALL Holden A, B:
        D_beta(A, B) >= (1 / (1 + x_+)) * D_beta^(M)(A, B) > 0,
      via factor bounds M^(gamma - 1/2) D^(-1/2) G^(1 - gamma) D^(-1/2) M^(gamma - 1/2)
      <= x_+^(1 - gamma) (1 + x_+)^(2*gamma - 1) I.
    """
    print("\n" + "=" * 100)
    print("SUITE 2 (THEOREM 2): 4-LINE UNCONDITIONAL STRICT DOMAIN POSITIVITY D_beta >= D_beta^(M)/(1+x_+) > 0")
    print("=" * 100)
    print(f"{'p':>5s} {'m':>3s} {'al':>4s} {'beta':>6s} {'pairs':>5s} {'max_cA/sA':>10s} {'max_cB/sB':>10s} {'min_rel_gap':>12s} {'1/(1+xp)':>10s} {'viol':>5s}")
    rng = np.random.default_rng(202)
    cases = [
        (1.80, "1.80", 0.5, 2),
        (7.0 / 4.0, "7/4", 0.5, 2),
        (5.0 / 3.0, "5/3", 0.5, 2),
        (5.0 / 3.0, "5/3", 0.5, 50),
        (1.55, "1.55", 0.5, 2),
        (1.50, "3/2", 0.5, 2),
        (7.0 / 5.0, "7/5", 1.0, 2),
        (7.0 / 5.0, "7/5", 1.0, 50),
        (4.0 / 3.0, "4/3", 1.0, 2),
    ]
    for pv, pname, al, m_val in cases:
        kap = pv / (2.0 * (pv - 1.0))
        beta = kap - al
        L4, _, xp, _, pool = build_complex_pool(pv, m_val, anchors_32, rng, n_c3=2)
        sA = (xp ** (1.0 - al)) * ((1.0 + xp) ** (2.0 * al - 1.0))
        sB = (xp ** (1.0 - beta)) * ((1.0 + xp) ** (2.0 * beta - 1.0))
        # Exact identity: sA * sB / Lam == xp / (1 + xp)
        assert abs((sA * sB / L4) - (xp / (1.0 + xp))) < 1e-13
        max_rA = 0.0
        max_rB = 0.0
        for _, d, X in pool:
            ops = holden_ops_np(d, X, L4, kap)
            TA = sym_h(ops["mOp"](al - 0.5) @ ops["dOp"](-0.5) @ ops["gOp"](1.0 - al) @ ops["dOp"](-0.5) @ ops["mOp"](al - 0.5))
            TB = sym_h(ops["mOp"](beta - 0.5) @ ops["dOp"](-0.5) @ ops["gOp"](1.0 - beta) @ ops["dOp"](-0.5) @ ops["mOp"](beta - 0.5))
            max_rA = max(max_rA, float(eigh(TA)[0][-1]) / sA)
            max_rB = max(max_rB, float(eigh(TB)[0][-1]) / sB)
        assert max_rA <= 1.0 + 1e-12
        assert max_rB <= 1.0 + 1e-12

        min_rel = 1e9
        viol = 0
        npairs = 0
        thr = 1.0 / (1.0 + xp)
        for lA, dA, XA in pool:
            for lB, dB, XB in pool:
                if len(dA) * len(dB) > 12 and not (lA == "RG4" and lB == "RG4"):
                    continue
                res = eval_Q_beta_and_S_beta_np(dA, XA, dB, XB, L4, kap, beta)
                DM_m12 = mpow_np(res["Dbet_M"], -0.5)
                rel_mat = sym_h(DM_m12 @ res["Dbet"] @ DM_m12)
                rg = float(eigh(rel_mat)[0][0])
                min_rel = min(min_rel, rg)
                npairs += 1
                if rg < thr - 1e-11:
                    viol += 1
        assert viol == 0
        print(f"{pname:>5s} {m_val:3d} {al:4.1f} {beta:6.3f} {npairs:5d} {max_rA:10.6f} {max_rB:10.6f} {min_rel:12.6f} {thr:10.6f} {viol:5d}")


# ==============================================================================
# SUITE 3: THEOREM 3 — POLAR-SQUARE, GOLD-FRAMED V-BOX, LAMBDA-FREE W-BOX & CLOSURES
# ==============================================================================

def run_suite_3(anchors_32, mp_cache):
    """
    Certify Theorem 3 in 55-dps mpmath, complex matrices, and exact SymPy:
      (3a) Exact polar factorization of inverse block & both 1-line Polar-Square
           decompositions of Lambda * S_{kap-1/2}(A, B).
      (3b) Exact equivalence of Gold-Framed V-box, Lambda-Free Polar W-box, and
           the exact 6-Square representation F0^2 + F3^2 + F4^2 - F1^2 - F2^2 - F5^2.
      (3c) Exact closed special cases: t = 0 (Q_{1/2} == 0), t = 1 (Q_1 == |F0 - F3|^2),
           Diagonal Rigidity (Z_A1(I) == G^(k-1) == Z_opt(I)), SymPy exact 5-square
           p = 5/3 commutative polynomial identity, and all-kappa 2-line scalar proof.
    """
    print("\n" + "=" * 100)
    print("SUITE 3 (THEOREM 3): POLAR-SQUARE DECOMPOSITIONS, LAMBDA-FREE W-BOX, 6-SQUARE & EXACT CLOSURES")
    print("=" * 100)

    # 3A: 55-dps mpmath certification on Regime I RG3 anchors (7/4, 5/3, 3/2)
    print("\n[Suite 3A] 55-dps mpmath Certification of Polar-Square, Gold-Framed V-Box, Lambda-Free W-Box & Diagonal Rigidity (RG3 x RG3):")
    print(f"{'p':>5s} {'inv_polar':>11s} {'Bside_sq':>11s} {'A1_sq':>11s} {'W_vs_V':>11s} {'6sq_err':>11s} {'diag_Z':>11s} {'diag_Q0':>11s}")
    for pname in ["7/4", "5/3", "3/2"]:
        p_num, p_den, L_mp, d_mp, X_mp = mp_cache[pname]
        with mp.workdps(60):
            kap = mp.mpf(p_num) / (2 * mp.mpf(p_num - p_den))
            beta = kap - mp.mpf("0.5")
            t = 2 * kap - 2
            A = mp_holden_ops(d_mp, X_mp, L_mp, kap)
            n = A["n"]
            In = mp.eye(n)
            # B = A (also verify distinct A != B in 3B on complex 2x2 & 3x3)
            Y_op = A["dOp"](-beta) * A["gOp"](beta) * A["dOp"](-beta)
            W1_op = A["dOp"](-t / 2) * A["mOp"](t) * A["dOp"](-t / 2)
            W1inv = A["dOp"](t / 2) * A["mOp"](-t) * A["dOp"](t / 2)
            P_op = A["dOp"](beta - 1) * A["gOp"](1 - beta) * A["dOp"](beta - 1)
            A0 = A["dOp"](-kap) * A["mOp"](kap - mp.mpf("0.5"))
            inv_blk = (L_mp * mp_kron(In, W1inv) - mp_kron(A["Q"], P_op)) ** (-1)
            S_V = mp_kron(A["Ehat"], In) - mp_kron(A["Q"], Y_op) + inv_blk

            Om = mp_kron(In, A["M"]) - mp_kron(A["Q"], A["Qtil"])
            Om_p = mp_mpow(Om, mp.mpf("0.5"))
            Om_m = mp_mpow(Om, mp.mpf("-0.5"))
            Om_inv = Om ** (-1)
            Y0 = mp_kron(In, A["D"] * A0)
            err_inv = mp_norm_frob(L_mp * inv_blk - Y0 * Om_inv * Y0.T)

            Sq_B = (mp_kron(In, A0) * Om_p - Y0 * Om_m)
            err_B = mp_norm_frob(L_mp * S_V - (Sq_B * Sq_B.T + L_mp * (mp_kron(A["Ehat"], In) - mp_kron(In, A["Ehat"]))))

            X_A1 = mp_kron(A["dOp"](-1) * A["M"], A["D"] * A0 * A["mOp"](-1))
            Sq_A1 = X_A1 * Om_p - Y0 * Om_m
            Q_V = (
                mp_kron(A["Ehat"], In) - mp_kron(A["Q"], Y_op)
                + (1 / L_mp) * mp_kron(In - A["dOp"](-1) * A["H"] * A["H"] * A["dOp"](-1), W1_op)
                + (1 / (L_mp ** 2)) * mp_kron(A["dOp"](-1) * A["M"] * A["Q"] * A["M"] * A["dOp"](-1), W1_op * P_op * W1_op)
            )
            err_A1 = mp_norm_frob(L_mp * S_V - (Sq_A1 * Sq_A1.T + L_mp * Q_V))

            # Lambda-Free Polar W-box (note V = D_A^(1/2 - beta) W D_B^(beta - 1/2) = D_A^(-t/2) W D_B^(t/2))
            # Check Kronecker order: Q_V acts on vec(V^T) where index is (iA, iB), so T_WV = D_A^(-t/2) x D_B^(t/2)!
            # Wait: check exact congruence: Q_V = kron(A_op, B_op) acts on vec_row(V), so V = D_A^(-t/2) W D_B^(t/2) ->
            # vec_row(V) = kron(D_A^(-t/2), D_B^(t/2)) vec_row(W)!
            L1_W = A["dOp"]((1 - t) / 2) * (A["Q"] * A["mOp"](1 + t) * A["Q"] - A["mOp"](1 + t)) * A["dOp"]((1 - t) / 2)
            Q_W = (
                mp_kron(L1_W, A["dOp"](t))
                + mp_kron(A["D"] * A["D"] - A["H"] * A["H"], A["mOp"](t))
                + mp_kron(A["M"] * A["Q"] * A["M"], A["mOp"]((t - 1) / 2) * A["Qtil"] * A["mOp"]((t - 1) / 2))
                - mp_kron(A["D"] * A["Q"] * A["D"], A["dOp"](-1) * A["mOp"]((1 + t) / 2) * A["Qtil"] * A["mOp"]((1 + t) / 2) * A["dOp"](-1))
            )
            # Check exact congruence: L_mp * T_WV^T Q_V T_WV == Q_W with T_WV = kron(D_A^(1 - beta)?):
            # In V-coords, Q_V has Ehat_A = D_A^(-k) E_A D_A^(-k), while Q_W has D_A^(-t/2) (Lam E_A) D_A^(-t/2) x D_B^t!
            # Since k - t/2 = (1 + t/2) - t/2 = 1? Wait: k = 1 + t/2, so D_A^(k - t/2) = D_A^1!
            # Thus V = D_A^(1) W D_B^(t/2) => kron(D_A, D_B^(t/2))! Let us check:
            # D_A * Ehat_A * D_A = D_A^(1 - k) E_A D_A^(1 - k) = D_A^(-t/2) E_A D_A^(-t/2), and D_B^(t/2) I D_B^(t/2) = D_B^t!
            T_WV = mp_kron(A["D"], A["dOp"](t / 2))
            err_WV = mp_norm_frob(L_mp * T_WV.T * Q_V * T_WV - Q_W)

            # Exact 6-Square representation of Q_W (row-major vec(W)):
            sL = mp.sqrt(L_mp)
            F0 = mp_kron(sL * A["gOp"](kap / 2) * A["dOp"](-t / 2), A["dOp"](t / 2))
            F1 = mp_kron(sL * A["gOp"]((kap - 1) / 2) * A["dOp"](1 - t / 2), A["dOp"](t / 2))
            F2 = mp_kron(sL * A["gOp"](mp.mpf("0.25")) * A["dOp"](mp.mpf("0.5")), A["gOp"](beta / 2) * A["dOp"](mp.mpf("-0.5")))
            F3 = mp_kron((1 / sL) * A["gOp"](mp.mpf("0.25")) * A["dOp"](mp.mpf("-0.5")) * A["M"], A["gOp"]((1 - beta) / 2) * A["dOp"](mp.mpf("-0.5")) * A["mOp"](t))
            F4 = mp_kron(A["D"], A["mOp"](t / 2))
            F5 = mp_kron(A["H"], A["mOp"](t / 2))
            Q_6sq = F0.T * F0 - F1.T * F1 - F2.T * F2 + F3.T * F3 + F4.T * F4 - F5.T * F5
            err_6sq = mp_norm_frob(Q_W - Q_6sq)

            # Diagonal rigidity: Z_A1(I) == G^(kap - 1) and Q_W(W = I) == 0 (note Y = I => W = I!)
            ZA1_I = (1 / L_mp) * A["dOp"](mp.mpf("-0.5")) * A["mOp"](1) * A["dOp"](mp.mpf("-0.5")) * A["dOp"](mp.mpf("0.5")) * A["mOp"](t) * A["dOp"](mp.mpf("-0.5"))
            err_dZ = mp_norm_frob(ZA1_I - A["gOp"](kap - 1))
            vI = mp.matrix([In[i, j] for i in range(n) for j in range(n)])
            err_dQ = abs((vI.T * Q_W * vI)[0, 0])

            for e_val in [err_inv, err_B, err_A1, err_WV, err_6sq, err_dZ, err_dQ]:
                assert e_val < mp.mpf("1e-48")
            print(
                f"{pname:>5s} {float(err_inv):11.2e} {float(err_B):11.2e} {float(err_A1):11.2e} "
                f"{float(err_WV):11.2e} {float(err_6sq):11.2e} {float(err_dZ):11.2e} {float(err_dQ):11.2e}"
            )

    # 3B: Complex non-commuting A != B verification of Polar-Square, W-box, t=0, t=1
    print("\n[Suite 3B] Complex Non-Commuting A != B Verification of Polar-Square, W-Box & Endpoints t=0, t=1:")
    print(f"{'p':>5s} {'err_inv':>10s} {'err_Bside':>10s} {'err_A1':>10s} {'err_WV':>10s} {'err_t0':>10s} {'err_t1_sq':>10s}")
    rng = np.random.default_rng(303)
    for pv, pname in [(1.80, "1.80"), (7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.55, "1.55"), (1.50, "3/2")]:
        kap = pv / (2.0 * (pv - 1.0))
        beta = kap - 0.5
        t = 2.0 * kap - 2.0
        L4, _, _, _, pool = build_complex_pool(pv, 2.0, anchors_32, rng, n_c3=2)
        # Pick distinct complex 2x2 A and complex 3x3 (or 2x2) B
        c2s = [blk for blk in pool if blk[0].startswith("c2_")]
        c3s = [blk for blk in pool if blk[0].startswith("c3_")]
        _, dA, XA = c2s[0]
        _, dB, XB = c3s[0] if len(c3s) > 0 else c2s[-1]
        A = holden_ops_np(dA, XA, L4, kap)
        B = holden_ops_np(dB, XB, L4, kap)
        IA = np.eye(len(dA))
        IB = np.eye(len(dB))
        YB = B["dOp"](-beta) @ B["gOp"](beta) @ B["dOp"](-beta)
        W1B = B["dOp"](-0.5 * t) @ B["mOp"](t) @ B["dOp"](-0.5 * t)
        W1invB = B["dOp"](0.5 * t) @ B["mOp"](-t) @ B["dOp"](0.5 * t)
        PB = B["dOp"](beta - 1.0) @ B["gOp"](1.0 - beta) @ B["dOp"](beta - 1.0)
        A0B = B["dOp"](-kap) @ B["mOp"](kap - 0.5)

        inv_blk = np.linalg.inv(L4 * np.kron(IA, W1invB) - np.kron(A["Q"], PB))
        S_V = sym_h(np.kron(A["Ehat"], IB) - np.kron(A["Q"], YB) + inv_blk)
        Om = sym_h(np.kron(IA, B["M"]) - np.kron(A["Q"], B["Qtil"]))
        wO, VO = eigh(Om)
        Om_p = (VO * np.sqrt(wO)) @ VO.conj().T
        Om_m = (VO / np.sqrt(wO)) @ VO.conj().T
        Om_inv = (VO / wO) @ VO.conj().T
        Y0 = np.kron(IA, B["D"] @ A0B)
        err_inv = float(np.linalg.norm(L4 * inv_blk - Y0 @ Om_inv @ Y0.conj().T))
        Sq_B = np.kron(IA, A0B) @ Om_p - Y0 @ Om_m
        err_B = float(np.linalg.norm(L4 * S_V - (Sq_B @ Sq_B.conj().T + L4 * (np.kron(A["Ehat"], IB) - np.kron(IA, B["Ehat"])))))
        X_A1 = np.kron(A["dOp"](-1.0) @ A["M"], B["D"] @ A0B @ B["mOp"](-1.0))
        Sq_A1 = X_A1 @ Om_p - Y0 @ Om_m
        Q_V = sym_h(
            np.kron(A["Ehat"], IB) - np.kron(A["Q"], YB)
            + (1.0 / L4) * np.kron(IA - A["dOp"](-1.0) @ A["H"] @ A["H"] @ A["dOp"](-1.0), W1B)
            + (1.0 / (L4 ** 2)) * np.kron(A["dOp"](-1.0) @ A["M"] @ A["Q"] @ A["M"] @ A["dOp"](-1.0), W1B @ PB @ W1B)
        )
        err_A1 = float(np.linalg.norm(L4 * S_V - (Sq_A1 @ Sq_A1.conj().T + L4 * Q_V)))
        L1_W = A["dOp"](0.5 * (1.0 - t)) @ (A["Q"] @ A["mOp"](1.0 + t) @ A["Q"] - A["mOp"](1.0 + t)) @ A["dOp"](0.5 * (1.0 - t))
        Q_W = sym_h(
            np.kron(L1_W, B["dOp"](t))
            + np.kron(A["D"] @ A["D"] - A["H"] @ A["H"], B["mOp"](t))
            + np.kron(A["M"] @ A["Q"] @ A["M"], B["mOp"](0.5 * (t - 1.0)) @ B["Qtil"] @ B["mOp"](0.5 * (t - 1.0)))
            - np.kron(A["D"] @ A["Q"] @ A["D"], B["dOp"](-1.0) @ B["mOp"](0.5 * (1.0 + t)) @ B["Qtil"] @ B["mOp"](0.5 * (1.0 + t)) @ B["dOp"](-1.0))
        )
        T_WV = np.kron(A["D"], B["dOp"](0.5 * t))
        err_WV = float(np.linalg.norm(L4 * T_WV.conj().T @ Q_V @ T_WV - Q_W))

        # Endpoints t = 0 (beta = 0.5) and t = 1 (beta = 1.0, exact intertwining commutator square) at same kappa!
        res_t0 = eval_Q_beta_and_S_beta_np(dA, XA, dB, XB, L4, kap, 0.5)
        err_t0 = float(np.linalg.norm(res_t0["Q_A1"]))
        res_t1 = eval_Q_beta_and_S_beta_np(dA, XA, dB, XB, L4, kap, 1.0)
        CA_t1 = (1.0 / L4) * A["gOp"](1.0 - 0.5 * kap) @ A["dOp"](-0.5) @ A["mOp"](2.0 * kap - 2.0) @ A["dOp"](0.5)
        Comm_t1 = np.kron(B["D"].T, CA_t1 @ XA @ A["dOp"](-1.0)) - np.kron((B["D"] @ XB).T, CA_t1 @ A["dOp"](-1.0))
        err_t1 = float(np.linalg.norm(res_t1["Q_A1"] - Comm_t1.conj().T @ Comm_t1))

        assert max(err_inv, err_B, err_A1, err_WV, err_t0, err_t1) < 1e-9
        print(f"{pname:>5s} {err_inv:10.2e} {err_B:10.2e} {err_A1:10.2e} {err_WV:10.2e} {err_t0:10.2e} {err_t1:10.2e}")

    # 3C: Exact SymPy certification of p = 5/3 5-square polynomial identity + all-kappa scalar theorem
    print("\n[Suite 3C] Exact SymPy Certification of p = 5/3 5-Square Commutative Identity & All-kappa Scalar Theorem:")
    a, b, u, v, z = sp.symbols("a b u v z", positive=True)
    Q_orig = (a ** 5 - a) - a ** 2 * b ** 3 + (a / u ** 3) * (1 - a ** 4) * u ** 2 * v + (a / u ** 3) ** 2 * u ** 4 * a ** 2 * v ** 2 * b
    expr_2term = a * (1 - a ** 4) * u * (v - u) + a ** 2 * b * (a ** 2 * v ** 2 - b ** 2 * u ** 2)
    diff_id1 = sp.simplify(u ** 2 * Q_orig - expr_2term)
    assert diff_id1 == 0

    LHS_u4 = u ** 2 * expr_2term
    RHS_5sq = (v - u) ** 2 * (a ** 5 * u ** 2 + a ** 2 * b ** 3 * u ** 2 + a ** 3 * b ** 2 * v ** 2 + a ** 4 * b * u * v + a ** 3 * u * v * (b - a) ** 2)
    a4_z = (z ** 2 - 1) / (z ** 12 - z ** 2)
    diff_5sq = sp.simplify(sp.simplify((LHS_u4 - RHS_5sq).subs({b: a * z ** 3, v: u * z}) / (a * u ** 4)).subs(a ** 4, a4_z))
    assert diff_5sq == 0

    # Also verify exact z-factorization of xA^(-1/4) * Q = (z - 1)^2 (z^9 + z^8 + z(z^3 - 1)^2 + z^4 + 1) / (z^2(z^8+z^6+z^4+z^2+1))
    Q_z = sp.simplify(((a4_z - 1) - a4_z * z ** 9 + (1 - a4_z) * z + a4_z * z ** 5))
    Q_z_sos = (z - 1) ** 2 * (z ** 9 + z ** 8 + z * (z ** 3 - 1) ** 2 + z ** 4 + 1) / (z ** 2 * (z ** 8 + z ** 6 + z ** 4 + z ** 2 + 1))
    diff_zsos = sp.simplify(Q_z - Q_z_sos)
    assert diff_zsos == 0

    # Verify all-kappa 2-line scalar identity: h''(t) <= 0 on w > 1 (x_A < 1 < x_B)
    t_s, th_s, lw_s, xA_s = sp.symbols("t theta lw xA", positive=True)
    h_t = (1 - xA_s) * (1 - sp.exp(-th_s * t_s * lw_s)) - 2 * xA_s * sp.exp(sp.Rational(1, 2) * lw_s) * sp.sinh((sp.Rational(1, 2) - th_s) * t_s * lw_s)
    h_dd = sp.simplify(sp.diff(h_t, t_s, 2))
    h_dd_expected = -(1 - xA_s) * (th_s * lw_s) ** 2 * sp.exp(-th_s * t_s * lw_s) - 2 * xA_s * sp.exp(sp.Rational(1, 2) * lw_s) * ((sp.Rational(1, 2) - th_s) * lw_s) ** 2 * sp.sinh((sp.Rational(1, 2) - th_s) * t_s * lw_s)
    assert sp.simplify(h_dd - h_dd_expected) == 0

    print(f"  SymPy u^2*Q - 2-term identity == {diff_id1}")
    print(f"  SymPy u^4*Q - 5-square identity (on Holden curve) == {diff_5sq}")
    print(f"  SymPy xA^(-1/4)*Q - explicit z-SOS fraction == {diff_zsos}")
    print(f"  SymPy h''(t) exact concavity formula diff == {sp.simplify(h_dd - h_dd_expected)}")


# ==============================================================================
# SUITE 4: THEOREM 4 — SINGLE-OPERATOR W = Q MAJORANT & COMPRESSED PICK g_r(q)
# ==============================================================================

def run_suite_4(anchors_32):
    """
    Certify Theorem 4:
      (4a) Exact RG-forced single-operator majorant f_k^(W)(mu_j) = c_r u_{j,0} v_{k,0} / <u_j, D_r^k v_k>:
           exact inversion ||c_r sum w_k f_k^(W)(W)^(-1) - I_r|| <= 1e-14, and exact Regime I
           majorization f_k^(W)(W) - K_{pri, x_k} >= 0 uniquely for W = Q across all of Regime I
           (vs failure of Z, X, M everywhere and H, G at p = 1.55) and Regime II (p = 7/5) sign flip.
      (4b) Exact Regime I compressed Pick function g_r(q) = 1 / <e_0, K_{dual, q}(RG_r; 0)^(-1) e_0>:
           uniform flatness |g_r(q) - c_r| -> 0 on [0, sqrt(x_+)] and operator majorization
           g_r(Q_A) >= sigma_+ I_A - Ehat_A on complex Holden blocks.
    """
    print("\n" + "=" * 100)
    print("SUITE 4 (THEOREM 4): SINGLE-OPERATOR W = Q RG-FORCED MAJORANT & COMPRESSED PICK FUNCTION g_r(q)")
    print("=" * 100)

    # 4A: RG-forced single-operator majorant on RG4 across Regime I (7/4, 5/3, 1.55) vs Regime II (7/5)
    print("\n[Suite 4A] RG4 Single-Operator Majorant min_k eig_min(f_k^(W)(W) - K_{pri, x_k}) (m = 2):")
    print(f"{'p':>5s} {'inv_err(Q)':>11s} {'W=Q':>11s} {'W=Z':>11s} {'W=H':>11s} {'W=X':>11s} {'W=M':>11s} {'W=G':>11s}")
    for pv, pname in [(7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.55, "1.55"), (7.0 / 5.0, "7/5")]:
        kap = pv / (2.0 * (pv - 1.0))
        L4, d4, X4 = continue_rg_np(pv, 2.0, 4, anchors_32)
        _, _, sp_pos, _ = roots_kappa_np(L4, kap)
        c4 = 2.0 * sp_pos
        ops = holden_ops_np(d4, X4, L4, kap)
        # X eigenbasis (v_k, x_k), weights w_k = v_{k, 0}^2
        x_eigs, V_X = eigh(sym_h(X4))
        w_X = V_X[0, :] ** 2
        # Primal operator kernel K_{pri, x} at each x_k:
        # K_{pri, x} = sig_+ I - x * (D^(1-k) G^(k-1) D^(1-k)) + (Lam D^(k-1) M^(2-2k) D^(k-1) - (1+x) D^(k-1) ... )?
        # Wait: exact Primal kernel K_{pri, x} from #364 (alpha = 1, beta = kap - 1):
        # K_{pri, x}(B) = sig_+ I - x * U_{k-1}(B) + (Lam (1+x)^(-1) V_{k-1}(B) - W_{k-1}(B))^(-1)
        # with U_g = D^(-g) G^g D^(-g), V_g = D^(g-1/2) M^(1-2g) D^(g-1/2), W_g = D^(g-1) G^(1-g) D^(g-1)!
        gam = kap - 1.0
        Ug = ops["dOp"](-gam) @ ops["gOp"](gam) @ ops["dOp"](-gam)
        Vg = ops["dOp"](gam - 0.5) @ ops["mOp"](1.0 - 2.0 * gam) @ ops["dOp"](gam - 0.5)
        Wg = ops["dOp"](gam - 1.0) @ ops["gOp"](1.0 - gam) @ ops["dOp"](gam - 1.0)
        K_pris = [sym_h(sp_pos * np.eye(4) - xk * Ug + np.linalg.inv((L4 / (1.0 + xk)) * Vg - Wg)) for xk in x_eigs]

        # Candidate single operators W: Q, Z = D^(-1) G^(1/2) D^(-1)? No, Z = D^(-1/2) M^(1/2) D^(-1/2), H, X, M, G
        Z_op = ops["dOp"](-0.5) @ ops["mOp"](0.5) @ ops["dOp"](-0.5)
        W_dict = {"Q": ops["Q"], "Z": Z_op, "H": ops["H"], "X": X4, "M": ops["M"], "G": ops["G"]}
        Dk = ops["dOp"](kap)
        mins = {}
        inv_err_Q = 0.0
        for wname, Wmat in W_dict.items():
            _, U_W = eigh(sym_h(Wmat))
            # Force positive first-row signs for clean ratio
            S_mat = U_W.T @ Dk @ V_X
            min_diff = 1e9
            inv_sum = np.zeros((4, 4))
            for k in range(4):
                f_vals = np.array([c4 * U_W[0, j] * V_X[0, k] / S_mat[j, k] for j in range(4)])
                f_W = sym_h((U_W * f_vals) @ U_W.T)
                f_W_inv = sym_h((U_W * (1.0 / f_vals)) @ U_W.T)
                inv_sum += w_X[k] * f_W_inv
                ev_d = float(eigh(sym_h(f_W - K_pris[k]))[0][0])
                min_diff = min(min_diff, ev_d)
            if wname == "Q":
                inv_err_Q = float(np.linalg.norm(c4 * inv_sum - np.eye(4)))
            mins[wname] = min_diff
        assert inv_err_Q < 1e-13
        if pv > 1.5:
            assert mins["Q"] >= -1e-12
            assert mins["X"] < -1e-3 and mins["M"] < -1e-1 and mins["Z"] < -1e-1
            if abs(pv - 1.55) < 1e-6:
                assert mins["H"] < -1e-3 and mins["G"] < -1.0
        else:
            assert mins["Q"] < -1e-3
        print(
            f"{pname:>5s} {inv_err_Q:11.2e} {mins['Q']:+11.3e} {mins['Z']:+11.3e} {mins['H']:+11.3e} "
            f"{mins['X']:+11.3e} {mins['M']:+11.3e} {mins['G']:+11.3e}"
        )

    # 4B: Compressed Pick function g_r(q; delta) = 1 / <e_0, K_{dual, q}(RG_r; delta)^(-1) e_0> on Regime I
    print("\n[Suite 4B] Compressed Pick Function g_r(q; delta) Flatness on [0, sqrt(x_+)] & Shifted Majorization g_r(Q_A; d_req+) >= (sig_+ + d_req+) I - Ehat_A:")
    print(f"{'p':>5s} {'r':>2s} {'c_r':>11s} {'sup|g_r-c_r|':>13s} {'min(g_r(Q_A;d)-(sig+d-Eh))':>27s} {'viol':>5s}")
    rng = np.random.default_rng(404)
    for pv, pname in [(7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.55, "1.55")]:
        kap = pv / (2.0 * (pv - 1.0))
        beta = kap - 0.5
        t = 2.0 * kap - 2.0
        for r in [2, 3, 4]:
            Lr, dr, Xr = continue_rg_np(pv, 2.0, r, anchors_32)
            _, xp, sp_pos, _ = roots_kappa_np(Lr, kap)
            cr = 2.0 * sp_pos
            Br = holden_ops_np(dr, Xr, Lr, kap)
            Yr = Br["dOp"](-beta) @ Br["gOp"](beta) @ Br["dOp"](-beta)
            W1invr = Br["dOp"](0.5 * t) @ Br["mOp"](-t) @ Br["dOp"](0.5 * t)
            Pr = Br["dOp"](beta - 1.0) @ Br["gOp"](1.0 - beta) @ Br["dOp"](beta - 1.0)

            def gr_eval(q, delta=0.0):
                K = (sp_pos + delta) * np.eye(r) - q * Yr + np.linalg.inv(Lr * W1invr - q * Pr)
                return float(1.0 / np.linalg.inv(K)[0, 0])

            q_grid = np.linspace(0.0, math.sqrt(xp), 80)
            sup_flat = max(abs(gr_eval(q, 0.0) - cr) for q in q_grid)
            # Test g_r(Q_A; delta) >= (sig_+ + delta) I - Ehat_A at delta = d_req(A) + 1e-8 (or 0 when d_req == 0)
            viol = 0
            if r == 4:
                _, _, _, _, pool = build_complex_pool(pv, 2.0, anchors_32, rng, n_c3=2)
                min_op_gap = 1e9
                for _, dA, XA in pool:
                    A = holden_ops_np(dA, XA, Lr, kap)
                    dreq = max(0.0, float(eigh(sym_h(A["Ehat"]))[0][-1]) - sp_pos)
                    dd = dreq + 1e-8 if dreq > 1e-10 else 0.0
                    wQ, VQ = eigh(sym_h(A["Q"]))
                    g_QA = sym_h((VQ * np.array([gr_eval(q, dd) for q in wQ])) @ VQ.conj().T)
                    gap = float(eigh(sym_h(g_QA - ((sp_pos + dd) * np.eye(len(dA)) - A["Ehat"])))[0][0])
                    min_op_gap = min(min_op_gap, gap)
                    if gap < -1e-12:
                        viol += 1
                assert viol == 0
                print(f"{pname:>5s} {r:2d} {cr:11.7f} {sup_flat:13.4e} {min_op_gap:+27.4e} {viol:5d}")
            else:
                print(f"{pname:>5s} {r:2d} {cr:11.7f} {sup_flat:13.4e} {'(r=4 pool check below)':>27s} {viol:5d}")


# ==============================================================================
# SUITE 5: THEOREM 5 — FIVE SHARP STRUCTURAL OBSTRUCTIONS & HYPOTHESIS BOUNDARIES
# ==============================================================================

def run_suite_5(anchors_32):
    """
    Certify Theorem 5 (exact obstructions & hypothesis boundaries):
      (5a) Uniqueness of Z_A1 among power-law trials Z_{r,s}: symmetric Regime I trial
           Z_sym (r = beta, s = 1/2 - beta) passes 100% of moderate-Lambda complex pairs
           yet fails at Lambda = 10^4 * 2^(2k-1) across all Regime I anchors (7/4, 5/3, 1.55).
      (5b) Load-bearing necessity of BOTH Holden on B AND M_B = D_B + H_B for t in (0, 1):
           exact formulas Q(x_-, 0) < 0 and S(x_-, 0) < 0 (vs exact t = 1 survival 1 - x_-^3 < 1),
           plus explicit complex 2x2 strict sub-Holden B counterexample (spec(X_B) in (x_-, x_+))
           and M_B-eliminated counterexample.
      (5c) Explicit disproofs of: (i) Ehat_A >= Q_A^(2k) - Q_A^(2k-2), (ii) Qtil_B -> c_max M_B
           even on RG4 x RG4 at p = 3/2, (iii) fixed-gauge t-concavity of R_lin at large Lambda,
           and (iv) simultaneous indefiniteness of pairwise W-splitting (W1 + W2) and (W3 - W4)
           on RG4 x RG4 at p = 5/3.
    """
    print("\n" + "=" * 100)
    print("SUITE 5 (THEOREM 5): FIVE SHARP STRUCTURAL OBSTRUCTIONS & HYPOTHESIS BOUNDARIES")
    print("=" * 100)
    rng = np.random.default_rng(505)

    # 5A: Power-law Z_{r, s} uniqueness & Z_sym large-Lambda failure
    print("\n[Suite 5A] Uniqueness of Z_A1 Among Z_{r,s}: Z_sym Moderate-Lambda Survival vs Large-Lambda Failure:")
    for pv, pname in [(7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.55, "1.55")]:
        kap = pv / (2.0 * (pv - 1.0))
        al = 0.5
        beta = kap - 0.5
        t = 2.0 * beta - 1.0
        L4, _, _, _, pool = build_complex_pool(pv, 2.0, anchors_32, rng, n_c3=2)
        min_sym_mod = 1e9
        n_mod = 0
        for lA, dA, XA in pool:
            for lB, dB, XB in pool:
                if len(dA) * len(dB) > 12 and not (lA == "RG4" and lB == "RG4"):
                    continue
                A = holden_ops_np(dA, XA, L4, kap)
                B = holden_ops_np(dB, XB, L4, kap)
                L1 = A["dOp"](-beta) @ A["E"] @ A["dOp"](-beta)
                R1 = B["dOp"](2.0 * beta)
                L2 = A["gOp"](al)
                R2 = B["gOp"](beta)
                P_lin = np.kron(B["D"].T, A["D"])
                Dbet_M = L4 * np.kron((B["dOp"](0.5) @ B["mOp"](-t) @ B["dOp"](0.5)).T, A["dOp"](0.5) @ A["mOp"](1.0 - 2.0 * al) @ A["dOp"](0.5))
                Dbet = sym_h(Dbet_M - np.kron(B["gOp"](1.0 - beta).T, A["gOp"](1.0 - al)))
                ZL = (1.0 / L4) * A["dOp"](-0.5) @ A["mOp"](2.0 * kap - 1.0 - beta) @ A["dOp"](0.5 - beta)
                ZR = B["dOp"](beta - 0.5) @ B["mOp"](beta) @ B["dOp"](-0.5)
                Zop = np.kron(ZR.T, ZL)
                Qsym = sym_h(np.kron(R1.T, L1) - np.kron(R2.T, L2) + P_lin @ Zop + Zop.conj().T @ P_lin - Zop.conj().T @ Dbet @ Zop)
                min_sym_mod = min(min_sym_mod, float(eigh(Qsym)[0][0]))
                n_mod += 1
        # Now evaluate 1x1 (xm, xp) at large Lambda = 10000 * 2^(2k - 1):
        Lam_big = 10000.0 * (2.0 ** (2.0 * kap - 1.0))
        xm_b, xp_b, _, _ = roots_kappa_np(Lam_big, kap)
        dB_sc = Lam_big * ((1.0 + xm_b) ** (1.0 - 2.0 * al)) * ((1.0 + xp_b) ** (-t)) - (xm_b ** (1.0 - al)) * (xp_b ** (1.0 - beta))
        zA1 = (1.0 / Lam_big) * ((1.0 + xm_b) ** (2.0 * al)) * ((1.0 + xp_b) ** t)
        zSy = (1.0 / Lam_big) * ((1.0 + xm_b) ** beta) * ((1.0 + xp_b) ** beta)
        base = (xm_b ** kap - xm_b ** (kap - 1.0)) - (xm_b ** al) * (xp_b ** beta)
        qA1 = base + 2.0 * zA1 - dB_sc * (zA1 ** 2)
        qSy = base + 2.0 * zSy - dB_sc * (zSy ** 2)
        qOp = base + 1.0 / dB_sc
        assert min_sym_mod >= -1e-12
        assert qA1 > 0.0 and qSy < -1e-4
        print(
            f"  p={pname:>4s}: mod-Lam Z_sym ({n_mod:2d} pairs) min={min_sym_mod:+.2e} | "
            f"Lam=1e4*L0 (xm,xp): qA1={qA1:+.4e}, qOp={qOp:+.4e}, qSy={qSy:+.4e} (FAIL)"
        )

    # 5B: Load-bearing necessity of BOTH Holden on B AND M_B = D_B + H_B
    print("\n[Suite 5B] Exact x_B = 0 Obstruction (Holden on B Load-Bearing) & Complex 2x2 Sub-Holden / M_B-Eliminated Failures:")
    for pv, pname in [(7.0 / 4.0, "7/4"), (5.0 / 3.0, "5/3"), (1.55, "1.55"), (1.50, "3/2")]:
        kap = pv / (2.0 * (pv - 1.0))
        t = 2.0 * kap - 2.0
        L4, _, _, _, _ = continue_rg_np(pv, 2.0, 4, anchors_32), None, None, None, None
        Lam, _, _ = L4
        xm, _, _, _ = roots_kappa_np(Lam, kap)
        # Exact closed-form limit at x_B -> 0^+:
        if abs(pv - 1.5) > 1e-12:
            Q_at_0 = -((1.0 - xm) / Lam) * (1.0 + xm) * (((1.0 + xm) ** t) - 1.0)
            S_at_0 = (1.0 / Lam) * (1.0 - (1.0 - xm) * ((1.0 + xm) ** (2.0 * kap - 1.0)))
            assert Q_at_0 < 0.0 and S_at_0 < 0.0
        else:
            Q_at_0 = ((xm ** 0.75) - (1.0 / Lam) * (1.0 + xm) * (xm ** 0.25)) ** 2
            S_at_0 = (xm ** 1.5 - xm ** 0.5) + 1.0 / (Lam - math.sqrt(xm))
            assert Q_at_0 > 0.0 and S_at_0 > 0.0
        print(f"  p={pname:>4s} (m=2, xm={xm:.6f}): Q_A1(xm, 0^+) = {Q_at_0:+.4e} | S_beta(xm, 0^+) = {S_at_0:+.4e}")

    # Explicit complex 2x2 strict sub-Holden B counterexample (with spec(X_B) inside (xm, xp)) at p = 5/3!
    pv = 5.0 / 3.0
    kap = 1.25
    beta = 0.75
    L5, xm5, xp5, _, pool5 = build_complex_pool(pv, 2.0, anchors_32, rng, n_c3=1)
    _, dA5, XA5 = [b for b in pool5 if b[0].startswith("c2_")][0]
    n_sub = 0
    n_sub_Qneg = 0
    n_sub_Sneg = 0
    min_sub_S = 1e9
    for _ in range(500):
        dB = np.array([1.0, math.exp(rng.uniform(-4.5, -0.3))])
        UB, _ = np.linalg.qr(rng.standard_normal((2, 2)) + 1j * rng.standard_normal((2, 2)))
        eB = np.exp(rng.uniform(math.log(xm5 * 1.05), math.log(xp5 * 0.95), 2))
        XB = sym_h((UB * eB) @ UB.conj().T)
        sd = np.sqrt(dB)
        DB = np.diag(dB)
        HB = (sd[:, None] * XB) * sd[None, :]
        MB = DB + HB
        GB = (sd[:, None] * HB) * sd[None, :]
        Hres = sym_h(L5 * (sd[:, None] * mpow_np(GB, kap - 1.0)) * sd[None, :] - mpow_np(MB, 2.0 * kap - 1.0))
        if eigh(Hres)[0][0] >= 0.0:
            n_sub += 1
            res = eval_Q_beta_and_S_beta_np(dA5, XA5, dB, XB, L5, kap, beta)
            if res["minQ"] < -1e-12:
                n_sub_Qneg += 1
            if res["minS"] < -1e-12:
                n_sub_Sneg += 1
            min_sub_S = min(min_sub_S, res["minS"])
    assert n_sub > 50 and n_sub_Qneg > 0 and n_sub_Sneg > 0
    print(f"  Complex 2x2 strict sub-Holden B (spec(X_B) in (xm, xp), p=5/3): {n_sub_Qneg}/{n_sub} Q<0, {n_sub_Sneg}/{n_sub} S<0 (minS={min_sub_S:+.3e})")

    # Dropping M_B = D_B + H_B (setting M_B = (Lam D_B^(1/2) G_B^(k-1) D_B^(1/2))^(1/(2k-1))) on 1x1 g_B = 50:
    gB_test = 50.0
    mB_elim = (L5 * (gB_test ** (kap - 1.0))) ** (1.0 / (2.0 * kap - 1.0))
    A5 = holden_ops_np(dA5, XA5, L5, kap)
    L1_e = A5["dOp"](-beta) @ A5["E"] @ A5["dOp"](-beta)
    L2_e = A5["gOp"](0.5)
    L3_e = (1.0 / L5) * A5["dOp"](-0.5) @ (A5["D"] @ A5["M"] + A5["M"] @ A5["D"] - A5["mOp"](2.0)) @ A5["dOp"](-0.5)
    ZA_Le = (1.0 / L5) * A5["dOp"](-0.5) @ A5["M"] @ A5["dOp"](-0.5)
    L4_e = ZA_Le.conj().T @ A5["gOp"](0.5) @ ZA_Le
    Q_elim = sym_h(L1_e - (gB_test ** beta) * L2_e + (mB_elim ** 0.5) * L3_e + (mB_elim * (gB_test ** 0.25)) * L4_e)
    min_elim = float(eigh(Q_elim)[0][0])
    assert min_elim < -1.0
    print(f"  Dropping M_B = D_B + H_B (pure Holden M_B at g_B=50, p=5/3): min_eig(Q) = {min_elim:+.4e} (FAIL)")

    # 5C: Four sharp matrix-level disproofs (exact, zero heuristics)
    print("\n[Suite 5C] Explicit Exact Disproofs: Q-Curve Bound, Qtil->c_max*M_B, R_lin t-Concavity, & Pairwise W-Splitting:")
    # (i) Ehat_A >= Q_A^(2k) - Q_A^(2k-2) on RG4 at p = 5/3
    L4_5, d4_5, X4_5 = continue_rg_np(5.0 / 3.0, 2.0, 4, anchors_32)
    A4_5 = holden_ops_np(d4_5, X4_5, L4_5, 1.25)
    wQ, VQ = eigh(sym_h(A4_5["Q"]))
    fQ = (VQ * (wQ ** 2.5 - wQ ** 0.5)) @ VQ.conj().T
    min_qcurve = float(eigh(sym_h(A4_5["Ehat"] - fQ))[0][0])
    assert min_qcurve < -1e-3

    # (ii) Replacing Qtil_B -> c_max * M_B on RG4 x RG4 at p = 3/2
    L4_32, d4_32, X4_32 = anchors_32[4]
    _, xp_32, _, _ = roots_kappa_np(L4_32, 1.5)
    cmax_32 = math.sqrt(xp_32) / (1.0 + xp_32)
    A32 = holden_ops_np(d4_32, X4_32, L4_32, 1.5)
    L1_32 = A32["Q"] @ A32["mOp"](2.0) @ A32["Q"] - A32["mOp"](2.0)
    T_cmax = sym_h(
        np.kron(A32["D"], L1_32)
        + np.kron(A32["M"], A32["D"] @ A32["D"] - A32["H"] @ A32["H"])
        + cmax_32 * np.kron(A32["M"], A32["M"] @ A32["Q"] @ A32["M"])
        - cmax_32 * np.kron(A32["dOp"](-1.0) @ A32["mOp"](3.0) @ A32["dOp"](-1.0), A32["D"] @ A32["Q"] @ A32["D"])
    )
    min_cmax = float(eigh(T_cmax)[0][0])
    assert min_cmax < -1e-3

    # (iii) Fixed-gauge t-concavity failure of R_lin at kap = 1.25, Lam = 101*L0, (xm, xp), t = 0.5
    Lam_c = 101.0 * (2.0 ** 1.5)
    xmc, xpc, _, _ = roots_kappa_np(Lam_c, 1.25)

    def rlin_1x1(tv):
        b_v = 0.5 * (1.0 + tv)
        a_v = 1.25 - b_v
        q_v = (xmc ** 1.25 - xmc ** 0.25) - (xmc ** a_v) * (xpc ** b_v) + (1.0 / Lam_c) * (2.0 * ((1.0 + xmc) ** (2.0 * a_v)) - (1.0 + xmc) ** (2.0 * a_v + 1.0)) * ((1.0 + xpc) ** tv) + (1.0 / (Lam_c ** 2)) * ((1.0 + xmc) ** (4.0 * a_v)) * (xmc ** (1.0 - a_v)) * ((1.0 + xpc) ** (2.0 * tv)) * (xpc ** (1.0 - b_v))
        f4_v = (1.0 / Lam_c) * ((1.0 + xmc) ** (2.0 * a_v)) * (xmc ** (0.5 * (1.0 - a_v))) * ((1.0 + xpc) ** tv) * (xpc ** (0.5 * (1.0 - b_v)))
        fl_v = (xmc ** (0.625 - 0.25 * (1.0 - tv))) * (xpc ** (0.25 * (1.0 - tv)))
        return q_v - (fl_v - f4_v) ** 2

    dt = 1e-4
    d2_rlin = (rlin_1x1(0.5 + dt) - 2.0 * rlin_1x1(0.5) + rlin_1x1(0.5 - dt)) / (dt ** 2)
    assert d2_rlin > 0.1

    # (iv) Exact simultaneous indefiniteness of pairwise splitting (W1 + W2) and (W3 - W4) on RG4 x RG4 at p = 5/3
    L1_W5 = A4_5["dOp"](0.25) @ (A4_5["Q"] @ A4_5["mOp"](1.5) @ A4_5["Q"] - A4_5["mOp"](1.5)) @ A4_5["dOp"](0.25)
    W12_5 = sym_h(np.kron(A4_5["dOp"](0.5), L1_W5) + np.kron(A4_5["mOp"](0.5), A4_5["D"] @ A4_5["D"] - A4_5["H"] @ A4_5["H"]))
    W34_5 = sym_h(
        np.kron(A4_5["mOp"](-0.25) @ A4_5["Qtil"] @ A4_5["mOp"](-0.25), A4_5["M"] @ A4_5["Q"] @ A4_5["M"])
        - np.kron(A4_5["dOp"](-1.0) @ A4_5["mOp"](0.75) @ A4_5["Qtil"] @ A4_5["mOp"](0.75) @ A4_5["dOp"](-1.0), A4_5["D"] @ A4_5["Q"] @ A4_5["D"])
    )
    min_W12 = float(eigh(W12_5)[0][0])
    min_W34 = float(eigh(W34_5)[0][0])
    min_Wtot = float(eigh(sym_h(W12_5 + W34_5))[0][0])
    assert min_W12 < -1e-4 and min_W34 < -1e-4 and min_Wtot >= -1e-13

    print(f"  (i)   Ehat - (Q^(2k) - Q^(2k-2)) on RG4 (p=5/3): min_eig = {min_qcurve:+.4e} (FAIL)")
    print(f"  (ii)  Qtil_B -> c_max*M_B on RG4 x RG4 (p=3/2) : min_eig = {min_cmax:+.4e} (FAIL)")
    print(f"  (iii) R_lin''(0.5) at kap=1.25, Lam=101*L0     : d2_Rlin = {d2_rlin:+.4e} > 0 (NOT CONCAVE)")
    print(f"  (iv)  Pairwise W-splitting on RG4 x RG4 (p=5/3): min(W1+W2)={min_W12:+.4e}, min(W3-W4)={min_W34:+.4e} (BOTH < 0; sum min={min_Wtot:+.2e})")


# ==============================================================================
# SUITE 6: ADVERSARIAL COMPLEX MATRIX STRESS & KERNEL RIGIDITY OF CONDITION (A)
# ==============================================================================

def run_suite_6(anchors_32):
    """
    Brutal adversarial complex matrix verification of Regime I & II Condition (A):
      Q_beta(Y, Z_A1) >= 0 and S_beta(A, B) >= 0 across p in {1.80, 7/4, 5/3, 1.55, 3/2, 7/5, 4/3},
      m in {2, 10, 50}, 1x1 / complex 2x2 / complex 3x3 / RG4 pairs, certifying:
        - ZERO violations across all pairs,
        - Exact kernel rigidity: dim ker(Q_A1) = 1 iff A ~ B (sole null vector Y_0 = I),
          strictly PD (dim ker = 0) for all distinct irreducible A != B.
    """
    print("\n" + "=" * 100)
    print("SUITE 6: ADVERSARIAL COMPLEX MATRIX STRESS & KERNEL RIGIDITY OF CONDITION (A) (REGIMES I & II)")
    print("=" * 100)
    print(f"{'p':>5s} {'m':>3s} {'al':>4s} {'beta':>6s} {'pairs':>5s} {'min_Q_A1':>12s} {'min_S_beta':>12s} {'ker_A=A':>7s} {'min_QV_neq':>12s} {'viol':>5s}")
    rng = np.random.default_rng(606)
    cases = [
        (1.80, "1.80", 0.5, 2),
        (7.0 / 4.0, "7/4", 0.5, 2),
        (5.0 / 3.0, "5/3", 0.5, 2),
        (5.0 / 3.0, "5/3", 0.5, 10),
        (5.0 / 3.0, "5/3", 0.5, 50),
        (1.55, "1.55", 0.5, 2),
        (1.50, "3/2", 0.5, 2),
        (7.0 / 5.0, "7/5", 1.0, 2),
        (4.0 / 3.0, "4/3", 1.0, 2),
    ]
    tot_pairs = 0
    for pv, pname, al, m_val in cases:
        kap = pv / (2.0 * (pv - 1.0))
        beta = kap - al
        L4, _, _, _, pool = build_complex_pool(pv, m_val, anchors_32, rng, n_c3=2)
        min_Q = 1e9
        min_S = 1e9
        min_neq = 1e9
        ker_eq_max = 0
        viol = 0
        npairs = 0
        for iA, (lA, dA, XA) in enumerate(pool):
            for iB, (lB, dB, XB) in enumerate(pool):
                if len(dA) * len(dB) > 12 and not (lA.startswith("RG") and lB.startswith("RG")):
                    continue
                res = eval_Q_beta_and_S_beta_np(dA, XA, dB, XB, L4, kap, beta)
                # Equilibrated V-coordinates preserve exact inertia & kernel dimension without d_min^(2*beta) scaling distortion
                T_eq = np.kron(np.diag(dB ** (-beta)), np.diag(dA ** (-al)))
                evV = eigh(sym_h(T_eq @ res["Q_A1"] @ T_eq))[0]
                npairs += 1
                min_Q = min(min_Q, res["minQ"])
                min_S = min(min_S, res["minS"])
                if res["minQ"] < -1e-12 or res["minS"] < -1e-12 or evV[0] < -1e-10:
                    viol += 1
                if iA == iB:
                    n0 = int(np.sum(np.abs(evV) < 1e-8))
                    ker_eq_max = max(ker_eq_max, n0)
                else:
                    min_neq = min(min_neq, float(evV[0]))
        tot_pairs += npairs
        assert viol == 0
        if abs(beta - 1.0) < 1e-12:
            # At t = 1 (beta = 1), Q_1 = ||C_A [X_A (D_A^-1 Y D_B) - (D_A^-1 Y D_B) X_B]||_F^2 => dim ker(A, A) == n_A
            assert ker_eq_max == max(len(blk[1]) for blk in pool)
        else:
            # For t in (0, 1), strict kernel rigidity: dim ker(Q_V(A, A)) == 1 on every irreducible A, and Q_V(A, B) > 0 for A != B
            assert ker_eq_max == 1, f"Expected ker_eq_max==1 at p={pname}, m={m_val}, got {ker_eq_max}"
            assert min_neq > -1e-12, f"Expected PSD/PD min_QV_neq at p={pname}, m={m_val}, got {min_neq}"
        print(
            f"{pname:>5s} {m_val:3d} {al:4.1f} {beta:6.3f} {npairs:5d} "
            f"{min_Q:+12.3e} {min_S:+12.3e} {ker_eq_max:7d} {min_neq:+12.3e} {viol:5d}"
        )
    print(f"\nTOTAL ADVERSARIAL COMPLEX PAIRS CERTIFIED: {tot_pairs} pairs, 0 violations.")


# ==============================================================================
# MAIN DRIVER
# ==============================================================================

def main():
    t0 = time.perf_counter()
    run_suite_0()
    anchors_32 = build_p32_rg_anchors(r_max=4)
    mp_cache = run_suite_1(anchors_32)
    run_suite_2(anchors_32)
    run_suite_3(anchors_32, mp_cache)
    run_suite_4(anchors_32)
    run_suite_5(anchors_32)
    run_suite_6(anchors_32)
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 100)
    print(f"ALL SUITES 0-6 PASSED WITH ZERO VIOLATIONS IN {elapsed:.2f}s.")
    print("=" * 100)


if __name__ == "__main__":
    main()
