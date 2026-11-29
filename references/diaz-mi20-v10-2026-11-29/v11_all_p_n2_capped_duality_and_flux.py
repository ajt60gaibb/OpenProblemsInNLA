#!/usr/bin/env python3
"""MI-20 V11 Track 4: Unconditional global complex n = 2 capped duality across ALL p in [4/3, 2) and n >= 3 Zero-Bargmann-Flux evidence.

Self-contained (stdlib + numpy + scipy + mpmath + sympy). Suites:
  Suite 0: static AST self-audit (0 unused imports / locals / args, 0 forbidden references).
  Suite 1: Theorem A1 -- exact closed forms of Q_M, Q_G, alpha_M, alpha_G; symbolic-kappa SymPy proof of the
           Q-ODEs; 60-dps checks at 4 irrational kappa; exact dB/dtau identity (generic and at B = 0).
  Suite 1D: Theorem A0 (Verified Theorem 4 of #460) -- Jensen identities, symbolic kappa: Delta alpha > 0 on (1, 2].
  Suite 1E: Lemma A3 -- exact small-scale expansion of the Lambda-free fold locus (symbolic kappa) and the
           threshold Lambda_* < 2^(2k-1).
  Suite 1F: Theorem A4 (Category II, exact SymPy + zero-float mpmath.iv) -- unconditional fold transversality
           dB/dtau|_{B=0} < 0 across ALL kappa in (1, 2] (ALL p in [4/3, 2)) and ALL Lambda > 2^(2k-1), closing
           global complex n = 2 capped duality max R_p^cap = R_p^cap(RG_2) > R_p^cap(RG_1) with 0 remaining boxes.
  Suite 2: Category III -- fixed-Lambda arch scans over kappa in [1.05, 5] and Lambda/2^(2k-1) in [1.02, 1000]:
           unique transversal fold and strict monotonicity of g = dP/dalpha - dQ.
  Suite 2B: Category III -- Lambda-free fold locus over 14 kappa in (1, 2] x 25 scales: one branch, J < 0,
           Lambda_fold strictly increasing.
  Suite 3: Category III -- RG-seeded complex 3x3 / 4x4 Holden blocks: triangle Bargmann fluxes and the
           gauge-reduced flux Jacobian at fully connected real 4x4 blocks.
  Suite 3B: Category III -- distinct real Holden solutions per fixed D, all vs irreducible (correction of #465).
  Suite 4: Obstruction -- the pair-current identity behind the 3x3 flux theorem is exactly anti-aligned for
           n = 3 but not anti-aligned off the Holden manifold for n >= 4.
Core RG / Holden float64 primitives are reproduced verbatim from the signed-off V10 decisive-tests engine.
"""

import ast
from concurrent.futures import ProcessPoolExecutor
import math
import os
import time
from itertools import combinations

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares
import mpmath as mp
import sympy as sp


# ==============================================================================
# Core float64 scalar, Daleckii-Krein, RG continuation and Holden primitives
# ==============================================================================

def roots_kappa_np(Lam, kap):
    """Return exact scalar Holden roots x_- < (kap-1)/kap < x_+, sig_- = E(x_-), and sig_+ = E(x_+)."""
    t0 = math.log((kap - 1.0) / kap)
    logL = math.log(Lam)

    def f(t):
        return (2.0 * kap - 1.0) * float(np.logaddexp(0.0, t)) - (kap - 1.0) * t - logL

    t_lo = t0 - 1.0
    while f(t_lo) < 0.0:
        t_lo -= 20.0
    t_hi = t0 + 1.0
    while f(t_hi) < 0.0:
        t_hi += 20.0
    xm = math.exp(float(brentq(f, t_lo, t0, xtol=1e-15, rtol=1e-15)))
    xp = math.exp(float(brentq(f, t0, t_hi, xtol=1e-15, rtol=1e-15)))
    sm = (xm ** (kap - 1.0)) * (xm - 1.0)
    sp = (xp ** (kap - 1.0)) * (xp - 1.0)
    return xm, xp, sm, sp


def scalar_1x1_np(kap, m):
    """Exact 1x1 critical multiplier Lambda_{1x1}(kap, m) where sig_+ + (m-1)*sig_- = 0."""
    L0 = 2.0 ** (2.0 * kap - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m) + 4.0)
    while roots_kappa_np(hi, kap)[3] + (m - 1.0) * roots_kappa_np(hi, kap)[2] < 0.0:
        hi *= 2.0
    return float(brentq(
        lambda L: roots_kappa_np(L, kap)[3] + (m - 1.0) * roots_kappa_np(L, kap)[2],
        L0 + 1e-12,
        hi,
        xtol=1e-15,
        rtol=1e-15,
    ))


def matpow_and_eig_np(A, alpha):
    """Symmetric/Hermitian matrix power A^alpha via eigh."""
    Ah = 0.5 * (A + A.conj().T)
    w, V = eigh(Ah)
    if float(w[0]) <= 1e-300:
        raise ValueError(f"Non-positive eigenvalue {w[0]:.3e}")
    Ap = (V * (w ** alpha)) @ V.conj().T
    return 0.5 * (Ap + Ap.conj().T), w, V


def dk_divdiff_np(w, alpha):
    """Exact Daleckii-Krein divided-difference matrix L_{ij} = (w_i^a - w_j^a)/(w_i - w_j)."""
    wp = w ** alpha
    diff_w = w[:, None] - w[None, :]
    diff_wp = wp[:, None] - wp[None, :]
    diag_val = alpha * (w ** (alpha - 1.0))
    close = np.abs(diff_w) < 1e-12 * np.maximum(w[:, None], w[None, :])
    safe_dw = np.where(close, 1.0, diff_w)
    return np.where(close, 0.5 * (diag_val[:, None] + diag_val[None, :]), diff_wp / safe_dw)


def dk_exp_divdiff_np(w):
    """Exact Daleckii-Krein divided-difference matrix for exp(S)."""
    ew = np.exp(w)
    diff_w = w[:, None] - w[None, :]
    avg = 0.5 * (w[:, None] + w[None, :])
    small = np.abs(diff_w) < 1e-4
    safe_dw = np.where(small, 1.0, diff_w)
    return np.where(small, np.exp(avg) * (1.0 + (diff_w * diff_w) / 24.0), (ew[:, None] - ew[None, :]) / safe_dw)


def solve_rg_dk_ls_np(p_val, m_val, r, L_init, d_init, X_init, max_nfev=120):
    """Exact Daleckii-Krein LM solver for rank-r symmetric RG block (Lam, d, X)."""
    kap = p_val / (2.0 * (p_val - 1.0))
    L0 = 2.0 ** (2.0 * kap - 1.0)
    wS0, VS0 = eigh(0.5 * (X_init + X_init.T))
    S0 = (VS0 * np.log(np.maximum(wS0, 1e-18))) @ VS0.T
    triu = np.triu_indices(r)
    m_sym = len(triu[0])
    E_basis = []
    for a in range(m_sym):
        i, j = int(triu[0][a]), int(triu[1][a])
        Em = np.zeros((r, r))
        Em[i, j] = 1.0
        Em[j, i] = 1.0
        E_basis.append(Em)
    x0 = np.concatenate([[math.log(max(L_init - L0, 1e-14))], np.log(d_init[1:]), S0[triu]])
    n_tot = 2 * m_sym
    n_var = r + m_sym
    cache = {}

    def eval_both(x):
        key = x.tobytes()
        if key in cache:
            return cache[key]
        uL = float(np.clip(x[0], -45.0, 25.0))
        dL_duL = math.exp(uL)
        L = L0 + dL_duL
        d = np.exp(np.concatenate([[0.0], np.clip(x[1:r], -60.0, 5.0)]))
        S = np.zeros((r, r))
        S[triu] = np.clip(x[r:], -32.0, 12.0)
        S = S + S.T - np.diag(np.diag(S))
        wS, VS = eigh(S)
        X = (VS * np.exp(wS)) @ VS.T
        sd = np.sqrt(d)
        D = np.diag(d)
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        try:
            Mpow, wM, VM = matpow_and_eig_np(M, 2.0 * kap - 1.0)
            Gkm1, wG, VG = matpow_and_eig_np(G, kap - 1.0)
            _, xp, _, sp = roots_kappa_np(L, kap)
        except Exception:
            out = (np.full(n_tot, 1e4), np.zeros((n_tot, n_var)), L, d, X, 1e4)
            cache.clear()
            cache[key] = out
            return out

        dL_dxp = L * ((2.0 * kap - 1.0) / (1.0 + xp) - (kap - 1.0) / xp)
        dsp_dL = ((xp ** (kap - 2.0)) * (kap * xp - (kap - 1.0))) / dL_dxp
        Gk = (VG * (wG ** kap)) @ VG.T
        Ds = d ** (-kap + 0.5)
        D1mk = d ** (1.0 - kap)
        Dmk = d ** (-kap)
        A_M = (Ds[:, None] * Mpow) * Ds[None, :]
        Z = (D1mk[:, None] * Gkm1) * D1mk[None, :]
        A_G = (Dmk[:, None] * Gk) * Dmk[None, :]
        R1 = A_M - L * Z
        Ehat = A_G - Z
        targ = np.diag(np.concatenate([[-sp / (m_val - 1.0)], np.full(r - 1, sp)]))
        R2 = Ehat - targ
        f = np.concatenate([R1[triu], R2[triu]])

        J = np.zeros((n_tot, n_var))
        dtarg_duL = np.diag(np.concatenate([[-dsp_dL / (m_val - 1.0)], np.full(r - 1, dsp_dL)])) * dL_duL
        J[:m_sym, 0] = -Z[triu] * dL_duL
        J[m_sym:, 0] = -dtarg_duL[triu]

        LM = dk_divdiff_np(wM, 2.0 * kap - 1.0)
        LGkm1 = dk_divdiff_np(wG, kap - 1.0)
        LGk = dk_divdiff_np(wG, kap)
        Lexp = dk_exp_divdiff_np(wS)

        for k in range(1, r):
            dH = np.zeros((r, r))
            dH[k, :] += 0.5 * H[k, :]
            dH[:, k] += 0.5 * H[:, k]
            dM = dH.copy()
            dM[k, k] += d[k]
            dG = np.zeros((r, r))
            dG[k, :] += G[k, :]
            dG[:, k] += G[:, k]
            dMpow = VM @ (LM * (VM.T @ dM @ VM)) @ VM.T
            dGkm1 = VG @ (LGkm1 * (VG.T @ dG @ VG)) @ VG.T
            dGk = VG @ (LGk * (VG.T @ dG @ VG)) @ VG.T
            dAM = (Ds[:, None] * dMpow) * Ds[None, :]
            dAM[k, :] += (-kap + 0.5) * A_M[k, :]
            dAM[:, k] += (-kap + 0.5) * A_M[:, k]
            dZ = (D1mk[:, None] * dGkm1) * D1mk[None, :]
            dZ[k, :] += (1.0 - kap) * Z[k, :]
            dZ[:, k] += (1.0 - kap) * Z[:, k]
            dAG = (Dmk[:, None] * dGk) * Dmk[None, :]
            dAG[k, :] += (-kap) * A_G[k, :]
            dAG[:, k] += (-kap) * A_G[:, k]
            J[:m_sym, k] = (dAM - L * dZ)[triu]
            J[m_sym:, k] = (dAG - dZ)[triu]

        for a in range(m_sym):
            dX = VS @ (Lexp * (VS.T @ E_basis[a] @ VS)) @ VS.T
            dH = (sd[:, None] * dX) * sd[None, :]
            dG = (d[:, None] * dX) * d[None, :]
            dMpow = VM @ (LM * (VM.T @ dH @ VM)) @ VM.T
            dGkm1 = VG @ (LGkm1 * (VG.T @ dG @ VG)) @ VG.T
            dGk = VG @ (LGk * (VG.T @ dG @ VG)) @ VG.T
            dZ = (D1mk[:, None] * dGkm1) * D1mk[None, :]
            J[:m_sym, r + a] = ((Ds[:, None] * dMpow) * Ds[None, :] - L * dZ)[triu]
            J[m_sym:, r + a] = ((Dmk[:, None] * dGk) * Dmk[None, :] - dZ)[triu]

        off_e = float(np.linalg.norm(R2 - np.diag(np.diag(R2))))
        cache.clear()
        cache[key] = (f, J, L, d, X, off_e)
        return cache[key]

    sol = least_squares(
        lambda x: eval_both(x)[0],
        x0,
        jac=lambda x: eval_both(x)[1],
        method="lm",
        xtol=1e-14,
        ftol=1e-14,
        gtol=1e-14,
        max_nfev=max_nfev,
    )
    f, _, L, d, X, oe = eval_both(sol.x)
    return L, d, X, float(np.linalg.norm(f)), oe


def build_p32_anchors_np(r_max):
    """Build exact float64 rank-2..r_max RG blocks at p = 3/2, m = 2 via Toeplitz shift."""
    L1 = scalar_1x1_np(1.5, 2)
    xm1, _, _, _ = roots_kappa_np(L1, 1.5)
    L = L1 + 5e-4
    d = np.array([1.0, 0.075])
    Q = np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]])
    H = Q @ np.diag(d) @ Q
    X = (d ** (-0.5))[:, None] * H * (d ** (-0.5))[None, :]
    L, d, X, err, oe = solve_rg_dk_ls_np(1.5, 2, 2, L, d, X)
    assert err < 1e-12 and oe < 1e-12
    out = {2: (L, d, X)}
    for rk in range(3, r_max + 1):
        ratio = d[-1] / d[-2]
        dn = np.concatenate([d, [d[-1] * min(0.8, ratio * 1.2)]])
        sd = np.sqrt(d)
        H = (sd[:, None] * X) * sd[None, :]
        G = (sd[:, None] * H) * sd[None, :]
        Gh, _, _ = matpow_and_eig_np(G, 0.5)
        Q = (d ** (-0.5))[:, None] * Gh * (d ** (-0.5))[None, :]
        _, xp, _, _ = roots_kappa_np(L, 1.5)
        Qn = np.zeros((rk, rk))
        Qn[:rk - 1, :rk - 1] = Q
        Qn[rk - 1, rk - 1] = Q[-1, -1] + 0.04 * (math.sqrt(xp) - Q[-1, -1])
        if rk == 3:
            Qn[1, 2] = Q[0, 1] * 1.5
            Qn[0, 2] = Q[0, 1] * 0.08
        else:
            Qn[rk - 2, rk - 1] = Q[rk - 3, rk - 2] * 1.06
            for j in range(rk - 2):
                if j > 0:
                    Qn[j, rk - 1] = Q[j - 1, rk - 2] * 1.05
                else:
                    Qn[0, rk - 1] = Q[0, rk - 2] * abs(Q[0, rk - 2] / Q[1, rk - 2])
        Qn[rk - 1, :rk - 1] = Qn[:rk - 1, rk - 1]
        Hn = Qn @ np.diag(dn) @ Qn
        Xn = (dn ** (-0.5))[:, None] * Hn * (dn ** (-0.5))[None, :]
        L, d, X, err, oe = solve_rg_dk_ls_np(1.5, 2, rk, L, dn, Xn)
        assert err < 1e-11 and oe < 1e-11 and d[-1] < d[-2] * 0.9
        out[rk] = (L, d, X)
    return out


def continue_rg_dk_np(p_target, m_target, r_cur, rg32):
    """Adaptive step-halving continuation of rank-r RG block from (p=3/2, m=2) to (p_target, m_target)."""
    L, d, X = rg32[r_cur]
    L1_prev = scalar_1x1_np(1.5, 2)
    p_cur = 1.5
    if abs(p_target - 1.5) > 1e-12:
        n_steps = 40.0 if (p_target <= 1.12 or p_target >= 1.82) else 22.0
        step = (p_target - 1.5) / n_steps
        while abs(p_target - p_cur) > 1e-12:
            p_next = p_target if abs(p_target - p_cur) <= abs(step) * 1.01 else p_cur + step
            kap = p_next / (2.0 * (p_next - 1.0))
            L1 = scalar_1x1_np(kap, 2)
            Lg = L1 * max(1.0000005, L / L1_prev)
            try:
                Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_next, 2, r_cur, Lg, d, X, max_nfev=50)
                if en < 1e-9 and oen < 1e-9 and np.all(np.diff(dn) < 0):
                    p_cur, L, d, X, L1_prev = p_next, Ln, dn, Xn, L1
                else:
                    step *= 0.5
                    if abs(step) < 1e-5:
                        return None
            except Exception:
                step *= 0.5
                if abs(step) < 1e-5:
                    return None
    if m_target > 2:
        kap = p_target / (2.0 * (p_target - 1.0))
        lm_cur, lm_tgt = math.log(2.0), math.log(float(m_target))
        step = (lm_tgt - lm_cur) / (24.0 if m_target >= 20 else 12.0)
        while lm_tgt - lm_cur > 1e-12:
            lm_next = lm_tgt if (lm_tgt - lm_cur) <= step * 1.01 else lm_cur + step
            mm = math.exp(lm_next)
            L1 = scalar_1x1_np(kap, mm)
            Lg = L1 * max(1.0000005, L / L1_prev)
            try:
                Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_target, mm, r_cur, Lg, d, X, max_nfev=50)
                if en < 1e-9 and oen < 1e-9 and np.all(np.diff(dn) < 0):
                    lm_cur, L, d, X, L1_prev = lm_next, Ln, dn, Xn, L1
                else:
                    step *= 0.5
                    if step < 1e-5:
                        return None
            except Exception:
                step *= 0.5
                if step < 1e-5:
                    return None
    return L, d, X


def solve_holden_logX_lm_np(d, X_init, Lam, kappa, is_complex=False, max_nfev=80):
    """Exact Daleckii-Krein log-X LM Holden solver for real symmetric or complex Hermitian X > 0."""
    n = len(d)
    sd = np.sqrt(d)
    D = np.diag(d)
    Ds = d ** (-kappa + 0.5)
    D1mk = d ** (1.0 - kappa)
    X0 = 0.5 * (X_init + X_init.conj().T)
    if not is_complex:
        X0 = np.real(X0)
    w0, V0 = eigh(X0)
    S0 = (V0 * np.log(np.maximum(w0, 1e-16))) @ V0.conj().T
    triu = np.triu_indices(n)
    striu = np.triu_indices(n, k=1)
    m_sym = len(triu[0])
    basis = []
    for a in range(m_sym):
        i, j = int(triu[0][a]), int(triu[1][a])
        Em = np.zeros((n, n), dtype=np.complex128 if is_complex else np.float64)
        Em[i, j] = 1.0
        Em[j, i] = 1.0
        basis.append(Em)
    if is_complex:
        for i, j in zip(striu[0], striu[1]):
            Em = np.zeros((n, n), dtype=np.complex128)
            Em[int(i), int(j)] = 1j
            Em[int(j), int(i)] = -1j
            basis.append(Em)
    nvar = len(basis)

    def pack(A):
        if not is_complex:
            return np.real(A[triu])
        return np.concatenate([np.real(A[triu]), np.imag(A[striu])])

    def unpack(x):
        xc = np.clip(x, -22.0, 10.0)
        S = np.zeros((n, n), dtype=np.complex128 if is_complex else np.float64)
        S[triu] = xc[:m_sym]
        S = S + S.T - np.diag(np.diag(S))
        if is_complex:
            im = np.zeros((n, n))
            im[striu] = xc[m_sym:]
            S = S + 1j * (im - im.T)
        return S

    cache = {}

    def eval_both(x):
        key = x.tobytes()
        if key in cache:
            return cache[key]
        S = unpack(x)
        wS, VS = eigh(S)
        wS = np.clip(wS, -24.0, 10.0)
        X = (VS * np.exp(wS)) @ VS.conj().T
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        try:
            Mpow, wM, VM = matpow_and_eig_np(M, 2.0 * kappa - 1.0)
            Gkm1, wG, VG = matpow_and_eig_np(G, kappa - 1.0)
        except Exception:
            out = (np.full(nvar, 1e4), np.zeros((nvar, nvar)), X)
            cache.clear()
            cache[key] = out
            return out
        R = (Ds[:, None] * Mpow) * Ds[None, :] - Lam * ((D1mk[:, None] * Gkm1) * D1mk[None, :])
        f = pack(R)
        LM = dk_divdiff_np(wM, 2.0 * kappa - 1.0)
        LG = dk_divdiff_np(wG, kappa - 1.0)
        Lexp = dk_exp_divdiff_np(wS)
        J = np.zeros((nvar, nvar))
        for a, Ea in enumerate(basis):
            dX = VS @ (Lexp * (VS.conj().T @ Ea @ VS)) @ VS.conj().T
            dH = (sd[:, None] * dX) * sd[None, :]
            dG = (d[:, None] * dX) * d[None, :]
            dMp = VM @ (LM * (VM.conj().T @ dH @ VM)) @ VM.conj().T
            dGm = VG @ (LG * (VG.conj().T @ dG @ VG)) @ VG.conj().T
            dR = (Ds[:, None] * dMp) * Ds[None, :] - Lam * ((D1mk[:, None] * dGm) * D1mk[None, :])
            J[:, a] = pack(dR)
        cache.clear()
        cache[key] = (f, J, X)
        return cache[key]

    sol = least_squares(
        lambda x: eval_both(x)[0],
        pack(S0),
        jac=lambda x: eval_both(x)[1],
        method="lm",
        xtol=1e-14,
        ftol=1e-14,
        gtol=1e-14,
        max_nfev=max_nfev,
    )
    f, _, Xf = eval_both(sol.x)
    return 0.5 * (Xf + Xf.conj().T), float(np.linalg.norm(f))


# ==============================================================================
# PART A -- n = 2 hyperbolic fold anatomy (closed forms, mpmath)
# ==============================================================================

def psi_mp(r, w):
    """Psi(r, y) = r sinh(w)/sinh(r w) with w = y/(r - 1)."""
    return r * mp.sinh(w) / mp.sinh(r * w)


def alpha_g_mp(k, v):
    """alpha_G(w_G) = (k coth(k v) - coth v) / [(k-1)^2 coth((k-1) v) + k^2 coth(k v) - (2k-1) coth v]."""
    num = k * mp.coth(k * v) - mp.coth(v)
    den = (k - 1) ** 2 * mp.coth((k - 1) * v) + k ** 2 * mp.coth(k * v) - (2 * k - 1) * mp.coth(v)
    return num / den


def alpha_m_mp(k, u):
    """alpha_M(w_M) = (2k coth(2k u) - coth u) / ((2k-1)[(2k-1) coth((2k-1) u) - coth u])."""
    num = 2 * k * mp.coth(2 * k * u) - mp.coth(u)
    den = (2 * k - 1) * ((2 * k - 1) * mp.coth((2 * k - 1) * u) - mp.coth(u))
    return num / den


def q_m_mp(k, u):
    """Closed form Q_M = 4k^2(2k-1) cosh((2k-1)u) sinh(u) / sinh(2k u)."""
    return 4 * k ** 2 * (2 * k - 1) * mp.cosh((2 * k - 1) * u) * mp.sinh(u) / mp.sinh(2 * k * u)


def q_g_mp(k, v):
    """Closed form Q_G = 2k^3 (1 - sinh^2((k-1)v)/sinh^2(k v))."""
    return 2 * k ** 3 * (1 - (mp.sinh((k - 1) * v) / mp.sinh(k * v)) ** 2)


def lnf_m_mp(k, u):
    return (2 * k - 1) * (mp.log(mp.sinh((2 * k - 1) * u)) - mp.log(mp.sinh(u)))


def lnf_g_mp(k, v):
    return (k - 1) * mp.log(mp.sinh((k - 1) * v)) + k * mp.log(mp.sinh(k * v)) - (2 * k - 1) * mp.log(mp.sinh(v))


def dlnf_m_du(k, u):
    return (2 * k - 1) * ((2 * k - 1) * mp.coth((2 * k - 1) * u) - mp.coth(u))


def dlnf_g_dv(k, v):
    return (k - 1) ** 2 * mp.coth((k - 1) * v) + k ** 2 * mp.coth(k * v) - (2 * k - 1) * mp.coth(v)


def fold_parts(k, u, v):
    pm, pg = psi_mp(2 * k, u) ** 2, psi_mp(k, v) ** 2
    return pm, pg, alpha_m_mp(k, u), alpha_g_mp(k, v), q_m_mp(k, u), q_g_mp(k, v)


def fold_b(k, u, v):
    pm, pg, am, ag, qm, qg = fold_parts(k, u, v)
    return (pg - pm) - (am - ag) * (qm - qg)


def fold_g(k, u, v):
    pm, pg, am, ag, qm, qg = fold_parts(k, u, v)
    return (pg - pm) / (am - ag) - (qm - qg)


def fold_alpha_rates(k, u, v):
    dam = mp.diff(lambda t: alpha_m_mp(k, t), u) / dlnf_m_du(k, u)
    dag = mp.diff(lambda t: alpha_g_mp(k, t), v) / dlnf_g_dv(k, v)
    return dam, dag


def fold_db_formula(k, u, v):
    """Theorem A1(3): exact d B / d tau along any fixed-Lambda arch (valid at every arch point)."""
    pm, pg, am, ag, qm, qg = fold_parts(k, u, v)
    dam, dag = fold_alpha_rates(k, u, v)
    da, dq = am - ag, qm - qg
    return (2 * am * pm - 2 * ag * pg - (dam - dag) * dq - da * ((2 * k - 1) * pm - 2 * k * pg)
            + da * dq * (1 - 2 * (k - 1) * am) - 2 * (k - 1) * da ** 2 * qg)


def fold_db_at_zero(k, u, v):
    """Theorem A1(4): the same derivative after substituting B = 0 (Delta alpha * Delta Q = Delta P)."""
    pm, pg, am, ag, qm, qg = fold_parts(k, u, v)
    dam, dag = fold_alpha_rates(k, u, v)
    c_g = 1 + 2 * am - 2 * (k + 1) * ag
    c_m = am + (2 * k - 1) * ag - 1
    return c_g * pg + c_m * pm - (dam - dag) * (qm - qg) - 2 * (k - 1) * (am - ag) ** 2 * qg


def fold_db_numeric(k, u, v):
    bu = mp.diff(lambda t: fold_b(k, t, v), u)
    bv = mp.diff(lambda t: fold_b(k, u, t), v)
    return bu / dlnf_m_du(k, u) + bv / dlnf_g_dv(k, v)


def mp_bisect(f, a, b, iters):
    fa = f(a)
    for _ in range(iters):
        c = (a + b) / 2
        fc = f(c)
        if (fc > 0) == (fa > 0):
            a, fa = c, fc
        else:
            b = c
    return (a + b) / 2


def scalar_roots_mp(k, lam):
    f = lambda t: (2 * k - 1) * mp.log(1 + mp.exp(t)) - (k - 1) * t - mp.log(lam)
    t0 = mp.log((k - 1) / k)
    lo, hi = t0 - 10, t0 + 2
    while f(lo) < 0:
        lo = 2 * lo - 10
    while f(hi) < 0:
        hi = 2 * hi + 2
    it = int(mp.mp.prec * 1.05)
    return mp.exp(mp_bisect(f, lo, t0, it)), mp.exp(mp_bisect(f, t0, hi, it))


def arch_endpoints_mp(k, lam):
    """Exact arch endpoints (Theorem 1(2) of the V10 closure report), in G-coordinate v = y_G/(k-1)."""
    xm, xp = scalar_roots_mp(k, lam)
    yg_min = mp.log((1 + xp) / (1 + xm)) / 2
    target = xm / (1 + xm)
    gk = lambda dd: dd * (1 - dd ** (2 * k - 2)) / ((1 + dd) * (1 - dd ** (2 * k - 1))) - target
    eps = mp.mpf(10) ** (-(mp.mp.dps // 2))
    d2 = mp_bisect(gk, xm * (1 + eps), 1 - eps, int(mp.mp.prec * 1.05))
    yg_max = mp.log((1 - d2 * xm) / (1 - xm / d2)) / 2
    return yg_min / (k - 1), yg_max / (k - 1)


def u_of_v_mp(k, lam, v):
    """Solve F_M(y_M) = Lambda F_G(y_G) for the M-coordinate u = y_M/(2k-1)."""
    target = mp.log(lam) + lnf_g_mp(k, v)
    lo, hi = mp.mpf(10) ** (-30), mp.mpf(4)
    while lnf_m_mp(k, hi) < target:
        hi *= 2
    return mp_bisect(lambda t: lnf_m_mp(k, t) - target, lo, hi, int(mp.mp.prec * 1.05))


def irreducible_h(k, u, v):
    """h > 0  <=>  delta > y_M - y_G (|z|^2 > 0), with cosh(delta) = Psi_G/Psi_M."""
    ratio = psi_mp(k, v) / psi_mp(2 * k, u)
    if ratio <= 1:
        return mp.mpf(-1)
    return mp.acosh(ratio) - ((2 * k - 1) * u - (k - 1) * v)


def blocks_m_mp(k, u):
    """M-side closed forms: (P_M, Q_M, alpha_M, d alpha_M/d tau, ln F_M), with the exact rate alpha_M'(u)/F_M'(u)."""
    m = 2 * k - 1
    su, sy, s2 = mp.sinh(u), mp.sinh(m * u), mp.sinh(2 * k * u)
    f1 = m * (m * mp.coth(m * u) - mp.coth(u))
    n0 = 2 * k * mp.coth(2 * k * u) - mp.coth(u)
    f2 = m * (1 / su ** 2 - m * m / sy ** 2)
    n1 = 1 / su ** 2 - 4 * k * k / s2 ** 2
    return ((2 * k * su / s2) ** 2, 4 * k * k * m * mp.cosh(m * u) * su / s2, n0 / f1,
            (n1 * f1 - n0 * f2) / f1 ** 3, m * (mp.log(sy) - mp.log(su)))


def blocks_g_mp(k, v):
    """G-side closed forms: (P_G, Q_G, alpha_G, d alpha_G/d tau, ln F_G), with the exact rate alpha_G'(v)/F_G'(v)."""
    a = k - 1
    sv, sy, sk = mp.sinh(v), mp.sinh(a * v), mp.sinh(k * v)
    f1 = a * a * mp.coth(a * v) + k * k * mp.coth(k * v) - (2 * k - 1) * mp.coth(v)
    n0 = k * mp.coth(k * v) - mp.coth(v)
    f2 = (2 * k - 1) / sv ** 2 - a ** 3 / sy ** 2 - k ** 3 / sk ** 2
    n1 = 1 / sv ** 2 - k * k / sk ** 2
    return ((k * sv / sk) ** 2, 2 * k ** 3 * (1 - (sy / sk) ** 2), n0 / f1,
            (n1 * f1 - n0 * f2) / f1 ** 3, a * mp.log(sy) + k * mp.log(sk) - (2 * k - 1) * mp.log(sv))


def fold_locus_point(k, u, v):
    """Lambda-free data at (u, v): B, J := (A1.4) evaluated with exact alpha rates, Delta P, ln Lambda(u, v), h."""
    pm, qm, am, dam, lfm = blocks_m_mp(k, u)
    pg, qg, ag, dag, lfg = blocks_g_mp(k, v)
    da, dq = am - ag, qm - qg
    bval = (pg - pm) - da * dq
    jval = ((1 + 2 * am - 2 * (k + 1) * ag) * pg + (am + (2 * k - 1) * ag - 1) * pm
            - (dam - dag) * dq - 2 * (k - 1) * da ** 2 * qg)
    hval = mp.acosh(mp.sqrt(pg / pm)) - ((2 * k - 1) * u - (k - 1) * v) if pg > pm else mp.mpf(-1)
    return bval, jval, pg - pm, lfm - lfg, hval


# --- exact truncated even power series in w with symbolic coefficients (used by the small-scale lemma) ---
SER_N = 4  # coefficients of w^0, w^2, w^4, w^6


def ser_norm(c):
    c = [sp.cancel(x) for x in c] + [sp.Integer(0)] * SER_N
    return c[:SER_N]


def ser_add(x, y):
    return ser_norm([p + q for p, q in zip(ser_norm(x), ser_norm(y))])


def ser_scale(x, s):
    return ser_norm([p * s for p in x])


def ser_mul(x, y):
    r = [sp.Integer(0)] * SER_N
    for i in range(SER_N):
        for j in range(SER_N - i):
            r[i + j] += x[i] * y[j]
    return ser_norm(r)


def ser_inv(x):
    r = [1 / x[0]]
    for n in range(1, SER_N):
        r.append(-sum(x[i] * r[n - i] for i in range(1, n + 1)) / x[0])
    return ser_norm(r)


def ser_div(x, y):
    return ser_mul(x, ser_inv(y))


def ser_sinh_w(c):
    """sinh(c w)/w."""
    return ser_norm([c ** (2 * j + 1) / sp.factorial(2 * j + 1) for j in range(SER_N)])


def ser_cosh(c):
    return ser_norm([c ** (2 * j) / sp.factorial(2 * j) for j in range(SER_N)])


def ser_wcoth(c):
    """w coth(c w)."""
    return ser_div(ser_cosh(c), ser_sinh_w(c))


def ser_down(x):
    """x / w^2 for a series with vanishing constant term (one coefficient of accuracy is lost)."""
    assert sp.simplify(x[0]) == 0
    return ser_norm(x[1:])


def ser_wdiff(x):
    """w d/dw."""
    return ser_norm([2 * j * x[j] for j in range(SER_N)])


def ser_rate(f, fw):
    """d f/d tau = (w f'(w)) / (w F'(w)), both O(w^2)."""
    return ser_div(ser_down(ser_wdiff(f)), ser_down(fw))


def ser_eval(x, z):
    return sp.expand(sum(x[j] * z ** (2 * j) for j in range(SER_N)))


# ==============================================================================
# PART B -- complex Holden blocks, Bargmann fluxes, flux Jacobian (numpy)
# ==============================================================================

def herm_fun_np(A, f):
    w, V = eigh(0.5 * (A + A.conj().T))
    return (V * f(w)) @ V.conj().T


def triangle_flux_stats(X, tol=1e-10):
    """Number of triangles whose three normalized off-diagonals exceed tol, and max |Im z|/|z| over them."""
    n = X.shape[0]
    dg = np.sqrt(np.abs(np.real(np.diag(X))))
    s = np.abs(X) / np.outer(dg, dg)
    ncyc, rel = 0, 0.0
    for i, j, k in combinations(range(n), 3):
        if min(s[i, j], s[j, k], s[i, k]) < tol:
            continue
        ncyc += 1
        z = X[i, j] * X[j, k] * X[k, i]
        rel = max(rel, abs(z.imag) / abs(z))
    return ncyc, rel


def fully_connected(X, tol=1e-8):
    n = X.shape[0]
    dg = np.sqrt(np.abs(np.real(np.diag(X))))
    s = np.abs(X) / np.outer(dg, dg)
    return float(np.min(s[np.triu_indices(n, 1)])) > tol


def graph_connected(X, tol=1e-6):
    """Irreducibility: the support graph of the normalized off-diagonal entries is connected."""
    n = X.shape[0]
    dg = np.sqrt(np.abs(np.real(np.diag(X))))
    s = np.abs(X) / np.outer(dg, dg)
    seen, stack = {0}, [0]
    while stack:
        i = stack.pop()
        for j in range(n):
            if j not in seen and s[i, j] > tol:
                seen.add(j)
                stack.append(j)
    return len(seen) == n


def holden_invariants(X):
    """Gauge invariants: moduli of entries and all triangle products (real, imaginary)."""
    n = X.shape[0]
    a = [abs(X[i, j]) for i in range(n) for j in range(i, n)]
    tri = [X[i, j] * X[j, k] * X[k, i] for i, j, k in combinations(range(n), 3)]
    return np.array(a + [z.real for z in tri] + [z.imag for z in tri])


def holden_residual_np(d, X, Lam, kap):
    sd = np.sqrt(d)
    H = sd[:, None] * X * sd[None, :]
    M = np.diag(d) + H
    G = sd[:, None] * H * sd[None, :]
    Ds = d ** (-kap + 0.5)
    D1 = d ** (1.0 - kap)
    Mp = herm_fun_np(M, lambda w: w ** (2.0 * kap - 1.0))
    Gp = herm_fun_np(G, lambda w: w ** (kap - 1.0))
    return Ds[:, None] * Mp * Ds[None, :] - Lam * (D1[:, None] * Gp * D1[None, :])


def gauge_reduced_flux_jacobian(d, X, Lam, kap, eps=1e-7):
    """Singular values of the linearized Holden map in imaginary (flux) directions, gauge quotiented out."""
    n = len(d)
    idx = [(i, j) for i in range(n) for j in range(i + 1, n)]
    L = np.zeros((len(idx), len(idx)))
    for c, (i, j) in enumerate(idx):
        K = np.zeros((n, n))
        K[i, j], K[j, i] = 1.0, -1.0
        dR = (holden_residual_np(d, X + 1j * eps * K, Lam, kap) - holden_residual_np(d, X - 1j * eps * K, Lam, kap)) / (2.0 * eps)
        L[:, c] = [float(np.imag(dR[a, b])) for (a, b) in idx]
    gauge = []
    for t in range(1, n):
        th = np.zeros(n)
        th[t] = 1.0
        Kg = (th[:, None] - th[None, :]) * np.real(X)
        gauge.append([Kg[a, b] for (a, b) in idx])
    Qg, _ = np.linalg.qr(np.array(gauge).T)
    P = np.eye(len(idx)) - Qg @ Qg.T
    Uc = np.linalg.svd(P)[0]
    Bperp = Uc[:, : len(idx) - (n - 1)]
    sv = np.linalg.svd(L @ Bperp, compute_uv=False)
    gauge_leak = float(np.linalg.norm(L @ Qg)) / max(1.0, float(np.linalg.norm(L)))
    return sv, gauge_leak


def pair_currents_np(A, f):
    """J_ij = Im(A_ij f(A)_ji): the flux-odd pair currents of (3.4), for all pairs (i, j)."""
    F = herm_fun_np(A, f)
    return np.imag(A * F.T)


# ==============================================================================
# SUITES
# ==============================================================================

ANCHORS_P = [(7, 4), (5, 3), (3, 2), (7, 5), (4, 3), (5, 4), (6, 5)]


def run_suite_0(path):
    print("=" * 100)
    print("SUITE 0: static AST self-audit")
    print("=" * 100)
    with open(path, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imported.add((a.asname or a.name).split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            for a in node.names:
                imported.add(a.asname or a.name)
    loaded = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    loaded |= {n.value.id for n in ast.walk(tree) if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name)}
    unused_imports = sorted(imported - loaded)
    unused_locals, unused_args = [], []
    funcs = [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.Lambda))]
    for fn in funcs:
        if not isinstance(fn, ast.FunctionDef):
            continue
        stores, loads = set(), set()
        for n in ast.walk(fn):
            if isinstance(n, ast.Name):
                (stores if isinstance(n.ctx, ast.Store) else loads).add(n.id)
        for nm in sorted(stores - loads):
            if nm != "_":
                unused_locals.append(f"{fn.name}.{nm}")
        for arg in fn.args.args + fn.args.kwonlyargs:
            if arg.arg != "_" and arg.arg not in loads:
                unused_args.append(f"{fn.name}.{arg.arg}")
    banned = ["Down" + "loads", "Core" + " Rank"]
    forbidden = [b for b in banned if b in src]
    prior_imports = sorted(m for m in imported if m.startswith("v") and m[1:2].isdigit())
    nfun = sum(isinstance(n, ast.FunctionDef) for n in ast.walk(tree))
    print(f"lines={len(src.splitlines())}  bytes={len(src.encode())}  functions={nfun}  ast_nodes={sum(1 for _ in ast.walk(tree))}")
    print(f"unused imports={len(unused_imports)} {unused_imports}  unused locals={len(unused_locals)} {unused_locals}  unused args={len(unused_args)} {unused_args}")
    print(f"forbidden references={len(forbidden)}  imports of prior-version modules={len(prior_imports)}")
    assert not unused_imports and not unused_locals and not unused_args and not forbidden and not prior_imports
    print("SUITE 0 PASS")


def run_suite_1():
    print("=" * 100)
    print("SUITE 1 (Theorem A1): exact fold-derivative identities for the n = 2 hyperbolic arch")
    print("=" * 100)
    # 1A: exact SymPy proof for SYMBOLIC kappa (A = e^w, B = e^{kappa w} treated as independent symbols)
    print("1A: exact SymPy proof for symbolic kappa: closed forms of Q_M, Q_G and both Q-ODEs (A = e^w, B = e^(kappa w), d/dw: A -> A, B -> kappa B)")
    A, B, k = sp.symbols("A B k", positive=True)

    def ex(a, b):
        return A ** a * B ** b

    def sh(a, b):
        return (ex(a, b) - ex(-a, -b)) / 2

    def ch(a, b):
        return (ex(a, b) + ex(-a, -b)) / 2

    def dw(f):
        return sp.diff(f, A) * A + sp.diff(f, B) * k * B

    psim = 2 * k * sh(1, 0) / sh(0, 2)
    dlnfm = (2 * k - 1) * (dw(sh(-1, 2)) / sh(-1, 2) - dw(sh(1, 0)) / sh(1, 0))
    am = -(dw(psim) / psim) / dlnfm
    qm = 4 * k ** 2 * (2 * k - 1) * ch(-1, 2) * sh(1, 0) / sh(0, 2)
    qm_def = k * (2 * k - 1) * (2 * ch(-1, 2) / psim) * psim ** 2
    ode_m = dw(qm) / dlnfm - ((2 * k - 1) * psim ** 2 + (2 * (k - 1) * am - 1) * qm)
    psig = k * sh(1, 0) / sh(0, 1)
    dlnfg = (k - 1) * dw(sh(-1, 1)) / sh(-1, 1) + k * dw(sh(0, 1)) / sh(0, 1) - (2 * k - 1) * dw(sh(1, 0)) / sh(1, 0)
    ag = -(dw(psig) / psig) / dlnfg
    qg = 2 * k ** 3 * (1 - sh(-1, 1) ** 2 / sh(0, 1) ** 2)
    qg_def = 2 * k * (k * (2 * ch(-1, 1) / psig) - 1) * psig ** 2
    ode_g = dw(qg) / dlnfg - (2 * k * psig ** 2 + (2 * (k - 1) * ag - 1) * qg)
    res = [sp.simplify(sp.factor(sp.together(e))) for e in (qm - qm_def, qg - qg_def, ode_m, ode_g)]
    print(f"  [Q_M closed form, Q_G closed form, ODE_M, ODE_G] residuals (symbolic kappa) = {res}")
    assert all(r == 0 for r in res)
    print("  1A: 4/4 symbolic-kappa SymPy identities == 0")
    # 1B: 60-dps checks at irrational kappa
    print("1B: 60-dps checks at irrational kappa (closed-form alpha vs -dlnPsi/dlnF, closed-form Q vs definitions, Q-ODEs)")
    mp.mp.dps = 60
    worst = mp.mpf(0)
    for k in [mp.sqrt(2), 1 + 1 / mp.sqrt(3), mp.e / 2, mp.mpf(13) / 7]:
        for w in [mp.mpf("0.13"), mp.mpf("0.9"), mp.mpf("2.7")]:
            am_num = -mp.diff(lambda t: mp.log(psi_mp(2 * k, t)), w) / dlnf_m_du(k, w)
            ag_num = -mp.diff(lambda t: mp.log(psi_mp(k, t)), w) / dlnf_g_dv(k, w)
            qm_def = k * (2 * k - 1) * 2 * mp.cosh((2 * k - 1) * w) * psi_mp(2 * k, w)
            qg_def = 2 * k * (k * 2 * mp.cosh((k - 1) * w) / psi_mp(k, w) - 1) * psi_mp(k, w) ** 2
            ode_m = mp.diff(lambda t: q_m_mp(k, t), w) / dlnf_m_du(k, w) - ((2 * k - 1) * psi_mp(2 * k, w) ** 2 + (2 * (k - 1) * alpha_m_mp(k, w) - 1) * q_m_mp(k, w))
            ode_g = mp.diff(lambda t: q_g_mp(k, t), w) / dlnf_g_dv(k, w) - (2 * k * psi_mp(k, w) ** 2 + (2 * (k - 1) * alpha_g_mp(k, w) - 1) * q_g_mp(k, w))
            errs = [am_num - alpha_m_mp(k, w), ag_num - alpha_g_mp(k, w), qm_def - q_m_mp(k, w), qg_def - q_g_mp(k, w), ode_m, ode_g]
            worst = max(worst, max(abs(e) for e in errs))
    print(f"  1B: 72 checks, max |residual| = {mp.nstr(worst, 3)}")
    assert worst < mp.mpf(10) ** (-45)
    # 1C: dB/dtau generic formula and at-zero reduced formula
    print("1C: dB/dtau along fixed-Lambda arches -- generic closed formula (A1.3) and B = 0 reduced formula (A1.4) vs numerical derivative (40 dps)")
    mp.mp.dps = 40
    worst_gen, worst_zero, npts, nz = mp.mpf(0), mp.mpf(0), 0, 0
    for kf in ["1.25", "1.5", "1.75", "2"]:
        k = mp.mpf(kf)
        for mult in ["1.3", "30"]:
            lam = mp.mpf(mult) * 2 ** (2 * k - 1)
            a, b = arch_endpoints_mp(k, lam)
            for fr in ["0.2", "0.5", "0.8"]:
                v = a + (b - a) * mp.mpf(fr)
                u = u_of_v_mp(k, lam, v)
                worst_gen = max(worst_gen, abs(fold_db_formula(k, u, v) - fold_db_numeric(k, u, v)))
                npts += 1
            vz = mp_bisect(lambda t: fold_b(k, u_of_v_mp(k, lam, t), t), a + (b - a) / 1000, b - (b - a) / 1000, 150)
            uz = u_of_v_mp(k, lam, vz)
            worst_zero = max(worst_zero, abs(fold_db_at_zero(k, uz, vz) - fold_db_numeric(k, uz, vz)))
            nz += 1
    print(f"  1C: generic formula at {npts} arch points: max error {mp.nstr(worst_gen, 3)}; reduced formula at {nz} fold zeros: max error {mp.nstr(worst_zero, 3)}")
    assert worst_gen < mp.mpf(10) ** (-30) and worst_zero < mp.mpf(10) ** (-30)
    print("SUITE 1 PASS")


def run_suite_1d():
    print("=" * 100)
    print("SUITE 1D (Theorem A0 = Verified Theorem 4 of #460): Jensen bound alpha_G <= 1/(2(k-1)) < alpha_M on k in (1, 2]")
    print("=" * 100)
    A, B, k, x, w = sp.symbols("A B k x w", positive=True)

    def sh(a, b):
        return (A ** a * B ** b - A ** (-a) * B ** (-b)) / 2

    def dw(f):
        return sp.diff(f, A) * A + sp.diff(f, B) * k * B

    psim = 2 * k * sh(1, 0) / sh(0, 2)
    dlnfm = (2 * k - 1) * (dw(sh(-1, 2)) / sh(-1, 2) - dw(sh(1, 0)) / sh(1, 0))
    am = -(dw(psim) / psim) / dlnfm
    psig = k * sh(1, 0) / sh(0, 1)
    dlnfg = (k - 1) * dw(sh(-1, 1)) / sh(-1, 1) + k * dw(sh(0, 1)) / sh(0, 1) - (2 * k - 1) * dw(sh(1, 0)) / sh(1, 0)
    ag = -(dw(psig) / psig) / dlnfg
    uu = A ** 2  # u = e^{2w}; u^{2k} = B^4, u^{2k-1} = B^4/A^2, u^k = B^2, u^{k-1} = B^2/A^2
    br_m = (1 / (2 * k - 1)) / (uu - 1) + ((2 * k - 2) / (2 * k - 1)) * (2 * k) / (B ** 4 - 1) - (2 * k - 1) / (B ** 4 / A ** 2 - 1)
    br_g = (k - 1) ** 2 / (B ** 2 / A ** 2 - 1) + (2 - k) * k / (B ** 2 - 1) - 1 / (uu - 1)
    id_m = 2 * (k - 1) * dlnfm * (am - 1 / (2 * (k - 1))) - 2 * (2 * k - 1) * br_m
    id_g = 2 * (k - 1) * dlnfg * (1 / (2 * (k - 1)) - ag) - 2 * br_g
    fx = x / (sp.exp(x) - 1)
    f2 = sp.diff(fx, x, 2) - sp.exp(x) * ((x - 2) * sp.exp(x) + x + 2) / (sp.exp(x) - 1) ** 3
    phi = (x - 2) * sp.exp(x) + x + 2
    res = [sp.simplify(sp.factor(sp.together(id_m))), sp.simplify(sp.factor(sp.together(id_g))), sp.simplify(f2),
           phi.subs(x, 0), sp.diff(phi, x).subs(x, 0), sp.simplify(sp.diff(phi, x, 2) - x * sp.exp(x)),
           sp.cancel((2 * w + (2 * k - 2) * 4 * k * w) / (2 * k - 1) - 2 * (2 * k - 1) * w),
           sp.expand((k - 1) * 2 * (k - 1) * w + (2 - k) * 2 * k * w - 2 * w)]
    print(f"  [identity_M, identity_G, f'' formula, phi(0), phi'(0), phi'' - x e^x, Jensen mean (M), Jensen mean (G)] = {res}")
    assert all(r == 0 for r in res)
    mp.mp.dps = 50
    lo_m, hi_g, lo_da = mp.inf, -mp.inf, mp.inf
    for kf in ["1.01", "1.1", "1.25", "1.5", "1.75", "1.99", "2"]:
        kk = mp.mpf(kf)
        c = 1 / (2 * (kk - 1))
        for wf in ["0.001", "0.05", "0.3", "1", "3", "8", "20"]:
            ww = mp.mpf(wf)
            lo_m = min(lo_m, alpha_m_mp(kk, ww) - c)
            if kk < 2:
                hi_g = max(hi_g, alpha_g_mp(kk, ww) - c)
            for wf2 in ["0.001", "0.3", "3", "20"]:
                lo_da = min(lo_da, alpha_m_mp(kk, ww) - alpha_g_mp(kk, mp.mpf(wf2)))
    g2 = max(abs(alpha_g_mp(mp.mpf(2), mp.mpf(wf)) - mp.mpf(1) / 2) for wf in ["0.001", "0.3", "3", "20"])
    print(f"  50-dps grid (7 kappa x 7 w): min(alpha_M - 1/(2(k-1))) = {mp.nstr(lo_m, 4)} > 0;  max over k < 2 of (alpha_G - 1/(2(k-1))) = {mp.nstr(hi_g, 4)} < 0;"
          f"  |alpha_G - 1/2| at k = 2: {mp.nstr(g2, 3)};  min Delta alpha (196 pairs) = {mp.nstr(lo_da, 4)} > 0")
    assert lo_m > 0 and hi_g < 0 and g2 < mp.mpf(10) ** (-40) and lo_da > 0
    print("SUITE 1D PASS")


def run_suite_1e():
    print("=" * 100)
    print("SUITE 1E (Lemma A3): small-scale anatomy of the Lambda-free fold locus (symbolic kappa) and the threshold Lambda_* < 2^(2k-1)")
    print("=" * 100)
    k, t, lam, l2 = sp.symbols("k t lam l2", positive=True)
    m, a = 2 * k - 1, k - 1
    pm = ser_mul(ser_scale(ser_div(ser_sinh_w(1), ser_sinh_w(2 * k)), 2 * k), ser_scale(ser_div(ser_sinh_w(1), ser_sinh_w(2 * k)), 2 * k))
    qm = ser_scale(ser_div(ser_mul(ser_cosh(m), ser_sinh_w(1)), ser_sinh_w(2 * k)), 4 * k ** 2 * m)
    fmw = ser_scale(ser_add(ser_scale(ser_wcoth(m), m), ser_scale(ser_wcoth(1), -1)), m)
    am = ser_div(ser_down(ser_add(ser_scale(ser_wcoth(2 * k), 2 * k), ser_scale(ser_wcoth(1), -1))), ser_down(fmw))
    rg = ser_div(ser_sinh_w(1), ser_sinh_w(k))
    pg = ser_scale(ser_mul(rg, rg), k ** 2)
    ra = ser_div(ser_sinh_w(a), ser_sinh_w(k))
    qg = ser_scale(ser_add([sp.Integer(1)], ser_scale(ser_mul(ra, ra), -1)), 2 * k ** 3)
    fgw = ser_add(ser_add(ser_scale(ser_wcoth(a), a * a), ser_scale(ser_wcoth(k), k * k)), ser_scale(ser_wcoth(1), -(2 * k - 1)))
    ag = ser_div(ser_down(ser_add(ser_scale(ser_wcoth(k), k), ser_scale(ser_wcoth(1), -1))), ser_down(fgw))
    dam, dag = ser_rate(am, fmw), ser_rate(ag, fgw)
    dpm, dqm, dpg, dqg = ser_rate(pm, fmw), ser_rate(qm, fmw), ser_rate(pg, fgw), ser_rate(qg, fgw)
    odes = [ser_add(dpm, ser_scale(ser_mul(am, pm), 2)), ser_add(dqm, ser_scale(ser_add(ser_scale(pm, m), ser_mul(ser_add(ser_scale(am, 2 * (k - 1)), [sp.Integer(-1)]), qm)), -1)),
            ser_add(dpg, ser_scale(ser_mul(ag, pg), 2)), ser_add(dqg, ser_scale(ser_add(ser_scale(pg, 2 * k), ser_mul(ser_add(ser_scale(ag, 2 * (k - 1)), [sp.Integer(-1)]), qg)), -1))]
    ode_res = [sp.simplify(c) for o in odes for c in o[:SER_N - 1]]
    print(f"  series self-check (rate identities and both Q-ODEs through w^4): {len(ode_res)} coefficients, all zero = {all(r == 0 for r in ode_res)}")
    assert all(r == 0 for r in ode_res)
    uu, vv = lam * t, t
    bt = sp.expand(ser_eval(pg, vv) - ser_eval(pm, uu) - (ser_eval(am, uu) - ser_eval(ag, vv)) * (ser_eval(qm, uu) - ser_eval(qg, vv)))
    jt = sp.expand(ser_eval(dpg, vv) - ser_eval(dpm, uu) - (ser_eval(dam, uu) - ser_eval(dag, vv)) * (ser_eval(qm, uu) - ser_eval(qg, vv))
                   - (ser_eval(am, uu) - ser_eval(ag, vv)) * (ser_eval(dqm, uu) - ser_eval(dqg, vv)))
    b0, b2 = sp.simplify(bt.coeff(t, 0)), sp.factor(bt.coeff(t, 2))
    c4 = sp.cancel(sp.expand(bt.subs(lam, sp.Rational(1, 2) + l2 * t ** 2)).coeff(t, 4))
    l2v = sp.factor(sp.cancel(-c4.subs(l2, 0) / sp.diff(c4, l2)))
    jf = sp.expand(jt.subs(lam, sp.Rational(1, 2) + l2v * t ** 2))
    dpf = sp.expand((ser_eval(pg, vv) - ser_eval(pm, uu)).subs(lam, sp.Rational(1, 2)))
    j0, j2, p2 = sp.simplify(jf.coeff(t, 0)), sp.factor(jf.coeff(t, 2)), sp.factor(dpf.coeff(t, 2))
    print(f"  alpha_M(0) = {sp.factor(am[0])}, alpha_G(0) = {sp.factor(ag[0])}")
    print(f"  B(lam v, v) = [{b0}] + [{b2}] v^2 + O(v^4)")
    print(f"  fold branch u/v = 1/2 + ({l2v}) v^2 + O(v^4);  J = [{j0}] + [{j2}] v^2 + O(v^4);  Delta P = [{p2}] v^2 + O(v^4);  dlnR/dtau -> {sp.factor(j2 / p2)}")
    assert b0 == 0 and sp.simplify(b2 - (k - 1) * (2 * k - 1) * (4 * lam ** 2 - 1) / 6) == 0
    assert l2v == sp.Rational(1, 12) and j0 == 0 and sp.simplify(j2 + sp.Rational(5, 6) / k) == 0 and p2 == sp.Rational(1, 4)
    # threshold: Lambda(u, v) -> Lambda_* as (u, v) -> 0, and Lambda_* < 2^(2k-1)
    mp.mp.dps = 60
    worst_lim, worst_gap = mp.mpf(0), mp.mpf(0)
    for kf in ["1.01", "1.1", "1.25", "1.5", "1.75", "2"]:
        kk = mp.mpf(kf)
        lstar = (2 * kk - 1) ** (2 * kk - 1) / ((kk - 1) ** (kk - 1) * kk ** kk)
        vs = mp.mpf("1e-12")
        lam_num = mp.exp(lnf_m_mp(kk, vs / 2) - lnf_g_mp(kk, vs))
        worst_lim = max(worst_lim, abs(lam_num / lstar - 1))
        gap = lstar / 2 ** (2 * kk - 1)
        worst_gap = max(worst_gap, gap)
        print(f"  kappa={kf:>4}: Lambda_* = (2k-1)^(2k-1)/((k-1)^(k-1) k^k) = {mp.nstr(lstar, 8)},  Lambda_*/2^(2k-1) = {mp.nstr(gap, 6)}")
    book = [mp.mpf(27) / 4 - (3 ** 3 / (1 * 4)), 16 * mp.sqrt(3) / 9 - mp.mpf(4) / (mp.sqrt(mp.mpf("0.5")) * mp.mpf("1.5") ** mp.mpf("1.5"))]
    print(f"  max |Lambda(v/2, v)/Lambda_* - 1| at v = 1e-12: {mp.nstr(worst_lim, 3)};  max Lambda_*/2^(2k-1) = {mp.nstr(worst_gap, 6)} < 1;"
          f"  Book values (k = 2: R_2(1) = 27/4; k = 3/2: R(1/sqrt3)/4 = 16 sqrt3/9) residuals = {[mp.nstr(abs(b), 3) for b in book]}")
    assert worst_lim < mp.mpf(10) ** (-20) and worst_gap < 1 and all(abs(b) < mp.mpf(10) ** (-50) for b in book)
    print("SUITE 1E PASS")


# ==============================================================================
# PART A2 -- Suite 1F: Zero-float mpmath.iv + exact SymPy global certification
#            of dB/dtau|_{B=0} < 0 across ALL kappa in (1, 2] (ALL p in [4/3, 2))
# ==============================================================================

_CACHE_1F = {}


def _iv_init_prec():
    mp.iv.prec = 53
    return mp.mpf(0), mp.iv.mpf(0), mp.iv.mpf(1), mp.iv.log(mp.iv.mpf(2))


def _iv_rat(p, q):
    return mp.iv.mpf(p) / mp.iv.mpf(q)


def _iv_box(p1, p2, q):
    return mp.iv.mpf([_iv_rat(p1, q).a, _iv_rat(p2, q).b])


def _mk_iv(lo_iv, hi_iv):
    return mp.iv.mpf([lo_iv.a, hi_iv.b])


def _split_iv(X):
    mid = (X.a + X.b) / 2
    return mp.iv.mpf([X.a, mid.b]), mp.iv.mpf([mid.a, X.b])


def _exact_mid_pt(X):
    """Exact zero-width dyadic rational point inside X (zero IEEE-754 float)."""
    m = ((X.a + X.b) / 2).a
    if m < X.a:
        m = X.a
    elif m > X.b:
        m = X.b
    pt = mp.iv.mpf(m)
    assert X.a <= pt.a and pt.b <= X.b and pt.a == pt.b
    return pt


def _w0_iv(K_pt):
    return mp.iv.log(2 * K_pt / (2 * K_pt - 1)) / (2 * (K_pt - 1))


def _z_pow_inv_e(Z, E, zero_mpf):
    lo = zero_mpf if Z.a == zero_mpf else (mp.iv.exp(mp.iv.log(Z.a) / E.a)).a
    hi = zero_mpf if Z.b == zero_mpf else (mp.iv.exp(mp.iv.log(Z.b) / E.b)).b
    return mp.iv.mpf([lo, hi])


class IVJet3:
    """Exact first-order interval automatic differentiation in (K, U, D) for rigorous MVT enclosures."""
    __slots__ = ("v", "dk", "du", "dd")

    def __init__(self, v, dk, du, dd):
        self.v = v
        self.dk = dk
        self.du = du
        self.dd = dd

    def __add__(a, b):
        if isinstance(b, IVJet3):
            return IVJet3(a.v + b.v, a.dk + b.dk, a.du + b.du, a.dd + b.dd)
        return IVJet3(a.v + b, a.dk, a.du, a.dd)

    def __radd__(a, b):
        return IVJet3(b + a.v, a.dk, a.du, a.dd)

    def __sub__(a, b):
        if isinstance(b, IVJet3):
            return IVJet3(a.v - b.v, a.dk - b.dk, a.du - b.du, a.dd - b.dd)
        return IVJet3(a.v - b, a.dk, a.du, a.dd)

    def __rsub__(a, b):
        return IVJet3(b - a.v, -a.dk, -a.du, -a.dd)

    def __neg__(a):
        return IVJet3(-a.v, -a.dk, -a.du, -a.dd)

    def __mul__(a, b):
        if isinstance(b, IVJet3):
            av, bv = a.v, b.v
            return IVJet3(av * bv, a.dk * bv + av * b.dk, a.du * bv + av * b.du, a.dd * bv + av * b.dd)
        return IVJet3(a.v * b, a.dk * b, a.du * b, a.dd * b)

    def __rmul__(a, b):
        return IVJet3(b * a.v, b * a.dk, b * a.du, b * a.dd)

    def __truediv__(a, b):
        if isinstance(b, IVJet3):
            inv = 1 / b.v
            q = a.v * inv
            return IVJet3(q, (a.dk - q * b.dk) * inv, (a.du - q * b.du) * inv, (a.dd - q * b.dd) * inv)
        inv = 1 / mp.iv.mpf(b)
        return IVJet3(a.v * inv, a.dk * inv, a.du * inv, a.dd * inv)

    def __rtruediv__(a, b):
        inv = 1 / a.v
        q = b * inv
        return IVJet3(q, -q * a.dk * inv, -q * a.du * inv, -q * a.dd * inv)

    def __pow__(a, n):
        p = a.v ** (n - 1)
        c = n * p
        return IVJet3(p * a.v, c * a.dk, c * a.du, c * a.dd)

    def exp(a):
        e = mp.iv.exp(a.v)
        return IVJet3(e, e * a.dk, e * a.du, e * a.dd)


def _compile_1f_sympy_identities(verify_all=True):
    """Exact SymPy verification of all 18 symbolic-kappa identities (== 0) and CSE compilation of BR/BS/JR/JS."""
    eps, z, zM, rG, rM = sp.symbols("eps z zM rG rM", positive=True)
    k, m, r, s = 1 + eps, 1 + 2 * eps, eps ** 2 * rG, eps * rM
    DG = (1 - r) * (1 - r * z ** 2) - m * rG * (1 - z) ** 2
    DM = (1 - s) * (1 + s * zM ** 2) - rM * (1 - zM ** 2)

    dlFG_raw = eps ** 2 * (1 + z) / (1 - z) + k ** 2 * (1 + z * r) / (1 - z * r) - m * (1 + r) / (1 - r)
    mdlpG_raw = k * (1 + z * r) / (1 - z * r) - (1 + r) / (1 - r)
    eG_raw = 1 - 2 * eps * mdlpG_raw / dlFG_raw
    PG_raw = k ** 2 * z * (1 - r) ** 2 / (1 - z * r) ** 2

    dlFM_raw = m * (m * (1 + s * zM ** 2) / (1 - s * zM ** 2) - (1 + s) / (1 - s))
    mdlpM_raw = 2 * k * (1 + s ** 2 * zM ** 2) / (1 - s ** 2 * zM ** 2) - (1 + s) / (1 - s)
    eM_raw = 2 * eps * mdlpM_raw / dlFM_raw - 1

    eG_1_num = sp.factor(sp.cancel(((eG_raw - z) / rG) * DG))
    MG_num = sp.factor(sp.cancel(((PG_raw - k ** 2 * eG_raw) / rG) * DG * (1 - z * r) ** 2))
    eM_num = sp.factor(sp.cancel((eM_raw / rM) * DM * m * (1 - s ** 2 * zM ** 2)))

    eG_1 = eG_1_num / DG
    MG_tilde = MG_num / (DG * (1 - z * r) ** 2)
    qG_hat = 2 * k ** 3 * (1 - z) ** 2 / (1 - z * r) ** 2
    eM_hat = eM_num / (DM * m * (1 - s ** 2 * zM ** 2))
    PM_hat = 4 * k ** 2 * zM ** 2 * (1 - s) ** 2 / (1 - s ** 2 * zM ** 2) ** 2
    qM_hat = 2 * k ** 2 * m * (1 - zM ** 2) / (1 - s ** 2 * zM ** 2)

    dG_eG1_num = sp.factor(sp.cancel((sp.diff(eG_1, rG) * (-2 * rG) + sp.diff(eG_1, z) * (-2 * eps * z)) * DG ** 2))
    dG_MG_num = sp.factor(sp.cancel((sp.diff(MG_tilde, rG) * (-2 * rG) + sp.diff(MG_tilde, z) * (-2 * eps * z)) * DG ** 2 * (1 - z * r) ** 3))
    dG_qG_num = sp.factor(sp.cancel((sp.diff(qG_hat, rG) * (-2 * rG) + sp.diff(qG_hat, z) * (-2 * eps * z)) * (1 - z * r) ** 3))
    dM_eM_num = sp.factor(sp.cancel((sp.diff(eM_hat, rM) * (-2 * eps * rM) + sp.diff(eM_hat, zM) * (-2 * eps ** 2 * zM)) * DM ** 2 * m * (1 - s ** 2 * zM ** 2) ** 2))
    dM_PM_num = sp.factor(sp.cancel((sp.diff(PM_hat, rM) * (-2 * eps * rM) + sp.diff(PM_hat, zM) * (-2 * eps ** 2 * zM)) * (1 - s ** 2 * zM ** 2) ** 3))
    dM_qM_num = sp.factor(sp.cancel((sp.diff(qM_hat, rM) * (-2 * eps * rM) + sp.diff(qM_hat, zM) * (-2 * eps ** 2 * zM)) * (1 - s ** 2 * zM ** 2) ** 2))

    n_checked = 0
    if verify_all:
        def chk_num_zero(expr):
            num, _ = sp.fraction(sp.together(expr))
            assert sp.expand(num) == 0

        # Identities 1-5: exact rational factorizations and singularity-free reconstructions
        assert sp.cancel(dlFG_raw - 2 * eps ** 2 * DG / ((1 - z) * (1 - r) * (1 - z * r))) == 0
        assert sp.cancel(dlFM_raw - 2 * eps * m * DM / ((1 - s) * (1 - s * zM ** 2))) == 0
        assert sp.cancel(eG_raw - (z + rG * eG_1)) == 0
        assert sp.cancel(PG_raw - (k ** 2 * eG_raw + rG * MG_tilde)) == 0
        assert sp.cancel(eM_raw - rM * eM_hat) == 0

        # Identities 6-7: exact decompositions B = rG * BR + rM * BS and eps^2 * dB/dtau = rG * JR + rM * JS
        feG1, fMG, fqG, feM, fPM, fqM = sp.symbols("feG1 fMG fqG feM fPM fqM")
        deG1, dMG, dqG, deM, dPM, dqM = sp.symbols("deG1 dMG dqG deM dPM dqM")
        dlFG_s, dlFM_s = sp.symbols("dlFG_s dlFM_s", positive=True)
        eG_t_a = z + rG * feG1
        B_def = ((k ** 2 * eG_t_a + rG * fMG) - eps * rM * fPM
                 - ((rM * feM + eG_t_a) / (2 * eps)) * (2 * k ** 2 * eps + eps ** 2 * rG * fqG - eps * rM * fqM))
        BR_a = fMG - (eps / 2) * (rM * feM + eG_t_a) * fqG + (feG1 * rM * fqM) / 2
        BS_a = -eps * fPM - k ** 2 * feM + ((rM * feM + z) * fqM) / 2
        B_a = rG * BR_a + rM * BS_a
        assert sp.expand(B_def - B_a) == 0
        DeG_a = (-2 * eps * z - 2 * rG * feG1 + rG * deG1) / dlFG_s
        DeM_a = (-2 * eps * rM * feM + rM * deM) / dlFM_s
        JR_a = ((-2 / dlFG_s) * BR_a + dMG / dlFG_s
                - (eps / 2) * ((DeM_a + DeG_a) * fqG + (rM * feM + eG_t_a) * (dqG / dlFG_s))
                + ((deG1 / dlFG_s) * rM * fqM + feG1 * (-2 * eps * rM / dlFM_s) * fqM + feG1 * rM * (dqM / dlFM_s)) / 2)
        JS_a = ((-2 * eps / dlFM_s) * BS_a - eps * (dPM / dlFM_s) - k ** 2 * (deM / dlFM_s)
                + ((DeM_a - 2 * eps * z / dlFG_s) * fqM + (rM * feM + z) * (dqM / dlFM_s)) / 2)
        D_Ba = (sp.diff(B_a, rG) * (-2 * rG / dlFG_s) + sp.diff(B_a, z) * (-2 * eps * z / dlFG_s)
                + sp.diff(B_a, rM) * (-2 * eps * rM / dlFM_s) + sp.diff(B_a, zM) * (-2 * eps ** 2 * zM / dlFM_s)
                + sp.diff(B_a, feG1) * (deG1 / dlFG_s) + sp.diff(B_a, fMG) * (dMG / dlFG_s) + sp.diff(B_a, fqG) * (dqG / dlFG_s)
                + sp.diff(B_a, feM) * (deM / dlFM_s) + sp.diff(B_a, fPM) * (dPM / dlFM_s) + sp.diff(B_a, fqM) * (dqM / dlFM_s))
        assert sp.cancel(D_Ba - (rG * JR_a + rM * JS_a)) == 0

        # Identities 8-16: exact polynomial cancellation-free direct (B, dB0) formulas (r = e^{-2w}, z = e^{-2(k-1)w})
        rr, zz, kk = sp.symbols("rr zz kk", positive=True)
        aa, mm = kk - 1, 2 * kk - 1

        def dw_rz(expr):
            return sp.diff(expr, rr) * (-2 * rr) + sp.diff(expr, zz) * (-2 * aa * zz)

        def cth_e(e):
            return (1 + e) / (1 - e)

        def csch2_e(e):
            return 4 * e / (1 - e) ** 2

        eu_p, e2Mu_p, e2k_p = rr, rr * zz ** 2, rr ** 2 * zz ** 2
        F1M_raw_p = mm * (mm * cth_e(e2Mu_p) - cth_e(eu_p))
        F1M_cf_p = 2 * mm * (aa + mm * e2Mu_p / (1 - e2Mu_p) - eu_p / (1 - eu_p))
        chk_num_zero(F1M_raw_p - F1M_cf_p)
        N0M_raw_p = 2 * kk * cth_e(e2k_p) - cth_e(eu_p)
        EM_num_p = 2 * (eu_p / (1 - eu_p) + 4 * aa * kk * e2k_p / (1 - e2k_p) - mm * mm * e2Mu_p / (1 - e2Mu_p))
        chk_num_zero(2 * aa * N0M_raw_p - F1M_cf_p - EM_num_p)
        dEM_num_p = -(csch2_e(eu_p) + 8 * aa * kk * kk * csch2_e(e2k_p) - mm ** 3 * csch2_e(e2Mu_p))
        chk_num_zero(dw_rz(EM_num_p) - dEM_num_p)
        dF1M_p = mm * (csch2_e(eu_p) - mm * mm * csch2_e(e2Mu_p))
        chk_num_zero(dw_rz(F1M_cf_p) - dF1M_p)

        ev_p, eyG_p, ekv_p = rr, zz, rr * zz
        F1G_raw_p = aa * aa * cth_e(eyG_p) + kk * kk * cth_e(ekv_p) - mm * cth_e(ev_p)
        F1G_cf_p = 2 * aa * aa / (1 - eyG_p) + 2 * kk * kk * ekv_p / (1 - ekv_p) - 2 * mm * ev_p / (1 - ev_p)
        chk_num_zero(F1G_raw_p - F1G_cf_p)
        N0G_raw_p = kk * cth_e(ekv_p) - cth_e(ev_p)
        EG_num_p = 2 * (aa * aa * eyG_p / (1 - eyG_p) + (2 - kk) * kk * ekv_p / (1 - ekv_p) - ev_p / (1 - ev_p))
        chk_num_zero(F1G_cf_p - 2 * aa * N0G_raw_p - EG_num_p)
        dEG_num_p = -(aa ** 3 * csch2_e(eyG_p) + (2 - kk) * kk * kk * csch2_e(ekv_p) - csch2_e(ev_p))
        chk_num_zero(dw_rz(EG_num_p) - dEG_num_p)
        dF1G_p = mm * csch2_e(ev_p) - aa ** 3 * csch2_e(eyG_p) - kk ** 3 * csch2_e(ekv_p)
        chk_num_zero(dw_rz(F1G_cf_p) - dF1G_p)

        eM_s, eG_s, PG_s, PM_s, dQ_s, QG_s, daM_s, daG_s = sp.symbols("eM_s eG_s PG_s PM_s dQ_s QG_s daM_s daG_s")
        aM_s, aG_s = (1 + eM_s) / (2 * aa), (1 - eG_s) / (2 * aa)
        da_s = (eM_s + eG_s) / (2 * aa)
        dB0_old = (1 + 2 * aM_s - 2 * (kk + 1) * aG_s) * PG_s + (aM_s + mm * aG_s - 1) * PM_s - (daM_s - daG_s) * dQ_s - 2 * aa * da_s ** 2 * QG_s
        dB0_new = (((-1 + eM_s + (kk + 1) * eG_s) / aa) * PG_s + ((2 + eM_s - mm * eG_s) / (2 * aa)) * PM_s
                   - (daM_s - daG_s) * dQ_s - ((eM_s + eG_s) ** 2 / (2 * aa)) * QG_s)
        chk_num_zero(dB0_old - dB0_new)

        # Identities 17-18: exact rational equivalence of h > 0 and cancellation-free same-u exponent in ln(F_M/F_G)
        # Psi_G / (Psi_M * cosh(y_M - y_G)) - 1 = [z(1-r)(1-s^2 zM^2) - (z + s zM^2)(1-rz)(1-s)] / [(z + s zM^2)(1-rz)(1-s)]
        psi_rat_2e = (1 - r) * (1 - s ** 2 * zM ** 2) / ((1 - r * z) * (1 - s))
        cosh_2e = 1 + s * zM ** 2 / z
        chk_num_zero((psi_rat_2e - cosh_2e) - (z * (1 - r) * (1 - s ** 2 * zM ** 2) - (z + s * zM ** 2) * (1 - r * z) * (1 - s)) / (z * (1 - r * z) * (1 - s)))
        assert sp.expand((2 * eps * m - 2 * eps ** 2) - 2 * eps * k) == 0 and sp.expand(eps ** 2 + k ** 2 - m - 2 * eps ** 2) == 0
        n_checked = 18

    f_BR = sp.lambdify((eps, z, zM, rG, rM), (eG_1_num, MG_num, eM_num), cse=True)
    f_JR = sp.lambdify((eps, z, zM, rG, rM), (dG_eG1_num, dG_MG_num, dG_qG_num, dM_eM_num, dM_PM_num, dM_qM_num), cse=True)
    return f_BR, f_JR, n_checked


def _ensure_1f_compiled(verify_all=False):
    if "br" not in _CACHE_1F:
        f_BR, f_JR, n_checked = _compile_1f_sympy_identities(verify_all=verify_all)
        _CACHE_1F["br"] = f_BR
        _CACHE_1F["jr"] = f_JR
        _CACHE_1F["n"] = n_checked
    return _CACHE_1F["br"], _CACHE_1F["jr"], _CACHE_1F["n"]


def _eval_BR_BS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv):
    K = 1 + E
    M = 1 + 2 * E
    eG1_n, MG_n, eM_n = _CACHE_1F["br"](E, Z, ZM, RG, RM)
    om_zr = 1 - Z * R_iv
    om_sz2 = 1 - S_iv * S_iv * ZM * ZM
    eG1 = eG1_n / DG_iv
    MG = MG_n / (DG_iv * om_zr * om_zr)
    qG = 2 * K ** 3 * (1 - Z) ** 2 / (om_zr * om_zr)
    eM = eM_n / (DM_iv * M * om_sz2)
    PM = 4 * K * K * ZM * ZM * (1 - S_iv) ** 2 / (om_sz2 * om_sz2)
    qM = 2 * K * K * M * (1 - ZM * ZM) / om_sz2
    eG_t = Z + RG * eG1
    BR_v = MG - (E / 2) * (RM * eM + eG_t) * qG + (eG1 * RM * qM) / 2
    BS_v = -E * PM - K * K * eM + ((RM * eM + Z) * qM) / 2
    return BR_v, BS_v, (eG1, MG, qG, eM, PM, qM, eG_t, om_zr, om_sz2)


def _eval_JR_JS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv, BR_v, BS_v, cache):
    K = 1 + E
    M = 1 + 2 * E
    eG1, _, qG, eM, _, qM, eG_t, om_zr, om_sz2 = cache
    deG1_n, dMG_n, dqG_n, deM_n, dPM_n, dqM_n = _CACHE_1F["jr"](E, Z, ZM, RG, RM)
    DG2 = DG_iv * DG_iv
    DM2 = DM_iv * DM_iv
    om_zr3 = om_zr ** 3
    om_sz2_2 = om_sz2 * om_sz2
    dlFG = 2 * DG_iv / ((1 - Z) * (1 - R_iv) * om_zr)
    dlFM = 2 * M * DM_iv / ((1 - S_iv) * (1 - S_iv * ZM * ZM))
    deG1 = deG1_n / DG2
    dMG = dMG_n / (DG2 * om_zr3)
    dqG = dqG_n / om_zr3
    deM = deM_n / (DM2 * M * om_sz2_2)
    dPM = dPM_n / (om_sz2_2 * om_sz2)
    dqM = dqM_n / om_sz2_2
    DeG = (-2 * E * Z - 2 * RG * eG1 + RG * deG1) / dlFG
    DeM = (-2 * E * RM * eM + RM * deM) / dlFM
    JR_v = ((-2 / dlFG) * BR_v + dMG / dlFG
            - (E / 2) * ((DeM + DeG) * qG + (RM * eM + eG_t) * (dqG / dlFG))
            + ((deG1 / dlFG) * RM * qM + eG1 * (-2 * E * RM / dlFM) * qM + eG1 * RM * (dqM / dlFM)) / 2)
    JS_v = ((-2 * E / dlFM) * BS_v - E * (dPM / dlFM) - K * K * (deM / dlFM)
            + ((DeM - 2 * E * Z / dlFG) * qM + (RM * eM + Z) * (dqM / dlFM)) / 2)
    return JR_v, JS_v


def _eval_BdB0_pt_1f(k, u, d, zero_mpf):
    m, a, v = 2 * k - 1, k - 1, u + d
    eu = mp.iv.exp(-2 * u)
    e2Au = mp.iv.exp(-4 * a * u)
    e2k = mp.iv.exp(-4 * k * u)
    e2Mu = eu * e2Au
    ev = mp.iv.exp(-2 * v)
    eyG = mp.iv.exp(-2 * a * v)
    ekv = ev * eyG
    om_eu, om_e2Mu, om_e2k = 1 - eu, 1 - e2Mu, 1 - e2k
    om_ev, om_eyG, om_ekv = 1 - ev, 1 - eyG, 1 - ekv
    if min(om_eu.a, om_e2Mu.a, om_e2k.a, om_ev.a, om_eyG.a, om_ekv.a) <= zero_mpf:
        return None
    r_eu, r_e2Mu, r_e2k = eu / om_eu, e2Mu / om_e2Mu, e2k / om_e2k
    r_ev, r_eyG, r_ekv = ev / om_ev, eyG / om_eyG, ekv / om_ekv
    F1M = 2 * m * (a + m * r_e2Mu - r_eu)
    F1G = 2 * a * a / om_eyG + 2 * k * k * r_ekv - 2 * m * r_ev
    if F1M.a <= zero_mpf or F1G.a <= zero_mpf:
        return None
    EM_num = 2 * (r_eu + 4 * a * k * r_e2k - m * m * r_e2Mu)
    EG_num = 2 * (a * a * r_eyG + (2 - k) * k * r_ekv - r_ev)
    eM, eG = EM_num / F1M, EG_num / F1G
    pm = (2 * k * om_eu / om_e2k) ** 2 * e2Mu
    pg = (k * om_ev / om_ekv) ** 2 * eyG
    qm = 2 * k * k * m * eu * (1 - e2Au) / om_e2k
    qg = 2 * k ** 3 * ev * (om_eyG / om_ekv) ** 2
    dq = 2 * k * k * a + qg - qm
    B = (pg - pm) - ((eM + eG) / (2 * a)) * dq
    return B, (k, m, a, eu, e2Mu, e2k, ev, eyG, ekv, om_eu, om_e2Mu, om_e2k, om_ev, om_eyG, om_ekv,
               F1M, EM_num, eM, F1G, EG_num, eG, pm, pg, qg, dq)


def _eval_dB0_from_cache_1f(cache):
    (k, m, a, eu, e2Mu, e2k, ev, eyG, ekv, om_eu, om_e2Mu, om_e2k, om_ev, om_eyG, om_ekv,
     F1M, EM_num, eM, F1G, EG_num, eG, pm, pg, qg, dq) = cache
    qG = 2 * k ** 3 - qg
    csU = 4 * eu / (om_eu * om_eu)
    csMU = 4 * e2Mu / (om_e2Mu * om_e2Mu)
    cs2KU = 4 * e2k / (om_e2k * om_e2k)
    dEM_num = -(csU + 8 * a * k * k * cs2KU - m ** 3 * csMU)
    dF1M = m * (csU - m * m * csMU)
    daM = (dEM_num * F1M - EM_num * dF1M) / (2 * a * F1M ** 3)
    csV = 4 * ev / (om_ev * om_ev)
    csAV = 4 * eyG / (om_eyG * om_eyG)
    csKV = 4 * ekv / (om_ekv * om_ekv)
    dEG_num = -(a ** 3 * csAV + (2 - k) * k * k * csKV - csV)
    dF1G = m * csV - a ** 3 * csAV - k ** 3 * csKV
    daG = -(dEG_num * F1G - EG_num * dF1G) / (2 * a * F1G ** 3)
    return (((-1 + eM + (k + 1) * eG) / a) * pg + ((2 + eM - m * eG) / (2 * a)) * pm
            - (daM - daG) * dq - ((eM + eG) ** 2 / (2 * a)) * qG)


def _eval_B_jet_1f(K, U, D, zero_mpf):
    M, A, V = 2 * K - 1, K - 1, U + D
    eu = (-2 * U).exp()
    e2Au = (-4 * A * U).exp()
    e2k = (-4 * K * U).exp()
    e2Mu = eu * e2Au
    ev = (-2 * V).exp()
    eyG = (-2 * A * V).exp()
    ekv = ev * eyG
    om_eu, om_e2Mu, om_e2k = 1 - eu, 1 - e2Mu, 1 - e2k
    om_ev, om_eyG, om_ekv = 1 - ev, 1 - eyG, 1 - ekv
    if min(om_eu.v.a, om_e2Mu.v.a, om_e2k.v.a, om_ev.v.a, om_eyG.v.a, om_ekv.v.a) <= zero_mpf:
        return None
    r_eu, r_e2Mu, r_e2k = eu / om_eu, e2Mu / om_e2Mu, e2k / om_e2k
    r_ev, r_eyG, r_ekv = ev / om_ev, eyG / om_eyG, ekv / om_ekv
    F1M = 2 * M * (A + M * r_e2Mu - r_eu)
    F1G = 2 * A * A / om_eyG + 2 * K * K * r_ekv - 2 * M * r_ev
    if F1M.v.a <= zero_mpf or F1G.v.a <= zero_mpf:
        return None
    EM_num = 2 * (r_eu + 4 * A * K * r_e2k - M * M * r_e2Mu)
    EG_num = 2 * (A * A * r_eyG + (2 - K) * K * r_ekv - r_ev)
    eM, eG = EM_num / F1M, EG_num / F1G
    PM = (2 * K * om_eu / om_e2k) ** 2 * e2Mu
    PG = (K * om_ev / om_ekv) ** 2 * eyG
    qM = 2 * K * K * M * eu * (1 - e2Au) / om_e2k
    qG = 2 * K ** 3 * ev * (om_eyG / om_ekv) ** 2
    dQ = 2 * K * K * A + qG - qM
    Bj = (PG - PM) - ((eM + eG) / (2 * A)) * dQ
    return Bj, (K, M, A, eu, e2Mu, e2k, ev, eyG, ekv, om_eu, om_e2Mu, om_e2k, om_ev, om_eyG, om_ekv,
                F1M, EM_num, eM, F1G, EG_num, eG, PM, PG, qG, dQ)


def _ln_FM_over_FG_same_u_iv(K, u_iv):
    E, M = K - 1, 2 * K - 1
    s = mp.iv.exp(-2 * u_iv)
    zM = mp.iv.exp(-2 * E * u_iv)
    return 2 * E * K * u_iv + M * mp.iv.log(1 - s * zM * zM) - E * mp.iv.log(1 - zM) - K * mp.iv.log(1 - s * zM)


def _ln_FM_over_FG_uv_iv(K, u_iv, v_iv):
    E, M = K - 1, 2 * K - 1
    s = mp.iv.exp(-2 * u_iv)
    zM = mp.iv.exp(-2 * E * u_iv)
    r = mp.iv.exp(-2 * v_iv)
    z = mp.iv.exp(-2 * E * v_iv)
    return (2 * E * (M * u_iv - E * v_iv)
            + M * (mp.iv.log(1 - s * zM * zM) + mp.iv.log(1 - r) - mp.iv.log(1 - s))
            - E * mp.iv.log(1 - z) - K * mp.iv.log(1 - r * z))


def _check_EZ_box_1f(E, Z, ZM, zero_mpf, ln2_iv):
    if ZM.b < Z.a:
        return "ord"
    K, M = 1 + E, 1 + 2 * E
    zcap = ((1 + 2 * E.b) / (2 * (1 + E.b))).b
    if Z.a >= zcap:
        return "zcap"
    R_iv = _z_pow_inv_e(Z, E, zero_mpf)
    S_iv = _z_pow_inv_e(ZM, E, zero_mpf)
    if (S_iv * ZM * ZM - Z).a >= zero_mpf:
        return "cone"
    h_lhs = Z * (1 - R_iv) * (1 - S_iv * S_iv * ZM * ZM)
    h_rhs = (Z + S_iv * ZM * ZM) * (1 - R_iv * Z) * (1 - S_iv)
    if (h_lhs - h_rhs).b <= zero_mpf:
        return "h"
    if Z.a > zero_mpf and ZM.a > zero_mpf:
        lnFM = M * (-mp.iv.log(ZM) + mp.iv.log(1 - S_iv * ZM * ZM) - mp.iv.log(1 - S_iv))
        lnFG = -E * mp.iv.log(Z) + E * mp.iv.log(1 - Z) + K * mp.iv.log(1 - R_iv * Z) - M * mp.iv.log(1 - R_iv)
        if (lnFM - lnFG - M * ln2_iv).b <= zero_mpf:
            return "lam"
    RG, RM = R_iv / (E * E), S_iv / E
    DG_iv = (1 - R_iv) * (1 - R_iv * Z * Z) - M * RG * (1 - Z) ** 2
    DM_iv = (1 - S_iv) * (1 + S_iv * ZM * ZM) - RM * (1 - ZM * ZM)
    if DG_iv.a <= zero_mpf or DM_iv.a <= zero_mpf:
        return None
    BR_v, BS_v, c = _eval_BR_BS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv)
    rat_lo = (E.a * mp.iv.exp(mp.iv.log(ZM.a / Z.b) / E.b)).a if (Z.b > zero_mpf and ZM.a >= Z.b) else E.a
    if BS_v.b < zero_mpf and (BR_v + rat_lo * BS_v).b < zero_mpf:
        return "Bneg"
    if BR_v.a > zero_mpf and BS_v.a > zero_mpf:
        return "Bpos"
    rat_hi = None
    if Z.a > zero_mpf:
        rat_hi = (E.b * mp.iv.exp(mp.iv.log(ZM.b / Z.a) / E.a)).b if ZM.b >= Z.a else E.b
        Bn = BR_v + mp.iv.mpf([rat_lo, rat_hi]) * BS_v
        if Bn.a > zero_mpf:
            return "Bpos"
        if Bn.b < zero_mpf:
            return "Bneg"
    JR_v, JS_v = _eval_JR_JS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv, BR_v, BS_v, c)
    if BR_v.a > zero_mpf and BS_v.b < zero_mpf and (JR_v * BS_v - BR_v * JS_v).a > zero_mpf:
        return "elim"
    if BR_v.b < zero_mpf and BS_v.a > zero_mpf and (JR_v * BS_v - BR_v * JS_v).b < zero_mpf:
        return "elim2"
    if rat_hi is not None:
        if (JR_v + mp.iv.mpf([rat_lo, rat_hi]) * JS_v).b < zero_mpf:
            return "Jn"
    elif JS_v.b < zero_mpf and (JR_v + rat_lo * JS_v).b < zero_mpf:
        return "Jn"
    return None


def _check_KUD_box_1f(K, U, D, zero_mpf, zero_iv, one_iv, ln2_iv, k_raw_hi, u_raw_lo, d_jet_hi):
    E, M = K - 1, 2 * K - 1
    ub = mp.iv.mpf(U.b)
    if (_ln_FM_over_FG_same_u_iv(K, ub) - M * ln2_iv).b <= zero_mpf:
        return "lam0"
    v_lo = mp.iv.mpf(U.a) + mp.iv.mpf(D.a)
    if (_ln_FM_over_FG_uv_iv(K, ub, v_lo) - M * ln2_iv).b <= zero_mpf:
        return "lam"
    V = U + D
    Z, ZM = mp.iv.exp(-2 * E * V), mp.iv.exp(-2 * E * U)
    R_iv, S_iv = mp.iv.exp(-2 * V), mp.iv.exp(-2 * U)
    h_lhs = ((1 - R_iv) * (1 - S_iv * S_iv * ZM * ZM)) / ((1 - R_iv * Z) * (1 - S_iv))
    h_rhs = 1 + mp.iv.exp(-2 * (K * U - E * D))
    if (h_lhs - h_rhs).b <= zero_mpf:
        return "h"
    if K.a <= k_raw_hi or U.b >= u_raw_lo:
        RG, RM = R_iv / (E * E), S_iv / E
        DG_iv = (1 - R_iv) * (1 - R_iv * Z * Z) - M * RG * (1 - Z) ** 2
        DM_iv = (1 - S_iv) * (1 + S_iv * ZM * ZM) - RM * (1 - ZM * ZM)
        if DG_iv.a > zero_mpf and DM_iv.a > zero_mpf:
            rat = E * mp.iv.exp(2 * D)
            BR_v, BS_v, c = _eval_BR_BS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv)
            Bn = BR_v + rat * BS_v
            if Bn.a > zero_mpf or Bn.b < zero_mpf:
                return "B_raw"
            JR_v, JS_v = _eval_JR_JS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv, BR_v, BS_v, c)
            if BR_v.a > zero_mpf and BS_v.b < zero_mpf and (JR_v * BS_v - BR_v * JS_v).a > zero_mpf:
                return "elim"
            if (JR_v + rat * JS_v).b < zero_mpf:
                return "J_raw"
    if U.delta > d_jet_hi or D.delta > d_jet_hi:
        return None
    kc, uc, dc = _exact_mid_pt(K), _exact_mid_pt(U), _exact_mid_pt(D)
    pt_res = _eval_BdB0_pt_1f(kc, uc, dc, zero_mpf)
    if pt_res is None:
        return None
    Bc, pt_cache = pt_res
    jet_res = _eval_B_jet_1f(IVJet3(K, one_iv, zero_iv, zero_iv),
                             IVJet3(U, zero_iv, one_iv, zero_iv),
                             IVJet3(D, zero_iv, zero_iv, one_iv), zero_mpf)
    if jet_res is None:
        return None
    Bj, jet_cache = jet_res
    dK, dU, dD = K - kc, U - uc, D - dc
    B_mv = Bc + Bj.dk * dK + Bj.du * dU + Bj.dd * dD
    if B_mv.a > zero_mpf or B_mv.b < zero_mpf:
        return "B_mv"
    dB0c = _eval_dB0_from_cache_1f(pt_cache)
    dB0j = _eval_dB0_from_cache_1f(jet_cache)
    dB0_mv = dB0c + dB0j.dk * dK + dB0j.du * dU + dB0j.dd * dD
    if dB0_mv.b < zero_mpf:
        return "dB0_mv"
    return None


def _run_1b_strip_worker(args):
    idx, e1_n, e2_n, eq = args
    zero_mpf, _, _, ln2_iv = _iv_init_prec()
    _ensure_1f_compiled(verify_all=False)
    ts = time.time()
    e_lo, e_hi = _iv_rat(e1_n, eq), _iv_rat(e2_n, eq)
    zcap = ((1 + 2 * e_hi) / (2 * (1 + e_hi))).b
    st = [(_mk_iv(e_lo, e_hi), mp.iv.mpf([zero_mpf, zcap]), mp.iv.mpf([zero_mpf, zcap]))]
    ne, cnt = 0, {}
    while st:
        E, Z, ZM = st.pop()
        if ZM.b < Z.a:
            continue
        ne += 1
        tag = _check_EZ_box_1f(E, Z, ZM, zero_mpf, ln2_iv)
        if tag is not None:
            cnt[tag] = cnt.get(tag, 0) + 1
            continue
        we = float(E.delta) / float(E.a)
        wz = float(Z.delta) / 0.4
        wzm = float(ZM.delta) / 0.4
        if we >= wz and we >= wzm:
            E1, E2 = _split_iv(E)
            st.extend([(E1, Z, ZM), (E2, Z, ZM)])
        elif wz >= wzm:
            Z1, Z2 = _split_iv(Z)
            st.extend([(E, Z1, ZM), (E, Z2, ZM)])
        else:
            ZM1, ZM2 = _split_iv(ZM)
            st.extend([(E, Z, ZM1), (E, Z, ZM2)])
    return idx, e1_n, e2_n, eq, len(st), ne, cnt, time.time() - ts


def _run_p4_strip_worker(args):
    idx, p1, p2, q, u0_num, u0_den, dcut_num, dcut_den = args
    zero_mpf, zero_iv, one_iv, ln2_iv = _iv_init_prec()
    _ensure_1f_compiled(verify_all=False)
    k_raw_hi = _iv_rat(29, 20).a
    u_raw_lo = _iv_rat(3, 2).a
    d_jet_hi = _iv_rat(7, 20).a
    ts = time.time()
    k_lo, k_hi = _iv_rat(p1, q), _iv_rat(p2, q)
    K0 = _mk_iv(k_lo, k_hi)
    u_lo, u_hi = _w0_iv(k_hi).a, _iv_rat(u0_num, u0_den)
    D_cut = _iv_rat(dcut_num, dcut_den)
    stack = [(K0, _mk_iv(u_lo, u_hi), _mk_iv(zero_iv, D_cut))]
    ne, cnt = 0, {}
    while stack:
        K, U, D = stack.pop()
        E = K - 1
        if U.b <= _w0_iv(K.b).a:
            cnt["w0"] = cnt.get("w0", 0) + 1
            continue
        if (K * U - E * D).b <= zero_mpf:
            cnt["cone"] = cnt.get("cone", 0) + 1
            continue
        ne += 1
        tag = _check_KUD_box_1f(K, U, D, zero_mpf, zero_iv, one_iv, ln2_iv, k_raw_hi, u_raw_lo, d_jet_hi)
        if tag is not None:
            cnt[tag] = cnt.get(tag, 0) + 1
            continue
        wk = 2.0 * float(K.delta) / float(E.a)
        wu = float(U.delta) / max(float(U.a), 0.25)
        wd = float(D.delta) / 0.5
        if wk >= wu and wk >= wd:
            K1, K2 = _split_iv(K)
            stack.extend([(K1, U, D), (K2, U, D)])
        elif wd >= wu:
            D1, D2 = _split_iv(D)
            stack.extend([(K, U, D1), (K, U, D2)])
        else:
            U1, U2 = _split_iv(U)
            stack.extend([(K, U1, D), (K, U2, D)])
    return idx, p1, p2, q, float(u_lo), u0_num / u0_den, len(stack), ne, cnt, time.time() - ts


def run_suite_1f():
    print("=" * 100)
    print("SUITE 1F (Theorem A4, Category II): Unconditional zero-float mpmath.iv + exact SymPy certification")
    print("         of fold transversality dB/dtau|_{B=0} < 0 across ALL kappa in (1, 2] (ALL p in [4/3, 2))")
    print("=" * 100)
    zero_mpf, _, _, ln2_iv = _iv_init_prec()
    tsym = time.time()
    _, _, n_sym = _ensure_1f_compiled(verify_all=True)
    assert n_sym == 18
    print(f"  SymPy symbolic-kappa rational/polynomial identities: {n_sym}/18 == 0 + CSE compiled in {time.time() - tsym:.2f}s")

    # Piece 1A: kappa in (1, 1.05] (eps in (0, 1/20]), ALL physical arches v > u > w_0(kappa)
    t1a = time.time()
    assert 400 * (11 ** 20) * 1000 < 21 ** 20
    assert 20 * (11 ** 20) * 10000 < 21 ** 20
    assert (mp.iv.log(_iv_rat(21, 11)) - _iv_rat(1, 10)).a > zero_mpf
    assert 11 * 100 < 53 * 21
    RG1, RM1 = _iv_box(0, 1, 1000), _iv_box(0, 1, 10000)
    ok1a = 0
    for ie in range(5):
        E = _iv_box(ie, ie + 1, 100)
        R_iv, S_iv = E * E * RG1, E * RM1
        for iz in range(12):
            Z = _iv_box(iz * 53, (iz + 1) * 53, 1200)
            DG_iv = (1 - R_iv) * (1 - R_iv * Z * Z) - (1 + 2 * E) * RG1 * (1 - Z) ** 2
            assert DG_iv.a > zero_mpf
            for izm in range(iz, 12):
                ZM = _iv_box(izm * 53, (izm + 1) * 53, 1200)
                DM_iv = (1 - S_iv) * (1 + S_iv * ZM * ZM) - RM1 * (1 - ZM * ZM)
                assert DM_iv.a > zero_mpf
                BR_v, BS_v, c = _eval_BR_BS_1f(E, Z, ZM, RG1, RM1, R_iv, S_iv, DG_iv, DM_iv)
                JR_v, JS_v = _eval_JR_JS_1f(E, Z, ZM, RG1, RM1, R_iv, S_iv, DG_iv, DM_iv, BR_v, BS_v, c)
                assert BR_v.a > zero_mpf and BS_v.b < zero_mpf and (JR_v * BS_v - BR_v * JS_v).a > zero_mpf
                ok1a += 1
    print(f"  Piece 1A [k in (1, 1.05], ALL arches]: rem=0, certified boxes={ok1a} ({time.time() - t1a:.2f}s)")

    # Piece 1B: kappa in [1.05, 1.25] (eps in [1/20, 1/4]), ALL physical arches via exact (E, Z, ZM) branch-and-bound
    t1b = time.time()
    p1b_specs = [(0, 1, 2, 20), (1, 2, 3, 20), (2, 3, 4, 20), (3, 8, 9, 40), (4, 9, 10, 40)]
    # Exact contiguous rational cover check of [1/20, 1/4]
    assert p1b_specs[0][1] * 20 == p1b_specs[0][3] and p1b_specs[-1][2] * 4 == p1b_specs[-1][3]
    for j in range(len(p1b_specs) - 1):
        assert p1b_specs[j][2] * p1b_specs[j + 1][3] == p1b_specs[j + 1][1] * p1b_specs[j][3]
    with ProcessPoolExecutor(max_workers=min(5, os.cpu_count() or 4)) as ex:
        res1b = list(ex.map(_run_1b_strip_worker, p1b_specs))
    tot1b_ne = sum(r[5] for r in res1b)
    tot1b_rem = sum(r[4] for r in res1b)
    for _, e1_n, e2_n, eq, rem, ne, cnt, dt in res1b:
        print(f"    1B k in [{1 + e1_n / eq:.3f}, {1 + e2_n / eq:.3f}]: rem={rem} ne={ne:5d} {dict(sorted(cnt.items()))} ({dt:.2f}s)")
    assert tot1b_rem == 0
    print(f"  Piece 1B [k in [1.05, 1.25], ALL arches]: rem={tot1b_rem}, evals={tot1b_ne} ({time.time() - t1b:.2f}s)")

    # Piece 2: kappa in [1.25, 2.00], ALL u >= U0(strip), v > u
    p2_strips = [
        (25, 26, 20, 7, 2),  # [1.25, 1.30], U0 = 7/2
        (26, 29, 20, 3, 1),  # [1.30, 1.45], U0 = 3
        (29, 35, 20, 5, 2),  # [1.45, 1.75], U0 = 5/2
        (35, 40, 20, 2, 1),  # [1.75, 2.00], U0 = 2
    ]
    fine_strips = [(p, p + 1, q, u0n, u0d) for p1, p2, q, u0n, u0d in p2_strips for p in range(p1, p2)]
    # Exact contiguous rational cover check of [5/4, 2]
    assert fine_strips[0][0] * 4 == 5 * fine_strips[0][2] and fine_strips[-1][1] == 2 * fine_strips[-1][2]
    for j in range(len(fine_strips) - 1):
        assert fine_strips[j][1] * fine_strips[j + 1][2] == fine_strips[j + 1][0] * fine_strips[j][2]
    t2 = time.time()
    ok2 = 0
    for p1, p2, q, u0n, u0d in fine_strips:
        U0 = _iv_rat(u0n, u0d)
        e2U0 = mp.iv.exp(-2 * U0)
        e_lo, e_hi = _iv_rat(p1 - q, q), _iv_rat(p2 - q, q)
        E = _mk_iv(e_lo, e_hi)
        k_hi = 1 + e_hi
        z_cap1 = (2 * k_hi - 1) / (2 * k_hi)
        z_cap2 = mp.iv.exp(-2 * U0 * e_lo)
        z_hi = z_cap1.b if z_cap1.b < z_cap2.b else z_cap2.b
        RG = mp.iv.mpf([zero_mpf, (e2U0 / (e_lo * e_lo)).b])
        RM = mp.iv.mpf([zero_mpf, (e2U0 / e_lo).b])
        R_iv = mp.iv.mpf([zero_mpf, e2U0.b])
        S_iv = mp.iv.mpf([zero_mpf, e2U0.b])
        nz = 16
        for iz in range(nz):
            Z = mp.iv.mpf([(z_hi * iz / nz).a, (z_hi * (iz + 1) / nz).b])
            DG_iv = (1 - R_iv) * (1 - R_iv * Z * Z) - (1 + 2 * E) * RG * (1 - Z) ** 2
            assert DG_iv.a > zero_mpf
            for izm in range(iz, nz):
                ZM = mp.iv.mpf([(z_hi * izm / nz).a, (z_hi * (izm + 1) / nz).b])
                DM_iv = (1 - S_iv) * (1 + S_iv * ZM * ZM) - RM * (1 - ZM * ZM)
                assert DM_iv.a > zero_mpf
                BR_v, BS_v, c = _eval_BR_BS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv)
                JR_v, JS_v = _eval_JR_JS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv, BR_v, BS_v, c)
                assert BR_v.a > zero_mpf and BS_v.b < zero_mpf and (JR_v * BS_v - BR_v * JS_v).a > zero_mpf
                ok2 += 1
    print(f"  Piece 2  [k in [1.25, 2.00], ALL u >= U0]: rem=0, certified boxes={ok2} ({time.time() - t2:.2f}s)")

    # Piece 3: kappa in [1.25, 2.00], w_0(kappa) <= u <= U0, D = v - u >= 3/2 to +infinity (proves B < 0!)
    t3 = time.time()
    dcut_num, dcut_den = 3, 2
    D_cut = _iv_rat(dcut_num, dcut_den)
    e2Dcut = mp.iv.exp(2 * D_cut)
    ok3 = 0
    for p1, p2, q, u0n, u0d in fine_strips:
        k_lo, k_hi = _iv_rat(p1, q), _iv_rat(p2, q)
        u_lo, u_hi = _w0_iv(k_hi).a, _iv_rat(u0n, u0d)
        st = [(_mk_iv(k_lo, k_hi), _mk_iv(u_lo, u_hi))]
        while st:
            K, U = st.pop()
            E = K - 1
            if U.b <= _w0_iv(K.b).a or (K * U - D_cut * E).b <= zero_mpf:
                ok3 += 1
                continue
            if (_ln_FM_over_FG_same_u_iv(K, mp.iv.mpf(U.b)) - (2 * K - 1) * ln2_iv).b <= zero_mpf:
                ok3 += 1
                continue
            V_lo = U + D_cut
            Z = mp.iv.mpf([zero_mpf, mp.iv.exp(-2 * E * V_lo).b])
            ZM = mp.iv.exp(-2 * E * U)
            R_iv = mp.iv.mpf([zero_mpf, mp.iv.exp(-2 * V_lo).b])
            S_iv = mp.iv.exp(-2 * U)
            RG, RM = R_iv / (E * E), S_iv / E
            DG_iv = (1 - R_iv) * (1 - R_iv * Z * Z) - (2 * K - 1) * RG * (1 - Z) ** 2
            DM_iv = (1 - S_iv) * (1 + S_iv * ZM * ZM) - RM * (1 - ZM * ZM)
            if DG_iv.a > zero_mpf and DM_iv.a > zero_mpf:
                BR_v, BS_v, _ = _eval_BR_BS_1f(E, Z, ZM, RG, RM, R_iv, S_iv, DG_iv, DM_iv)
                if BS_v.b < zero_mpf and (BR_v + (E * e2Dcut) * BS_v).b < zero_mpf:
                    ok3 += 1
                    continue
            wk, wu = float(K.delta) / float(E.a), float(U.delta) / float(U.a)
            if wu >= wk:
                U1, U2 = _split_iv(U)
                st.extend([(K, U1), (K, U2)])
            else:
                K1, K2 = _split_iv(K)
                st.extend([(K1, U), (K2, U)])
    print(f"  Piece 3  [k in [1.25, 2.00], D >= 3/2 to +inf]: rem=0, certified boxes={ok3} ({time.time() - t3:.2f}s)")

    # Piece 4: compact non-singular box kappa in [1.25, 2.00], w_0(kappa) <= u <= U0, D in [0, 3/2]
    t4 = time.time()
    p4_strips = []
    for p1, p2, q, u0n, u0d in fine_strips:
        if p1 < 29 or p1 >= 35:
            p4_strips.append((2 * p1, 2 * p1 + 1, 2 * q, u0n, u0d))
            p4_strips.append((2 * p1 + 1, 2 * p2, 2 * q, u0n, u0d))
        else:
            p4_strips.append((p1, p2, q, u0n, u0d))
    # Exact contiguous rational cover check of [5/4, 2]
    assert p4_strips[0][0] * 4 == 5 * p4_strips[0][2] and p4_strips[-1][1] == 2 * p4_strips[-1][2]
    for j in range(len(p4_strips) - 1):
        assert p4_strips[j][1] * p4_strips[j + 1][2] == p4_strips[j + 1][0] * p4_strips[j][2]
    tasks = [(idx, p1, p2, q, u0n, u0d, dcut_num, dcut_den) for idx, (p1, p2, q, u0n, u0d) in enumerate(p4_strips)]
    n_workers = min(10, os.cpu_count() or 4)
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        res4 = list(ex.map(_run_p4_strip_worker, tasks))
    tot4_ne = sum(r[7] for r in res4)
    tot4_rem = sum(r[6] for r in res4)
    tot4_cnt = {}
    for idx, p1, p2, q, ulo, uhi, rem, ne, cnt, dt in res4:
        for k_tag, v_tag in cnt.items():
            tot4_cnt[k_tag] = tot4_cnt.get(k_tag, 0) + v_tag
        print(f"    P4 {idx:2d} k in [{p1 / q:.3f}, {p2 / q:.3f}] u in [{ulo:.2f}, {uhi:.1f}]: rem={rem} ne={ne:5d} {dict(sorted(cnt.items()))} ({dt:.2f}s)")
    assert tot4_rem == 0
    print(f"  Piece 4  [k in [1.25, 2.00], compact D in [0, 3/2]]: rem={tot4_rem}, evals={tot4_ne}, tags={dict(sorted(tot4_cnt.items()))} ({time.time() - t4:.2f}s)")
    print(f"  GLOBAL SUMMARY (ALL kappa in (1, 2], ALL p in [4/3, 2), ALL Lambda > 2^(2k-1)):")
    print(f"    Piece 1A={ok1a} boxes, Piece 1B={tot1b_ne} evals (rem=0), Piece 2={ok2} boxes, Piece 3={ok3} boxes, Piece 4={tot4_ne} evals (rem=0)")
    print("SUITE 1F PASS (UNCONDITIONAL GLOBAL COMPLEX n = 2 CAPPED DUALITY CERTIFIED ACROSS ALL p in [4/3, 2))")


def run_suite_2():
    print("=" * 100)
    print("SUITE 2 (Category III): fixed-Lambda arch scans -- unique fold, transversality, monotone g")
    print("=" * 100)
    total, good_unique = 0, 0
    tot_le2, good_g_le2, viol_gt2 = 0, 0, 0
    worst_ratio = mp.mpf(0)
    for kf, mults, dps in [("1.05", ["1.02", "1.3", "3", "30"], 120), ("1.1", ["1.02", "1.3", "3", "30", "1000"], 100),
                           ("1.25", ["1.02", "1.3", "3", "30", "1000"], 60), ("1.5", ["1.02", "1.3", "3", "30", "1000"], 50),
                           ("1.75", ["1.02", "1.3", "3", "30", "1000"], 50), ("2", ["1.02", "1.3", "3", "30", "1000"], 50),
                           ("2.5", ["1.02", "3", "1000"], 50), ("3", ["1.02", "3", "1000"], 50), ("5", ["1.02", "3", "1000"], 50)]:
        mp.mp.dps = dps
        k = mp.mpf(kf)
        for mult in mults:
            lam = mp.mpf(mult) * 2 ** (2 * k - 1)
            a, b = arch_endpoints_mp(k, lam)
            fracs = [mp.mpf("1e-6"), mp.mpf("1e-4"), mp.mpf("1e-3")] + [(mp.mpf(i) + mp.mpf("0.5")) / 24 for i in range(24)] + [1 - mp.mpf("1e-4")]
            vs = [a + (b - a) * f for f in fracs]
            us = [u_of_v_mp(k, lam, v) for v in vs]
            hmin = min(irreducible_h(k, u, v) for u, v in zip(us, vs))
            bs = [fold_b(k, u, v) for u, v in zip(us, vs)]
            gs = [fold_g(k, u, v) for u, v in zip(us, vs)]
            changes = [i for i in range(len(bs) - 1) if (bs[i] > 0) != (bs[i + 1] > 0)]
            g_viol = sum(1 for i in range(len(gs) - 1) if not gs[i + 1] < gs[i])
            dbz = []
            for i in changes:
                vz = mp_bisect(lambda t: fold_b(k, u_of_v_mp(k, lam, t), t), vs[i], vs[i + 1], 120)
                uz = u_of_v_mp(k, lam, vz)
                dbz.append(fold_db_at_zero(k, uz, vz))
                worst_ratio = max(worst_ratio, dbz[-1] / abs(fold_db_numeric(k, uz, vz)))
            total += 1
            uniq = (hmin > 0 and bs[0] > 0 and bs[-1] < 0 and len(changes) == 1 and dbz[0] < 0)
            good_unique += int(uniq)
            if k <= 2:
                tot_le2 += 1
                good_g_le2 += int(g_viol == 0)
            else:
                viol_gt2 += int(g_viol > 0)
            print(f"  kappa={kf:>4} Lam/2^(2k-1)={mult:>5}: min h={mp.nstr(hmin, 3):>10}  B(left)={mp.nstr(bs[0], 3):>10}  B(right)={mp.nstr(bs[-1], 3):>10}  sign changes={len(changes)}  dB/dtau at fold={[mp.nstr(x, 4) for x in dbz]}  g decreasing violations={g_viol}/{len(gs) - 1}")
    print(f"  SUMMARY: {good_unique}/{total} arches with exactly one transversal fold (B: + -> -, dB/dtau < 0)")
    print(f"  SUMMARY: kappa <= 2 (p in [4/3, 2)): {good_g_le2}/{tot_le2} arches with g = dP/dalpha - dQ strictly decreasing on all 27 grid steps")
    print(f"  SUMMARY: kappa > 2 (p < 4/3): g fails to be monotone on {viol_gt2}/{total - tot_le2} arches (the fold is still unique there)")
    assert good_unique == total and good_g_le2 == tot_le2
    print("SUITE 2 PASS")


def run_suite_2b():
    print("=" * 100)
    print("SUITE 2B (Category III): the Lambda-free fold locus Z_k = {B = 0} for k in (1, 2] -- one branch, J < 0, Lambda_fold increasing")
    print("=" * 100)
    mp.mp.dps = 80
    worst_rate = mp.mpf(0)
    for kf, wf in [("1.3", "0.4"), ("1.7", "2.5"), ("2", "7")]:
        kk, ww = mp.mpf(kf), mp.mpf(wf)
        dm_num = mp.diff(lambda s: alpha_m_mp(kk, s), ww) / dlnf_m_du(kk, ww)
        dg_num = mp.diff(lambda s: alpha_g_mp(kk, s), ww) / dlnf_g_dv(kk, ww)
        worst_rate = max(worst_rate, abs(blocks_m_mp(kk, ww)[3] - dm_num), abs(blocks_g_mp(kk, ww)[3] - dg_num))
    print(f"  closed-form alpha rates vs numerical derivatives (3 points x 2 sides): max error {mp.nstr(worst_rate, 3)}")
    assert worst_rate < mp.mpf(10) ** (-50)
    kaps = ["1.01", "1.02", "1.05", "1.1", "1.2", "1.3", "1.4", "1.5", "1.6", "1.7", "1.8", "1.9", "1.95", "2"]
    vs = [mp.mpf(10) ** (mp.mpf(-2) + mp.mpf(i) * mp.mpf("3.5") / 24) for i in range(25)]
    npts = nfeas = 0
    one_root_all, mono_all, neg_all, h_all = True, True, True, True
    worst = -mp.inf
    for kf in kaps:
        k = mp.mpf(kf)
        rmin = (k - 1) / (2 * k - 1)
        lnl0 = (2 * k - 1) * mp.log(2)
        lams, rates, hs, nroot = [], [], [], 0
        for v in vs:
            grid = [v * (rmin + (1 - rmin) * mp.mpf(j) / 40) for j in range(1, 40)] + [v * (1 + mp.mpf(j) / 10) for j in range(31)]
            bs = [fold_locus_point(k, uu, v)[0] for uu in grid]
            ch = [i for i in range(len(bs) - 1) if (bs[i] > 0) != (bs[i + 1] > 0)]
            if len(ch) != 1:
                one_root_all = False
                continue
            nroot += 1
            uz = mp_bisect(lambda s: fold_locus_point(k, s, v)[0], grid[ch[0]], grid[ch[0] + 1], 110)
            _, jz, dpz, lnl, hz = fold_locus_point(k, uz, v)
            rates.append(jz / dpz)
            lams.append(lnl)
            neg_all = neg_all and jz < 0
            if lnl > lnl0:
                nfeas += 1
                hs.append(hz)
            npts += 1
        mono = all(lams[i + 1] > lams[i] for i in range(len(lams) - 1))
        mono_all = mono_all and mono
        worst = max(worst, max(rates))
        h_all = h_all and all(h > 0 for h in hs)
        print(f"  kappa={kf:>4}: one root of B(., v) in (r_min v, 4v) at {nroot}/25 v-values;  max dlnR/dtau on Z_k = {mp.nstr(max(rates), 4):>11};"
              f"  Lambda_fold strictly increasing = {mono};  Lambda_fold/2^(2k-1) from {mp.nstr(mp.exp(lams[0] - lnl0), 4)} to {mp.nstr(mp.exp(lams[-1] - lnl0), 4)};"
              f"  admissible points (Lambda > 2^(2k-1)) {len(hs)}, all irreducible (h > 0) = {all(h > 0 for h in hs)}")
    print(f"  SUMMARY: {npts} fold-locus points (14 kappa x 25 v in [0.01, 31.6]); J < 0 at all = {neg_all}; max dlnR/dtau = {mp.nstr(worst, 4)};"
          f" Lambda_fold increasing on all 14 branches = {mono_all}; admissible points = {nfeas}")
    assert one_root_all and mono_all and neg_all and h_all and npts == 350
    print("SUITE 2B PASS")


def rg_block(p, m, n, cache, rg32):
    key = (p, m, n)
    if key not in cache:
        cache[key] = continue_rg_dk_np(p, m, n, rg32)
    return cache[key]


def run_suite_3(rg32):
    print("=" * 100)
    print("SUITE 3 (Category III): RG-seeded complex Holden blocks -- Bargmann fluxes and gauge-reduced flux Jacobian")
    print("=" * 100)
    rng = np.random.default_rng(20261129)
    cache = {}
    grand = {3: [0, 0, 0.0], 4: [0, 0, 0.0]}
    jac_min, jac_cnt, leak_max = 1e9, 0, 0.0
    for n, ntr in [(3, 16), (4, 16)]:
        for (a, b) in ANCHORS_P:
            p = a / b
            kap = p / (2.0 * (p - 1.0))
            for m in [2, 10]:
                res = rg_block(p, m, n, cache, rg32)
                if res is None:
                    continue
                Lam, dR, XR = res
                nconv = ncyc_blk = 0
                worst = 0.0
                for tr in range(ntr):
                    sc = [0.01, 0.05, 0.15, 0.3][tr % 4]
                    fac = np.exp(rng.normal(0.0, sc, n))
                    fac[0] = 1.0
                    d = dR * fac
                    ph = np.exp(1j * rng.uniform(-np.pi, np.pi, (n, n)))
                    ph = np.triu(ph, 1)
                    ph = ph + ph.conj().T + np.eye(n)
                    A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
                    X0 = XR * ph + 0.05 * sc * (A + A.conj().T)
                    w, V = eigh(0.5 * (X0 + X0.conj().T))
                    X0 = (V * np.maximum(w, 1e-6)) @ V.conj().T
                    X, r = solve_holden_logX_lm_np(d, X0, Lam, kap, is_complex=True, max_nfev=500)
                    if r > 1e-11:
                        continue
                    nconv += 1
                    ncyc, rel = triangle_flux_stats(X)
                    if ncyc > 0:
                        ncyc_blk += 1
                        worst = max(worst, rel)
                    if n == 4 and fully_connected(X):
                        dg = np.ones(n, dtype=complex)
                        for j in range(1, n):
                            dg[j] = X[0, j] / abs(X[0, j])
                        Xr0 = np.real((dg.conj()[:, None] * X) * dg[None, :])
                        Xr, rr = solve_holden_logX_lm_np(d, Xr0, Lam, kap, is_complex=False, max_nfev=200)
                        if rr < 1e-11 and fully_connected(Xr):
                            sv, leak = gauge_reduced_flux_jacobian(d, Xr, Lam, kap)
                            jac_min = min(jac_min, float(sv[-1] / sv[0]))
                            jac_cnt += 1
                            leak_max = max(leak_max, leak)
                grand[n][0] += nconv
                grand[n][1] += ncyc_blk
                grand[n][2] = max(grand[n][2], worst)
                print(f"  n={n} p={a}/{b} m={m:2d}: converged {nconv:2d}/{ntr}, blocks with >= 1 triangle cycle {ncyc_blk:2d}, max |Im z|/|z| = {worst:.2e}")
    for n in (3, 4):
        print(f"  TOTAL n={n}: converged {grand[n][0]}, with triangle cycles {grand[n][1]}, max relative flux {grand[n][2]:.2e}")
    print(f"  flux Jacobian (gauge-reduced) at {jac_cnt} fully connected real 4x4 blocks: min sigma_min/sigma_max = {jac_min:.3e}, max gauge leakage = {leak_max:.1e}")
    assert grand[3][2] < 1e-10 and grand[4][2] < 1e-10 and grand[3][1] > 0 and grand[4][1] > 0 and jac_cnt > 0 and jac_min > 1e-3 and leak_max < 1e-5
    print("SUITE 3 PASS")


def run_suite_3b(rg32):
    print("=" * 100)
    print("SUITE 3B (Category III; correction of #465): distinct real Holden solutions per FIXED D -- all vs irreducible (connected support)")
    print("=" * 100)
    rng = np.random.default_rng(4651129)
    cache = {}
    max_all_g, max_irr_g, n_irr_g = 0, 0, 0
    sign_tot = {}
    for n in (3, 4):
        for (a, b) in [(7, 4), (3, 2), (4, 3), (5, 4)]:
            p = a / b
            kap = p / (2.0 * (p - 1.0))
            res = rg_block(p, 2, n, cache, rg32)
            if res is None:
                continue
            Lam, dR, XR = res
            xm, xp = roots_kappa_np(Lam, kap)[:2]
            dlist = [dR] + [np.concatenate([[1.0], np.exp(-np.cumsum(rng.uniform(0.2, 2.5, n - 1)))]) for _ in range(3)]
            row_all, row_irr = 0, 0
            for di, d in enumerate(dlist):
                sols, irr = [], 0
                for s in range(20):
                    if di == 0 and s < 6:
                        noise = rng.normal(scale=0.3, size=(n, n))
                        P0 = XR + 0.5 * (noise + noise.T) * np.abs(XR) * (s > 0)
                        w, V = np.linalg.eigh(P0)
                        P0 = (V * np.clip(w, max(0.5 * xm, 1e-8), 2.0 * xp)) @ V.T
                    else:
                        Qr, _ = np.linalg.qr(rng.normal(size=(n, n)))
                        P0 = (Qr * np.exp(rng.uniform(math.log(max(xm, 1e-10)), math.log(xp), n))) @ Qr.T
                    X, r = solve_holden_logX_lm_np(d, P0, Lam, kap, is_complex=False, max_nfev=400)
                    if r > 1e-11:
                        continue
                    inv = holden_invariants(X)
                    if any(np.max(np.abs(inv - q) / (1 + np.abs(q))) < 1e-6 for q in sols):
                        continue
                    sols.append(inv)
                    if graph_connected(X):
                        irr += 1
                        sg = tuple(int(np.sign(z.real)) if abs(z.real) > 1e-9 else 0
                                   for z in (X[i, j] * X[j, kk] * X[kk, i] for i, j, kk in combinations(range(n), 3)))
                        sign_tot[sg] = sign_tot.get(sg, 0) + 1
                        n_irr_g += 1
                row_all, row_irr = max(row_all, len(sols)), max(row_irr, irr)
            max_all_g, max_irr_g = max(max_all_g, row_all), max(max_irr_g, row_irr)
            print(f"  n={n} p={a}/{b} m=2: over 4 fixed D (RG_n + 3 random), max distinct solutions per D = {row_all:2d}, max irreducible per D = {row_irr}")
    pos = sum(c for sg, c in sign_tot.items() if any(x > 0 for x in sg))
    print(f"  SUMMARY: max distinct per D = {max_all_g} (diagonal/reducible included), max irreducible per D = {max_irr_g}; {n_irr_g} irreducible solutions,"
          f" triangle-product sign patterns {dict(sorted(sign_tot.items()))}, patterns with a positive triangle product = {pos}")
    assert max_irr_g == 1 and max_all_g > 1 and pos == 0
    print("SUITE 3B PASS")


def run_suite_4():
    print("=" * 100)
    print("SUITE 4 (obstruction): pair-current anti-alignment off the Holden manifold, n = 3 vs n >= 4")
    print("=" * 100)
    rng = np.random.default_rng(7)
    best_off = -2.0
    for n in [3, 4, 5]:
        for kap in [1.25, 1.5, 1.75]:
            cmax, cmin = -2.0, 2.0
            for _ in range(1500):
                d = np.exp(-np.sort(rng.uniform(0.0, rng.uniform(0.1, 8.0), n)))
                d[0] = 1.0
                Qm, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
                X = (Qm * np.exp(rng.uniform(-6.0, 3.0, n))) @ Qm.conj().T
                sd = np.sqrt(d)
                H = sd[:, None] * X * sd[None, :]
                M = np.diag(d) + H
                G = sd[:, None] * H * sd[None, :]
                JM = pair_currents_np(M, lambda w: w ** (2.0 * kap - 1.0))
                JG = pair_currents_np(G, lambda w: w ** (kap - 1.0))
                nm = float(np.linalg.norm(JM) * np.linalg.norm(JG))
                if nm < 1e-14:
                    continue
                c = float(np.sum(JM * JG)) / nm
                cmax, cmin = max(cmax, c), min(cmin, c)
            print(f"  n={n} kappa={kap}: cos<J^f(M), J^g(G)> over 1500 random non-Holden (D, H): min {cmin:+.3f}, max {cmax:+.3f}")
            if n == 3:
                assert cmax < -0.999
            else:
                assert cmax > -0.99
                best_off = max(best_off, cmax)
    print(f"  largest cosine found for n >= 4: {best_off:+.3f} (> 0: the currents can even be positively aligned)")
    assert best_off > 0.0
    print("SUITE 4 PASS (n = 3: exactly anti-aligned; n >= 4: anti-alignment fails off-manifold)")


def main():
    t0 = time.time()
    run_suite_0(os.path.abspath(__file__))
    t = time.time()
    run_suite_1()
    print(f"[Suite 1 time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_1d()
    print(f"[Suite 1D time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_1e()
    print(f"[Suite 1E time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_1f()
    print(f"[Suite 1F time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_2()
    print(f"[Suite 2 time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_2b()
    print(f"[Suite 2B time {time.time() - t:.2f}s]")
    t = time.time()
    rg32 = build_p32_anchors_np(4)
    run_suite_3(rg32)
    print(f"[Suite 3 time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_3b(rg32)
    print(f"[Suite 3B time {time.time() - t:.2f}s]")
    t = time.time()
    run_suite_4()
    print(f"[Suite 4 time {time.time() - t:.2f}s]")
    print(f"ALL SUITES (0, 1, 1D, 1E, 1F, 2, 2B, 3, 3B, 4) PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
