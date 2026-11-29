#!/usr/bin/env python3
"""
Step-2 V11 Track 2 (Wall 1B): Condition (B) on p in [4/3, 2).

Self-contained verification engine (stdlib + numpy + scipy + mpmath + sympy only)
matching Theorems 1-6 of v11_condB_and_strip_normality.md one-to-one (Suites 0-7).
  Suite 0: AST / SHA-256 / hygiene self-audit.
  Suite 1: Thm 1 unconditional kernel majorization on [0, t_+] for all p in [4/3, 2).
  Suite 2: Thm 2 uniform Lipschitz bounds and global delta > 0 strip normality.
  Suite 3: Thm 3 derivative-killer identity, Norm-Variance identity, eigenvector form
           of (B2) at RG eigenvalues, exact Spectral Sum Rule.
  Suite 4: Thm 4 exact SymPy certificates at p = 4/3 and p = 3/2 (interior, edges,
           non-singular corners, 2D domination) and unconditional Fatou consequences.
  Suite 5: Thm 5 exact first-order killer identities, sharp explicit (B2) windows,
           and Dual + Primal exact RG-eigenvector identities.
  Suite 6: Thm 6 exact Sherman-Morrison form of 1 - c_r F_r and sharp Dual + Primal
           D-weighted J(t) lower bounds for (B1).
  Suite 7: Thm 7 sharpness on the 1x1 block (1, x_+) and non-Holden 3x3 obstruction
           vs all-p RG positivity of the exact corner second-order killer.
Writes nothing; touches no frozen or peer file.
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

MP_DPS = 40


# ==============================================================================
# SECTION 0: FLOAT64 HOLDEN / RG INFRASTRUCTURE
# ==============================================================================

def sym_h(A):
    """Hermitian symmetrization."""
    return 0.5 * (A + A.conj().T)


def mpow_np(A, power):
    """Hermitian matrix power via spectral decomposition."""
    w, U = eigh(sym_h(A))
    return (U * (np.maximum(w, 1e-300) ** power)) @ U.conj().T


def roots_kappa_np(Lam, kap):
    """Roots x_- < (k-1)/k < x_+ of (1 + x)^(2k-1) = Lam x^(k-1); returns (x_-, x_+, sigma_+)."""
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
            R2 = QQ @ Dm @ QQ @ Dm @ QQ - Dm @ QQ @ Dm - np.diag(np.concatenate([[-sp_pos], sp_pos * dd[1:] ** 2]))
            wt = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * wt)[triu], (R2 * wt)[triu]])

        sol = least_squares(res, x0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12
        return unpack(sol.x)

    anchors = {}
    Lam, ds, Q = solve_k(2, Lam1 + 5e-4, np.array([1.0, 0.075]), np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]]))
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
        Gk1 = (VG * wG ** (kap - 1)) @ VG.T
        R_h = (VM * wM ** (2 * kap - 1)) @ VM.T - Lam * (sd[:, None] * Gk1) * sd[None, :]
        E = (VG * wG ** kap) @ VG.T - np.diag(d) @ Gk1 @ np.diag(d)
        Ehat = (d ** -kap)[:, None] * E * (d ** -kap)[None, :]
        _, _, sp_pos = roots_kappa_np(Lam, kap)
        e_t = np.full(r, sp_pos)
        e_t[0] = -sp_pos / (m_val - 1.0)
        w_h = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        return np.concatenate([(R_h * w_h)[triu], (Ehat - np.diag(e_t))[triu]])

    sol = least_squares(res_fn, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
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
                    Lc, dc, Xc, err = solve_rg_step_np(1.5, 2.0 * (m_target / 2.0) ** (s / n_m), r, Lc, dc, Xc)
                    assert err < 1e-10
            kap_t = p_target / (2.0 * (p_target - 1.0))
            if abs(kap_t - 1.5) > 1e-12:
                n_p = refine * max(6, int(math.ceil(abs(kap_t - 1.5) * 16.0)))
                kap_prev = 1.5
                for s in range(1, n_p + 1):
                    kap_c = 1.5 + (kap_t - 1.5) * (s / n_p)
                    Lc, dc, Xc, err = solve_rg_step_np(2.0 * kap_c / (2.0 * kap_c - 1.0), m_target, r,
                                                       Lc * 2.0 ** (2.0 * (kap_c - kap_prev)), dc, Xc)
                    assert err < 1e-10
                    kap_prev = kap_c
            Lc, dc, Xc, err = solve_rg_step_np(p_target, m_target, r, Lc, dc, Xc)
            assert err < 1e-9
            return Lc, dc, Xc
        except AssertionError:
            continue
    raise AssertionError(f"RG continuation failed at p={p_target}, m={m_target}, r={r}")


def holden_rel_residual_np(d, X, Lam, kap):
    """Equilibrated Holden residual."""
    sd = np.sqrt(d)
    Hm = (sd[:, None] * X) * sd[None, :]
    Gm = (sd[:, None] * Hm) * sd[None, :]
    R = mpow_np(np.diag(d) + Hm, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(Gm, kap - 1.0)) * sd[None, :]
    w = d ** (0.5 - kap)
    return float(np.linalg.norm((w[:, None] * R) * w[None, :]))


def solve_2x2_arch_np(theta, Lam, kap, u_init):
    """Non-commuting 2x2 Holden arch at fixed eigen-angle theta."""
    c, s = math.cos(theta), math.sin(theta)
    Rm = np.array([[c, -s], [s, c]])

    def res_fn(uv):
        d = np.array([1.0, math.exp(uv[0])])
        Xm = (Rm * np.array([math.exp(uv[1]), math.exp(uv[2])])) @ Rm.T
        sd = np.sqrt(d)
        Hm = (sd[:, None] * Xm) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        Rr = mpow_np(np.diag(d) + Hm, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(Gm, kap - 1.0)) * sd[None, :]
        w = d ** (0.5 - kap)
        Rw = (w[:, None] * Rr) * w[None, :]
        return np.array([Rw[0, 0], Rw[1, 1], Rw[0, 1]])

    sol = least_squares(res_fn, u_init, method="trf", bounds=([-18.0, -30.0, -30.0], [2.0, 12.0, 12.0]),
                        xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=800)
    uv = sol.x
    Xm = sym_h((Rm * np.array([math.exp(uv[1]), math.exp(uv[2])])) @ Rm.T)
    return math.exp(uv[0]), Xm, holden_rel_residual_np(np.array([1.0, math.exp(uv[0])]), Xm, Lam, kap), uv


def solve_complex_holden_np(d, X_init, Lam, kap, max_nfev=260):
    """Complex Hermitian Holden block at fixed D = diag(d) via X = expm(S)."""
    n = len(d)
    sd = np.sqrt(d)
    w = d ** (0.5 - kap)

    def unpack(vv):
        Hm = np.zeros((n, n), dtype=complex)
        idx = 0
        for i in range(n):
            Hm[i, i] = vv[idx]
            idx += 1
        for i in range(n):
            for j in range(i + 1, n):
                Hm[i, j] = vv[idx] + 1j * vv[idx + 1]
                Hm[j, i] = vv[idx] - 1j * vv[idx + 1]
                idx += 2
        return Hm

    def pack(Hm):
        out = [Hm[i, i].real for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                out += [Hm[i, j].real, Hm[i, j].imag]
        return np.array(out, dtype=float)

    def res_fn(vv):
        Xm = expm(unpack(vv))
        Hm = (sd[:, None] * Xm) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        Rr = mpow_np(np.diag(d) + Hm, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow_np(Gm, kap - 1.0)) * sd[None, :]
        return pack(sym_h((w[:, None] * Rr) * w[None, :]))

    sol = least_squares(res_fn, pack(sym_h(logm(sym_h(X_init)))), method="trf", xtol=1e-14, ftol=1e-14,
                        gtol=1e-14, max_nfev=max_nfev)
    Xm = sym_h(expm(unpack(sol.x)))
    return Xm, holden_rel_residual_np(d, Xm, Lam, kap)


def build_general_pool(p_val, anchors, rng):
    """Same-Lambda (m = 2 level) pool of strictly irreducible non-RG complex Holden blocks."""
    kap = p_val / (2.0 * (p_val - 1.0))
    L3, d3, X3 = continue_rg_np(p_val, 2.0, 3, anchors)
    _, d2, X2 = continue_rg_np(p_val, 2.0, 2, anchors)
    xm, xp, _ = roots_kappa_np(L3, kap)
    pool = [("1xm", np.array([1.0]), np.array([[xm]], dtype=complex)),
            ("1xp", np.array([1.0]), np.array([[xp]], dtype=complex))]
    ev2, V2 = eigh(sym_h(X2))
    u0 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
    th_rg2 = math.atan2(abs(V2[1, 0]), abs(V2[0, 0]))
    for th_targ in [0.55 * th_rg2, 1.45 * th_rg2, 2.2 * th_rg2]:
        u_cur = u0.copy()
        ok = True
        for step in range(1, 5):
            d1, X2c, er2, u_cur = solve_2x2_arch_np(th_rg2 + (th_targ - th_rg2) * step / 4.0, L3, kap, u_cur)
            ok = ok and er2 < 1e-10
        if ok and 1e-6 < d1 < 0.99 and abs(X2c[0, 1]) > 1e-4:
            ph = np.diag([1.0, np.exp(1j * rng.uniform(0.3, 5.8))])
            pool.append((f"c2_{th_targ:.2f}", np.array([1.0, d1]), sym_h(ph @ X2c @ ph.conj().T)))
    S3 = sym_h(logm(sym_h(X3))).astype(complex)
    added = 0
    for _ in range(12):
        if added >= 2:
            break
        dc = d3 * np.exp(rng.normal(0.0, 0.002, size=3))
        dc[0] = 1.0
        pt = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        Xc, ec = solve_complex_holden_np(dc, sym_h(expm(S3 + 0.002 * (pt + pt.conj().T))), L3, kap)
        ph3 = np.diag([1.0, np.exp(1j * rng.uniform(0.3, 5.8)), np.exp(1j * rng.uniform(0.3, 5.8))])
        Xc = sym_h(ph3 @ Xc @ ph3.conj().T)
        if ec < 1e-11 and min(abs(Xc[0, 1]), abs(Xc[1, 2])) > 1e-4:
            pool.append((f"c3_{added}", dc, Xc))
            added += 1
    return L3, xp, pool


# ==============================================================================
# SECTION 1: 40-DPS MPMATH RG POLISHER AND OPERATOR KERNELS
# ==============================================================================

def mp_fun(A, f):
    """Real symmetric matrix function at the current precision."""
    E, Qm = mp.eigsy(A)
    n = A.rows
    Dg = mp.zeros(n, n)
    for i in range(n):
        Dg[i, i] = f(E[i])
    return Qm * Dg * Qm.T


def mp_symm(A):
    """Real symmetrization."""
    return (A + A.T) / 2


def mp_min_eig(A):
    """Smallest eigenvalue of a real symmetric matrix."""
    return min(mp.eigsy(mp_symm(A))[0])


def mp_roots(Lam, kap):
    """High-precision (x_-, x_+, sigma_+)."""
    xm_f, xp_f, _ = roots_kappa_np(float(Lam), float(kap))
    f = lambda x: (1 + x) ** (2 * kap - 1) - Lam * x ** (kap - 1)
    xm = mp.findroot(f, mp.mpf(repr(xm_f)))
    xp = mp.findroot(f, mp.mpf(repr(xp_f)))
    return xm, xp, xp ** kap - xp ** (kap - 1)


def mp_block_core(d, X):
    """D, H, M = D + H, G = D^(1/2) H D^(1/2) for a real symmetric block (d, X)."""
    n = len(d)
    sd = [mp.sqrt(v) for v in d]
    D = mp.diag(d)
    H = mp.zeros(n, n)
    G = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            H[i, j] = sd[i] * X[i, j] * sd[j]
            G[i, j] = sd[i] * H[i, j] * sd[j]
    return D, H, D + H, G


def mp_polish_rg(p_frac, m_val, Lam_f, d_f, X_f, iters=4):
    """Newton polish (finite-difference Jacobian) of a float64 RG block to about MP_DPS digits."""
    kap = mp.mpf(p_frac[0]) / (2 * mp.mpf(p_frac[0] - p_frac[1]))
    m_mp = mp.mpf(m_val)
    n = len(d_f)
    half = mp.mpf(1) / 2
    idx_u = [(i, j) for i in range(n) for j in range(i, n)]
    vec = [mp.mpf(repr(float(Lam_f)))] + [mp.mpf(repr(float(d_f[k]))) for k in range(1, n)] + \
          [mp.mpf(repr(float(X_f[i, j].real))) for i, j in idx_u]

    def unpack(vv):
        d = [mp.mpf(1)] + list(vv[1:n])
        X = mp.zeros(n, n)
        for k, (i, j) in enumerate(idx_u):
            X[i, j] = X[j, i] = vv[n + k]
        return vv[0], d, X

    def residual(vv):
        Lam, d, X = unpack(vv)
        D, _, M, G = mp_block_core(d, X)
        Gk1 = mp_fun(G, lambda e: e ** (kap - 1))
        Rh = mp_fun(M, lambda e: e ** (2 * kap - 1))
        E = mp_fun(G, lambda e: e ** kap) - D * Gk1 * D
        _, _, sp_pos = mp_roots(Lam, kap)
        out = []
        for i, j in idx_u:
            val = Rh[i, j] - Lam * mp.sqrt(d[i]) * Gk1[i, j] * mp.sqrt(d[j])
            out.append(val * d[i] ** (half - kap) * d[j] ** (half - kap))
        for i in range(n):
            target = -sp_pos / (m_mp - 1) if i == 0 else sp_pos
            out.append(E[i, i] * d[i] ** (-2 * kap) - target)
        return out

    N = len(vec)
    for _ in range(iters):
        r0 = residual(vec)
        if mp.sqrt(sum(v * v for v in r0)) < mp.mpf(10) ** (-(mp.mp.dps - 6)):
            break
        J = mp.zeros(N, N)
        for c in range(N):
            hstep = mp.mpf(10) ** (-(mp.mp.dps // 2)) * max(mp.mpf(1), abs(vec[c]))
            vp = list(vec)
            vp[c] += hstep
            rp = residual(vp)
            for row in range(N):
                J[row, c] = (rp[row] - r0[row]) / hstep
        delta = mp.lu_solve(J, mp.matrix([-v for v in r0]))
        vec = [vec[c] + delta[c] for c in range(N)]
    r_fin = residual(vec)
    Lam, d, X = unpack(vec)
    return Lam, d, X, mp.sqrt(sum(v * v for v in r_fin))


class MPKernel:
    """Regime I Dual ('D') or Regime II Primal ('P') operator kernel K_op(t) on a Holden block."""

    def __init__(self, Lam, d, X, kap, mode, m_val):
        self.n = len(d)
        self.Lam, self.kap, self.mode, self.d, self.X = Lam, kap, mode, d, X
        self.D, self.H, self.M, self.G = mp_block_core(d, X)
        self.xm, self.xp, self.sig = mp_roots(Lam, kap)
        self.c = mp.mpf(m_val) / (mp.mpf(m_val) - 1) * self.sig
        self.I = mp.eye(self.n)
        half = mp.mpf(1) / 2
        dpow = lambda e: mp.diag([v ** e for v in d])
        gpow = lambda e: mp_fun(self.G, lambda z: z ** e)
        mpow = lambda e: mp_fun(self.M, lambda z: z ** e)
        self.dpow, self.gpow, self.mpow = dpow, gpow, mpow
        self.E = gpow(kap) - self.D * gpow(kap - 1) * self.D
        self.Ehat = dpow(-kap) * self.E * dpow(-kap)
        self.Q = dpow(-half) * gpow(half) * dpow(-half)
        if mode == "D":
            self.Y = dpow(half - kap) * gpow(kap - half) * dpow(half - kap)
            self.P = dpow(kap - 3 * half) * gpow(3 * half - kap) * dpow(kap - 3 * half)
            self.W1inv = dpow(kap - 1) * mpow(2 - 2 * kap) * dpow(kap - 1)
            self.spec = self.Q
            self.tp = mp.sqrt(self.xp)
            self.Lp = 2 * self.xp ** (kap - half)
            self.tstar = (1 + self.xp) / (2 * mp.sqrt(self.xp))
        else:
            self.Z = dpow(1 - kap) * gpow(kap - 1) * dpow(1 - kap)
            self.T1 = dpow(kap - 3 * half) * mpow(3 - 2 * kap) * dpow(kap - 3 * half)
            self.T2 = dpow(kap - 2) * gpow(2 - kap) * dpow(kap - 2)
            self.spec = X
            self.tp = self.xp
            self.Lp = self.xp ** (kap - 1) + Lam * self.xp ** (2 * kap - 2)
            self.tstar = (1 + self.xp) / mp.sqrt(self.xp) - 1
        self.floor = self.xp ** (1 - kap)

    def inner(self, t):
        """Dual A(t) = Lam W1^{-1} - t P;  Primal B(t) = T1 - ((1+t)/Lam) T2."""
        if self.mode == "D":
            return self.Lam * self.W1inv - t * self.P
        return self.T1 - ((1 + t) / self.Lam) * self.T2

    def K(self, t, delta=0):
        """K_op(t; delta)."""
        Ai = self.inner(t) ** -1
        if self.mode == "D":
            return (self.sig + delta) * self.I - t * self.Y + Ai
        return (self.sig + delta) * self.I - t * self.Z + ((1 + t) / self.Lam) * Ai

    def K1(self, t):
        """First t-derivative of K_op."""
        Ai = self.inner(t) ** -1
        if self.mode == "D":
            return -self.Y + Ai * self.P * Ai
        return -self.Z + Ai * self.T1 * Ai / self.Lam

    def K2(self, t):
        """Second t-derivative of K_op."""
        Ai = self.inner(t) ** -1
        if self.mode == "D":
            return 2 * Ai * self.P * Ai * self.P * Ai
        return (Ai * self.T2 * Ai * self.T1 * Ai + Ai * self.T1 * Ai * self.T2 * Ai) / self.Lam ** 2

    def Kc(self, z, delta):
        """Complex-argument kernel K_op(z; delta), z = t + i y."""
        if self.mode == "D":
            return (self.sig + delta) * self.I - z * self.Y + (self.Lam * self.W1inv - z * self.P) ** -1
        g = (1 + z) / self.Lam
        return (self.sig + delta) * self.I - z * self.Z + g * (self.T1 - g * self.T2) ** -1

    def F(self, t):
        """F(t) = <e0, K_op(t)^{-1} e0>."""
        return mp.lu_solve(self.K(t), e0_vec(self.n))[0]

    def first_order_killer(self, t):
        """Exact closed form of K_op(t) - sigma_+ I - t K_op'(t)."""
        Ai = self.inner(t) ** -1
        if self.mode == "D":
            return Ai * (self.Lam * self.W1inv - 2 * t * self.P) * Ai
        return Ai * (self.T1 - ((1 + t) ** 2 / self.Lam) * self.T2) * Ai / self.Lam


def e0_vec(n):
    """First standard basis vector."""
    return mp.matrix([1] + [0] * (n - 1))


def b2_from_K(Km, m_val):
    """(B2) quantity (m - 1) ||R_perp^{-1} b||^2 from the block decomposition of K."""
    n = Km.rows
    b = mp.matrix([Km[i, 0] for i in range(1, n)])
    R = mp.zeros(n - 1, n - 1)
    for i in range(1, n):
        for j in range(1, n):
            R[i - 1, j - 1] = Km[i, j]
    z = mp.lu_solve(R, b)
    return (m_val - 1) * sum(z[i] ** 2 for i in range(n - 1))


def mp_herm_min_eig(A):
    """Smallest eigenvalue of the Hermitian part of a complex matrix."""
    return min(mp.eighe((A + A.H) / 2)[0])


def mp_opnorm(A):
    """Spectral norm of a complex matrix."""
    return mp.sqrt(max(mp.eighe(A.H * A)[0]))


# ==============================================================================
# SECTION 2: EXACT SYMPY POLYNOMIAL CERTIFICATE HELPERS
# ==============================================================================

SA, SX, SY, ST, SU, SV = sp.symbols("a x y t u v")


def homogenize(expr, xmap, ymap):
    """Substitute a = 1 + t, x = xn/xd, y = yn/yd (Polys in t, u, v) and clear the denominators."""
    gens = (ST, SU, SV)
    P = sp.Poly(sp.expand(expr), SA, SX, SY)
    dx, dy = P.degree(SX), P.degree(SY)
    out = sp.Poly(0, *gens, domain=sp.ZZ)
    A = sp.Poly(1 + ST, *gens, domain=sp.ZZ)
    for (i, j, k), cf in P.terms():
        out += sp.Poly(cf, *gens, domain=sp.ZZ) * A ** i * xmap[0] ** j * xmap[1] ** (dx - j) * ymap[0] ** k * ymap[1] ** (dy - k)
    return out


def sign_counts(Pg):
    """(# positive, # negative) monomial coefficients."""
    return sum(1 for _, c in Pg.terms() if c > 0), sum(1 for _, c in Pg.terms() if c < 0)


def has_pure_t_positive(Pg):
    """True iff some monomial t^k (no u, v) carries a positive coefficient (strictness for t > 0)."""
    return any(c > 0 and mon[1] == 0 and mon[2] == 0 for mon, c in Pg.terms())


def anchor_polys(anchor):
    """Cleared-denominator polynomials of the anchor kernels K(x, y): a = x_+ at 4/3, a = sqrt(x_+) at 3/2."""
    a, x, y = SA, SX, SY
    if anchor == "4/3":
        L = (1 + a) ** 3
        sig = a * (a - 1)
        S = L - a * (1 + x) * (1 + y)
        KS = (sig - 1 - x * y) * S + L
        K1S2 = -y * S ** 2 + L * a * (1 + y)
        K2S3 = 2 * L * a ** 2 * (1 + y) ** 2
        P = 6 * a ** 2 * (3 * a ** 2 - 1) * (KS - sig * S) * KS * S ** 2 \
            - 2 * (3 * a ** 2 - 1) * (3 * a ** 2 * x + 1) * K1S2 * KS * S \
            + 3 * a ** 5 * (2 * K1S2 ** 2 - K2S3 * KS)
        Kxy = sig - x * y + a * (1 + x) * (1 + y) / (L - a * (1 + x) * (1 + y))
        ymax = a
        c2 = a ** 3 / (2 * (3 * a ** 2 - 1))
    else:
        L = (1 + a ** 2) ** 2
        sig = a * (a ** 2 - 1)
        S = L - a * x * (1 + y)
        KS = (sig - x * y) * S + a * (1 + y)
        K1S2 = -y * S ** 2 + a ** 2 * (1 + y) ** 2
        K2S3 = 2 * a ** 3 * (1 + y) ** 3
        Dc = 3 * a ** 6 - 3 * a ** 2 + 1
        P = 8 * a ** 2 * Dc * (KS - sig * S) * KS * S ** 2 - 2 * Dc * (4 * a ** 2 * x + 1) * K1S2 * KS * S \
            + 4 * a ** 6 * (a ** 2 - 1) * (2 * K1S2 ** 2 - K2S3 * KS)
        Kxy = sig - x * y + a * (1 + y) / (L - a * x * (1 + y))
        ymax = a ** 2
        c2 = a ** 4 * (a ** 2 - 1) / (2 * Dc)
    return P, KS, S, Kxy, sig, ymax, c2


# ==============================================================================
# SUITE 0: AST & SELF-CONTAINMENT AUDIT
# ==============================================================================

def run_suite_0():
    """Self-audit: unused locals/args, unused top-level imports, forbidden imports, SHA-256."""
    print("=" * 100)
    print("SUITE 0: SELF-CONTAINED AST, SHA-256 & HYGIENE AUDIT")
    print("=" * 100)
    src_path = os.path.abspath(__file__)
    with open(src_path, "rb") as f:
        raw = f.read()
    tree = ast.parse(raw.decode("utf-8"))
    unused = []
    for fn in [nd for nd in ast.walk(tree) if isinstance(nd, (ast.FunctionDef, ast.Lambda))]:
        loaded = {s.id for s in ast.walk(fn) if isinstance(s, ast.Name) and isinstance(s.ctx, ast.Load)}
        for a_ in [x_.arg for x_ in fn.args.args + fn.args.kwonlyargs]:
            if not a_.startswith("_") and a_ != "self" and a_ not in loaded:
                unused.append((getattr(fn, "name", "lambda"), "arg", a_))
        if isinstance(fn, ast.FunctionDef):
            for st in ast.walk(fn):
                if isinstance(st, ast.Assign):
                    for tgt in st.targets:
                        for s in ast.walk(tgt):
                            if isinstance(s, ast.Name) and isinstance(s.ctx, ast.Store) and not s.id.startswith("_") and s.id not in loaded:
                                unused.append((fn.name, "local", s.id))
    loaded_all = {s.id for s in ast.walk(tree) if isinstance(s, ast.Name) and isinstance(s.ctx, ast.Load)}
    allowed = {"ast", "hashlib", "math", "os", "time", "mpmath", "numpy", "scipy", "sympy"}
    unused_imports, bad = [], []
    for nd in tree.body:
        if isinstance(nd, ast.Import):
            for al in nd.names:
                if (al.asname or al.name.split(".")[0]) not in loaded_all:
                    unused_imports.append(al.name)
                if al.name.split(".")[0] not in allowed:
                    bad.append(al.name)
        elif isinstance(nd, ast.ImportFrom):
            for al in nd.names:
                if (al.asname or al.name) not in loaded_all:
                    unused_imports.append(al.name)
            if nd.module.split(".")[0] not in allowed:
                bad.append(nd.module)
    assert not unused, f"unused locals/args: {unused}"
    assert not unused_imports, f"unused imports: {unused_imports}"
    assert not bad, f"forbidden imports: {bad}"
    n_fn = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef))
    n_top = sum(1 for nd in tree.body if isinstance(nd, (ast.FunctionDef, ast.ClassDef)))
    print(f"Script path      : {src_path}")
    print(f"Lines / Bytes    : {len(raw.decode('utf-8').splitlines())} lines / {len(raw)} bytes")
    print(f"Defs / AST       : {n_top} top-level defs / {n_fn} total fns / {sum(1 for _ in ast.walk(tree))} AST nodes")
    print(f"Unused / BadImp  : {len(unused)} unused locals/args, {len(unused_imports)} unused imports, {len(bad)} forbidden imports")
    print(f"SHA-256          : {hashlib.sha256(raw).hexdigest()}")


# ==============================================================================
# RG BLOCK FACTORY (shared by Suites 1-7)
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


def build_mp_rg_blocks(anchors):
    """Float64 continuation + 40-dps Newton polish of every RG block in GRID."""
    cache = {}
    worst = mp.mpf(0)
    for _, pf, _, m_list, r_list in GRID:
        for m_val in m_list:
            for r in r_list:
                key = (pf, m_val, r)
                if key not in cache:
                    Lf, df, Xf = continue_rg_np(pf[0] / pf[1], float(m_val), r, anchors)
                    with mp.workdps(MP_DPS + 20):
                        Lmp, dmp, Xmp, err = mp_polish_rg(pf, m_val, Lf, df, Xf)
                    assert err < mp.mpf(10) ** (-(MP_DPS - 4)), f"polish failed {key}: {err}"
                    cache[key] = (Lmp, dmp, Xmp)
                    worst = max(worst, err)
    return cache, worst


def kernels_for(cache, pf, mode, m_val, r):
    """MPKernel for a cached RG block."""
    Lmp, dmp, Xmp = cache[(pf, m_val, r)]
    kap = mp.mpf(pf[0]) / (2 * mp.mpf(pf[0] - pf[1]))
    return MPKernel(Lmp, dmp, Xmp, kap, mode, m_val)


# ==============================================================================
# SUITE 1: THEOREM 1 - UNCONDITIONAL KERNEL MAJORIZATION
# ==============================================================================

def run_suite_1(cache, anchors):
    """Certify Theorem 1: exact enclosure constants, 40-dps RG audit, general complex blocks."""
    print("\n" + "=" * 100)
    print("SUITE 1 (THEOREM 1): UNCONDITIONAL KERNEL MAJORIZATION K_op(t) >= sig_+ I - Ehat ON [0, t_+], ALL p IN [4/3, 2)")
    print("=" * 100)
    kap_s, x_s, t_s = sp.symbols("kappa x t", positive=True)
    Lam_s = (1 + x_s) ** (2 * kap_s - 1) * x_s ** (1 - kap_s)
    ids = [
        ("dual floor:    Lam(1+x)^(2-2k) - sqrt(x) x^(3/2-k) - x^(1-k)",
         Lam_s * (1 + x_s) ** (2 - 2 * kap_s) - sp.sqrt(x_s) * x_s ** (sp.Rational(3, 2) - kap_s) - x_s ** (1 - kap_s)),
        ("primal floor:  Lam(1+x)^(2-2k) - x^(2-k) - x^(1-k)",
         Lam_s * (1 + x_s) ** (2 - 2 * kap_s) - x_s ** (2 - kap_s) - x_s ** (1 - kap_s)),
        ("ceiling:       (x^k - x^(k-1)) + x^(k-1) - x^k",
         (x_s ** kap_s - x_s ** (kap_s - 1)) + x_s ** (kap_s - 1) - x_s ** kap_s),
        ("dual window:   Lam(1+x)^(2-2k) - 2t x^(3/2-k) - x^(1-k)(1+x-2t sqrt(x))",
         Lam_s * (1 + x_s) ** (2 - 2 * kap_s) - 2 * t_s * x_s ** (sp.Rational(3, 2) - kap_s) - x_s ** (1 - kap_s) * (1 + x_s - 2 * t_s * sp.sqrt(x_s))),
        ("primal window: Lam(1+x)^(3-2k) x^(k-2) - (1+x)^2/x",
         Lam_s * (1 + x_s) ** (3 - 2 * kap_s) * x_s ** (kap_s - 2) - (1 + x_s) ** 2 / x_s),
    ]
    print("\n[Suite 1A] Exact SymPy enclosure / window / corner constants (kappa, x_+ symbolic, Lam = (1+x)^(2k-1) x^(1-k)):")
    for lbl, ex in ids:
        val = sp.simplify(sp.powsimp(sp.expand(ex), force=True))
        assert val == 0, lbl
        print(f"  {lbl:74s} == {val}")
    y_s = sp.Symbol("y", positive=True)
    sig_s = x_s ** kap_s - x_s ** (kap_s - 1)
    for mlbl, Ksc, t0, c2_closed, k_anch, s_sub in [
        ("dual   corner c2(k, x_+)",
         sig_s - t_s * y_s ** (kap_s - sp.Rational(1, 2)) + 1 / (Lam_s * (1 + y_s) ** (2 - 2 * kap_s) - t_s * y_s ** (sp.Rational(3, 2) - kap_s)),
         sp.sqrt(x_s),
         x_s * (x_s - 1) * (2 * kap_s - 1) * ((2 * kap_s - 1) * x_s - (2 * kap_s - 3))
         / (2 * (3 * (2 * kap_s - 1) ** 2 * x_s ** 3 - 3 * (4 * kap_s ** 2 - 8 * kap_s + 3) * x_s ** 2
                 - 16 * kap_s * (kap_s - 1) * x_s + 16 * (kap_s - 1) ** 2)),
         sp.Rational(3, 2),
         lambda expr: sp.simplify(expr.subs({kap_s: sp.Rational(3, 2), x_s: SA ** 2}) - SA ** 4 * (SA ** 2 - 1) / (2 * (3 * SA ** 6 - 3 * SA ** 2 + 1)))),
        ("primal corner c2(k, x_+)",
         sig_s - t_s * y_s ** (kap_s - 1) + ((1 + t_s) / Lam_s) / ((1 + y_s) ** (3 - 2 * kap_s) - ((1 + t_s) / Lam_s) * y_s ** (2 - kap_s)),
         x_s,
         x_s ** 2 * (x_s ** 2 - 1) * (kap_s - 1) * ((kap_s - 1) * x_s - (kap_s - 2))
         / (2 * (3 * (kap_s - 1) ** 2 * x_s ** 4 - 3 * (kap_s - 1) * (kap_s - 2) * x_s ** 3
                 - kap_s * (3 * kap_s - 4) * x_s ** 2 + 2 * (kap_s - 1) * (kap_s - 2) * x_s + (kap_s - 1) ** 2)),
         sp.Integer(2),
         lambda expr: sp.simplify(expr.subs({kap_s: 2, x_s: SA}) - SA ** 3 / (2 * (3 * SA ** 2 - 1)))),
    ]:
        A2 = sp.simplify(sp.diff(Ksc.subs(t_s, t0), y_s, 2).subs(y_s, x_s) / 2)
        B1 = sp.simplify(-sp.diff(sp.diff(Ksc, t_s).subs(t_s, t0), y_s).subs(y_s, x_s))
        C0c = sp.simplify(sp.diff(Ksc, t_s, 2).subs({t_s: t0, y_s: x_s}))
        c2_sym = sp.simplify(sig_s / (2 * B1 ** 2 / A2 - C0c))
        diff_c2 = sp.simplify(sp.powsimp(c2_sym - c2_closed, force=True))
        diff_an = s_sub(c2_closed)
        assert diff_c2 == 0 and diff_an == 0, (mlbl, diff_c2, diff_an)
        print(f"  {mlbl + f' vs Taylor & anchor k={k_anch}':74s} == 0")

    print("\n[Suite 1B] 40-dps RG audit (t-grid of 25 points on [0, t_+] plus every eigenvalue t_k):")
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'r':>5s} {'min eig(K-c e0e0)/sig':>23s} {'min eig K/sig':>14s} {'max cF-1':>10s} {'max|cF(t_k)-1|':>15s} {'min (inner-floor)/floor':>24s} {'balance':>9s}")
    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            mk, mK, mxF, eF, fl, bal = mp.inf, mp.inf, -mp.inf, mp.mpf(0), mp.inf, mp.mpf(0)
            for r in r_list:
                Kn = kernels_for(cache, pf, mode, m_val, r)
                E00 = mp.zeros(r, r)
                E00[0, 0] = 1
                bal = max(bal, mp.mnorm(Kn.Ehat - Kn.sig * (Kn.I - (mp.mpf(m_val) / (m_val - 1)) * E00), 1) / Kn.sig)
                tk = mp.eigsy(mp_symm(Kn.spec))[0]
                for t in [Kn.tp * mp.mpf(i) / 24 for i in range(25)] + [tk[i] for i in range(r)]:
                    Km = Kn.K(t)
                    mk = min(mk, mp_min_eig(Km - Kn.c * E00) / Kn.sig)
                    mK = min(mK, mp_min_eig(Km) / Kn.sig)
                    mxF = max(mxF, Kn.c * Kn.F(t) - 1)
                    inner = Kn.inner(t) if mode == "D" else Kn.inner(t) * (Kn.Lam / (1 + t))
                    fl = min(fl, (mp_min_eig(inner) - Kn.floor) / Kn.floor)
                for i in range(r):
                    eF = max(eF, abs(Kn.c * Kn.F(tk[i]) - 1))
            tol = mp.mpf(10) ** -25
            assert mk > -tol and mK > 0 and mxF < tol and eF < tol and fl > -tol and bal < tol
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {min(r_list)}..{max(r_list)} {float(mk):+23.3e} {float(mK):14.4e} "
                  f"{float(mxF):+10.2e} {float(eF):15.2e} {float(fl):+24.4e} {float(bal):9.1e}")

    print("\n[Suite 1C] General strictly irreducible complex Holden blocks (m = 2 level, float64):")
    print(f"{'p':>5s} {'md':>2s} {'blocks':>6s} {'min eig(K-(sig-Eh))/sig':>25s} {'max 1-square rel err':>21s} {'max delta_req/sig':>18s}")
    rng = np.random.default_rng(1101)
    for pname, pf, mode in [("1.55", (31, 20), "D"), ("3/2", (3, 2), "D"), ("3/2", (3, 2), "P"), ("7/5", (7, 5), "P"), ("4/3", (4, 3), "P")]:
        pv = pf[0] / pf[1]
        kap = pv / (2.0 * (pv - 1.0))
        L3, xp, pool = build_general_pool(pv, anchors, rng)
        _, _, sig = roots_kappa_np(L3, kap)
        mn, err1, dreq = 1e9, 0.0, 0.0
        for _, d, X in pool:
            n = len(d)
            I = np.eye(n)
            sd = np.sqrt(d)
            Hm = (sd[:, None] * X) * sd[None, :]
            Gm = (sd[:, None] * Hm) * sd[None, :]
            Mm = np.diag(d) + Hm
            dp = lambda e: np.diag(d ** e)
            gp = lambda e: mpow_np(Gm, e)
            Eh = dp(-kap) @ (gp(kap) - np.diag(d) @ gp(kap - 1) @ np.diag(d)) @ dp(-kap)
            dreq = max(dreq, max(0.0, float(eigh(sym_h(Eh))[0][-1]) - sig) / sig)
            Qm = dp(-0.5) @ gp(0.5) @ dp(-0.5)
            Xn = dp(-0.5) @ Hm @ dp(-0.5)
            for t in np.linspace(0.0, math.sqrt(xp) if mode == "D" else xp, 17):
                if mode == "D":
                    Y = dp(0.5 - kap) @ gp(kap - 0.5) @ dp(0.5 - kap)
                    P = dp(kap - 1.5) @ gp(1.5 - kap) @ dp(kap - 1.5)
                    A = L3 * dp(kap - 1) @ mpow_np(Mm, 2 - 2 * kap) @ dp(kap - 1) - t * P
                    K = sig * I - t * Y + np.linalg.inv(A)
                    Fd = dp(0.5) @ gp(0.5) @ dp(-1.5)
                    rhs = dp(-kap) @ (Qm - t * I) @ Fd @ np.linalg.inv(dp(-kap) @ A @ dp(-kap)) @ Fd.conj().T @ (Qm - t * I) @ dp(-kap)
                else:
                    Zm = dp(1 - kap) @ gp(kap - 1) @ dp(1 - kap)
                    T1 = dp(kap - 1.5) @ mpow_np(Mm, 3 - 2 * kap) @ dp(kap - 1.5)
                    T2 = dp(kap - 2) @ gp(2 - kap) @ dp(kap - 2)
                    gam = (1 + t) / L3
                    K = sig * I - t * Zm + gam * np.linalg.inv(T1 - gam * T2)
                    JP = (I + Xn) @ gp(-kap) @ (I + Xn) - (1 + t) * dp(-1) @ gp(1 - kap) @ dp(-1)
                    rhs = dp(-kap) @ (Xn - t * I) @ np.linalg.inv(JP) @ (Xn - t * I) @ dp(-kap)
                diff = sym_h(K - (sig * I - Eh))
                mn = min(mn, float(eigh(diff)[0][0]) / sig)
                err1 = max(err1, float(np.linalg.norm(diff - sym_h(rhs))) / max(1.0, float(np.linalg.norm(diff))))
        assert mn > -1e-9 and err1 < 1e-7
        print(f"{pname:>5s} {mode:>2s} {len(pool):6d} {mn:+25.3e} {err1:21.2e} {dreq:18.4e}")


# ==============================================================================
# SUITE 2: THEOREM 2 - LIPSCHITZ BOUNDS & GLOBAL delta > 0 STRIP NORMALITY
# ==============================================================================

def run_suite_2(cache):
    """Certify Theorem 2: ||K(t+iy) - K(t)|| <= L_p |y| and Re K(t+iy; delta) >= (delta - L_p |y|) I."""
    print("\n" + "=" * 100)
    print("SUITE 2 (THEOREM 2): UNIFORM LIPSCHITZ BOUNDS & GLOBAL delta > 0 STRIP NORMALITY (40-dps, z = t + iy)")
    print("=" * 100)
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'r':>2s} {'L_p':>10s} {'max Lip ratio':>14s} {'min ReK/(delta-L|y|)':>21s} {'min ReK/(delta/2)':>18s}")
    tol = mp.mpf(10) ** -25
    for pname, pf, mode, _, _ in GRID:
        for m_val, r in [(2, 3), (10, 4)]:
            Kn = kernels_for(cache, pf, mode, m_val, r)
            lip, rat, half = mp.mpf(0), mp.inf, mp.inf
            for delta_rel in [mp.mpf("0.01"), mp.mpf("0.1"), mp.mpf(1)]:
                delta = delta_rel * Kn.sig
                for i in range(9):
                    t = Kn.tp * mp.mpf(i) / 8
                    Kt = Kn.K(t, delta)
                    for ys in [mp.mpf("0.5"), mp.mpf(1), mp.mpf(-1)]:
                        y = ys * delta / (2 * Kn.Lp)
                        Kz = Kn.Kc(mp.mpc(t, y), delta)
                        lip = max(lip, mp_opnorm(Kz - Kt) / (Kn.Lp * abs(y)))
                        lam = mp_herm_min_eig(Kz)
                        rat = min(rat, lam / (delta - Kn.Lp * abs(y)))
                        half = min(half, lam / (delta / 2))
            assert lip <= 1 + tol and rat >= 1 - tol and half >= 1 - tol
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {r:2d} {float(Kn.Lp):10.5f} {float(lip):14.6f} {float(rat):21.6f} {float(half):18.6f}")


# ==============================================================================
# SUITE 3: THEOREM 3 - DERIVATIVE-KILLER, NORM-VARIANCE, EIGENVECTOR (B2), SUM RULE
# ==============================================================================

def run_suite_3(cache):
    """Certify Theorem 3 on all RG blocks of GRID."""
    print("\n" + "=" * 100)
    print("SUITE 3 (THEOREM 3): DERIVATIVE-KILLER IDENTITY, NORM-VARIANCE, EIGENVECTOR FORM OF (B2), SPECTRAL SUM RULE")
    print("=" * 100)
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'DK id err':>10s} {'max|F1(t_k)|':>13s} {'max F2(t_k)':>12s} {'NV err':>9s} {'B2 eig err':>11s} {'sum-rule err':>13s} {'max B2_k':>10s} {'max rho_r':>10s}")
    c1o, c2o = mp.mpf("0.3"), mp.mpf("0.7")
    hfd = mp.mpf(10) ** -7
    tol = mp.mpf(10) ** -25
    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            dk, f1, f2, nv, be, sr, mb2, mrho = mp.mpf(0), mp.mpf(0), -mp.inf, mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)
            for r in r_list:
                Kn = kernels_for(cache, pf, mode, m_val, r)
                e0 = e0_vec(r)
                for frac in [mp.mpf("0.17"), mp.mpf("0.53"), mp.mpf("0.91")]:
                    t = frac * Kn.tp
                    Km, K1, K2 = Kn.K(t), Kn.K1(t), Kn.K2(t)
                    u = mp.lu_solve(Km, e0)
                    Mop = (Km - Kn.sig * Kn.I) - (t + c1o) * K1 + c2o * (2 * K1 * (Km ** -1) * K1 - K2)
                    fs = [Kn.F(t + k * hfd) for k in (-2, -1, 1, 2)]
                    Fp = (fs[0] - 8 * fs[1] + 8 * fs[2] - fs[3]) / (12 * hfd)
                    Fpp = (-fs[0] + 16 * fs[1] - 30 * Kn.F(t) + 16 * fs[2] - fs[3]) / (12 * hfd ** 2)
                    lhs = (u.T * Mop * u)[0]
                    rhs = (u.T * (Km - Kn.sig * Kn.I) * u)[0] + (t + c1o) * Fp + c2o * Fpp
                    dk = max(dk, abs(lhs - rhs) / Kn.sig)
                tk, V = mp.eigsy(mp_symm(Kn.spec))
                rho = (m_val - 1) * sum(Kn.d[j] ** (2 * Kn.kap) for j in range(1, r))
                acc = mp.mpf(0)
                for k in range(r):
                    Km, K1, K2 = Kn.K(tk[k]), Kn.K1(tk[k]), Kn.K2(tk[k])
                    u = mp.lu_solve(Km, e0)
                    f1 = max(f1, abs((u.T * K1 * u)[0]) / Kn.sig)
                    f2 = max(f2, (u.T * (2 * K1 * (Km ** -1) * K1 - K2) * u)[0] * Kn.sig)
                    B2 = b2_from_K(Km, m_val)
                    vk = [V[j, k] for j in range(r)]
                    B2e = (m_val - 1) * sum(Kn.d[j] ** (2 * Kn.kap) * vk[j] ** 2 for j in range(1, r)) / vk[0] ** 2
                    be = max(be, abs(B2 - B2e))
                    nv = max(nv, abs((u.T * (Km - Kn.sig * Kn.I) * u)[0] - Kn.sig * u[0] ** 2 / (m_val - 1) * (1 - B2)) / Kn.sig)
                    acc += vk[0] ** 2 * B2
                    mb2 = max(mb2, B2)
                sr = max(sr, abs(acc - rho))
                mrho = max(mrho, rho)
            assert dk < mp.mpf(10) ** -20 and f1 < tol and f2 < tol and nv < tol and be < tol and sr < tol and mb2 < 1
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {float(dk):10.1e} {float(f1):13.1e} {float(f2):+12.3e} {float(nv):9.1e} "
                  f"{float(be):11.1e} {float(sr):13.1e} {float(mb2):10.6f} {float(mrho):10.6f}")


# ==============================================================================
# SUITE 4: THEOREM 4 - EXACT ANCHOR CERTIFICATES & CONSEQUENCES
# ==============================================================================

def run_suite_4(cache):
    """Certify Theorem 4: exact SymPy positivity certificates and their RG consequences."""
    print("\n" + "=" * 100)
    print("SUITE 4 (THEOREM 4): EXACT SYMPY DERIVATIVE-KILLER & 2D-DOMINATION CERTIFICATES AT p = 4/3 AND p = 3/2")
    print("=" * 100)
    gens = (ST, SU, SV)
    one = sp.Poly(1, *gens, domain=sp.ZZ)
    A = sp.Poly(1 + ST, *gens, domain=sp.ZZ)
    U = sp.Poly(SU, *gens, domain=sp.ZZ)
    V = sp.Poly(SV, *gens, domain=sp.ZZ)
    zero = sp.Poly(0, *gens, domain=sp.ZZ)
    for anchor in ["4/3", "3/2"]:
        P, KS, S, Kxy, sig, ymax, c2_used = anchor_polys(anchor)
        yt = A if anchor == "4/3" else A ** 2
        slices = [("interior 0<=x<t+, 0<=y<ymax", (A * U, one + U), (yt * V, one + V)),
                  ("right edge x = t+, 0<=y<ymax", (A, one), (yt * V, one + V)),
                  ("x = 0", (zero, one), (yt * V, one + V)),
                  ("y = 0", (A * U, one + U), (zero, one)),
                  ("y = ymax, 0<=x<t+", (A * U, one + U), (yt, one))]
        print(f"\n[Suite 4A] p = {anchor}: cleared-denominator polynomials in (t, u, v), a = 1 + t:")
        for lbl, xm_, ym_ in slices:
            row = []
            for qn, Qe in [("P_M", P), ("K*S", KS), ("S", S)]:
                Hq = homogenize(Qe, xm_, ym_)
                pos, neg = sign_counts(Hq)
                if qn == "P_M" and neg > 0:
                    cs = list(reversed(sp.Poly(Hq.as_expr(), SV).all_coeffs()))
                    cps = [sp.Poly(cs[i], ST, SU) for i in range(len(cs))]
                    assert all(sign_counts(cps[i])[1] == 0 for i in range(len(cps)) if i != 1)
                    disc = sp.Poly(sp.expand(4 * cs[0] * cs[2] - cs[1] ** 2), ST, SU)
                    dpos, dneg = sign_counts(disc)
                    assert dneg == 0 and any(c > 0 and mon[1] == 0 for mon, c in cps[0].terms())
                    assert any(c > 0 and mon[1] == 0 for mon, c in cps[3].terms())
                    row.append(f"{qn} +{pos}/-{neg} (all in v^1; 4C0C2-C1^2 +{dpos}/-{dneg})")
                else:
                    assert neg == 0 and has_pure_t_positive(Hq)
                    row.append(f"{qn} +{pos}/-{neg}")
            print(f"  {lbl:30s}: " + " | ".join(row))
        for cname, sdict in [("corner (0, 0)", {SX: 0, SY: 0}), ("corner (0, ymax)", {SX: 0, SY: ymax}), ("corner (t+, 0)", {SX: SA, SY: 0})]:
            crow = []
            for qn, Qe in [("P_M", P), ("K*S", KS), ("S", S)]:
                pt = sp.Poly(sp.expand(Qe.subs(sdict).subs(SA, 1 + ST)), ST, domain=sp.ZZ)
                p_c, n_c = sign_counts(pt)
                assert n_c == 0 and p_c > 0, (anchor, cname, qn)
                crow.append(f"{qn} +{p_c}/-{n_c}")
            print(f"  {cname:30s}: " + " | ".join(crow))
        print(f"  edges: K(x, ymax) = {sp.factor(sp.cancel(Kxy.subs(SY, ymax)))}; K(t+, y) = {sp.factor(sp.cancel(Kxy.subs(SX, SA)))}")
        C0 = sp.factor(sp.cancel(Kxy.subs({SX: SA, SY: 0}) / Kxy.subs({SX: 0, SY: 0})))
        nd, dd = sp.fraction(sp.together(C0 * Kxy - Kxy.subs(SX, SA)))
        dom = []
        for lbl, ym_ in [("interior", (yt * V, one + V)), ("y = ymax", (yt, one))]:
            Hn, Hd = homogenize(nd, (A * U, one + U), ym_), homogenize(dd, (A * U, one + U), ym_)
            if Hd.eval({ST: 1, SU: 1, SV: 1}) < 0:
                Hn, Hd = -Hn, -Hd
            pn, nn = sign_counts(Hn)
            pdn, ndn = sign_counts(Hd)
            assert nn == 0 and ndn == 0
            dom.append(f"{lbl}: num +{pn}/-{nn}, den +{pdn}/-{ndn}")
        print(f"  2D domination C0 K(x,y) >= K(t+,y) with C0 = {C0}: " + " | ".join(dom))
        if anchor == "4/3":
            assert sp.simplify(C0 - (1 + (SA + 1) ** 2 / ((SA ** 2 + SA + 1) * (SA ** 3 + 2 * SA ** 2 - SA - 1)))) == 0
        corner = sp.simplify(Kxy.subs({SX: SA, SY: ymax}))
        assert corner == 0
        D2 = 2 * sp.diff(Kxy, SX) ** 2 / Kxy - sp.diff(Kxy, SX, 2)
        D2c = sp.factor(sp.limit(sp.factor(sp.cancel(D2.subs(SX, SA))), SY, ymax))
        c2e = sp.factor(sig / D2c)
        assert sp.simplify(c2e - c2_used) == 0
        print(f"  corner K(t+, ymax) == {corner}; D2(t+, ymax-) = {D2c}; c2 = sig_+/D2 = {c2e} (== certificate c2)")

    print("\n[Suite 4B] Anchor RG consequences (40-dps): derivative-killer M on [0, t+] grid & at spec, strict (B2), rho_r < 1:")
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'r':>5s} {'min eig M(grid)/sig':>20s} {'min eig M(t_k)/sig':>19s} {'max B2_k':>10s} {'max rho_r':>10s}")
    for pname, pf, mode in [("4/3", (4, 3), "P"), ("3/2", (3, 2), "D")]:
        for m_val in [2, 10, 50]:
            mg, mk, mb, mr = mp.inf, mp.inf, mp.mpf(0), mp.mpf(0)
            for r in [2, 3, 4, 5]:
                Kn = kernels_for(cache, pf, mode, m_val, r)
                if pname == "4/3":
                    a_ = Kn.xp
                    c10, c2 = 1 / (3 * a_ ** 2), a_ ** 3 / (2 * (3 * a_ ** 2 - 1))
                else:
                    s_ = Kn.tp
                    c10, c2 = 1 / (4 * s_ ** 2), s_ ** 4 * (s_ ** 2 - 1) / (2 * (3 * s_ ** 6 - 3 * s_ ** 2 + 1))
                tk, V = mp.eigsy(mp_symm(Kn.spec))
                pts = [(Kn.tp * mp.mpf(i) / 20, False) for i in range(21)] + [(tk[k], True) for k in range(r)]
                for t, is_k in pts:
                    Km, K1, K2 = Kn.K(t), Kn.K1(t), Kn.K2(t)
                    Mop = (Km - Kn.sig * Kn.I) - (t + c10) * K1 + c2 * (2 * K1 * (Km ** -1) * K1 - K2)
                    lam = mp_min_eig(Mop) / Kn.sig
                    if is_k:
                        mk = min(mk, lam)
                        mb = max(mb, b2_from_K(Km, m_val))
                    else:
                        mg = min(mg, lam)
                mr = max(mr, (m_val - 1) * sum(Kn.d[j] ** (2 * Kn.kap) for j in range(1, r)))
            assert mg > 0 and mk > 0 and mb < 1 and mr < 1
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {2}..{5} {float(mg):20.6e} {float(mk):19.6e} {float(mb):10.6f} {float(mr):10.6f}")


# ==============================================================================
# SUITE 5: THEOREM 5 - FIRST-ORDER KILLER IDENTITIES & SHARP (B2) WINDOWS
# ==============================================================================

def run_suite_5(cache):
    """Certify Theorem 5: exact first-order killer identity, window floors, eigenvalue-window (B2)."""
    print("\n" + "=" * 100)
    print("SUITE 5 (THEOREM 5): EXACT FIRST-ORDER KILLER IDENTITIES & EXPLICIT UNCONDITIONAL (B2) WINDOWS t < t_*")
    print("=" * 100)
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'id err':>9s} {'min floor ratio':>16s} {'t*/t+':>7s} {'max t_k/t+':>11s} {'#t_k>=t*':>9s} {'1st fail/t+':>12s} {'max B2_k(win)':>14s} {'eig-id err':>11s}")
    tol = mp.mpf(10) ** -25
    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            ide, flr, tmax, nout, fail, b2w, eie = mp.mpf(0), mp.inf, mp.mpf(0), 0, mp.inf, mp.mpf(0), mp.mpf(0)
            ts_ratio = mp.mpf(0)
            for r in r_list:
                Kn = kernels_for(cache, pf, mode, m_val, r)
                ts_ratio = Kn.tstar / Kn.tp
                for i in range(41):
                    t = Kn.tp * mp.mpf(i) / 40
                    lhs = Kn.K(t) - Kn.sig * Kn.I - t * Kn.K1(t)
                    ide = max(ide, mp.mnorm(lhs - Kn.first_order_killer(t), 1) / Kn.sig)
                    lam = mp_min_eig(Kn.first_order_killer(t))
                    if lam < 0:
                        fail = min(fail, t / Kn.tp)
                    if t < Kn.tstar:
                        if mode == "D":
                            inner = Kn.Lam * Kn.W1inv - 2 * t * Kn.P
                            bound = Kn.floor * (1 + Kn.xp - 2 * t * mp.sqrt(Kn.xp))
                        else:
                            inner = Kn.T1 - ((1 + t) ** 2 / Kn.Lam) * Kn.T2
                            bound = (1 + Kn.xp) ** (3 - 2 * Kn.kap) - ((1 + t) ** 2 / Kn.Lam) * Kn.xp ** (2 - Kn.kap)
                        flr = min(flr, mp_min_eig(inner) / bound)
                tk, V = mp.eigsy(mp_symm(Kn.spec))
                for k in range(r):
                    tmax = max(tmax, tk[k] / Kn.tp)
                    vk = mp.matrix([V[j, k] for j in range(r)])
                    lhs2 = Kn.c * vk[0] ** 2 - Kn.sig * sum((Kn.d[j] ** Kn.kap * vk[j]) ** 2 for j in range(r))
                    if mode == "D":
                        w1 = (Kn.inner(tk[k]) ** -1) * Kn.dpow(Kn.kap) * vk
                        w2 = Kn.dpow(mp.mpf(3) / 2 - Kn.kap) * Kn.gpow(Kn.kap - 1) * Kn.dpow(mp.mpf(1) / 2) * vk
                        dh = Kn.dpow(mp.mpf(1) / 2) * vk
                        rhs2 = (vk.T * Kn.mpow(2 * Kn.kap) * vk)[0] / Kn.Lam - 2 * tk[k] * (dh.T * Kn.gpow(Kn.kap - mp.mpf(1) / 2) * dh)[0]
                    else:
                        w1 = ((1 + tk[k]) / Kn.Lam) * (Kn.inner(tk[k]) ** -1) * Kn.dpow(Kn.kap) * vk
                        w2 = Kn.dpow(2 - Kn.kap) * Kn.gpow(Kn.kap - 1) * vk
                        dmh = Kn.dpow(-mp.mpf(1) / 2) * vk
                        rhs2 = (dmh.T * Kn.mpow(2 * Kn.kap + 1) * dmh)[0] / (Kn.Lam * (1 + tk[k]) ** 2) - (vk.T * Kn.gpow(Kn.kap) * vk)[0]
                    eie = max(eie, mp.norm(w1 - w2) / mp.norm(w2), abs(lhs2 - rhs2) / Kn.sig)
                    if tk[k] >= Kn.tstar:
                        nout += 1
                        continue
                    Km = Kn.K(tk[k])
                    b2w = max(b2w, b2_from_K(Km, m_val))
                    u = mp.lu_solve(Km, e0_vec(r))
                    assert (u.T * Kn.first_order_killer(tk[k]) * u)[0] > 0
            assert ide < tol and flr >= 1 - tol and b2w < 1 and eie < tol
            fail_s = "none" if fail == mp.inf else f"{float(fail):.4f}"
            if fail != mp.inf:
                assert fail >= ts_ratio
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {float(ide):9.1e} {float(flr):16.6f} {float(ts_ratio):7.4f} {float(tmax):11.4f} {nout:9d} {fail_s:>12s} {float(b2w):14.6f} {float(eie):11.1e}")


# ==============================================================================
# SUITE 6: THEOREM 6 - SHERMAN-MORRISON FORM OF 1 - c_r F_r & SHARP J(t) BOUNDS
# ==============================================================================

def run_suite_6(cache):
    """Certify Theorem 6: 1 - cF = 1/(1 + c phi), phi = <g, J g>, and sharp Dual & Primal D-weighted J(t) bounds."""
    print("\n" + "=" * 100)
    print("SUITE 6 (THEOREM 6): SHERMAN-MORRISON 1 - c_r F_r AND SHARP DUAL/PRIMAL D-WEIGHTED J(t) LOWER BOUNDS (70-dps)")
    print("=" * 100)
    print(f"{'p':>5s} {'md':>2s} {'m':>3s} {'SM err':>9s} {'phi-<g,Jg> rel':>15s} {'J/intw id err':>14s} {'min eig(DkJDk)/bnd':>19s} {'min phi/(bnd|D^-k g|^2)':>24s} {'1-c_rF_r(0) at r=2..max':>38s}")
    tol = mp.mpf(10) ** -25
    for pname, pf, mode, m_list, r_list in GRID:
        for m_val in m_list:
            sme, phe, jce, rJ, rphi = mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.inf, mp.inf
            gaps = []
            for r in r_list:
                with mp.workdps(MP_DPS + 30):
                    Kn = kernels_for(cache, pf, mode, m_val, r)
                    assert max(Kn.d) == mp.mpf(1)
                    e0 = e0_vec(r)
                    E00 = mp.zeros(r, r)
                    E00[0, 0] = 1
                    tk = mp.eigsy(mp_symm(Kn.spec))[0]
                    pts = [mp.mpf(0)] + [(tk[k] + tk[k + 1]) / 2 for k in range(r - 1)] + [(tk[r - 1] + Kn.tp) / 2]
                    Dk = Kn.dpow(Kn.kap)
                    Dmk = Kn.dpow(-Kn.kap)
                    for t in pts:
                        R = Kn.K(t) - Kn.c * E00
                        phi = mp.lu_solve(R, e0)[0]
                        sme = max(sme, abs((1 - Kn.c * Kn.F(t)) - 1 / (1 + Kn.c * phi)))
                        g = mp.lu_solve(Kn.spec - t * Kn.I, e0)
                        if mode == "D":
                            Fd = Kn.dpow(mp.mpf(1) / 2) * Kn.gpow(mp.mpf(1) / 2) * Kn.dpow(-mp.mpf(3) / 2)
                            J = (Fd.T ** -1) * Dmk * Kn.inner(t) * Dmk * (Fd ** -1)
                            Jc = Kn.dpow(-mp.mpf(1) / 2) * (Kn.gpow(-mp.mpf(1) / 2) * Kn.D + Kn.gpow(mp.mpf(1) / 2) * Kn.dpow(-1) - t * Kn.I) \
                                * Kn.gpow(mp.mpf(1) / 2 - Kn.kap) * Kn.dpow(-mp.mpf(1) / 2)
                            jce = max(jce, mp.mnorm(J - Jc, 1) / mp.mnorm(J, 1))
                            bnd = (1 + Kn.xp - t * mp.sqrt(Kn.xp)) * Kn.xp ** (-Kn.kap)
                        else:
                            Xn = Kn.X
                            J = (Kn.I + Xn) * Kn.gpow(-Kn.kap) * (Kn.I + Xn) - (1 + t) * Kn.dpow(-1) * Kn.gpow(1 - Kn.kap) * Kn.dpow(-1)
                            U = Kn.D * (Kn.I + Xn)
                            G1k = Kn.gpow(1 - Kn.kap)
                            jce = max(jce, mp.mnorm(U * G1k - G1k * U.T, 1) / mp.mnorm(U * G1k, 1))
                            bnd = ((1 + Kn.xp) ** 2 - (1 + t) * Kn.xp) * Kn.xp ** (-Kn.kap)
                        rJ = min(rJ, mp_min_eig(Dk * J * Dk) / bnd)
                        gJg = (g.T * J * g)[0]
                        phe = max(phe, abs(phi - gJg) / abs(phi))
                        wgn2 = sum((Kn.d[i] ** (-Kn.kap) * g[i]) ** 2 for i in range(r))
                        rphi = min(rphi, phi / (bnd * wgn2))
                    gaps.append(1 - Kn.c * Kn.F(mp.mpf(0)))
            assert sme < tol and phe < tol and jce < tol and rJ >= 1 - tol and rphi >= 1 - tol
            gs = ", ".join(f"{float(gv):.2e}" for gv in gaps)
            print(f"{pname:>5s} {mode:>2s} {m_val:3d} {float(sme):9.1e} {float(phe):15.1e} {float(jce):14.1e} {float(rJ):19.6f} {float(rphi):24.6f} {gs:>38s}")


# ==============================================================================
# SUITE 7: SHARPNESS & NON-HOLDEN 3x3 OBSTRUCTION VS ALL-p RG CORNER KILLER
# ==============================================================================

def c2_corner_np(xp, kap, mode):
    """Exact universal corner weight c2(kappa, x_+) = sigma_+ / D2(t_+, x_+^-) for Dual or Primal."""
    a, k = xp, kap
    if mode == "D":
        num = a * (a - 1.0) * (2.0 * k - 1.0) * ((2.0 * k - 1.0) * a - (2.0 * k - 3.0))
        den = 2.0 * (3.0 * (2.0 * k - 1.0) ** 2 * a ** 3 - 3.0 * (4.0 * k ** 2 - 8.0 * k + 3.0) * a ** 2
                     - 16.0 * k * (k - 1.0) * a + 16.0 * (k - 1.0) ** 2)
        return num / den
    num = a ** 2 * (a ** 2 - 1.0) * (k - 1.0) * ((k - 1.0) * a - (k - 2.0))
    den = 2.0 * (3.0 * (k - 1.0) ** 2 * a ** 4 - 3.0 * (k - 1.0) * (k - 2.0) * a ** 3
                 - k * (3.0 * k - 4.0) * a ** 2 + 2.0 * (k - 1.0) * (k - 2.0) * a + (k - 1.0) ** 2)
    return num / den


def eval_killer_np(d, X, Lam, kap, mode, t, c1, c2):
    """Evaluate K_op(t) and second-order derivative-killer M_op(t; c1, c2) in float64."""
    n = len(d)
    I = np.eye(n)
    sd = np.sqrt(d)
    H = (sd[:, None] * X) * sd[None, :]
    G = (sd[:, None] * H) * sd[None, :]
    M = np.diag(d) + H
    dp = lambda e: np.diag(d ** e)
    gp = lambda e: mpow_np(G, e)
    mpw = lambda e: mpow_np(M, e)
    _, _, sig = roots_kappa_np(Lam, kap)
    if mode == "D":
        Y = dp(0.5 - kap) @ gp(kap - 0.5) @ dp(0.5 - kap)
        P = dp(kap - 1.5) @ gp(1.5 - kap) @ dp(kap - 1.5)
        Ai = np.linalg.inv(Lam * dp(kap - 1.0) @ mpw(2.0 - 2.0 * kap) @ dp(kap - 1.0) - t * P)
        K = sym_h(sig * I - t * Y + Ai)
        K1 = sym_h(-Y + Ai @ P @ Ai)
        K2 = sym_h(2.0 * Ai @ P @ Ai @ P @ Ai)
    else:
        Z = dp(1.0 - kap) @ gp(kap - 1.0) @ dp(1.0 - kap)
        T1 = dp(kap - 1.5) @ mpw(3.0 - 2.0 * kap) @ dp(kap - 1.5)
        T2 = dp(kap - 2.0) @ gp(2.0 - kap) @ dp(kap - 2.0)
        Bi = np.linalg.inv(T1 - ((1.0 + t) / Lam) * T2)
        K = sym_h(sig * I - t * Z + ((1.0 + t) / Lam) * Bi)
        K1 = sym_h(-Z + Bi @ T1 @ Bi / Lam)
        K2 = sym_h((Bi @ T2 @ Bi @ T1 @ Bi + Bi @ T1 @ Bi @ T2 @ Bi) / (Lam ** 2))
    Ki = np.linalg.inv(K)
    return K, sym_h((K - sig * I) - c1 * K1 + c2 * (2.0 * K1 @ Ki @ K1 - K2)), sig


def run_suite_7(cache):
    """Certify Theorem 7: 1x1 sharpness of windows & J(t) bounds, and all-p RG positivity vs non-Holden 3x3 obstruction."""
    print("\n" + "=" * 100)
    print("SUITE 7 (THEOREM 7): 1x1 SHARPNESS & NON-HOLDEN 3x3 OBSTRUCTION VS ALL-p RG CORNER DERIVATIVE-KILLER")
    print("=" * 100)
    print("\n[Suite 7A] Exact 1x1 Holden block (1, x_+) sharpness of first-order window t = t_* and J(t) lower bound:")
    print(f"{'p':>5s} {'md':>2s} {'t*/t+':>8s} {'killer(t*)/sig':>15s} {'killer(t*(1-1e-3))/sig':>23s} {'killer(t*(1+1e-3))/sig':>23s} {'max|J/bnd-1|':>13s}")
    eps = mp.mpf(10) ** -3
    for pname, pf, mode, _, _ in GRID:
        Lmp = cache[(pf, 2, 3)][0]
        kap = mp.mpf(pf[0]) / (2 * mp.mpf(pf[0] - pf[1]))
        _, xp, _ = mp_roots(Lmp, kap)
        Kn = MPKernel(Lmp, [mp.mpf(1)], mp.matrix([[xp]]), kap, mode, 2)
        at = Kn.first_order_killer(Kn.tstar)[0, 0] / Kn.sig
        lo = Kn.first_order_killer(Kn.tstar * (1 - eps))[0, 0] / Kn.sig
        hi = Kn.first_order_killer(Kn.tstar * (1 + eps))[0, 0] / Kn.sig
        jerr = mp.mpf(0)
        for frac in [mp.mpf(0), mp.mpf("0.5"), mp.mpf(1)]:
            tv = frac * Kn.tp
            if mode == "D":
                jv = (xp ** (-mp.mpf(1) / 2) + xp ** (mp.mpf(1) / 2) - tv) * xp ** (mp.mpf(1) / 2 - kap)
                bv = (1 + xp - tv * mp.sqrt(xp)) * xp ** (-kap)
            else:
                jv = (1 + xp) ** 2 * xp ** (-kap) - (1 + tv) * xp ** (1 - kap)
                bv = ((1 + xp) ** 2 - (1 + tv) * xp) * xp ** (-kap)
            jerr = max(jerr, abs(jv / bv - 1))
        assert abs(at) < mp.mpf(10) ** -30 and lo > 0 and hi < 0 and jerr < mp.mpf(10) ** -35
        print(f"{pname:>5s} {mode:>2s} {float(Kn.tstar / Kn.tp):8.4f} {float(at):+15.2e} {float(lo):+23.4e} {float(hi):+23.4e} {float(jerr):13.1e}")

    print("\n[Suite 7B] Universal corner killer M_op(t; t+c10, c2_corner): all 63 RG blocks vs non-Holden 3x3 blocks (Seed=1107):")
    print(f"{'p':>5s} {'md':>2s} {'RG min eig M/sig':>17s} {'RG min <u_k,Mu_k>':>18s} {'non-Holden 3x3 min eig M/sig':>29s} {'status':>18s}")
    rng = np.random.default_rng(1107)
    for pname, pf, mode, m_list, r_list in GRID:
        pv = pf[0] / pf[1]
        kap = pv / (2.0 * (pv - 1.0))
        min_rg, min_uk = 1e9, 1e9
        for m_val in m_list:
            for r in r_list:
                Lmp, dmp, Xmp = cache[(pf, m_val, r)]
                Lf = float(Lmp)
                df = np.array([float(v) for v in dmp])
                Xf = np.array([[float(Xmp[i, j]) for j in range(r)] for i in range(r)])
                _, xp, _ = roots_kappa_np(Lf, kap)
                tp = math.sqrt(xp) if mode == "D" else xp
                c10 = 1.0 / (4.0 * xp) if mode == "D" else 1.0 / (3.0 * xp ** 2)
                c2 = c2_corner_np(xp, kap, mode)
                for tv in np.linspace(0.0, tp, 21):
                    _, Mop, sig = eval_killer_np(df, Xf, Lf, kap, mode, tv, tv + c10, c2)
                    min_rg = min(min_rg, float(eigh(Mop)[0][0]) / sig)
                sd = np.sqrt(df)
                G = (sd[:, None] * ((sd[:, None] * Xf) * sd[None, :])) * sd[None, :]
                spec = (df ** -0.5)[:, None] * mpow_np(G, 0.5) * (df ** -0.5)[None, :] if mode == "D" else Xf
                tk, _ = eigh(sym_h(spec))
                e0 = np.zeros(r)
                e0[0] = 1.0
                for tv in tk:
                    K, Mop, sig = eval_killer_np(df, Xf, Lf, kap, mode, tv, tv + c10, c2)
                    u = np.linalg.solve(K, e0)
                    min_uk = min(min_uk, float(u @ Mop @ u) / (sig * float(u @ u)))
        L3 = float(cache[(pf, 2, 3)][0])
        _, xp3, _ = roots_kappa_np(L3, kap)
        tp3 = math.sqrt(xp3) if mode == "D" else xp3
        c10_3 = 1.0 / (4.0 * xp3) if mode == "D" else 1.0 / (3.0 * xp3 ** 2)
        c2_3 = c2_corner_np(xp3, kap, mode)
        min_nh = 1e9
        for _ in range(300):
            dn = np.array([1.0, 10.0 ** rng.uniform(-4.0, 0.0), 10.0 ** rng.uniform(-4.0, 0.0)])
            U, _ = np.linalg.qr(rng.standard_normal((3, 3)))
            evs = xp3 * np.array([rng.uniform(0.001, 0.1), rng.uniform(0.2, 0.7), rng.uniform(0.95, 0.999)])
            Xn = sym_h((U * evs) @ U.T)
            t_test = tp3 * rng.uniform(0.85, 1.0)
            K, Mop, sig3 = eval_killer_np(dn, Xn, L3, kap, mode, t_test, t_test + c10_3, c2_3)
            if float(eigh(K)[0][0]) > 1e-10:
                min_nh = min(min_nh, float(eigh(Mop)[0][0]) / sig3)
        is_comm = pname in ("3/2", "4/3")
        assert min_rg > 0.0 and min_uk > 0.0
        if is_comm:
            assert min_nh > 0.0
            st = "anchor: no viol."
        else:
            assert min_nh < -0.2
            st = "Holden required"
        print(f"{pname:>5s} {mode:>2s} {min_rg:+17.4e} {min_uk:+18.4e} {min_nh:+29.4e} {st:>18s}")


# ==============================================================================
# MAIN DRIVER
# ==============================================================================

def main():
    t0 = time.perf_counter()
    mp.mp.dps = MP_DPS
    run_suite_0()
    anchors = build_p32_rg_anchors(5)
    cache, worst = build_mp_rg_blocks(anchors)
    print(f"\n[RG factory] {len(cache)} distinct RG blocks polished at {MP_DPS} dps; worst equilibrated residual = {float(worst):.2e}")
    run_suite_1(cache, anchors)
    run_suite_2(cache)
    run_suite_3(cache)
    run_suite_4(cache)
    run_suite_5(cache)
    run_suite_6(cache)
    run_suite_7(cache)
    print("\n" + "=" * 100)
    print(f"ALL SUITES 0-7 PASSED IN {time.perf_counter() - t0:.2f}s.")
    print("=" * 100)


if __name__ == "__main__":
    main()
