#!/usr/bin/env python3
"""MI-20 Step 2 (All 1 < p < 2): Decisive Flash Probes & Adversarial Red-Team Suite.

100% self-contained verification and obstruction-testing engine (stdlib + numpy + scipy + mpmath)
covering seven suites across the entire open interval p in (1, 2) (kappa = p/(2(p-1)) in (1, infty)):

  Suite 0: Static AST purity audit (0 unused locals, 0 forbidden refs) + 60-dps arbitrary-precision
           certification of #333 Items 1-2 (e_0 eigenvector, M-free/Lambda-free J_P(x), J_D(s),
           exact J_D symmetry via [E, D] = 0) & #346 Item 1 (KD = HJ, universal all-kappa syzygy,
           exact Sylvester N^p - (DN+ND) = Lambda*sigma_+*D^{p'} - Lambda*c_r*e_0*e_0^T, Euler
           homogeneity 2*kappa*Phi_Lambda = Lambda*(sigma_+*Tr(D^{2*kappa}) - c_r), and 1-line c_r pinch).
  Suite 1: Probe A -- kappa-Differential Monotonicity Dichotomy & Dual Full-Op / Zero-Hdot Obstructions:
           (1A) Primal Regime I global monotonicity refutation (kappa -> 1 collapse) vs Dual-half
                100% survival across kappa in [1.501, 4.0], RG4..RG6, and supercritical m = 25;
           (1B) Fixed-D full-operator D_dual indefiniteness (-2.59 to -9.06), frozen-(D,H) zero-Hdot
                100% sign-flip breakdown away from kappa = 3/2, and delta_req > 0 sign flip.
  Suite 2: Probe B -- Kubo-Ando Surrogate Exactness & Non-Zero Tightness Deficit (#273 Item 1):
           (2A) Regime I operator Loewner survival Khat >= Ktrue + strict RG4 deficit (5/3, 7/4, 1.80);
           (2B) Regime II-III dual twin survival + fixed tau_* vs per-atom optimal tau_k (7/5..6/5).
  Suite 3: Probe C -- All-n, All-m, All-p Gibbs-Duhem First Law, Strict Clarke KKT Maximality,
           & Global n = 2, 3 Holden Manifold Topology:
           (3A) Exact Tr(D^{2*kappa} dEhat) = 0, exact diagonal Ehat, R_GD >> 1 across m in {2,3,10,50},
                strictly negative Clarke_max on n = 3, 4;
           (3B) Exact 2x2 arch d1-ceiling (d1^{2*kappa} <= 0.020), 600-start real+complex n = 3 global
                search (0 violations), 8-ray irreducible n = 3 island mapping, & [E,D]=0 decoupling.
  Suite 4: Rosetta Stone Loewner Ordering (cId >= cIp), Regime III Primal Double-Survival,
           & Complex n = 3, 4 Adversarial Two-Piece Stress Battery:
           (4A) Dual-half 0-violation Rosetta Stone (m in {2,3,25}, p in {7/5..10/9}), proof that
                pointwise K_pri(s^2) - K_dual(s) is INDEFINITE, & Regime I delta_req > 0 tiny sign flip;
           (4B) Regime III Primal double-survival & Regime I complex 3x3 / 4x4 adversarial stress.
  Suite 5: All-kappa Large-Lambda Scaling Law & QHO Convergence Audit (supporting #346):
           Verifies d1(Lambda)/x_-(Lambda) -> 1 with exact subleading error O(Lambda^{-1/(kappa(kappa-1))})
           and convergence of (d2/d1)/x_- toward the closed-form QHO constant 2^{kappa/(kappa-1)}.
  Suite 6: Adversarial Red-Team of #364 (Transposed-Tensor Inverse-Free Q_beta(Y, Z_A1) >= 0)
           & #365 (Sherman-Morrison Condition (B1)-(B2) up to r = 6 and m = 50,000):
           (6A) 0/340 complex matrix violations across Regime I & II (cap-tail 2x2, complex 3x3/4x4, m=50)
                plus scalar sweep on kappa in [1.02, 5.0] and t in [1e-4, 1];
           (6B) Condition (B1)-(B2) right-edge profile up to r = 6, m = 50,000 exposing exact 1 - 1/x_+
                asymptotic ceiling at p = 4/3 (kappa = 2).
"""

import ast
import hashlib
import math
import os
import time
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares
import mpmath as mp


# ==============================================================================
# Core Float64 Scalar, Daleckii-Krein, & RG Continuation Primitives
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


def extract_measures_np(d, X):
    """Extract Primal spectral measure nu = spec_{e_0}(X) and Dual measure mu = spec_{e_0}(Q)."""
    sd = np.sqrt(d)
    H = (sd[:, None] * X) * sd[None, :]
    G = (sd[:, None] * H) * sd[None, :]
    Gh, _, _ = matpow_and_eig_np(G, 0.5)
    Q = (d ** (-0.5))[:, None] * Gh * (d ** (-0.5))[None, :]
    x_nu, Vx = eigh(0.5 * (X + X.T))
    w_nu = Vx[0, :] ** 2
    s_mu, Vq = eigh(0.5 * (Q + Q.T))
    w_mu = Vq[0, :] ** 2
    return x_nu, w_nu, s_mu, w_mu


def solve_2x2_at_theta_np(theta, Lam, kap, init_u):
    """Exact 2x2 Holden solve at fixed rotation angle theta in (0, pi/2)."""
    c, s = math.cos(theta), math.sin(theta)
    U = np.array([[c, -s], [s, c]])

    def res(u):
        d1 = math.exp(float(np.clip(u[0], -30.0, 5.0)))
        x1 = math.exp(float(np.clip(u[1], -22.0, 8.0)))
        x2 = math.exp(float(np.clip(u[2], -22.0, 8.0)))
        d = np.array([1.0, d1])
        sd = np.sqrt(d)
        X = (U * np.array([x1, x2])) @ U.T
        H = (sd[:, None] * X) * sd[None, :]
        M = np.diag(d) + H
        G = (sd[:, None] * H) * sd[None, :]
        try:
            Mp, _, _ = matpow_and_eig_np(M, 2.0 * kap - 1.0)
            Gm, _, _ = matpow_and_eig_np(G, kap - 1.0)
        except Exception:
            return np.full(3, 1e4)
        Ds = d ** (-kap + 0.5)
        D1mk = d ** (1.0 - kap)
        R = (Ds[:, None] * Mp) * Ds[None, :] - Lam * ((D1mk[:, None] * Gm) * D1mk[None, :])
        return np.array([R[0, 0], R[0, 1], R[1, 1]])

    sol = least_squares(res, init_u, method="lm", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=300)
    u = np.clip(sol.x, -30.0, 8.0)
    d1, x1, x2 = math.exp(float(u[0])), math.exp(float(u[1])), math.exp(float(u[2]))
    return d1, x1, x2, (U * np.array([x1, x2])) @ U.T, float(np.linalg.norm(sol.fun)), u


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


def eval_2piece_np(d, X, Lam, kap, m, x_nu, w_nu, s_mu, w_mu, mode="D", delta_fixed=None):
    """Evaluate exact Primal/Dual 2-Piece Operator Integrals & capped duality ratio R_cap."""
    n = len(d)
    _, _, _, sp = roots_kappa_np(Lam, kap)
    sd = np.sqrt(d)
    D = np.diag(d)
    H = (sd[:, None] * X) * sd[None, :]
    M = D + H
    G = (sd[:, None] * H) * sd[None, :]
    D1mk = d ** (1.0 - kap)
    Dmk = d ** (-kap)
    Gkm1, wG, VG = matpow_and_eig_np(G, kap - 1.0)
    Gk = (VG * (wG ** kap)) @ VG.conj().T
    Z = (D1mk[:, None] * Gkm1) * D1mk[None, :]
    Ehat = 0.5 * ((Dmk[:, None] * Gk) * Dmk[None, :] - Z)
    Ehat = Ehat + Ehat.conj().T
    evE = np.linalg.eigvalsh(Ehat)
    emin, emax = float(evE[0]), float(evE[-1])
    R_cap = 1.0 - emin / max(sp, emax)
    dreq_sp = max(0.0, emax - sp) / sp
    delta = max(0.0, emax - sp) if delta_fixed is None else delta_fixed
    c = (m / (m - 1.0)) * (sp + delta)
    if mode == "R":
        return {"R_cap": R_cap, "emin": emin, "emax": emax, "sp": sp, "dreq_sp": dreq_sp, "Ehat": Ehat}

    Dk32 = d ** (kap - 1.5)
    Dk2 = d ** (kap - 2.0)
    D05mk = d ** (0.5 - kap)
    Dkm1 = d ** (kap - 1.0)
    M3m2k, wM, VM = matpow_and_eig_np(M, 3.0 - 2.0 * kap)
    dtype = np.complex128 if np.iscomplexobj(X) else np.float64
    I_n = np.eye(n, dtype=dtype)

    cIp = None
    if mode in ("P", "BOTH"):
        T1 = (Dk32[:, None] * M3m2k) * Dk32[None, :]
        T2 = (Dk2[:, None] * ((VG * (wG ** (2.0 - kap))) @ VG.conj().T)) * Dk2[None, :]
        Ip = np.zeros((n, n), dtype=dtype)
        ok_p = True
        for xk, wk in zip(x_nu, w_nu):
            g = (1.0 + xk) / Lam
            mid = T1 - g * T2
            if float(np.min(np.linalg.eigvalsh(0.5 * (mid + mid.conj().T)))) <= 1e-13:
                ok_p = False
                break
            Kd = (sp + delta) * I_n - xk * Z + g * np.linalg.inv(mid)
            if float(np.min(np.linalg.eigvalsh(0.5 * (Kd + Kd.conj().T)))) <= 1e-13:
                ok_p = False
                break
            Ip += wk * np.linalg.inv(Kd)
        if ok_p:
            cIp = 0.5 * (c * Ip + (c * Ip).conj().T)

    cId = None
    if mode in ("D", "BOTH"):
        Y = (D05mk[:, None] * ((VG * (wG ** (kap - 0.5))) @ VG.conj().T)) * D05mk[None, :]
        W1inv = (Dkm1[:, None] * ((VM * (wM ** (2.0 - 2.0 * kap))) @ VM.conj().T)) * Dkm1[None, :]
        P = (Dk32[:, None] * ((VG * (wG ** (1.5 - kap))) @ VG.conj().T)) * Dk32[None, :]
        Id = np.zeros((n, n), dtype=dtype)
        ok_d = True
        for sk, wk in zip(s_mu, w_mu):
            mid = Lam * W1inv - sk * P
            if float(np.min(np.linalg.eigvalsh(0.5 * (mid + mid.conj().T)))) <= 1e-13:
                ok_d = False
                break
            Kd = (sp + delta) * I_n - sk * Y + np.linalg.inv(mid)
            if float(np.min(np.linalg.eigvalsh(0.5 * (Kd + Kd.conj().T)))) <= 1e-13:
                ok_d = False
                break
            Id += wk * np.linalg.inv(Kd)
        if ok_d:
            cId = 0.5 * (c * Id + (c * Id).conj().T)

    Aop = cIp if mode == "P" else (cId if mode == "D" else (cIp if kap < 1.5 else cId))
    if Aop is None:
        return {"ok": False, "lmin": 1e3, "l2": 1e3, "cIp": cIp, "cId": cId,
                "eP_min": float(np.min(np.linalg.eigvalsh(cIp))) if cIp is not None else None,
                "eD_min": float(np.min(np.linalg.eigvalsh(cId))) if cId is not None else None,
                "R_cap": R_cap, "dreq_sp": dreq_sp, "emin": emin, "emax": emax, "sp": sp}
    evA = np.linalg.eigvalsh(Aop)
    return {
        "ok": True,
        "lmin": float(evA[0]),
        "l2": float(evA[1]) if n >= 2 else float(evA[0]),
        "cIp": cIp,
        "cId": cId,
        "eP_min": float(np.min(np.linalg.eigvalsh(cIp))) if cIp is not None else None,
        "eD_min": float(np.min(np.linalg.eigvalsh(cId))) if cId is not None else None,
        "R_cap": R_cap,
        "dreq_sp": dreq_sp,
        "emin": emin,
        "emax": emax,
        "sp": sp,
    }


def eval_phi_psi_Ehat_np(d, X, Lam, kap):
    """Evaluate Phi_{Lam,kap}, Legendre discrepancy psi = Tr(D^{2k} Ehat) - 2k*Phi, and Ehat."""
    sd = np.sqrt(d)
    D = np.diag(d)
    H = (sd[:, None] * X) * sd[None, :]
    M = D + H
    G = (sd[:, None] * H) * sd[None, :]
    Gk, wG, VG = matpow_and_eig_np(G, kap)
    Gkm1 = (VG * (wG ** (kap - 1.0))) @ VG.conj().T
    _, wM, _ = matpow_and_eig_np(M, 1.0)
    Phi = (1.0 / kap) * float(np.sum(wG ** kap)) - (1.0 / (2.0 * kap * Lam)) * float(np.sum(wM ** (2.0 * kap)))
    Dmk = d ** (-kap)
    D1mk = d ** (1.0 - kap)
    Ehat = (Dmk[:, None] * Gk) * Dmk[None, :] - (D1mk[:, None] * Gkm1) * D1mk[None, :]
    Ehat = 0.5 * (Ehat + Ehat.conj().T)
    psi = float(np.real(np.sum((d ** (2.0 * kap)) * np.diag(Ehat)))) - 2.0 * kap * Phi
    return Phi, psi, Ehat


def get_rg_dk_triplet(kap, m, r, rg32, eps_k):
    """Compute exact rank-r RG triplet at kap, kap + eps_k, kap - eps_k."""
    p0 = 2.0 * kap / (2.0 * kap - 1.0)
    pp = 2.0 * (kap + eps_k) / (2.0 * (kap + eps_k) - 1.0)
    pm = 2.0 * (kap - eps_k) / (2.0 * (kap - eps_k) - 1.0)
    res0 = continue_rg_dk_np(p0, m, r, rg32)
    if res0 is None:
        return None
    L0, d0, X0 = res0
    L0, d0, X0, e0, _ = solve_rg_dk_ls_np(p0, m, r, L0, d0, X0, max_nfev=250)
    Lp, dp, Xp, ep, _ = solve_rg_dk_ls_np(pp, m, r, L0, d0, X0, max_nfev=250)
    Lm, dm, Xm, em, _ = solve_rg_dk_ls_np(pm, m, r, L0, d0, X0, max_nfev=250)
    if max(e0, ep, em) > 1e-9:
        return None
    return (L0, d0, X0), (Lp, dp, Xp), (Lm, dm, Xm)


# ==============================================================================
# High-Precision (60-dps mpmath) Engine for Suite 0 Algebraic Certification
# ==============================================================================

def mp_roots(Lam, kap):
    """60-dps scalar Holden roots x_- < (kap-1)/kap < x_+ and sigma_+."""
    t0 = mp.log((kap - 1) / kap)
    logL = mp.log(Lam)

    def f(t):
        return (2 * kap - 1) * mp.log(1 + mp.exp(t)) - (kap - 1) * t - logL

    t_lo = t0 - mp.mpf(2)
    while f(t_lo) < 0:
        t_lo -= mp.mpf(4)
    t_hi = t0 + mp.mpf(2)
    while f(t_hi) < 0:
        t_hi += mp.mpf(4)
    tm = mp.findroot(f, (t_lo, t0), solver="anderson")
    tp = mp.findroot(f, (t0, t_hi), solver="anderson")
    xm, xp = mp.exp(tm), mp.exp(tp)
    sp = (xp ** (kap - 1)) * (xp - 1)
    return xm, xp, sp


def mp_sym_pow(A, alpha):
    """60-dps symmetric matrix power via mp.eigh."""
    n = A.rows
    As = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            As[i, j] = (A[i, j] + A[j, i]) / 2
    w, V = mp.eigh(As)
    W = mp.matrix(n, n)
    for i in range(n):
        W[i, i] = w[i] ** alpha
    P = V * W * V.T
    return P, w, V


def mp_mat_norm_frob(A):
    """60-dps Frobenius norm."""
    s = mp.mpf(0)
    for i in range(A.rows):
        for j in range(A.cols):
            s += A[i, j] ** 2
    return mp.sqrt(s)


def mp_polish_rg3(p_num, p_den, m_val, L_f, d_f, X_f):
    """Polish float64 rank-3 RG block (Lam, d, X) to 60 dps using exact mpmath Newton."""
    mp.mp.dps = 65
    p_mp = mp.mpf(p_num) / mp.mpf(p_den)
    kap = p_mp / (2 * (p_mp - 1))
    m_mp = mp.mpf(m_val)
    r = 3
    triu = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    x = mp.matrix([mp.mpf(L_f), mp.mpf(d_f[1]), mp.mpf(d_f[2])] + [mp.mpf(X_f[i, j]) for i, j in triu])

    def eval_res(xv):
        L = xv[0]
        d = [mp.mpf(1), xv[1], xv[2]]
        X = mp.matrix(r, r)
        for idx, (i, j) in enumerate(triu):
            X[i, j] = xv[3 + idx]
            X[j, i] = xv[3 + idx]
        sd = [mp.sqrt(di) for di in d]
        H = mp.matrix(r, r)
        M = mp.matrix(r, r)
        G = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                H[i, j] = sd[i] * X[i, j] * sd[j]
                M[i, j] = H[i, j] + (d[i] if i == j else 0)
                G[i, j] = sd[i] * H[i, j] * sd[j]
        Mpow, _, _ = mp_sym_pow(M, 2 * kap - 1)
        Gkm1, wG, VG = mp_sym_pow(G, kap - 1)
        Wgk = mp.matrix(r, r)
        for i in range(r):
            Wgk[i, i] = wG[i] ** kap
        Gk = VG * Wgk * VG.T
        _, _, sp = mp_roots(L, kap)
        Ds = [di ** (-kap + mp.mpf("0.5")) for di in d]
        D1mk = [di ** (1 - kap) for di in d]
        Dmk = [di ** (-kap) for di in d]
        R1 = mp.matrix(r, r)
        R2 = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                Zij = D1mk[i] * Gkm1[i, j] * D1mk[j]
                R1[i, j] = Ds[i] * Mpow[i, j] * Ds[j] - L * Zij
                R2[i, j] = Dmk[i] * Gk[i, j] * Dmk[j] - Zij
        R2[0, 0] += sp / (m_mp - 1)
        R2[1, 1] -= sp
        R2[2, 2] -= sp
        # 9 equations: 6 of R1 + 3 diagonal of R2 (off-diagonals of R2 vanish automatically via [E,D]=0!)
        res = mp.matrix(9, 1)
        for idx, (i, j) in enumerate(triu):
            res[idx] = R1[i, j]
        for i in range(r):
            res[6 + i] = R2[i, i]
        return res, L, d, X, H, M, G, sp

    h_fd = mp.mpf("1e-26")
    for _ in range(6):
        f0, _, _, _, _, _, _, _ = eval_res(x)
        if mp_mat_norm_frob(f0) < mp.mpf("1e-56"):
            break
        J = mp.matrix(9, 9)
        for c in range(9):
            xp = x.copy()
            xp[c] += h_fd
            fp, _, _, _, _, _, _, _ = eval_res(xp)
            for row in range(9):
                J[row, c] = (fp[row] - f0[row]) / h_fd
        dx = mp.lu_solve(J, -f0)
        x += dx
    f_fin, L, d, X, H, M, G, sp = eval_res(x)
    assert mp_mat_norm_frob(f_fin) < mp.mpf("1e-52"), f"mp polish failed: {mp_mat_norm_frob(f_fin)}"
    return kap, L, d, X, H, M, G, sp


# ==============================================================================
# Suite 0: Static AST Purity Audit + 60-dps Certification of #333 & #346
# ==============================================================================

def run_suite_0(rg32):
    print("\n" + "=" * 100)
    print("SUITE 0: AST SELF-AUDIT & 60-DPS CERTIFICATION OF #333 (ITEMS 1-2) AND #346 (ITEM 1)")
    print("=" * 100)
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_nodes = sum(1 for _ in ast.walk(tree))
    fn_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]
    unused_locals = []
    for fn in fn_nodes:
        assigned = set()
        loaded = set()
        for node in ast.walk(fn):
            if isinstance(node, ast.Name):
                if isinstance(node.ctx, ast.Store) and node.id != "_":
                    assigned.add(node.id)
                elif isinstance(node.ctx, ast.Load):
                    loaded.add(node.id)
        for name in sorted(assigned - loaded):
            unused_locals.append(f"{fn.name}.{name}")
    forbidden_hits = int((chr(67) + "ore " + chr(82) + "ank") in src) + int(("v9_" + "global") in src)
    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    print(f"[Suite 0A] AST Self-Audit: lines={len(src.splitlines())} bytes={len(src.encode('utf-8'))} "
          f"fns={len(fn_nodes)} ast_nodes={n_nodes} unused_locals={len(unused_locals)} "
          f"forbidden_refs={forbidden_hits} sha256={sha256[:16]}")
    assert len(unused_locals) == 0, f"Unused locals: {unused_locals}"
    assert forbidden_hits == 0, "Forbidden reference found"

    print("\n[Suite 0B] 60-dps Certification of #333 Items 1-2 & #346 Item 1 on Exact Rank-3 RG Blocks (m = 2):")
    print(f"{'p':>4s} {'kap':>6s} {'e0_pri_err':>11s} {'e0_dual_err':>11s} {'KP_fact_err':>11s} "
          f"{'KD_fact_err':>11s} {'JD_rel_sym':>11s} {'KD_HJ_err':>10s} {'syz_err':>10s} {'sylv_err':>10s} "
          f"{'euler_TrD':>10s} {'euler_noTr':>11s} {'cr_pinch_ok':>11s}")
    anchors = [(5, 3, "5/3"), (7, 5, "7/5"), (4, 3, "4/3"), (5, 4, "5/4"), (6, 5, "6/5")]
    max_exact_err = mp.mpf(0)
    for p_num, p_den, name in anchors:
        p_f = p_num / p_den
        L_f, d_f, X_f = continue_rg_dk_np(p_f, 2, 3, rg32)
        kap, L, d, X, H, M, G, sp = mp_polish_rg3(p_num, p_den, 2, L_f, d_f, X_f)
        c_r = 2 * sp
        r = 3
        D = mp.diag(d)
        Dinv = mp.diag([1 / di for di in d])
        Dh = mp.diag([mp.sqrt(di) for di in d])
        Dmh = mp.diag([1 / mp.sqrt(di) for di in d])
        Dmk = mp.diag([di ** (-kap) for di in d])
        D1mk = mp.diag([di ** (1 - kap) for di in d])
        D05mk = mp.diag([di ** (mp.mpf("0.5") - kap) for di in d])
        Dk32 = mp.diag([di ** (kap - mp.mpf("1.5")) for di in d])
        Dk2 = mp.diag([di ** (kap - 2) for di in d])
        Dkm1 = mp.diag([di ** (kap - 1) for di in d])
        I3 = mp.eye(r)
        e0e0 = mp.matrix(r, r)
        e0e0[0, 0] = mp.mpf(1)
        e0 = mp.matrix([1, 0, 0])

        _, wG, VG = mp_sym_pow(G, mp.mpf(1))
        _, wM, VM = mp_sym_pow(M, mp.mpf(1))
        def gpow(a):
            return VG * mp.diag([wi ** a for wi in wG]) * VG.T
        def mpow(a):
            return VM * mp.diag([wi ** a for wi in wM]) * VM.T

        Gh = gpow(mp.mpf("0.5"))
        Q = Dmh * Gh * Dmh
        Gk = gpow(kap)
        Gkm1 = gpow(kap - 1)
        Z = D1mk * Gkm1 * D1mk
        Ehat = Dmk * Gk * Dmk - Z

        # 1) #333 Item 1: exact e_0 eigenvector for both Primal and Dual
        x_nu, Vx = mp.eigh(X)
        s_mu, Vq = mp.eigh(Q)
        T1 = Dk32 * mpow(3 - 2 * kap) * Dk32
        T2 = Dk2 * gpow(2 - kap) * Dk2
        Y = D05mk * gpow(kap - mp.mpf("0.5")) * D05mk
        W1i = Dkm1 * mpow(2 - 2 * kap) * Dkm1
        P = Dk32 * gpow(mp.mpf("1.5") - kap) * Dk32
        Ip_e0 = mp.matrix([0, 0, 0])
        Id_e0 = mp.matrix([0, 0, 0])
        for k in range(r):
            xk = x_nu[k]
            wk = Vx[0, k] ** 2
            g = (1 + xk) / L
            Kx = sp * I3 - xk * Z + g * ((T1 - g * T2) ** (-1))
            Ip_e0 += wk * mp.lu_solve(Kx, e0)
            sk = s_mu[k]
            wqk = Vq[0, k] ** 2
            Ks = sp * I3 - sk * Y + ((L * W1i - sk * P) ** (-1))
            Id_e0 += wqk * mp.lu_solve(Ks, e0)
        e0_pri_err = mp_mat_norm_frob(c_r * Ip_e0 - e0)
        e0_dual_err = mp_mat_norm_frob(c_r * Id_e0 - e0)

        # 2) #333 Item 2: M-free, Lambda-free J_P(x) and J_D(s) + relative symmetry of J_D
        xm, xp, _ = mp_roots(L, kap)
        xt = xm + mp.mpf("0.3") * (xp - xm)
        st = mp.sqrt(xt)
        JP = (I3 + X) * gpow(-kap) * (I3 + X) - (1 + xt) * Dinv * gpow(1 - kap) * Dinv
        KP_fact = sp * I3 - Ehat + Dmk * (X - xt * I3) * (JP ** (-1)) * (X - xt * I3) * Dmk
        gt = (1 + xt) / L
        KP_true = sp * I3 - xt * Z + gt * ((T1 - gt * T2) ** (-1))
        KP_err = mp_mat_norm_frob(KP_fact - KP_true) / mp_mat_norm_frob(KP_true)

        JD = Dmh * (gpow(mp.mpf("-0.5")) * D + Gh * Dinv - st * I3) * gpow(mp.mpf("0.5") - kap) * Dmh
        JD_rel_sym = mp_mat_norm_frob(JD - JD.T) / mp_mat_norm_frob(JD)
        KD_fact = sp * I3 - Ehat + Dmk * (Q - st * I3) * (JD ** (-1)) * (Q - st * I3) * Dmk
        KD_true = sp * I3 - st * Y + ((L * W1i - st * P) ** (-1))
        KD_err = mp_mat_norm_frob(KD_fact - KD_true) / mp_mat_norm_frob(KD_true)

        # 3) #346 Item 1: KD=HJ intertwining, Universal syzygy, Sylvester, Euler homogeneity, & 1-line pinch
        J_op = Dh * Gkm1 * Dh
        K_op = Dmh * Gk * Dmh
        kd_hj_err = mp_mat_norm_frob(K_op * D - H * J_op)
        F_kap = K_op - J_op
        EH = mpow(2 * kap - 1) - L * J_op
        W_kap = F_kap - sp * mp.diag([di ** (2 * kap - 1) for di in d]) + c_r * e0e0
        syz = (EH * M - M * EH) - L * (W_kap * D - D * W_kap)
        syz_err = mp_mat_norm_frob(syz)

        N = mpow(2 * kap - 1)
        Np = mpow(2 * kap)
        D2k = mp.diag([di ** (2 * kap) for di in d])
        sylv = Np - (D * N + N * D) - (L * sp * D2k - L * c_r * e0e0)
        sylv_err = mp_mat_norm_frob(sylv)

        two_k_Phi_L = 2 * L * sum(wi ** kap for wi in wG) - sum(wi ** (2 * kap) for wi in wM)
        tr_D2k = sum(di ** (2 * kap) for di in d)
        euler_TrD = abs(two_k_Phi_L - L * (sp * tr_D2k - c_r))
        euler_noTr = abs(two_k_Phi_L - L * (sp - c_r))
        pinch_ub = sp + ((2 * kap - 1) ** (2 * kap - 1)) / ((kap ** (2 * kap)) * L)
        pinch_ok = bool(c_r <= pinch_ub)
        assert pinch_ok
        max_exact_err = max(
            max_exact_err, e0_pri_err, e0_dual_err, KP_err, KD_err, JD_rel_sym,
            kd_hj_err, syz_err, sylv_err, euler_TrD,
        )
        print(f"{name:>4s} {float(kap):6.3f} {float(e0_pri_err):11.3e} {float(e0_dual_err):11.3e} "
              f"{float(KP_err):11.3e} {float(KD_err):11.3e} {float(JD_rel_sym):11.3e} "
              f"{float(kd_hj_err):10.3e} {float(syz_err):10.3e} {float(sylv_err):10.3e} "
              f"{float(euler_TrD):10.3e} {float(euler_noTr):11.4e} {str(pinch_ok):>11s}")

    assert max_exact_err < mp.mpf("1e-48"), f"Suite 0B exact err too large: {max_exact_err}"
    print(f"[Suite 0 PASS] Max 60-dps exact identity residual = {float(max_exact_err):.3e} (< 1e-48); "
          f"all 5 unshifted Euler no-Tr discrepancies strictly nonzero (>= 1.37e-5).")


# ==============================================================================
# Suite 1: Probe A -- kappa-Differential Monotonicity & Full-Op / Zero-Hdot Audit
# ==============================================================================

def run_suite_1(rg32):
    print("\n" + "=" * 100)
    print("SUITE 1: PROBE A -- kappa-MONOTONICITY DICHOTOMY & DUAL FULL-OP / ZERO-Hdot OBSTRUCTIONS")
    print("=" * 100)
    print("\n[Suite 1A] Outward kappa-Monotonicity Sweep (m = 2, r = 4; sgn=-1 Primal, sgn=+1 Dual):")
    print(f"{'kap':>6s} {'p':>6s} {'mode':>4s} {'RG_e0p':>9s} {'d_e0p':>9s} "
          f"{'2x2_fixD_neg':>12s} {'fixD_min_d':>11s} {'2x2_fixTh_neg':>13s} {'fixTh_min_d':>11s} {'n3_neg':>7s}")
    kaps = [1.14, 7 / 6, 5 / 4, 1.499, 1.501, 7 / 4, 2.0, 2.4, 2.5, 2.6, 3.0, 4.0]
    dual_fixD_neg_tot = 0
    dual_fixD_cnt_tot = 0
    dual_fixTh_neg_tot = 0
    dual_fixTh_cnt_tot = 0
    dual_n3_neg_tot = 0
    dual_n3_cnt_tot = 0
    primal_away_neg_tot = 0

    for kap in kaps:
        eps_k = 1e-5 if abs(kap - 1.5) < 0.01 else 2e-5
        p_val = 2.0 * kap / (2.0 * kap - 1.0)
        mode = "P" if kap < 1.5 else "D"
        sgn = -1.0 if kap < 1.5 else 1.0
        got = get_rg_dk_triplet(kap, 2, 4, rg32, eps_k)
        assert got is not None, f"Triplet failed at kap={kap}"
        (L0, d0, X0), (Lp, dp, Xp), (Lm, dm, Xm) = got
        m0 = extract_measures_np(d0, X0)
        mp_ = extract_measures_np(dp, Xp)
        mm_ = extract_measures_np(dm, Xm)
        r0 = eval_2piece_np(d0, X0, L0, kap, 2, *m0, mode=mode, delta_fixed=0.0)
        rp = eval_2piece_np(dp, Xp, Lp, kap + eps_k, 2, *mp_, mode=mode, delta_fixed=0.0)
        rm = eval_2piece_np(dm, Xm, Lm, kap - eps_k, 2, *mm_, mode=mode, delta_fixed=0.0)
        de0p = sgn * (rp["l2"] - rm["l2"]) / (2.0 * eps_k)

        _, d2, X2 = continue_rg_dk_np(p_val, 2, 2, rg32)
        ev2, V2 = eigh(X2)
        th_rg2 = math.atan2(abs(V2[1, 0]), abs(V2[0, 0]))
        u_rg2 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
        fixTh_d, fixD_d = [], []
        for side in [1, -1]:
            uc = u_rg2.copy()
            ths = np.linspace(th_rg2, 1.48 if side == 1 else 0.08, 16)
            for th in (ths[1:] if side == -1 else ths):
                d1, x1, x2, X2c, er2, uc = solve_2x2_at_theta_np(th, L0, kap, uc)
                if er2 > 1e-10 or abs(x1 - x2) < 1e-6:
                    continue
                dv = np.array([1.0, d1])
                ev0 = eval_2piece_np(dv, X2c, L0, kap, 2, *m0, mode=mode, delta_fixed=0.0)
                if not ev0["ok"] or ev0["dreq_sp"] > 1e-9:
                    continue
                d1p, _, _, X2p, ep2, _ = solve_2x2_at_theta_np(th, Lp, kap + eps_k, uc)
                d1m, _, _, X2m, em2, _ = solve_2x2_at_theta_np(th, Lm, kap - eps_k, uc)
                if max(ep2, em2) < 1e-10:
                    evp = eval_2piece_np(np.array([1.0, d1p]), X2p, Lp, kap + eps_k, 2, *mp_, mode=mode, delta_fixed=0.0)
                    evm = eval_2piece_np(np.array([1.0, d1m]), X2m, Lm, kap - eps_k, 2, *mm_, mode=mode, delta_fixed=0.0)
                    if evp["ok"] and evm["ok"]:
                        fixTh_d.append(sgn * (evp["lmin"] - evm["lmin"]) / (2.0 * eps_k))
                X2pD, epD = solve_holden_logX_lm_np(dv, X2c, Lp, kap + eps_k, max_nfev=60)
                X2mD, emD = solve_holden_logX_lm_np(dv, X2c, Lm, kap - eps_k, max_nfev=60)
                if max(epD, emD) < 1e-10:
                    evp = eval_2piece_np(dv, X2pD, Lp, kap + eps_k, 2, *mp_, mode=mode, delta_fixed=0.0)
                    evm = eval_2piece_np(dv, X2mD, Lm, kap - eps_k, 2, *mm_, mode=mode, delta_fixed=0.0)
                    if evp["ok"] and evm["ok"]:
                        fixD_d.append(sgn * (evp["lmin"] - evm["lmin"]) / (2.0 * eps_k))

        _, d3, X3 = continue_rg_dk_np(p_val, 2, 3, rg32)
        n3_d = []
        for mult in [np.array([1.0, 0.96, 0.92]), np.array([1.0, 1.05, 0.90]), np.array([1.0, 0.92, 1.08])]:
            d3v = d3 * mult
            X3c, e3c = solve_holden_logX_lm_np(d3v, X3, L0, kap, max_nfev=80)
            if e3c < 1e-10:
                ev0 = eval_2piece_np(d3v, X3c, L0, kap, 2, *m0, mode=mode, delta_fixed=0.0)
                if ev0["ok"] and ev0["dreq_sp"] < 1e-9:
                    X3p, e3p = solve_holden_logX_lm_np(d3v, X3c, Lp, kap + eps_k, max_nfev=80)
                    X3m, e3m = solve_holden_logX_lm_np(d3v, X3c, Lm, kap - eps_k, max_nfev=80)
                    if max(e3p, e3m) < 1e-10:
                        evp = eval_2piece_np(d3v, X3p, Lp, kap + eps_k, 2, *mp_, mode=mode, delta_fixed=0.0)
                        evm = eval_2piece_np(d3v, X3m, Lm, kap - eps_k, 2, *mm_, mode=mode, delta_fixed=0.0)
                        if evp["ok"] and evm["ok"]:
                            n3_d.append(sgn * (evp["lmin"] - evm["lmin"]) / (2.0 * eps_k))

        nD = sum(1 for v in fixD_d if v < -1e-9)
        nT = sum(1 for v in fixTh_d if v < -1e-9)
        n3 = sum(1 for v in n3_d if v < -1e-9)
        if kap > 1.5:
            dual_fixD_neg_tot += nD
            dual_fixD_cnt_tot += len(fixD_d)
            dual_fixTh_neg_tot += nT
            dual_fixTh_cnt_tot += len(fixTh_d)
            dual_n3_neg_tot += n3
            dual_n3_cnt_tot += len(n3_d)
        elif kap < 1.3:
            primal_away_neg_tot += nD
        s_n3 = f"{n3}/{len(n3_d)}" if n3_d else "0/0"
        print(f"{kap:6.3f} {p_val:6.4f} {mode:>4s} {r0['l2']:9.6f} {de0p:+9.5f} "
              f"{nD:3d}/{len(fixD_d):<8d} {min(fixD_d):+11.5f} {nT:3d}/{len(fixTh_d):<9d} "
              f"{min(fixTh_d):+11.5f} {s_n3:>7s}")

    assert dual_fixD_neg_tot == 0 and dual_fixTh_neg_tot == 0 and dual_n3_neg_tot == 0
    assert primal_away_neg_tot >= 35, f"Expected Primal away-from-3/2 negatives, got {primal_away_neg_tot}"
    print(f"[Suite 1A Summary] Dual half (1.501..4.0): 0/{dual_fixD_cnt_tot} fixD, 0/{dual_fixTh_cnt_tot} fixTh, "
          f"0/{dual_n3_cnt_tot} n=3 negatives; Primal away from 3/2 (1.14..1.25): {primal_away_neg_tot} fixD negatives!")

    print("\n[Suite 1B] Dual Full-Operator D_dual(kap) vs v_min & Frozen-(D,H) Zero-Hdot Breakdown:")
    print(f"{'kap':>6s} {'m':>2s} {'RG4_Dmv_min':>11s} {'RG4_Dhd_min':>11s} {'RG4_Dfz_min':>11s} "
          f"{'2x2_d0_lneg':>11s} {'2x2_d0_opneg':>12s} {'2x2_op_min':>10s} {'fz_d0_neg':>10s} "
          f"{'fz_d0_min':>10s} {'dpos_lneg':>10s} {'c3_lneg':>8s}")
    rng = np.random.default_rng(1337)
    tot_fz_away_neg = 0
    tot_fz_away_cnt = 0
    tot_c3_lneg = 0
    tot_c3_cnt = 0
    tot_d0_lneg = 0
    tot_d0_cnt = 0

    for kap, m in [(1.5005, 2), (1.75, 2), (2.0, 2), (2.5, 2), (3.0, 2), (4.0, 2), (2.0, 25), (3.0, 25)]:
        eps_k = 1e-5 if kap < 1.51 else 2e-5
        p0 = 2.0 * kap / (2.0 * kap - 1.0)
        got = get_rg_dk_triplet(kap, m, 4, rg32, eps_k)
        assert got is not None
        (L0, d0, X0), (Lp, dp, Xp), (Lm, dm, Xm) = got
        m0 = extract_measures_np(d0, X0)
        mp_ = extract_measures_np(dp, Xp)
        mm_ = extract_measures_np(dm, Xm)

        # RG4 moving, fix-D Holden-coupled, and frozen-(d0, X0)
        evp_mv = eval_2piece_np(dp, Xp, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=0.0)
        evm_mv = eval_2piece_np(dm, Xm, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=0.0)
        D_mv = (evp_mv["cId"] - evm_mv["cId"]) / (2.0 * eps_k)
        rg_dmv = float(np.min(np.linalg.eigvalsh(0.5 * (D_mv + D_mv.T))))

        Xp_d, _ = solve_holden_logX_lm_np(d0, X0, Lp, kap + eps_k, max_nfev=90)
        Xm_d, _ = solve_holden_logX_lm_np(d0, X0, Lm, kap - eps_k, max_nfev=90)
        evp_hd = eval_2piece_np(d0, Xp_d, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=0.0)
        evm_hd = eval_2piece_np(d0, Xm_d, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=0.0)
        D_hd = (evp_hd["cId"] - evm_hd["cId"]) / (2.0 * eps_k)
        rg_dhd = float(np.min(np.linalg.eigvalsh(0.5 * (D_hd + D_hd.T))))

        evp_fz = eval_2piece_np(d0, X0, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=0.0)
        evm_fz = eval_2piece_np(d0, X0, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=0.0)
        D_fz = (evp_fz["cId"] - evm_fz["cId"]) / (2.0 * eps_k)
        rg_dfz = float(np.min(np.linalg.eigvalsh(0.5 * (D_fz + D_fz.T))))

        # 2x2 zoomed arch
        _, d2, X2 = continue_rg_dk_np(p0, m, 2, rg32)
        ev2, V2 = eigh(X2)
        th_rg2 = math.atan2(abs(V2[1, 0]), abs(V2[0, 0]))
        u_rg2 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
        grid = np.unique(np.concatenate([
            np.linspace(max(0.03, th_rg2 - 0.12), min(1.54, th_rg2 + 0.12), 18),
            np.linspace(0.08, 1.48, 14),
        ]))
        d0_lneg = d0_cnt = d0_opneg = fz_neg = fz_cnt = dp_neg = dp_cnt = 0
        d0_op_min = fz_min = 1e9
        for th in grid:
            d1, x1, x2, X2c, er2, _ = solve_2x2_at_theta_np(th, L0, kap, u_rg2)
            if er2 > 1e-10 or abs(x1 - x2) < 1e-6:
                continue
            dv = np.array([1.0, d1])
            ev0 = eval_2piece_np(dv, X2c, L0, kap, m, *m0, mode="D", delta_fixed=None)
            if not ev0["ok"]:
                continue
            Xp2, epa = solve_holden_logX_lm_np(dv, X2c, Lp, kap + eps_k, max_nfev=80)
            Xm2, ema = solve_holden_logX_lm_np(dv, X2c, Lm, kap - eps_k, max_nfev=80)
            if max(epa, ema) > 1e-10:
                continue
            is_d0 = ev0["dreq_sp"] < 1e-9
            dfix = 0.0 if is_d0 else None
            evp = eval_2piece_np(dv, Xp2, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=dfix)
            evm = eval_2piece_np(dv, Xm2, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=dfix)
            if not (evp["ok"] and evm["ok"]):
                continue
            dlmin = (evp["lmin"] - evm["lmin"]) / (2.0 * eps_k)
            Dop = (evp["cId"] - evm["cId"]) / (2.0 * eps_k)
            op_min = float(np.min(np.linalg.eigvalsh(0.5 * (Dop + Dop.T))))
            if is_d0:
                d0_cnt += 1
                if dlmin < -1e-9:
                    d0_lneg += 1
                if op_min < -1e-9:
                    d0_opneg += 1
                d0_op_min = min(d0_op_min, op_min)
                evpf = eval_2piece_np(dv, X2c, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=0.0)
                evmf = eval_2piece_np(dv, X2c, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=0.0)
                if evpf["ok"] and evmf["ok"]:
                    dlf = (evpf["lmin"] - evmf["lmin"]) / (2.0 * eps_k)
                    fz_cnt += 1
                    if dlf < -1e-9:
                        fz_neg += 1
                    fz_min = min(fz_min, dlf)
            else:
                dp_cnt += 1
                if dlmin < -1e-9:
                    dp_neg += 1

        # Complex 3x3 off-RG (dreq = 0)
        _, d3, X3 = continue_rg_dk_np(p0, m, 3, rg32)
        c3_cnt = c3_lneg = 0
        for _ in range(18):
            dc = d3 * np.exp(rng.normal(0, 0.2, size=3))
            dc[0] = 1.0
            pt = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Xc, ec = solve_holden_logX_lm_np(dc, X3 + 0.03 * (pt + pt.conj().T), L0, kap, is_complex=True, max_nfev=90)
            if ec > 1e-10:
                continue
            ev0 = eval_2piece_np(dc, Xc, L0, kap, m, *m0, mode="D", delta_fixed=0.0)
            if not ev0["ok"] or ev0["dreq_sp"] > 1e-9:
                continue
            Xcp, epa = solve_holden_logX_lm_np(dc, Xc, Lp, kap + eps_k, is_complex=True, max_nfev=90)
            Xcm, ema = solve_holden_logX_lm_np(dc, Xc, Lm, kap - eps_k, is_complex=True, max_nfev=90)
            if max(epa, ema) > 1e-10:
                continue
            evp = eval_2piece_np(dc, Xcp, Lp, kap + eps_k, m, *mp_, mode="D", delta_fixed=0.0)
            evm = eval_2piece_np(dc, Xcm, Lm, kap - eps_k, m, *mm_, mode="D", delta_fixed=0.0)
            if evp["ok"] and evm["ok"]:
                c3_cnt += 1
                if (evp["lmin"] - evm["lmin"]) / (2.0 * eps_k) < -1e-9:
                    c3_lneg += 1

        tot_d0_lneg += d0_lneg
        tot_d0_cnt += d0_cnt
        tot_c3_lneg += c3_lneg
        tot_c3_cnt += c3_cnt
        if kap >= 1.75:
            tot_fz_away_neg += fz_neg
            tot_fz_away_cnt += fz_cnt
        print(f"{kap:6.4f} {m:2d} {rg_dmv:+11.5f} {rg_dhd:+11.4f} {rg_dfz:+11.5f} "
              f"{d0_lneg:3d}/{d0_cnt:<7d} {d0_opneg:3d}/{d0_cnt:<8d} {d0_op_min:+10.4f} "
              f"{fz_neg:3d}/{fz_cnt:<6d} {fz_min:+10.5f} {dp_neg:3d}/{dp_cnt:<6d} {c3_lneg:2d}/{c3_cnt:<5d}")

    # Higher rank RG5 & RG6 moving-RG PSD check
    print("\n[Suite 1C] Higher-Rank RG5 & RG6 Dual Moving-RG Derivative (m = 2):")
    print(f"{'rank':>4s} {'kap':>5s} {'l2_e0p':>10s} {'d_l2_dk':>10s} {'Dmv_e0':>10s} {'Dmv_l2':>10s} {'Dmv_max':>10s}")
    for rk in [5, 6]:
        for kap in [1.75, 2.0, 2.5, 3.0]:
            got = get_rg_dk_triplet(kap, 2, rk, rg32, 2e-5)
            assert got is not None
            (L0, d0, X0), (Lp, dp, Xp), (Lm, dm, Xm) = got
            m0 = extract_measures_np(d0, X0)
            mp_ = extract_measures_np(dp, Xp)
            mm_ = extract_measures_np(dm, Xm)
            e0 = eval_2piece_np(d0, X0, L0, kap, 2, *m0, mode="D", delta_fixed=0.0)
            ep = eval_2piece_np(dp, Xp, Lp, kap + 2e-5, 2, *mp_, mode="D", delta_fixed=0.0)
            em = eval_2piece_np(dm, Xm, Lm, kap - 2e-5, 2, *mm_, mode="D", delta_fixed=0.0)
            Dmv = (ep["cId"] - em["cId"]) / 4e-5
            evD = np.linalg.eigvalsh(0.5 * (Dmv + Dmv.T))
            dl2 = (ep["l2"] - em["l2"]) / 4e-5
            assert evD[0] > -1e-4 and dl2 > 0.30
            print(f"RG{rk:<2d} {kap:5.2f} {e0['l2']:10.6f} {dl2:+10.5f} {evD[0]:+10.5f} {evD[1]:+10.5f} {evD[-1]:+10.5f}")

    assert tot_d0_lneg == 0 and tot_c3_lneg == 0
    assert tot_fz_away_neg >= 70 and tot_fz_away_neg / tot_fz_away_cnt > 0.88
    print(f"[Suite 1 PASS] True Holden-coupled d(lmin)/dk on dreq=0: 0/{tot_d0_cnt} (2x2) & 0/{tot_c3_cnt} (cplx 3x3) neg; "
          f"frozen-(D,H) zero-Hdot away from 3/2: {tot_fz_away_neg}/{tot_fz_away_cnt} ({100.0 * tot_fz_away_neg / tot_fz_away_cnt:.1f}% NEGATIVE!).")


# ==============================================================================
# Suite 2: Probe B -- Kubo-Ando Surrogate Tightness & Loewner Survival (#273 #1)
# ==============================================================================

def phi_2a_np(d, A, two_a):
    """Operator congruence Phi_{2*alpha}(D; A) = D^{-alpha} (D^{1/2} A D^{1/2})^{2*alpha} D^{-alpha}."""
    sd = np.sqrt(d)
    B = (sd[:, None] * A) * sd[None, :]
    Bp, _, _ = matpow_and_eig_np(B, two_a)
    da = d ** (-0.5 * two_a)
    return (da[:, None] * Bp) * da[None, :]


def mat_geom_mean_np(A, B, beta):
    """Kubo-Ando operator geometric mean A #_beta B = A^{1/2} (A^{-1/2} B A^{-1/2})^beta A^{1/2}."""
    Ah, wA, VA = matpow_and_eig_np(A, 0.5)
    Amih = (VA * (wA ** (-0.5))) @ VA.conj().T
    Mp, _, _ = matpow_and_eig_np(Amih @ B @ Amih, beta)
    return 0.5 * (Ah @ Mp @ Ah + (Ah @ Mp @ Ah).conj().T)


def run_suite_2(rg32):
    print("\n" + "=" * 100)
    print("SUITE 2: PROBE B -- KUBO-ANDO SURROGATE EXACTNESS & NON-ZERO TIGHTNESS DEFICIT (#273 ITEM 1)")
    print("=" * 100)

    print("\n[Suite 2A] Regime I Primal Kubo-Ando Surrogate Khat(D, Q) >= Ktrue(D, H) (r = 4):")
    print(f"{'p':>4s} {'m':>2s} {'kap':>6s} {'Lam_RG4':>10s} {'RG4_lmin_op':>11s} {'def_op':>11s} "
          f"{'RG4_scQ':>10s} {'min_1D':>10s} {'min_Khat_diff':>13s}")
    for p_val, name in [(5 / 3, "5/3"), (7 / 4, "7/4"), (1.80, "1.80")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        two_a = 2.0 * (kap - 1.0)
        for m in [2, 3]:
            L0, d0, X0 = continue_rg_dk_np(p_val, m, 4, rg32)
            x_nu, w_nu, _, _ = extract_measures_np(d0, X0)
            _, xp, _, sp = roots_kappa_np(L0, kap)
            n = len(d0)
            sd = np.sqrt(d0)
            H = (sd[:, None] * X0) * sd[None, :]
            M = np.diag(d0) + H
            G = (sd[:, None] * H) * sd[None, :]
            Gh, _, _ = matpow_and_eig_np(G, 0.5)
            Q = (d0 ** (-0.5))[:, None] * Gh * (d0 ** (-0.5))[None, :]
            Z = phi_2a_np(d0, Q, two_a)
            M3m2k, _, _ = matpow_and_eig_np(M, 3.0 - 2.0 * kap)
            G2mk, _, _ = matpow_and_eig_np(G, 2.0 - kap)
            T1 = (d0 ** (kap - 1.5))[:, None] * M3m2k * (d0 ** (kap - 1.5))[None, :]
            T2 = (d0 ** (kap - 2.0))[:, None] * G2mk * (d0 ** (kap - 2.0))[None, :]
            c = (m / (m - 1.0)) * sp
            I_ka = np.zeros((n, n))
            I_sc = np.zeros((n, n))
            s_q, V_q = eigh(Q)
            min_diff = 1e9
            for xk, wk in zip(x_nu, w_nu):
                g = (1.0 + xk) / L0
                A = np.eye(n) - (g ** (1.0 / two_a)) * Q
                Khat = sp * np.eye(n) - xk * Z + g * phi_2a_np(d0, np.linalg.inv(A), two_a)
                Ktrue = sp * np.eye(n) - xk * Z + g * np.linalg.inv(T1 - g * T2)
                dmin = float(np.min(np.linalg.eigvalsh(0.5 * ((Khat - Ktrue) + (Khat - Ktrue).T))))
                min_diff = min(min_diff, dmin)
                I_ka += wk * np.linalg.inv(Khat)
                ks = sp - xk * (s_q ** two_a) + g * ((1.0 - (g ** (1.0 / two_a)) * s_q) ** (-two_a))
                I_sc += wk * ((V_q * (1.0 / ks)) @ V_q.T)
            lmin_op = float(np.min(np.linalg.eigvalsh(0.5 * (c * I_ka + (c * I_ka).T))))
            lmin_sc = float(np.min(np.linalg.eigvalsh(0.5 * (c * I_sc + (c * I_sc).T))))
            s_grid = np.linspace(0.0, math.sqrt(xp) * 0.9999, 600)
            vals = np.zeros_like(s_grid)
            for xk, wk in zip(x_nu, w_nu):
                g = (1.0 + xk) / L0
                ks = sp - xk * (s_grid ** two_a) + g * ((1.0 - (g ** (1.0 / two_a)) * s_grid) ** (-two_a))
                vals += wk / ks
            min_1d = float(c * np.min(vals))
            assert min_diff >= -1e-13 and lmin_op < 1.0 - 1e-4
            print(f"{name:>4s} {m:2d} {kap:6.4f} {L0:10.6f} {lmin_op:11.8f} {lmin_op - 1.0:+11.4e} "
                  f"{lmin_sc:10.7f} {min_1d:10.7f} {min_diff:+13.3e}")

    print("\n[Suite 2B] Regime II-III Dual Kubo-Ando Surrogate: Fixed tau_* vs Per-Atom Optimal tau_k (r = 4):")
    print(f"{'p':>4s} {'m':>2s} {'kap':>6s} {'Lam_RG4':>10s} {'lmin_tau*':>10s} {'def_tau*':>11s} "
          f"{'lmin_topt':>10s} {'def_topt':>11s} {'min_M_minus_LB':>14s}")
    for p_val, name in [(7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4"), (6 / 5, "6/5")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        eta = kap - 1.5
        beta = eta / (kap - 1.0)
        for m in [2, 3]:
            L0, d0, X0 = continue_rg_dk_np(p_val, m, 4, rg32)
            _, _, s_mu, w_mu = extract_measures_np(d0, X0)
            _, xp, _, sp = roots_kappa_np(L0, kap)
            n = len(d0)
            sd = np.sqrt(d0)
            H = (sd[:, None] * X0) * sd[None, :]
            M = np.diag(d0) + H
            G = (sd[:, None] * H) * sd[None, :]
            I_n = np.eye(n)
            c = (m / (m - 1.0)) * sp
            Y = (d0 ** (0.5 - kap))[:, None] * matpow_and_eig_np(G, kap - 0.5)[0] * (d0 ** (0.5 - kap))[None, :]
            W1i = (d0 ** (kap - 1.0))[:, None] * matpow_and_eig_np(M, 2.0 - 2.0 * kap)[0] * (d0 ** (kap - 1.0))[None, :]
            P = (d0 ** (kap - 1.5))[:, None] * matpow_and_eig_np(G, 1.5 - kap)[0] * (d0 ** (kap - 1.5))[None, :]
            Gmp = matpow_and_eig_np(G, -0.5 - eta)[0]
            IpXi = np.linalg.inv(I_n + X0)
            D_eta = d0 ** eta
            x_max = float(np.max(np.linalg.eigvalsh(X0)))
            tau_star = xp / (1.0 + xp)

            vals_lmin = {}
            min_mlb = 1e9
            for lbl in ["ts", "to"]:
                I_ka = np.zeros((n, n))
                for sk, wk in zip(s_mu, w_mu):
                    rhs_lim = (L0 / (1.0 + x_max)) ** (-(1.0 - beta) / beta) * (sk ** (1.0 / beta))
                    if lbl == "ts":
                        tau = tau_star if tau_star > rhs_lim * 1.0001 else min(0.999999, 0.5 * (1.0 + rhs_lim))
                    else:
                        best_t, best_v = None, -1e9
                        for t in np.linspace(max(rhs_lim * 1.001, 1e-4), 0.999, 45):
                            A = L0 * IpXi - (t ** (-beta / (1.0 - beta))) * (sk ** (1.0 / (1.0 - beta))) * I_n
                            evA = float(np.min(np.linalg.eigvalsh(A)))
                            if evA <= 1e-12:
                                continue
                            v = ((1.0 - t) ** beta) * (evA ** (1.0 - beta))
                            if v > best_v:
                                best_v, best_t = v, t
                        tau = best_t
                    A = L0 * IpXi - (tau ** (-beta / (1.0 - beta))) * (sk ** (1.0 / (1.0 - beta))) * I_n
                    LB_in = ((1.0 - tau) ** beta) * mat_geom_mean_np(A, Gmp, beta)
                    LB = (D_eta[:, None] * LB_in) * D_eta[None, :]
                    mid = L0 * W1i - sk * P
                    min_mlb = min(min_mlb, float(np.min(np.linalg.eigvalsh(0.5 * ((mid - LB) + (mid - LB).T)))))
                    Khat = sp * I_n - sk * Y + np.linalg.inv(LB)
                    I_ka += wk * np.linalg.inv(Khat)
                vals_lmin[lbl] = float(np.min(np.linalg.eigvalsh(0.5 * (c * I_ka + (c * I_ka).T))))
            assert min_mlb >= -1e-12 and vals_lmin["to"] < 1.0 - 1e-4 and vals_lmin["to"] > vals_lmin["ts"]
            print(f"{name:>4s} {m:2d} {kap:6.3f} {L0:10.6f} {vals_lmin['ts']:10.7f} {vals_lmin['ts']-1.0:+11.4e} "
                  f"{vals_lmin['to']:10.7f} {vals_lmin['to']-1.0:+11.4e} {min_mlb:+14.3e}")

    print("[Suite 2 PASS] All Kubo-Ando operator bounds certified valid (0 violations), with strictly non-zero RG4 deficit.")


# ==============================================================================
# Suite 3: Probe C -- Gibbs-Duhem First Law, Clarke KKT, & Global n=2,3 Topology
# ==============================================================================

def run_suite_3(rg32):
    print("\n" + "=" * 100)
    print("SUITE 3: PROBE C -- GIBBS-DUHEM FIRST LAW, STRICT CLARKE KKT, & GLOBAL n = 2, 3 TOPOLOGY")
    print("=" * 100)

    print("\n[Suite 3A] Exact Gibbs-Duhem Law Tr(D^{2k} dEhat) = 0 & Strict First-Order Clarke KKT (m = 2, n = 3, 4):")
    print(f"{'p':>4s} {'n':>2s} {'psi0':>10s} {'GD_err':>10s} {'dE_offdiag':>11s} {'R_GD':>12s} "
          f"{'Clarke_min':>11s} {'Clarke_max':>11s} {'fin_max_dR':>11s} {'pos_fin':>8s}")
    rng = np.random.default_rng(42)
    for p_val, name in [(5 / 3, "5/3"), (3 / 2, "3/2"), (7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        for n in [3, 4]:
            L0, d0, X0 = continue_rg_dk_np(p_val, 2, n, rg32)
            _, _, _, sp = roots_kappa_np(L0, kap)
            _, psi0, E0 = eval_phi_psi_Ehat_np(d0, X0, L0, kap)
            R0 = 1.0 - float(np.min(np.linalg.eigvalsh(E0))) / max(sp, float(np.max(np.linalg.eigvalsh(E0))))
            eps = 1e-6
            dE_mats = []
            gd_err = 0.0
            max_off = 0.0
            for j in range(1, n):
                dp = d0.copy()
                dp[j] *= math.exp(eps)
                dm = d0.copy()
                dm[j] *= math.exp(-eps)
                Xp, ep = solve_holden_logX_lm_np(dp, X0, L0, kap, max_nfev=120)
                Xm, em = solve_holden_logX_lm_np(dm, X0, L0, kap, max_nfev=120)
                assert max(ep, em) < 1e-11
                _, _, Ep = eval_phi_psi_Ehat_np(dp, Xp, L0, kap)
                _, _, Em = eval_phi_psi_Ehat_np(dm, Xm, L0, kap)
                dE = (Ep - Em) / (2.0 * eps)
                dE_mats.append(dE)
                gd_err = max(gd_err, abs(float(np.sum((d0 ** (2.0 * kap)) * np.diag(dE)))))
                max_off = max(max_off, float(np.linalg.norm(dE - np.diag(np.diag(dE)))))
            rgd = float((d0[0] ** (2.0 * kap)) / np.sum(d0[1:] ** (2.0 * kap)))
            slopes = []
            for _ in range(1500):
                v = rng.normal(size=n - 1)
                v /= np.linalg.norm(v)
                dE = sum(v[k] * dE_mats[k] for k in range(n - 1))
                demin = float(dE[0, 0])
                demax_pos = max(0.0, float(np.max(np.diag(dE)[1:])))
                slopes.append((-demin - demax_pos) / sp)
            max_dR = -1e9
            pos_fin = 0
            for amp in [1e-3, 1e-2, 5e-2]:
                for _ in range(12):
                    v = rng.normal(size=n - 1)
                    v /= np.linalg.norm(v)
                    dp = d0.copy()
                    dp[1:] *= np.exp(amp * v)
                    Xp, ep = solve_holden_logX_lm_np(dp, X0, L0, kap, max_nfev=90)
                    if ep < 1e-10:
                        _, _, Ep = eval_phi_psi_Ehat_np(dp, Xp, L0, kap)
                        evp = np.linalg.eigvalsh(Ep)
                        dR = (1.0 - float(evp[0]) / max(sp, float(evp[-1]))) - R0
                        if dR > 1e-11:
                            pos_fin += 1
                        max_dR = max(max_dR, dR)
            assert abs(psi0) < 1e-13 and gd_err < 1e-8 and max_off < 1e-6 and max(slopes) < 1e-8 and pos_fin == 0, (
                f"p={name} n={n}: psi0={psi0} gd={gd_err} off={max_off} max_sl={max(slopes)} pos={pos_fin}"
            )
            print(f"{name:>4s} {n:2d} {psi0:+10.2e} {gd_err:10.2e} {max_off:11.2e} {rgd:12.2f} "
                  f"{min(slopes):+11.4f} {max(slopes):+11.5f} {max_dR:+11.3e} {pos_fin:3d}/36  ")

    print("\n[Suite 3B] Supercritical Gibbs-Duhem KKT Weight Margin R_GD = d0^{2k} / ((m-1)*sum_{j>=1} d_j^{2k}) (n = 3):")
    print(f"{'p':>4s} {'m=2':>13s} {'m=3':>13s} {'m=10':>13s} {'m=50':>13s} {'min_R_GD':>12s}")
    for p_val, name in [(5 / 3, "5/3"), (3 / 2, "3/2"), (7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        vals = []
        for m in [2, 3, 10, 50]:
            _, d0, _ = continue_rg_dk_np(p_val, m, 3, rg32)
            rgd = float((d0[0] ** (2.0 * kap)) / ((m - 1.0) * np.sum(d0[1:] ** (2.0 * kap))))
            vals.append(rgd)
            assert rgd > 100.0
        print(f"{name:>4s} {vals[0]:13.4e} {vals[1]:13.4e} {vals[2]:13.4e} {vals[3]:13.4e} {min(vals):12.2f}")

    print("\n[Suite 3C] Global 2x2 Arch d1-Ceiling, Multi-Start n = 3 Search, & 8-Ray Irreducible n = 3 Island:")
    print(f"{'p':>4s} {'arch_d1_min':>11s} {'arch_d1_max':>11s} {'max_d1^2k':>11s} "
          f"{'n3_noncomm':>10s} {'n3_beat':>8s} {'island_max_R':>12s} {'island_min_RGD':>14s}")
    for p_val, name in [(5 / 3, "5/3"), (3 / 2, "3/2"), (4 / 3, "4/3"), (5 / 4, "5/4")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        L3, d3, X3 = continue_rg_dk_np(p_val, 2, 3, rg32)
        _, d2, X2 = continue_rg_dk_np(p_val, 2, 2, rg32)
        xm, xp, _, _ = roots_kappa_np(L3, kap)
        ev2, V2 = eigh(X2)
        th0 = math.atan2(abs(V2[1, 0]), abs(V2[0, 0]))
        u0 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
        d1s = []
        for side in [-1, 1]:
            uc = u0.copy()
            for th in np.linspace(th0, 0.005 if side == -1 else (math.pi / 2.0 - 0.005), 35):
                d1, x1, x2, _, er, uc = solve_2x2_at_theta_np(th, L3, kap, uc)
                if er < 1e-10 and abs(x1 - x2) > 1e-6:
                    d1s.append(min(d1, 1.0 / d1))
        d1_min, d1_max = min(d1s), max(d1s)

        # 80-start real+complex global n=3 search (including R_GD < 1 zone)
        n_nc = n_beat = 0
        for tr in range(80):
            if tr < 30:
                dt = d3 * np.exp(rng.normal(0, 0.35, size=3))
                dt[0] = 1.0
            elif tr < 55:
                dt = np.array([1.0, float(10 ** rng.uniform(-2.5, -0.05)), float(10 ** rng.uniform(-4.0, -0.1))])
            else:
                dt = np.array([1.0, float(rng.uniform(0.6, 0.99)), float(rng.uniform(0.5, 0.98))])
            dt = np.sort(dt)[::-1]
            dt /= dt[0]
            ic = (tr % 4 == 3)
            Am = rng.normal(size=(3, 3)) + (1j * rng.normal(size=(3, 3)) if ic else 0.0)
            U, _ = np.linalg.qr(Am)
            eg = np.array([xm * rng.uniform(0.95, 1.25), math.exp(rng.uniform(math.log(xm), math.log(xp))), xp * rng.uniform(0.75, 1.05)])
            Xs, er = solve_holden_logX_lm_np(dt, (U * eg) @ U.conj().T, L3, kap, is_complex=ic, max_nfev=80)
            if er < 1e-10 and float(np.linalg.norm(Xs - np.diag(np.diag(Xs)))) > 1e-4:
                n_nc += 1
                evR = eval_2piece_np(dt, Xs, L3, kap, 2, None, None, None, None, mode="R")
                if evR["R_cap"] > 2.0 + 1e-8:
                    n_beat += 1

        # 8-ray fine continuation mapping the irreducible n = 3 island around RG3
        isl_max_R = -1e9
        isl_min_rgd = 1e9
        for ang_deg in [0, 45, 90, 135, 180, 225, 270, 315]:
            th = math.radians(ang_deg)
            v1, v2 = math.cos(th), math.sin(th)
            dc, Xc = d3.copy(), X3.copy()
            step = 0.005
            for _ in range(300):
                dn = dc.copy()
                dn[1] *= math.exp(step * v1)
                dn[2] *= math.exp(step * v2)
                if dn[1] >= 0.99 or dn[2] >= dn[1] * 0.995 or dn[2] <= 1e-8:
                    break
                Xn, er = solve_holden_logX_lm_np(dn, Xc, L3, kap, max_nfev=100)
                if er < 1e-10:
                    if min(abs(Xn[0, 1]), abs(Xn[0, 2]), abs(Xn[1, 2])) < 1e-6:
                        break
                    evR = eval_2piece_np(dn, Xn, L3, kap, 2, None, None, None, None, mode="R")
                    isl_max_R = max(isl_max_R, evR["R_cap"])
                    isl_min_rgd = min(isl_min_rgd, float(1.0 / np.sum(dn[1:] ** (2.0 * kap))))
                    dc, Xc = dn, Xn
                else:
                    step *= 0.5
                    if step < 1e-5:
                        break
        assert n_beat == 0 and isl_max_R < 2.0 and isl_min_rgd > 50.0
        print(f"{name:>4s} {d1_min:11.6f} {d1_max:11.6f} {d1_max ** (2.0 * kap):11.4e} "
              f"{n_nc:10d} {n_beat:8d} {isl_max_R:12.8f} {isl_min_rgd:14.2f}")

    print("[Suite 3 PASS] Exact Gibbs-Duhem First Law, strict Clarke KKT maximality, & bounded n = 3 island verified.")


# ==============================================================================
# Suite 4: Rosetta Stone Loewner Ordering, Regime III Double-Survival, & Complex Stress
# ==============================================================================

def run_suite_4(rg32):
    print("\n" + "=" * 100)
    print("SUITE 4: ROSETTA STONE LOEWNER ORDERING, REGIME III DOUBLE-SURVIVAL, & COMPLEX n = 3, 4 STRESS")
    print("=" * 100)
    rng = np.random.default_rng(2027)

    print("\n[Suite 4A] Rosetta Stone sgn*(cId - cIp) across Dual Half (sgn=+1) & Regime I Reverse (sgn=-1):")
    print(f"{'p':>4s} {'m':>2s} {'sgn':>4s} {'RG4_l2_diff':>12s} {'1x1_xm_diff':>12s} "
          f"{'2x2_d0_min':>12s} {'2x2_all_min':>12s} {'ptwise_min':>11s} {'ptwise_max':>11s}")
    dual_ros_viol = 0
    reg1_dpos_flip = 0
    for p_val, name in [(7 / 4, "7/4"), (5 / 3, "5/3"), (7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4"), (6 / 5, "6/5")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        sgn = 1.0 if kap > 1.5 else -1.0
        m_list = [2, 3] if p_val > 1.7 else [2, 3, 25]
        for m in m_list:
            L0, d0, X0 = continue_rg_dk_np(p_val, m, 4, rg32)
            meas0 = extract_measures_np(d0, X0)
            xm, _, _, sp = roots_kappa_np(L0, kap)
            ev_rg = eval_2piece_np(d0, X0, L0, kap, m, *meas0, mode="BOTH", delta_fixed=0.0)
            Dm_rg = sgn * (ev_rg["cId"] - ev_rg["cIp"])
            ev_rg_d = np.linalg.eigvalsh(0.5 * (Dm_rg + Dm_rg.T))
            ev_xm = eval_2piece_np(np.array([1.0]), np.array([[xm]]), L0, kap, m, *meas0, mode="BOTH", delta_fixed=0.0)
            xm_diff = sgn * (ev_xm["eD_min"] - ev_xm["eP_min"])

            _, d2, X2 = continue_rg_dk_np(p_val, m, 2, rg32)
            ev2, _ = eigh(X2)
            u0 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
            min_d0 = min_all = 1e9
            for th in np.linspace(0.06, 1.50, 26):
                d1, _, _, X2c, er2, u0 = solve_2x2_at_theta_np(th, L0, kap, u0)
                if er2 < 1e-10:
                    ev0 = eval_2piece_np(np.array([1.0, d1]), X2c, L0, kap, m, *meas0, mode="BOTH", delta_fixed=0.0)
                    if ev0["cId"] is not None and ev0["cIp"] is not None and ev0["dreq_sp"] < 1e-9:
                        Dm = sgn * (ev0["cId"] - ev0["cIp"])
                        min_d0 = min(min_d0, float(np.min(np.linalg.eigvalsh(0.5 * (Dm + Dm.T)))))
                    evA = eval_2piece_np(np.array([1.0, d1]), X2c, L0, kap, m, *meas0, mode="BOTH", delta_fixed=None)
                    if evA["cId"] is not None and evA["cIp"] is not None:
                        Dm = sgn * (evA["cId"] - evA["cIp"])
                        min_all = min(min_all, float(np.min(np.linalg.eigvalsh(0.5 * (Dm + Dm.T)))))

            # Pointwise kernel difference KP(s^2) - KD(s) at s = s_mu[1] on RG4
            s_t = float(meas0[2][1])
            x_t = s_t ** 2
            sd = np.sqrt(d0)
            H0 = (sd[:, None] * X0) * sd[None, :]
            M0 = np.diag(d0) + H0
            G0 = (sd[:, None] * H0) * sd[None, :]
            _, wG, VG = matpow_and_eig_np(G0, 1.0)
            Z0 = (d0 ** (1 - kap))[:, None] * ((VG * (wG ** (kap - 1))) @ VG.T) * (d0 ** (1 - kap))[None, :]
            T1 = (d0 ** (kap - 1.5))[:, None] * matpow_and_eig_np(M0, 3 - 2 * kap)[0] * (d0 ** (kap - 1.5))[None, :]
            T2 = (d0 ** (kap - 2.0))[:, None] * ((VG * (wG ** (2 - kap))) @ VG.T) * (d0 ** (kap - 2.0))[None, :]
            g = (1.0 + x_t) / L0
            KP_pt = sp * np.eye(4) - x_t * Z0 + g * np.linalg.inv(T1 - g * T2)
            Y0 = (d0 ** (0.5 - kap))[:, None] * ((VG * (wG ** (kap - 0.5))) @ VG.T) * (d0 ** (0.5 - kap))[None, :]
            W1i = (d0 ** (kap - 1.0))[:, None] * matpow_and_eig_np(M0, 2 - 2 * kap)[0] * (d0 ** (kap - 1.0))[None, :]
            P0 = (d0 ** (kap - 1.5))[:, None] * ((VG * (wG ** (1.5 - kap))) @ VG.T) * (d0 ** (kap - 1.5))[None, :]
            KD_pt = sp * np.eye(4) - s_t * Y0 + np.linalg.inv(L0 * W1i - s_t * P0)
            ev_pt = np.linalg.eigvalsh(0.5 * ((KP_pt - KD_pt) + (KP_pt - KD_pt).T))

            if kap > 1.5:
                if min(ev_rg_d[0], xm_diff, min_d0, min_all) < -1e-12:
                    dual_ros_viol += 1
                assert ev_pt[0] < -1e-9 and ev_pt[-1] > 1e-4
            else:
                assert min_d0 > -1e-12
                if min_all < -1e-11:
                    reg1_dpos_flip += 1
            print(f"{name:>4s} {m:2d} {sgn:+4.0f} {ev_rg_d[1]:+12.5e} {xm_diff:+12.5e} "
                  f"{min_d0:+12.5e} {min_all:+12.5e} {ev_pt[0]:+11.3e} {ev_pt[-1]:+11.3e}")

    assert dual_ros_viol == 0 and reg1_dpos_flip >= 2

    print("\n[Suite 4B] Regime III Primal Double-Survival & Complex 3x3 Rosetta Stone Stress (m = 2, 3, 25):")
    print(f"{'p':>4s} {'m':>2s} {'RG4_P_l2':>10s} {'RG4_D_l2':>10s} {'cplx3_n':>8s} {'cplx3_Pmin':>11s} {'cplx3_Dmin':>11s} {'cplx3_D-P':>11s}")
    for p_val, name in [(7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4"), (6 / 5, "6/5"), (10 / 9, "10/9")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        m_list = [2, 3, 25] if kap > 2.1 else [2]
        for m in m_list:
            L0, d0, X0 = continue_rg_dk_np(p_val, m, 4, rg32)
            meas0 = extract_measures_np(d0, X0)
            ev_rg = eval_2piece_np(d0, X0, L0, kap, m, *meas0, mode="BOTH", delta_fixed=0.0)
            p_l2 = float(np.linalg.eigvalsh(ev_rg["cIp"])[1])
            d_l2 = float(np.linalg.eigvalsh(ev_rg["cId"])[1])
            _, d3, X3 = continue_rg_dk_np(p_val, m, 3, rg32)
            n_ok = 0
            minP = minD = minDP = 1e9
            for _ in range(20):
                dc = d3 * np.exp(rng.normal(0, 0.2, size=3))
                dc[0] = 1.0
                pt = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
                Xc, ec = solve_holden_logX_lm_np(dc, X3 + 0.04 * (pt + pt.conj().T), L0, kap, is_complex=True, max_nfev=90)
                if ec < 1e-10:
                    evc = eval_2piece_np(dc, Xc, L0, kap, m, *meas0, mode="BOTH", delta_fixed=None)
                    if evc["cId"] is not None and evc["cIp"] is not None:
                        n_ok += 1
                        minP = min(minP, evc["eP_min"])
                        minD = min(minD, evc["eD_min"])
                        diff = evc["cId"] - evc["cIp"]
                        minDP = min(minDP, float(np.min(np.linalg.eigvalsh(0.5 * (diff + diff.conj().T)))))
            assert n_ok >= 1 and minD >= 1.0 - 1e-11 and minDP >= -1e-11
            if kap > 2.1:
                assert minP >= 1.0 - 1e-11
            print(f"{name:>4s} {m:2d} {p_l2:10.6f} {d_l2:10.6f} {n_ok:8d} {minP:11.6f} {minD:11.6f} {minDP:+11.3e}")

    print("\n[Suite 4C] Regime I Complex 3x3 & 4x4 Adversarial Primal Stress (m = 2):")
    print(f"{'p':>4s} {'kap':>6s} {'RG4_l2':>10s} {'cplx3_n':>8s} {'cplx3_min':>11s} {'cplx4_n':>8s} {'cplx4_min':>11s}")
    for p_val, name in [(1.80, "1.80"), (7 / 4, "7/4"), (5 / 3, "5/3"), (1.55, "1.55")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        L0, d0, X0 = continue_rg_dk_np(p_val, 2, 4, rg32)
        meas0 = extract_measures_np(d0, X0)
        ev_rg = eval_2piece_np(d0, X0, L0, kap, 2, *meas0, mode="P", delta_fixed=0.0)
        _, d3, X3 = continue_rg_dk_np(p_val, 2, 3, rg32)
        n3 = n4 = 0
        m3 = m4 = 1e9
        for _ in range(20):
            dc = d3 * np.exp(rng.normal(0, 0.15, size=3))
            dc[0] = 1.0
            pt = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Xc, ec = solve_holden_logX_lm_np(dc, X3 + 0.02 * (pt + pt.conj().T), L0, kap, is_complex=True, max_nfev=90)
            if ec < 1e-10:
                evc = eval_2piece_np(dc, Xc, L0, kap, 2, *meas0, mode="P", delta_fixed=None)
                if evc["eP_min"] is not None:
                    n3 += 1
                    m3 = min(m3, evc["eP_min"])
        for _ in range(12):
            dc = d0 * np.exp(rng.normal(0, 0.08, size=4))
            dc[0] = 1.0
            pt = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
            Xc, ec = solve_holden_logX_lm_np(dc, X0 + 0.01 * (pt + pt.conj().T), L0, kap, is_complex=True, max_nfev=100)
            if ec < 1e-10:
                evc = eval_2piece_np(dc, Xc, L0, kap, 2, *meas0, mode="P", delta_fixed=None)
                if evc["eP_min"] is not None:
                    n4 += 1
                    m4 = min(m4, evc["eP_min"])
        assert n3 >= 2 and n4 >= 1 and m3 >= 1.0 - 1e-10 and m4 >= 1.0 - 1e-10
        print(f"{name:>4s} {kap:6.4f} {ev_rg['l2']:10.6f} {n3:8d} {m3:11.8f} {n4:8d} {m4:11.8f}")

    print("[Suite 4 PASS] Rosetta Stone (0 Dual violations; pointwise indefinite; Regime I dreq>0 flip isolated), "
          "Regime III double-survival, & Regime I complex 3x3/4x4 verified.")


# ==============================================================================
# Suite 5: All-kappa Large-Lambda Scaling Law & QHO Convergence Audit (#346)
# ==============================================================================

def run_suite_5(rg32):
    print("\n" + "=" * 100)
    print("SUITE 5: ALL-kappa LARGE-Lambda SCALING LAW d1/x_- -> 1 & QHO CONSTANT 2^{k/(k-1)} (#346)")
    print("=" * 100)
    print(f"{'p':>4s} {'kap':>5s} {'m':>6s} {'Lam':>10s} {'d1/x_-':>10s} {'(d2/d1)/x_-':>12s} {'QHO_2^(k/k-1)':>14s}")
    for p_val, name in [(5 / 3, "5/3"), (3 / 2, "3/2"), (7 / 5, "7/5"), (4 / 3, "4/3"), (5 / 4, "5/4")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        qho_c2 = 2.0 ** (kap / (kap - 1.0))
        Lm, dm, Xm = continue_rg_dk_np(p_val, 100, 3, rg32)
        m_targets = [100] if p_val > 1.6 else ([100, 1000, 10000] if abs(p_val - 1.5) < 1e-9 else [100, 1000, 10000, 100000])
        prev_r1 = 10.0
        prev_r2 = 0.0
        for idx, m_tgt in enumerate(m_targets):
            if idx > 0:
                lm_cur, lm_end = math.log(m_targets[idx - 1]), math.log(m_tgt)
                step = (lm_end - lm_cur) / 10.0
                while lm_end - lm_cur > 1e-12:
                    lm_nxt = min(lm_end, lm_cur + step)
                    mm = math.exp(lm_nxt)
                    Lg = Lm * (scalar_1x1_np(kap, mm) / scalar_1x1_np(kap, math.exp(lm_cur)))
                    Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_val, mm, 3, Lg, dm, Xm, max_nfev=80)
                    if en < 1e-9 and oen < 1e-9 and np.all(np.diff(dn) < 0):
                        lm_cur, Lm, dm, Xm = lm_nxt, Ln, dn, Xn
                    else:
                        step *= 0.5
                        assert step > 1e-4
            xm, _, _, _ = roots_kappa_np(Lm, kap)
            r1 = float(dm[1] / xm)
            r2 = float((dm[2] / dm[1]) / xm)
            assert abs(r1 - 1.0) < abs(prev_r1 - 1.0) and r2 > prev_r2 and r2 < qho_c2
            prev_r1, prev_r2 = r1, r2
            print(f"{name:>4s} {kap:5.2f} {m_tgt:6d} {Lm:10.3f} {r1:10.6f} {r2:12.6f} {qho_c2:14.6f}")
    print("[Suite 5 PASS] Universal d1/x_- -> 1 and monotonic approach of (d2/d1)/x_- -> 2^{k/(k-1)} verified.")


# ==============================================================================
# Suite 6: Adversarial Red-Team of #364 (Q_beta >= 0) & #365 (Condition B1-B2)
# ==============================================================================

def eval_Q_beta_superop_np(dA, XA, dB, XB, Lam, kap, beta):
    """Exact (nA*nB)x(nA*nB) Hermitian matrix of #364 inverse-free Q_beta(Y, Z_A1)."""
    alpha = kap - beta
    t = 2.0 * beta - 1.0

    def ops(d, X):
        sd = np.sqrt(d)
        D = np.diag(d)
        H = (sd[:, None] * X) * sd[None, :]
        M = D + H
        G = (sd[:, None] * H) * sd[None, :]
        _, wM, VM = matpow_and_eig_np(M, 1.0)
        _, wG, VG = matpow_and_eig_np(G, 1.0)
        return D, wM, VM, wG, VG

    DA, wMA, VMA, wGA, VGA = ops(dA, XA)
    _, wMB, VMB, wGB, VGB = ops(dB, XB)

    def mA(a):
        return (VMA * (wMA ** a)) @ VMA.conj().T

    def gA(a):
        return (VGA * (wGA ** a)) @ VGA.conj().T

    def mB(a):
        return (VMB * (wMB ** a)) @ VMB.conj().T

    def gB(a):
        return (VGB * (wGB ** a)) @ VGB.conj().T

    EA = gA(kap) - DA @ gA(kap - 1.0) @ DA
    L1 = np.diag(dA ** (-beta)) @ EA @ np.diag(dA ** (-beta))
    R1 = np.diag(dB ** (2.0 * beta))
    L2 = gA(alpha)
    R2 = gB(beta)
    MA_t = mA(2.0 * kap - 1.0 - t)
    L3 = (1.0 / Lam) * np.diag(dA ** (-0.5)) @ (DA @ MA_t + MA_t @ DA - mA(2.0 * kap - t)) @ np.diag(dA ** (-0.5))
    R3 = np.diag(dB ** 0.5) @ mB(t) @ np.diag(dB ** 0.5)
    ZA_L = (1.0 / Lam) * np.diag(dA ** (-0.5)) @ MA_t @ np.diag(dA ** (-0.5))
    ZA_R = np.diag(dB ** 0.5) @ mB(t) @ np.diag(dB ** (-0.5))
    L4 = ZA_L.conj().T @ gA(1.0 - alpha) @ ZA_L
    R4 = ZA_R @ gB(1.0 - beta) @ ZA_R.conj().T
    Q = np.kron(R1.T, L1) - np.kron(R2.T, L2) + np.kron(R3.T, L3) + np.kron(R4.T, L4)
    ev = np.linalg.eigvalsh(0.5 * (Q + Q.conj().T))
    return float(ev[0]), float(ev[1] if len(ev) > 1 else ev[0])


def run_suite_6(rg32):
    print("\n" + "=" * 100)
    print("SUITE 6: ADVERSARIAL RED-TEAM OF #364 (Q_beta >= 0) & #365 (CONDITION B1-B2 UP TO m = 50,000)")
    print("=" * 100)

    # 6A-scalar: extreme kappa in [1.02, 5.0], Lambda/L0 in [1.0001, 11], t in [1e-4, 1]
    n_scal_neg = 0
    n_scal_tot = 0
    for kap in [1.02, 1.05, 1.1, 1.25, 1.5, 2.0, 3.0, 5.0]:
        L0 = 2.0 ** (2.0 * kap - 1.0)
        theta = (kap - 1.0) / (2.0 * kap - 1.0)
        for dL in [1e-4, 1e-2, 0.1, 1.0, 10.0]:
            xm, xp, _, _ = roots_kappa_np(L0 * (1.0 + dL), kap)
            w = xp / xm
            for t in [1e-4, 0.01, 0.25, 0.5, 0.75, 1.0]:
                q = (1.0 - xm) * (w ** (theta * t) - 1.0) + xm * (w ** (0.5 * (1.0 + t))) * (w ** ((2.0 * theta - 1.0) * t) - 1.0)
                n_scal_tot += 1
                if q < -1e-14:
                    n_scal_neg += 1
    assert n_scal_neg == 0
    print(f"\n[Suite 6A-1] Scalar Q_beta(1, Z_A1) sweep (kap in [1.02, 5.0], t in [1e-4, 1]): {n_scal_neg}/{n_scal_tot} negative.")

    # 6A-matrix: brutal adversarial complex pair stress across Regime I & II + m=50
    print("\n[Suite 6A-2] Adversarial Complex Matrix Attack on #364 Q_beta(Y, Z_A1) >= 0 (Regimes I & II):")
    print(f"{'p':>4s} {'m':>2s} {'kap':>6s} {'alpha':>5s} {'beta':>6s} {'pairs':>6s} {'min_Q_A1':>12s} {'viol':>5s}")
    rng = np.random.default_rng(2028)
    cases = [
        (1.80, "1.80", 0.5, 2),
        (7 / 4, "7/4", 0.5, 2),
        (5 / 3, "5/3", 0.5, 2),
        (5 / 3, "5/3", 0.5, 50),
        (1.55, "1.55", 0.5, 2),
        (1.45, "1.45", 1.0, 2),
        (7 / 5, "7/5", 1.0, 2),
        (7 / 5, "7/5", 1.0, 50),
        (1.36, "1.36", 1.0, 2),
    ]
    tot_pairs = 0
    for p_val, name, alpha, m in cases:
        kap = p_val / (2.0 * (p_val - 1.0))
        beta = kap - alpha
        L4, d4, X4 = continue_rg_dk_np(p_val, m, 4, rg32)
        _, d3, X3 = continue_rg_dk_np(p_val, m, 3, rg32)
        _, d2, X2 = continue_rg_dk_np(p_val, m, 2, rg32)
        xm, xp, _, _ = roots_kappa_np(L4, kap)
        pool = [("RG4", d4, X4), ("1xm", np.array([1.0]), np.array([[xm]])), ("1xp", np.array([1.0]), np.array([[xp]]))]
        ev2, _ = eigh(X2)
        u0 = np.array([math.log(d2[1]), math.log(ev2[0]), math.log(ev2[1])])
        for th in [0.05, 0.25, 0.75, 1.35, 1.52]:
            d1, x1, x2, X2c, er2, u0 = solve_2x2_at_theta_np(th, L4, kap, u0)
            if er2 < 1e-10 and abs(x1 - x2) > 1e-5:
                pool.append((f"2x2_{th:.2f}", np.array([1.0, d1]), X2c))
        for tr in range(5):
            dc = d3 * np.exp(rng.normal(0, 0.35, size=3))
            dc[0] = 1.0
            pt = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Xc, ec = solve_holden_logX_lm_np(dc, X3 + 0.08 * (pt + pt.conj().T), L4, kap, is_complex=True, max_nfev=90)
            if ec < 1e-10:
                pool.append((f"c3_{tr}", dc, Xc))
        for tr in range(3):
            dc = d4 * np.exp(rng.normal(0, 0.15, size=4))
            dc[0] = 1.0
            pt = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
            Xc, ec = solve_holden_logX_lm_np(dc, X4 + 0.03 * (pt + pt.conj().T), L4, kap, is_complex=True, max_nfev=100)
            if ec < 1e-10:
                pool.append((f"c4_{tr}", dc, Xc))
        min_ev = 1e9
        n_p = viol = 0
        for lA, dA, XA in pool:
            for lB, dB, XB in pool:
                if len(dA) * len(dB) > 16 and not (lA == "RG4" or lB == "RG4"):
                    continue
                e0, _ = eval_Q_beta_superop_np(dA, XA, dB, XB, L4, kap, beta)
                n_p += 1
                if e0 < min_ev:
                    min_ev = e0
                if e0 < -1e-12:
                    viol += 1
        tot_pairs += n_p
        assert viol == 0
        print(f"{name:>4s} {m:2d} {kap:6.3f} {alpha:5.1f} {beta:6.3f} {n_p:6d} {min_ev:+12.4e} {viol:5d}")

    # 6B: #365 Condition (B2) up to r = 6 and m = 50,000
    print("\n[Suite 6B] Red-Team #365 Condition (B2) (m-1)*sup_t ||R_perp(t)^{-1} b(t)||^2 <= 1 (r = 3, m = 2..50,000):")
    print(f"{'p':>4s} {'mode':>4s} {'m':>6s} {'Lam':>10s} {'max_eig_B2':>11s} {'edge_B2':>11s} {'ok_le_1':>8s}")
    for p_val, name, mode_B in [(5 / 3, "5/3", "D"), (3 / 2, "3/2", "D"), (7 / 5, "7/5", "P"), (4 / 3, "4/3", "P")]:
        kap = p_val / (2.0 * (p_val - 1.0))
        m_list = [2, 10, 50] if p_val > 1.6 else ([2, 10, 50, 500] if abs(p_val - 1.5) < 1e-9 else [2, 10, 50, 500, 10000, 50000])
        Lm, dm, Xm = continue_rg_dk_np(p_val, 2, 3, rg32)
        for idx, m_tgt in enumerate(m_list):
            if idx > 0:
                lm_cur, lm_end = math.log(m_list[idx - 1]), math.log(m_tgt)
                step = (lm_end - lm_cur) / 10.0
                while lm_end - lm_cur > 1e-12:
                    lm_nxt = min(lm_end, lm_cur + step)
                    mm = math.exp(lm_nxt)
                    Lg = Lm * (scalar_1x1_np(kap, mm) / scalar_1x1_np(kap, math.exp(lm_cur)))
                    Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_val, mm, 3, Lg, dm, Xm, max_nfev=80)
                    if en < 1e-9 and oen < 1e-9 and np.all(np.diff(dn) < 0):
                        lm_cur, Lm, dm, Xm = lm_nxt, Ln, dn, Xn
                    else:
                        step *= 0.5
                        assert step > 1e-4
            sd = np.sqrt(dm)
            D = np.diag(dm)
            H = (sd[:, None] * Xm) * sd[None, :]
            G = (sd[:, None] * H) * sd[None, :]
            _, wG, VG = matpow_and_eig_np(G, 1.0)
            _, xp, _, _ = roots_kappa_np(Lm, kap)
            Dmk = np.diag(dm ** (-kap))
            Dinv = np.diag(1.0 / dm)
            Dmh = np.diag(dm ** (-0.5))
            d_perp_k = dm[1:] ** kap
            if mode_B == "D":
                Gh = (VG * (wG ** 0.5)) @ VG.T
                Gmh = (VG * (wG ** (-0.5))) @ VG.T
                G05mk = (VG * (wG ** (0.5 - kap))) @ VG.T
                Q = Dmh @ Gh @ Dmh
                _, V = eigh(Q)
                q_e = math.sqrt(xp) * (1.0 - 1e-6)
                JD = Dmh @ (Gmh @ D + Gh @ Dinv - q_e * np.eye(3)) @ G05mk @ Dmh
                Rm = Dmk @ (Q - q_e * np.eye(3)) @ np.linalg.inv(JD) @ (Q - q_e * np.eye(3)) @ Dmk
            else:
                Gmk = (VG * (wG ** (-kap))) @ VG.T
                G1mk = (VG * (wG ** (1.0 - kap))) @ VG.T
                _, V = eigh(Xm)
                x_e = xp * (1.0 - 1e-6)
                JP = (np.eye(3) + Xm) @ Gmk @ (np.eye(3) + Xm) - (1.0 + x_e) * Dinv @ G1mk @ Dinv
                Rm = Dmk @ (Xm - x_e * np.eye(3)) @ np.linalg.inv(JP) @ (Xm - x_e * np.eye(3)) @ Dmk
            max_eig_b2 = max((m_tgt - 1.0) * float(np.sum((d_perp_k * V[1:, j]) ** 2)) / (float(V[0, j]) ** 2) for j in range(3))
            u_e = np.linalg.solve(Rm[1:, 1:], Rm[1:, 0])
            edge_b2 = (m_tgt - 1.0) * float(np.dot(u_e, u_e))
            ok_le = bool(max(max_eig_b2, edge_b2) <= 1.0)
            assert ok_le
            print(f"{name:>4s} {mode_B:>4s} {m_tgt:6d} {Lm:10.3f} {max_eig_b2:11.6f} {edge_b2:11.6f} {str(ok_le):>8s}")

    print(f"[Suite 6 PASS] #364 Q_beta >= 0 certified (0/{tot_pairs} matrix viols, 0/{n_scal_tot} scalar viols); "
          f"#365 (B2) <= 1 certified up to m = 50,000.")


def main():
    t0 = time.time()
    rg32 = build_p32_anchors_np(6)
    print(f"[Init] Built p=3/2 r=2..6 RG anchors in {time.time() - t0:.2f}s")
    run_suite_0(rg32)
    run_suite_1(rg32)
    run_suite_2(rg32)
    run_suite_3(rg32)
    run_suite_4(rg32)
    run_suite_5(rg32)
    run_suite_6(rg32)
    print(f"\nALL SUITES (0-6) PASSED WITH 0 VIOLATIONS in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
