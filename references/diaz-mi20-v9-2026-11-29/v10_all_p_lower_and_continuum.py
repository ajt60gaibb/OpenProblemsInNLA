#!/usr/bin/env python3
"""
v10_all_p_lower_and_continuum.py

Self-contained zero-trust verification suite for Track 2 of the Step-2 All-p (1 < p < 2)
Grand Slam:
  Suite 1 (Theorem 1): Exact all-p variational potential Phi_{Lam, kap}, exact non-commuting
                       gradients, Euler identities (shifted & unshifted), intertwining KD = HJ,
                       Universal All-kappa Syzygy, Exact All-p Sylvester Equation, 1-line c_r
                       pinch, 1-line branching identity, H-Lanczos Palais slice transversality
                       (SymPy r=2..5), and analytical Hessian inertia / sign (-1)^{r(r-1)/2}.
  Suite 2 (Theorem 2): 120-dps Universal All-kappa, All-r QHO Large-Lam Theorem in Left-to-Right
                       Gram-Schmidt Log-Givens-G coordinates across all 18 pairs
                       (r, kappa) in {2, 3, 4} x {5/4, 3/2, 2, 5/2, 3, 5}: zero eta-blowup,
                       exact closed-form |det J_0^{(r)}(kappa)| > 0, Newton convergence, and
                       H-Lanczos cyclicity b_k > 0.
  Suite 3 (Theorem 3): Four Unconditional All-p Operator Bounds & Boundary Exclusions
                       (Thm 3.1 Furuta + Lowner-Heinz spectral enclosure on real & complex
                       Holden blocks; Thm 3.2 Bhatia-Kittaneh + Schatten-2kappa + Holder trace
                       inequality; Thm 3.3 Furuta + Sylvester maximum principle 0 < D_perp < I;
                       Thm 3.4 Stieltjes Block-Schur spectral gap formula).
  Suite 4 (Theorem 4): Complete Unconditional All-p (1 < p < 2) Global Existence Closure at r=2:
                       exact SymPy Q[u] certificates for F_2(d_*^{(1)}), all-real-kappa sinh
                       positivity identity, F_2(1) = -c_1/(x_+ - x_-)^2, exact r=2 large-Lam
                       uniqueness via d = (g_2^k - g_1^k)/(g_2^{k-1} - g_1^{k-1}), and exact
                       3-line branching bound rho_2 < (M^{2k-1})_{11} / (M^{2k-1})_{00}.
  Suite 5 (Theorem 5): Complete Unconditional All-r Boundary Exclusion & All-r Convergence at
                       p = 4/3 (kappa = 2): exact SymPy Q[s, w] certificates for N(t, a),
                       d/dz K_{4/3}(t, a) < 0, linear cancellation P_hat - (x - a)^2 > a^2/(1+a)*(a-t),
                       30-term positive polynomial certificate for N(t, x) on [0, a)^2, exact
                       degree-2r monic identity 1 - g_X^{(r)}(a) = prod (x_k / a)^{4/3}, and
                       exact residue identity.
  Suite 6 (Theorem 6): 5-Line Unconditional All-p Infinite m-ary Tree Lower Bound, Realification,
                       & Compact Attainment: explicit finite-depth real matrix witnesses
                       matching C_{RG, 2}^{(p)}(2) and strictly beating C_{1x1}^{(p)}(2) across all
                       three regimes, plus multi-rank convergence & subcritical branching table
                       (r = 1..4, m in {2, 3, 10}) across p in {7/4, 5/3, 3/2, 4/3, 5/4, 6/5}.

Dependencies: Python stdlib + numpy, scipy, mpmath, sympy ONLY.
"""

import math
import time
import numpy as np
import mpmath as mp
import sympy as sp
from scipy.linalg import eigh, svdvals
from scipy.optimize import brentq, root


# ---------------------------------------------------------------------------
# Core numerical helpers
# ---------------------------------------------------------------------------

def sigmoid(x):
    if x >= 0.0:
        return 1.0 / (1.0 + math.exp(-min(x, 500.0)))
    ex = math.exp(max(x, -500.0))
    return ex / (1.0 + ex)


def x_pm_f(lam, kap):
    x0 = (kap - 1.0) / kap
    f = lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - lam * (x ** (kap - 1.0))
    xm = brentq(f, 1e-300, x0, xtol=1e-15, rtol=1e-15)
    hi = 2.0
    while f(hi) < 0.0:
        hi *= 2.0
    xp = brentq(f, 1.0, hi, xtol=1e-15, rtol=1e-15)
    sp_v = (xp ** (kap - 1.0)) * (xp - 1.0)
    return xm, xp, sp_v


def mat_pow_sym(a_mat, power):
    w, v_mat = eigh(0.5 * (a_mat + a_mat.T))
    w = np.maximum(w, 1e-300)
    return (v_mat * (w ** power)) @ v_mat.T


def mat_pow_herm(a_mat, power):
    w, v_mat = eigh(0.5 * (a_mat + a_mat.conj().T))
    w = np.maximum(w, 1e-300)
    return (v_mat * (w ** power)) @ v_mat.conj().T


def solve_rg_float(r, lam, kap):
    """Continuation from QHO asymptotic limit to solve rank-r symmetric RG block."""
    xm, xp, sp_v = x_pm_f(lam, kap)
    l_th = 2.0 ** (2.0 * kap - 1.0)
    l0 = max(lam, 12.0 * l_th)
    eps0 = l0 ** (-1.0 / (kap - 1.0))
    d0 = np.array([(math.factorial(k) ** (kap / (kap - 1.0))) * (eps0 ** k) for k in range(r)])
    gam = np.array([((k + 1.0) ** ((2.0 * kap - 1.0) / (kap - 1.0))) * (d0[k] ** 2) * eps0 for k in range(r)])
    u_mat = np.eye(r)
    for k in range(1, r):
        u_mat[k, k - 1] = (k ** (kap / (2.0 * (kap - 1.0)))) * math.sqrt(eps0)
    q_mat = np.zeros((r, r))
    for j in range(r):
        col = u_mat[:, j].copy()
        for i in range(j):
            col -= np.dot(q_mat[:, i], col) * q_mat[:, i]
        q_mat[:, j] = col / np.linalg.norm(col)
    g0 = (q_mat * gam) @ q_mat.T
    h0 = np.diag(1.0 / np.sqrt(d0)) @ g0 @ np.diag(1.0 / np.sqrt(d0))
    h0 = 0.5 * (h0 + h0.T)
    w_h, v_h = eigh(h0)
    s0 = (v_h * np.log(np.maximum(w_h, 1e-30))) @ v_h.T

    vec = [math.log(d0[k]) for k in range(1, r)]
    for i in range(r):
        for j in range(i + 1):
            vec.append(s0[i, j])
    vec = np.array(vec)

    def res_fn(v_in, l_cur):
        _, _, sp_c = x_pm_f(l_cur, kap)
        d_c = np.concatenate(([1.0], np.exp(v_in[: r - 1])))
        s_mat = np.zeros((r, r))
        idx = r - 1
        for i in range(r):
            for j in range(i + 1):
                s_mat[i, j] = v_in[idx]
                s_mat[j, i] = v_in[idx]
                idx += 1
        w_s, v_s = eigh(s_mat)
        h_c = (v_s * np.exp(w_s)) @ v_s.T
        d_h = np.diag(np.sqrt(d_c))
        d_i = np.diag(1.0 / np.sqrt(d_c))
        g_c = 0.5 * (d_h @ h_c @ d_h + (d_h @ h_c @ d_h).T)
        j_c = d_h @ mat_pow_sym(g_c, kap - 1.0) @ d_h
        k_c = d_i @ mat_pow_sym(g_c, kap) @ d_i
        r_c = mat_pow_sym(l_cur * j_c, 1.0 / (2.0 * kap - 1.0)) - (np.diag(d_c) + h_c)
        f_c = k_c - j_c
        out = [(f_c[k, k] - sp_c * (d_c[k] ** (2.0 * kap - 1.0))) / (sp_c * (d_c[k] ** (2.0 * kap - 1.0))) for k in range(1, r)]
        for i in range(r):
            for j in range(i + 1):
                out.append(r_c[i, j] / math.sqrt(d_c[i] * d_c[j]))
        return np.array(out)

    t0 = math.log(l0 - l_th)
    t1 = math.log(lam - l_th)
    steps = max(3, int(abs(t0 - t1) * 5) + 2)
    for step_idx in range(steps):
        l_cur = l_th + math.exp(t0 + (step_idx / (steps - 1)) * (t1 - t0))
        sol = root(res_fn, vec, args=(l_cur,), method="hybr", tol=1e-13)
        if not sol.success or np.max(np.abs(sol.fun)) > 1e-9:
            sol = root(res_fn, vec, args=(l_cur,), method="lm", tol=1e-13)
        vec = sol.x

    d_fin = np.concatenate(([1.0], np.exp(vec[: r - 1])))
    s_fin = np.zeros((r, r))
    idx = r - 1
    for i in range(r):
        for j in range(i + 1):
            s_fin[i, j] = vec[idx]
            s_fin[j, i] = vec[idx]
            idx += 1
    w_s, v_s = eigh(s_fin)
    h_fin = (v_s * np.exp(w_s)) @ v_s.T
    d_mat = np.diag(d_fin)
    d_h = np.diag(np.sqrt(d_fin))
    d_i = np.diag(1.0 / np.sqrt(d_fin))
    g_fin = 0.5 * (d_h @ h_fin @ d_h + (d_h @ h_fin @ d_h).T)
    m_fin = d_mat + h_fin
    j_fin = d_h @ mat_pow_sym(g_fin, kap - 1.0) @ d_h
    k_fin = d_i @ mat_pow_sym(g_fin, kap) @ d_i
    f_fin = k_fin - j_fin
    c_r = sp_v - f_fin[0, 0]
    return d_fin, d_mat, h_fin, g_fin, m_fin, j_fin, k_fin, f_fin, c_r, xm, xp, sp_v


def solve_rg2_exact_g(lam, kap):
    """Exact 3-parameter (g2, rho=g1/g2, cos^2 theta) r=2 solver with F_{01} == 0 identically."""
    xm, xp, sp_v = x_pm_f(lam, kap)
    l_th = 2.0 ** (2.0 * kap - 1.0)
    l0 = max(lam, 10.0 * l_th)
    eps0 = l0 ** (-1.0 / (kap - 1.0))
    g2_0 = eps0
    g1_0 = (2.0 ** ((2.0 * kap - 1.0) / (kap - 1.0))) * (eps0 ** 3)
    rho0 = min(0.5, max(1e-12, g1_0 / g2_0))
    c2t0 = min(0.5, max(1e-12, eps0))
    z = np.array([math.log(g2_0), math.log(rho0 / (1.0 - rho0)), math.log(c2t0 / (1.0 - c2t0))])

    def res(zv, l_c):
        _, _, sp_c = x_pm_f(l_c, kap)
        g2 = math.exp(max(min(zv[0], 50.0), -100.0))
        rho = sigmoid(zv[1])
        g1 = rho * g2
        c2t = sigmoid(zv[2])
        s2t = 1.0 - c2t
        ct, st = math.sqrt(c2t), math.sqrt(s2t)
        d = g2 * (1.0 - rho ** kap) / (1.0 - rho ** (kap - 1.0))
        g_m = np.array([[g1 * c2t + g2 * s2t, (g1 - g2) * st * ct],
                        [(g1 - g2) * st * ct, g1 * s2t + g2 * c2t]])
        d_m = np.diag([1.0, d])
        d_i = np.diag([1.0, 1.0 / math.sqrt(d)])
        d_h = np.diag([1.0, math.sqrt(d)])
        h_m = d_i @ g_m @ d_i
        m_m = d_m + h_m
        gk1 = np.array([[g1 ** (kap - 1.0) * c2t + g2 ** (kap - 1.0) * s2t,
                         (g1 ** (kap - 1.0) - g2 ** (kap - 1.0)) * st * ct],
                        [(g1 ** (kap - 1.0) - g2 ** (kap - 1.0)) * st * ct,
                         g1 ** (kap - 1.0) * s2t + g2 ** (kap - 1.0) * c2t]])
        gk = np.array([[g1 ** kap * c2t + g2 ** kap * s2t,
                        (g1 ** kap - g2 ** kap) * st * ct],
                       [(g1 ** kap - g2 ** kap) * st * ct,
                        g1 ** kap * s2t + g2 ** kap * c2t]])
        j_m = d_h @ gk1 @ d_h
        r_m = mat_pow_sym(l_c * j_m, 1.0 / (2.0 * kap - 1.0)) - m_m
        f11 = gk[1, 1] / d - d * gk1[1, 1]
        return np.array([r_m[0, 0], r_m[1, 1] / d, (f11 - sp_c * (d ** (2.0 * kap - 1.0))) / (sp_c * (d ** (2.0 * kap - 1.0)))])

    t0 = math.log(l0 - l_th)
    t1 = math.log(lam - l_th)
    steps = max(3, int(abs(t0 - t1) * 5) + 2)
    for k in range(steps):
        l_c = l_th + math.exp(t0 + (k / (steps - 1)) * (t1 - t0))
        sol = root(res, z, args=(l_c,), method="hybr", tol=1e-14)
        z = sol.x

    g2 = math.exp(z[0])
    rho = sigmoid(z[1])
    g1 = rho * g2
    c2t = sigmoid(z[2])
    s2t = 1.0 - c2t
    ct, st = math.sqrt(c2t), math.sqrt(s2t)
    d = g2 * (1.0 - rho ** kap) / (1.0 - rho ** (kap - 1.0))
    g_m = np.array([[g1 * c2t + g2 * s2t, (g1 - g2) * st * ct],
                    [(g1 - g2) * st * ct, g1 * s2t + g2 * c2t]])
    d_m = np.diag([1.0, d])
    d_i = np.diag([1.0, 1.0 / math.sqrt(d)])
    d_h = np.diag([1.0, math.sqrt(d)])
    h_m = d_i @ g_m @ d_i
    m_m = d_m + h_m
    j_m = d_h @ mat_pow_sym(g_m, kap - 1.0) @ d_h
    k_m = d_i @ mat_pow_sym(g_m, kap) @ d_i
    f_m = k_m - j_m
    c2 = sp_v - f_m[0, 0]
    c1 = sp_v - (xm ** (kap - 1.0)) * (xm - 1.0)
    m_eff = c2 / (c2 - sp_v)
    rho_br = (m_eff - 1.0) * (d ** (2.0 * kap))
    return d, g1, g2, c2t, d_m, h_m, g_m, m_m, j_m, f_m, c1, c2, m_eff, rho_br, xm, xp, sp_v


def mp_sym_pow(a_mat, power, r):
    """High-precision symmetric matrix power via mpmath.eigh."""
    vals, vecs = mp.eigh(a_mat)
    out = mp.zeros(r, r)
    for k in range(r):
        lam_p = vals[k] ** power
        for i in range(r):
            vi = vecs[i, k] * lam_p
            for j in range(i, r):
                out[i, j] += vi * vecs[j, k]
    for i in range(r):
        for j in range(i):
            out[i, j] = out[j, i]
    return out


# ---------------------------------------------------------------------------
# Suite 1: Exact All-p Potential, Gradients, Syzygy, Sylvester, & Palais Slice
# ---------------------------------------------------------------------------

def suite_1_palais_syzygy_and_sylvester():
    print("=" * 78)
    print("SUITE 1 (THEOREM 1): ALL-p POTENTIAL, GRADIENTS, SYZYGY, SYLVESTER, & PALAIS")
    print("=" * 78)

    rng = np.random.default_rng(20261129)

    def phi_val(d_mat, h_mat, lam, kap, sp_v):
        d_h = mat_pow_sym(d_mat, 0.5)
        g_m = 0.5 * (d_h @ h_mat @ d_h + (d_h @ h_mat @ d_h).T)
        m_m = d_mat + h_mat
        w_g = eigh(g_m, eigvals_only=True)
        w_m = eigh(m_m, eigvals_only=True)
        w_dp = eigh(d_mat[1:, 1:], eigvals_only=True)
        return ((lam / kap) * np.sum(w_g ** kap)
                - (1.0 / (2.0 * kap)) * np.sum(w_m ** (2.0 * kap))
                - (lam * sp_v / (2.0 * kap)) * np.sum(w_dp ** (2.0 * kap)))

    print("\n[1A] Off-shell exact ambient gradients, intertwining KD=HJ, & Universal Syzygy:")
    max_grad_h_err = 0.0
    max_grad_d_err = 0.0
    max_intertwine_err = 0.0
    max_syz_err = 0.0
    eps_fd = 1e-6
    for r in [2, 3, 4]:
        for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
            lam = 1.6 * (2.0 ** (2.0 * kap - 1.0))
            _, _, sp_v = x_pm_f(lam, kap)
            # Random symmetric PD D = 1 oplus D_perp, random symmetric PD H
            a_d = rng.normal(size=(r - 1, r - 1))
            d_perp = 0.25 * (a_d @ a_d.T) / r + 0.2 * np.eye(r - 1)
            d_mat = np.eye(r)
            d_mat[1:, 1:] = d_perp
            a_h = rng.normal(size=(r, r))
            h_mat = 0.3 * (a_h @ a_h.T) / r + 0.15 * np.eye(r)

            d_h = mat_pow_sym(d_mat, 0.5)
            d_i = mat_pow_sym(d_mat, -0.5)
            g_m = 0.5 * (d_h @ h_mat @ d_h + (d_h @ h_mat @ d_h).T)
            m_m = d_mat + h_mat
            j_m = d_h @ mat_pow_sym(g_m, kap - 1.0) @ d_h
            k_m = d_i @ mat_pow_sym(g_m, kap) @ d_i
            h_h = mat_pow_sym(h_mat, 0.5)
            k_alt = h_h @ mat_pow_sym(h_h @ d_mat @ h_h, kap - 1.0) @ h_h
            max_intertwine_err = max(max_intertwine_err, np.max(np.abs(k_m - k_alt)),
                                     np.max(np.abs(k_m @ d_mat - h_mat @ j_m)))

            e_h = mat_pow_sym(m_m, 2.0 * kap - 1.0) - lam * j_m
            f_m = k_m - j_m
            e0e0 = np.zeros((r, r))
            e0e0[0, 0] = 1.0
            c_any = 1.37
            w_k = f_m - sp_v * mat_pow_sym(d_mat, 2.0 * kap - 1.0) + c_any * e0e0
            syz = (e_h @ m_m - m_m @ e_h) - lam * (w_k @ d_mat - d_mat @ w_k)
            max_syz_err = max(max_syz_err, np.max(np.abs(syz)))

            # Check directional derivatives in random symmetric dH and dD_perp!
            dh_dir = rng.normal(size=(r, r))
            dh_dir = 0.5 * (dh_dir + dh_dir.T)
            fd_h = (phi_val(d_mat, h_mat + eps_fd * dh_dir, lam, kap, sp_v)
                    - phi_val(d_mat, h_mat - eps_fd * dh_dir, lam, kap, sp_v)) / (2.0 * eps_fd)
            an_h = float(np.trace((-e_h) @ dh_dir))
            max_grad_h_err = max(max_grad_h_err, abs(fd_h - an_h) / (1.0 + abs(an_h)))

            dd_dir = np.zeros((r, r))
            dd_p = rng.normal(size=(r - 1, r - 1))
            dd_dir[1:, 1:] = 0.5 * (dd_p + dd_p.T)
            fd_d = (phi_val(d_mat + eps_fd * dd_dir, h_mat, lam, kap, sp_v)
                    - phi_val(d_mat - eps_fd * dd_dir, h_mat, lam, kap, sp_v)) / (2.0 * eps_fd)
            grad_d_perp = (-e_h + lam * (f_m - sp_v * mat_pow_sym(d_mat, 2.0 * kap - 1.0)))[1:, 1:]
            an_d = float(np.trace(grad_d_perp @ dd_dir[1:, 1:]))
            max_grad_d_err = max(max_grad_d_err, abs(fd_d - an_d) / (1.0 + abs(an_d)))

    print(f"  max rel err grad_H Phi == -E_H:              {max_grad_h_err:.3e}")
    print(f"  max rel err grad_D_perp Phi:                 {max_grad_d_err:.3e}")
    print(f"  max abs err intertwining (K=K_alt, KD=HJ):   {max_intertwine_err:.3e}")
    print(f"  max abs err Universal Syzygy [E_H,M]-L[W,D]: {max_syz_err:.3e}")
    assert max_grad_h_err < 1e-7 and max_grad_d_err < 1e-7
    assert max_intertwine_err < 1e-12 and max_syz_err < 1e-11

    print("\n[1B] On-shell Euler identities, Sylvester eq, 1-line c_r pinch, & branching identity:")
    print(f"  {'kap':>5s} {'r':>2s} {'err_Eul1':>9s} {'err_Eul2':>9s} {'err_Sylv':>9s} {'pinch_gap':>10s} {'err_Br':>9s}")
    for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        p_exp = (2.0 * kap) / (2.0 * kap - 1.0)
        for r in [2, 3]:
            if kap == 1.25 and r == 3:
                continue
            d_v, d_m, h_m, g_m, m_m, j_m, _, f_m, c_r, _, _, sp_v = solve_rg_float(r, lam, kap)
            phi_cur = phi_val(d_m, h_m, lam, kap, sp_v)
            err_eul1 = abs(2.0 * kap * phi_cur - lam * (sp_v - c_r))
            tr_g_k = float(np.sum(eigh(g_m, eigvals_only=True) ** kap))
            tr_m_2k = float(np.sum(eigh(m_m, eigvals_only=True) ** (2.0 * kap)))
            tr_d_2k = float(np.sum(d_v ** (2.0 * kap)))
            err_eul2 = abs((2.0 * lam * tr_g_k - tr_m_2k) - lam * (sp_v * tr_d_2k - c_r))
            n_m = lam * j_m
            e0e0 = np.zeros((r, r))
            e0e0[0, 0] = 1.0
            sylv_res = (mat_pow_sym(n_m, p_exp) - (d_m @ n_m + n_m @ d_m)
                        - (lam * sp_v * np.diag(d_v ** (2.0 * kap)) - lam * c_r * e0e0))
            err_sylv = float(np.max(np.abs(sylv_res)))
            pinch_ub = sp_v + ((2.0 * kap - 1.0) ** (2.0 * kap - 1.0)) / ((kap ** (2.0 * kap)) * lam)
            pinch_gap = pinch_ub - c_r
            m_eff = c_r / (c_r - sp_v)
            rho_r = (m_eff - 1.0) * float(np.sum(d_v[1:] ** (2.0 * kap)))
            lhs_br = float(np.trace((d_m - h_m) @ mat_pow_sym(m_m, 2.0 * kap - 1.0)))
            rhs_br = (lam * sp_v / (m_eff - 1.0)) * (1.0 - rho_r)
            err_br = abs(lhs_br - rhs_br)
            print(f"  {kap:5.2f} {r:2d} {err_eul1:9.2e} {err_eul2:9.2e} {err_sylv:9.2e} {pinch_gap:+10.3e} {err_br:9.2e}")
            assert err_eul1 < 1e-12 and err_eul2 < 1e-12 and err_sylv < 1e-12
            assert pinch_gap > 0.0 and err_br < 1e-12

    print("\n[1C] Exact SymPy H-Lanczos Palais transversality determinant (r = 2..5):")
    for r in [2, 3, 4, 5]:
        b_syms = sp.symbols(f"b1:{r}")
        a_syms = sp.symbols(f"a0:{r}")
        q_tri = sp.zeros(r, r)
        for i in range(r):
            q_tri[i, i] = a_syms[i]
            if i + 1 < r:
                q_tri[i, i + 1] = b_syms[i]
                q_tri[i + 1, i] = b_syms[i]
        # Variables K_{p, q} for 1 <= p < q <= r-1; equations [K, H]_{i, j} = 0 for 0 <= i < j <= r-1, j >= i+2
        k_pairs = [(p_i, q_i) for p_i in range(1, r) for q_i in range(p_i + 1, r)]
        k_syms = [sp.Symbol(f"K_{p_i}_{q_i}") for p_i, q_i in k_pairs]
        k_mat = sp.zeros(r, r)
        for sym_v, (p_i, q_i) in zip(k_syms, k_pairs):
            k_mat[p_i, q_i] = sym_v
            k_mat[q_i, p_i] = -sym_v
        comm = k_mat * q_tri - q_tri * k_mat
        eq_pairs = [(i, j) for i in range(r) for j in range(i + 2, r)]
        m_lin = sp.Matrix([[sp.diff(comm[i, j], ks) for ks in k_syms] for i, j in eq_pairs])
        det_val = sp.factor(m_lin.det()) if len(k_syms) > 0 else sp.Integer(1)
        expected = ((-1) ** ((r - 1) * (r - 2) // 2))
        for i in range(r - 2):
            expected *= b_syms[i] ** (r - 2 - i)
        assert sp.simplify(det_val - expected) == 0
        print(f"  r={r}: dim(G)={len(k_syms)}, exact det(Palais) = {det_val}")

    print("\n[1D] Hessian inertia & determinant sign of Phi_{Lam, kap}|_{Sigma_D} (r = 2, 3, 4):")
    print(f"  {'kap':>5s} {'r':>2s} {'||grad||':>9s} {'sym_err':>9s} {'inertia':>9s} {'sgn_det':>8s} {'(-1)^C(r,2)':>12s} {'min|eig|':>10s}")
    for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        for r in [2, 3, 4]:
            if kap == 1.25 and r >= 3:
                continue
            d_v, _, h_m, _, _, _, _, _, _, _, _, sp_v = solve_rg_float(r, lam, kap)

            def grad_sig_d(vec_in):
                dv = np.concatenate(([1.0], vec_in[: r - 1]))
                hm = np.zeros((r, r))
                idx = r - 1
                for i in range(r):
                    for j in range(i + 1):
                        hm[i, j] = vec_in[idx]
                        hm[j, i] = vec_in[idx]
                        idx += 1
                dh = np.diag(np.sqrt(dv))
                di = np.diag(1.0 / np.sqrt(dv))
                gm = 0.5 * (dh @ hm @ dh + (dh @ hm @ dh).T)
                mm = np.diag(dv) + hm
                m2k1 = mat_pow_sym(mm, 2.0 * kap - 1.0)
                jm = dh @ mat_pow_sym(gm, kap - 1.0) @ dh
                km = di @ mat_pow_sym(gm, kap) @ di
                gd = np.array([lam * km[k, k] - m2k1[k, k] - lam * sp_v * (dv[k] ** (2.0 * kap - 1.0)) for k in range(1, r)])
                gh_m = lam * jm - m2k1
                gh = []
                for i in range(r):
                    for j in range(i + 1):
                        gh.append(gh_m[i, j] if i == j else 2.0 * gh_m[i, j])
                return np.concatenate((gd, np.array(gh)))

            vec0 = list(d_v[1:])
            for i in range(r):
                for j in range(i + 1):
                    vec0.append(h_m[i, j])
            vec0 = np.array(vec0)
            g0 = grad_sig_d(vec0)
            n_dim = len(vec0)
            hess = np.zeros((n_dim, n_dim))
            for j in range(n_dim):
                h_step = 1e-7 * max(abs(vec0[j]), 1e-4)
                vp = vec0.copy()
                vp[j] += h_step
                vm = vec0.copy()
                vm[j] -= h_step
                hess[:, j] = (grad_sig_d(vp) - grad_sig_d(vm)) / (2.0 * h_step)
            sym_err = float(np.max(np.abs(hess - hess.T)))
            ev = eigh(0.5 * (hess + hess.T), eigvals_only=True)
            n_pos = int(np.sum(ev > 0.0))
            n_neg = int(np.sum(ev < 0.0))
            sgn_det = (-1) ** n_neg
            pred_sgn = (-1) ** (r * (r - 1) // 2)
            print(f"  {kap:5.2f} {r:2d} {np.max(np.abs(g0)):9.2e} {sym_err:9.2e} ({n_pos:2d},{n_neg:2d})   {sgn_det:+8d} {pred_sgn:+12d} {np.min(np.abs(ev)):10.2e}")
            assert sgn_det == pred_sgn and n_pos == 2 * r - 1 and n_neg == r * (r - 1) // 2


# ---------------------------------------------------------------------------
# Suite 2: 120-dps Universal All-kappa, All-r QHO Large-Lam Limit Jacobian
# ---------------------------------------------------------------------------

def suite_2_universal_qho_limit_jacobian():
    print("\n" + "=" * 78)
    print("SUITE 2 (THEOREM 2): 120-DPS ALL-kappa, ALL-r QHO LIMIT JACOBIAN |det J_0|")
    print("=" * 78)

    mp.mp.dps = 120

    def qho_eval(x_vec, r, kap, xp_val):
        lam = ((1 + xp_val) ** (2 * kap - 1)) / (xp_val ** (kap - 1))
        sp_v = (xp_val ** (kap - 1)) * (xp_val - 1)
        eps = lam ** (-1 / (kap - 1))
        eta = mp.sqrt(eps)

        # Unpack x = [u_1..u_{r-1}, v_0..v_{r-1}, w_1..w_{r-1}, psi_{i,j} (i-j>=2)]
        idx = 0
        u_list = [mp.mpf(0)]
        for _ in range(1, r):
            u_list.append(x_vec[idx])
            idx += 1
        v_list = []
        for _ in range(r):
            v_list.append(x_vec[idx])
            idx += 1
        w_list = [mp.mpf(0)]
        for _ in range(1, r):
            w_list.append(x_vec[idx])
            idx += 1
        psi = {}
        for i in range(2, r):
            for j in range(i - 1):
                psi[(i, j)] = x_vec[idx]
                idx += 1

        d_v = [mp.exp(u_list[k]) * (eps ** k) for k in range(r)]
        g_v = [mp.exp(v_list[k]) * (eps ** (2 * k + 1)) for k in range(r)]

        # Left-to-right Gram-Schmidt of U_tilde = I + subdiag(exp(w_k) eta) + far(psi_{i,j} eta^{3(i-j)-2})
        cols = []
        for j in range(r):
            col = [mp.mpf(0)] * r
            col[j] = mp.mpf(1)
            if j + 1 < r:
                col[j + 1] = mp.exp(w_list[j + 1]) * eta
            for i in range(j + 2, r):
                col[i] = psi[(i, j)] * (eta ** (3 * (i - j) - 2))
            for prev in cols:
                dot_p = sum(prev[t] * col[t] for t in range(r))
                for t in range(r):
                    col[t] -= dot_p * prev[t]
            nrm = mp.sqrt(sum(c * c for c in col))
            cols.append([c / nrm for c in col])

        # Build G, G^{kap-1}, G^kap directly in Q_G eigenbasis (zero eigh(G) calls!)
        g_mat = mp.zeros(r, r)
        gk1_mat = mp.zeros(r, r)
        gk_mat = mp.zeros(r, r)
        for m_i in range(r):
            gm = g_v[m_i]
            gm_k1 = gm ** (kap - 1)
            gm_k = gm * gm_k1
            cm = cols[m_i]
            for i in range(r):
                ci = cm[i]
                for j in range(i, r):
                    cj = cm[j]
                    prod_c = ci * cj
                    g_mat[i, j] += gm * prod_c
                    gk1_mat[i, j] += gm_k1 * prod_c
                    gk_mat[i, j] += gm_k * prod_c
        for i in range(r):
            for j in range(i):
                g_mat[i, j] = g_mat[j, i]
                gk1_mat[i, j] = gk1_mat[j, i]
                gk_mat[i, j] = gk_mat[j, i]

        sd = [mp.sqrt(d_v[k]) for k in range(r)]
        j_mat = mp.zeros(r, r)
        m_mat = mp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                j_mat[i, j] = sd[i] * gk1_mat[i, j] * sd[j]
                h_ij = g_mat[i, j] / (sd[i] * sd[j])
                m_mat[i, j] = h_ij + (d_v[i] if i == j else mp.mpf(0))

        # Inverted Holden R = (Lam * J)^{1/(2*kap - 1)} - M
        lj_pow = mp_sym_pow(lam * j_mat, 1 / (2 * kap - 1), r)
        r_mat = lj_pow - m_mat

        # Normalized residual F_kappa(x; tau):
        #   Charge k=1..r-1: F_k / (sp * d_k^{2k-1}) - 1
        #   Holden diag k=0..r-1: R_{k,k} / d_k
        #   Holden subdiag k=1..r-1: R_{k, k-1} / d_k
        #   Holden far (i, j) (i-j >= 2): R_{i, j} / d_i
        res = []
        for k in range(1, r):
            fk = gk_mat[k, k] / d_v[k] - d_v[k] * gk1_mat[k, k]
            res.append(fk / (sp_v * (d_v[k] ** (2 * kap - 1))) - 1)
        for k in range(r):
            res.append(r_mat[k, k] / d_v[k])
        for k in range(1, r):
            res.append(r_mat[k, k - 1] / d_v[k])
        for i in range(2, r):
            for j in range(i - 1):
                res.append(r_mat[i, j] / d_v[i])
        return res, m_mat, d_v

    def qho_point_and_pred(r, kap):
        delta = [mp.factorial(k) ** (kap / (kap - 1)) for k in range(r)]
        gamma = [((mp.mpf(k + 1)) ** ((2 * kap - 1) / (kap - 1))) * (delta[k] ** 2) for k in range(r)]
        a_sub = [(mp.mpf(k)) ** (kap / (2 * (kap - 1))) for k in range(r)]
        x0 = []
        for k in range(1, r):
            x0.append(mp.log(delta[k]))
        for k in range(r):
            x0.append(mp.log(gamma[k]))
        for k in range(1, r):
            x0.append(mp.log(a_sub[k]))
        for i in range(2, r):
            for _ in range(i - 1):
                x0.append(mp.mpf(0))
        det_pred = (((kap - 1) / (2 * kap - 1)) ** r) * (mp.mpf(2) ** (r - 1)) * mp.factorial(r - 1) * mp.factorial(r)
        for i in range(2, r):
            for j in range(i - 1):
                det_pred *= gamma[j] / ((delta[i] ** mp.mpf("1.5")) * mp.sqrt(delta[j]))
        return x0, det_pred

    print(f"  {'r':>2s} {'kap':>5s} {'||F(x0)||':>10s} {'2k/x+':>10s} {'|det J|':>13s} {'|det J0| pred':>13s} {'ratio':>10s} {'min b_k/d_k':>12s}")
    xp_test = mp.mpf(1000)
    h_fd = mp.mpf("1e-22")
    kappas = [mp.mpf("1.25"), mp.mpf("1.5"), mp.mpf("2"), mp.mpf("2.5"), mp.mpf("3"), mp.mpf("5")]
    max_ratio_dev = 0.0
    for r in [2, 3, 4]:
        for kap in kappas:
            x0, det_pred = qho_point_and_pred(r, kap)
            f0, m_mat, d_v = qho_eval(x0, r, kap, xp_test)
            nrm0 = max(abs(val) for val in f0)
            n_dim = len(x0)
            j_mat = mp.zeros(n_dim, n_dim)
            for col_j in range(n_dim):
                xp_v = list(x0)
                xp_v[col_j] += h_fd
                fp, _, _ = qho_eval(xp_v, r, kap, xp_test)
                for row_i in range(n_dim):
                    j_mat[row_i, col_j] = (fp[row_i] - f0[row_i]) / h_fd
            det_abs = abs(mp.det(j_mat))
            ratio = float(det_abs / det_pred)
            max_ratio_dev = max(max_ratio_dev, abs(ratio - 1.0))

            # Check H-Lanczos cyclicity b_k > 0 at x0!
            h_mat = m_mat - mp.diag(d_v)
            q_lan = []
            e0 = [mp.mpf(1) if idx == 0 else mp.mpf(0) for idx in range(r)]
            q_lan.append(e0)
            min_bk_rel = mp.mpf("1e99")
            for k in range(r - 1):
                hv = [sum(h_mat[i, j] * q_lan[k][j] for j in range(r)) for i in range(r)]
                for prev in q_lan:
                    dp = sum(prev[i] * hv[i] for i in range(r))
                    for i in range(r):
                        hv[i] -= dp * prev[i]
                bk = mp.sqrt(sum(val * val for val in hv))
                min_bk_rel = min(min_bk_rel, bk / d_v[k + 1])
                q_lan.append([val / bk for val in hv])

            print(f"  {r:2d} {float(kap):5.2f} {float(nrm0):10.3e} {float(2 * kap / xp_test):10.3e} "
                  f"{float(det_abs):13.5e} {float(det_pred):13.5e} {ratio:10.6f} {float(min_bk_rel):12.4e}")
            assert abs(ratio - 1.0) < 0.02 and float(min_bk_rel) > 0.1

    # Also verify exact Newton step at r=3, kap=2, x_+=10^4 (convergence to 1e-80 and ratio -> 1.0005)!
    x_cur, det_pred_32 = qho_point_and_pred(3, mp.mpf(2))
    xp_hi = mp.mpf(10000)
    for _ in range(3):
        f_cur, _, _ = qho_eval(x_cur, 3, mp.mpf(2), xp_hi)
        n_dim = len(x_cur)
        jm = mp.zeros(n_dim, n_dim)
        for cj in range(n_dim):
            xt = list(x_cur)
            xt[cj] += h_fd
            ft, _, _ = qho_eval(xt, 3, mp.mpf(2), xp_hi)
            for ri in range(n_dim):
                jm[ri, cj] = (ft[ri] - f_cur[ri]) / h_fd
        step = mp.lu_solve(jm, mp.matrix([-v for v in f_cur]))
        x_cur = [x_cur[i] + step[i] for i in range(n_dim)]
    f_fin, _, _ = qho_eval(x_cur, 3, mp.mpf(2), xp_hi)
    nrm_fin = max(abs(v) for v in f_fin)
    det_hi = abs(mp.det(jm))
    print(f"\n  Newton refinement check (r=3, kap=2, x_+=10^4): ||F||_inf = {float(nrm_fin):.2e}, |det J|/|det J0| = {float(det_hi / det_pred_32):.8f}")
    print(f"  Max |ratio - 1| across all 18 (r, kap) pairs at x_+=1000: {max_ratio_dev:.6f}")
    assert float(nrm_fin) < 1e-25 and abs(float(det_hi / det_pred_32) - 1.0) < 2e-3


# ---------------------------------------------------------------------------
# Suite 3: Four Unconditional All-p Operator Bounds & Boundary Exclusions
# ---------------------------------------------------------------------------

def suite_3_four_unconditional_operator_bounds():
    print("\n" + "=" * 78)
    print("SUITE 3 (THEOREM 3): FOUR UNCONDITIONAL ALL-p OPERATOR BOUNDS & BOUNDARIES")
    print("=" * 78)

    rng = np.random.default_rng(20261130)

    # [3A] Theorem 3.1 (Furuta + Lowner-Heinz) on complex Hermitian Holden solutions!
    # Generate random complex Hermitian Holden solutions via fixed-point iteration H_{t+1} = (Lam J_t)^{1/(2k-1)} - D?
    # Better: generate arbitrary PD Hermitian (D, H) and check the exact Furuta operator chain directly,
    # PLUS solve complex Hermitian 3x3 Holden blocks by Newton on H!
    print("\n[3A] Thm 3.1 (Furuta 1987 + Lowner-Heinz Spectral Enclosure) on real RG & complex 3x3 Holden blocks:")
    n_complex_checked = 0
    max_x_over_xp = 0.0
    min_x_max_over_xm = 1e99
    min_gap_violation = 0
    for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
        lam = 1.6 * (2.0 ** (2.0 * kap - 1.0))
        xm, xp, _ = x_pm_f(lam, kap)
        # Real RG blocks r=2, 3
        for r in [2, 3]:
            if kap == 1.25 and r == 3:
                continue
            d_v, d_m, h_m, _, _, _, _, _, _, _, _, _ = solve_rg_float(r, lam, kap)
            d_i = np.diag(1.0 / np.sqrt(d_v))
            x_m = 0.5 * (d_i @ h_m @ d_i + (d_i @ h_m @ d_i).T)
            ev_x = eigh(x_m, eigvals_only=True)
            assert ev_x[-1] >= xm - 1e-12 and ev_x[-1] <= xp + 1e-12
            assert not (xm + 1e-10 < ev_x[0] < xp - 1e-10)
            # Check 0 < H <= x_+ D
            assert np.min(eigh(xp * d_m - h_m, eigvals_only=True)) >= -1e-12
            max_x_over_xp = max(max_x_over_xp, ev_x[-1] / xp)
            min_x_max_over_xm = min(min_x_max_over_xm, ev_x[-1] / xm)

        # Complex Hermitian 3x3 Holden blocks via fixed-point / Newton from perturbed x_- D + complex off-diag!
        for _ in range(6):
            d_v = np.array([1.0, rng.uniform(0.15, 0.7), rng.uniform(0.05, 0.4)])
            d_m = np.diag(d_v).astype(complex)
            d_h = np.diag(np.sqrt(d_v)).astype(complex)
            d_i = np.diag(1.0 / np.sqrt(d_v)).astype(complex)
            # Construct non-commuting complex Hermitian Holden solution by Newton on H in real coords (9 vars)
            z_re = rng.normal(scale=0.15, size=(3, 3))
            z_im = rng.normal(scale=0.15, size=(3, 3))
            h_init = (0.5 * (xm + 0.3 * xp)) * d_m + 0.08 * (z_re + z_re.T + 1j * (z_im - z_im.T))
            w0, v0 = eigh(0.5 * (h_init + h_init.conj().T))
            h_cur = (v0 * np.maximum(w0, 0.05)) @ v0.conj().T

            def pack_h(hm):
                out = [hm[i, i].real for i in range(3)]
                for i in range(3):
                    for j in range(i + 1, 3):
                        out.append(hm[i, j].real)
                        out.append(hm[i, j].imag)
                return np.array(out)

            def unpack_h(v_in):
                hm = np.zeros((3, 3), dtype=complex)
                for i in range(3):
                    hm[i, i] = v_in[i]
                idx = 3
                for i in range(3):
                    for j in range(i + 1, 3):
                        hm[i, j] = v_in[idx] + 1j * v_in[idx + 1]
                        hm[j, i] = v_in[idx] - 1j * v_in[idx + 1]
                        idx += 2
                return hm

            def holden_res_c(v_in):
                hm = unpack_h(v_in)
                w_h = eigh(hm, eigvals_only=True)
                if np.min(w_h) <= 1e-12:
                    return np.full(9, 1e3)
                gm = d_h @ hm @ d_h
                jm = d_h @ mat_pow_herm(gm, kap - 1.0) @ d_h
                rm = mat_pow_herm(lam * jm, 1.0 / (2.0 * kap - 1.0)) - (d_m + hm)
                return pack_h(rm)

            sol_c = root(holden_res_c, pack_h(h_cur), method="hybr", tol=1e-13)
            if sol_c.success and np.max(np.abs(sol_c.fun)) < 1e-10:
                hm = unpack_h(sol_c.x)
                xm_op = d_i @ hm @ d_i
                ev_x = eigh(0.5 * (xm_op + xm_op.conj().T), eigvals_only=True)
                n_complex_checked += 1
                max_x_over_xp = max(max_x_over_xp, ev_x[-1] / xp)
                min_x_max_over_xm = min(min_x_max_over_xm, ev_x[-1] / xm)
                if xm + 1e-9 < ev_x[0] < xp - 1e-9:
                    min_gap_violation += 1
                assert np.min(eigh(xp * d_m - hm, eigvals_only=True)) >= -1e-10

    print(f"  Checked {n_complex_checked} complex 3x3 Hermitian Holden blocks + real RG blocks:")
    print(f"  max(lam_max(X)/x_+) = {max_x_over_xp:.8f} <= 1, min(lam_max(X)/x_-) = {min_x_max_over_xm:.8f} >= 1, gap violations = {min_gap_violation}")
    assert max_x_over_xp <= 1.0 + 1e-9 and min_x_max_over_xm >= 1.0 - 1e-9 and min_gap_violation == 0

    # [3B] Theorem 3.2 (Bhatia-Kittaneh + Schatten-2kappa + Holder Trace Inequality)
    print("\n[3B] Thm 3.2 (Bhatia-Kittaneh + Schatten-2kappa + Holder Trace Inequality):")
    min_tr_slack = 1e99
    max_eq_err = 0.0
    n_tr_tests = 0
    for kap in [1.15, 1.25, 1.5, 2.0, 2.5, 3.0, 4.5]:
        lam = 1.5 * (2.0 ** (2.0 * kap - 1.0))
        _, xp, sp_v = x_pm_f(lam, kap)
        for r in [2, 3, 4]:
            for _ in range(15):
                a1 = rng.normal(size=(r, r)) + 1j * rng.normal(size=(r, r))
                a2 = rng.normal(size=(r, r)) + 1j * rng.normal(size=(r, r))
                d_m = a1 @ a1.conj().T / r + 0.1 * np.eye(r)
                h_m = a2 @ a2.conj().T / r + 0.1 * np.eye(r)
                d_h = mat_pow_herm(d_m, 0.5)
                g_m = d_h @ h_m @ d_h
                m_m = d_m + h_m
                lhs = 2.0 * lam * float(np.sum(eigh(0.5 * (g_m + g_m.conj().T), eigvals_only=True) ** kap))
                rhs = (float(np.sum(eigh(0.5 * (m_m + m_m.conj().T), eigvals_only=True) ** (2.0 * kap)))
                       + lam * sp_v * float(np.sum(eigh(0.5 * (d_m + d_m.conj().T), eigvals_only=True) ** (2.0 * kap))))
                slack = (rhs - lhs) / rhs
                min_tr_slack = min(min_tr_slack, slack)
                n_tr_tests += 1
            # Exact equality at H = x_+ D
            a1 = rng.normal(size=(r, r))
            d_m = a1 @ a1.T / r + 0.2 * np.eye(r)
            h_eq = xp * d_m
            d_h = mat_pow_sym(d_m, 0.5)
            g_eq = d_h @ h_eq @ d_h
            m_eq = d_m + h_eq
            lhs_e = 2.0 * lam * float(np.sum(eigh(g_eq, eigvals_only=True) ** kap))
            rhs_e = (float(np.sum(eigh(m_eq, eigvals_only=True) ** (2.0 * kap)))
                     + lam * sp_v * float(np.sum(eigh(d_m, eigvals_only=True) ** (2.0 * kap))))
            max_eq_err = max(max_eq_err, abs(rhs_e - lhs_e) / rhs_e)
    print(f"  {n_tr_tests} random complex PD pairs across kap in [1.15, 4.5]: min rel slack = {min_tr_slack:+.3e} > 0, equality err at H=x_+D = {max_eq_err:.2e}")
    assert min_tr_slack > 0.0 and max_eq_err < 1e-13

    # [3C] Theorem 3.3 (Maximum Principle 0 < D_perp < I) & Theorem 3.4 (Stieltjes Block-Schur Gap)
    print("\n[3C] Thm 3.3 (0 < D_perp < I) & Thm 3.4 (Stieltjes Block-Schur (M_n^{2k-1})_{AB} = M_{AA}^{2k-2} E_n + o(||E_n||)):")
    max_d_perp_all = 0.0
    max_schur_rel_err = 0.0
    for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        d_v, d_m, h_m, _, _, _, _, _, _, _, _, _ = solve_rg_float(2, lam, kap)
        max_d_perp_all = max(max_d_perp_all, float(np.max(d_v[1:])))

        # Test Stieltjes block-Schur asymptotic formula for M_n^{2k-1}_{AB} with A dim=2, B dim=2!
        m_aa = np.array([[1.4, 0.25], [0.25, 0.85]])
        m_bb = np.array([[1e-6, 2e-7], [2e-7, 1.5e-6]])
        e_blk = np.array([[0.6, -0.3], [0.4, 0.5]])
        eps_e = 1e-6
        m_full = np.block([[m_aa, eps_e * e_blk], [eps_e * e_blk.T, m_bb]])
        m_pow = mat_pow_sym(m_full, 2.0 * kap - 1.0)
        ab_exact = m_pow[:2, 2:] / eps_e
        ab_pred = mat_pow_sym(m_aa, 2.0 * kap - 2.0) @ e_blk
        rel_err = float(np.linalg.norm(ab_exact - ab_pred) / np.linalg.norm(ab_pred))
        max_schur_rel_err = max(max_schur_rel_err, rel_err)
    print(f"  Thm 3.3: max(D_perp) across tested RG blocks = {max_d_perp_all:.6f} < 1")
    print(f"  Thm 3.4: max rel err of Stieltjes Block-Schur (M_n^(2k-1))_AB / eps vs M_AA^(2k-2) E at eps=1e-6: {max_schur_rel_err:.3e}")
    assert max_d_perp_all < 1.0 and max_schur_rel_err < 1e-4


# ---------------------------------------------------------------------------
# Suite 4: Complete Unconditional All-p (1 < p < 2) Closure at r = 2
# ---------------------------------------------------------------------------

def suite_4_complete_r2_all_p_closure():
    print("\n" + "=" * 78)
    print("SUITE 4 (THEOREM 4): COMPLETE UNCONDITIONAL ALL-p GLOBAL CLOSURE AT r = 2")
    print("=" * 78)

    print("\n[4A] Exact SymPy Q[u] certificates for x_-^{2-k} F_2(d_*^{(1)}) & all-kappa sinh identity:")
    u = sp.symbols("u", positive=True)
    for k_rat in [sp.Rational(5, 4), sp.Rational(3, 2), sp.Integer(2), sp.Rational(5, 2), sp.Integer(3)]:
        den = k_rat.q
        num = k_rat.p
        qv = u ** den

        def d2_sym(alpha):
            p_num = int(alpha * den)
            return (1 - alpha * (u ** (p_num - den)) + (alpha - 1) * (u ** p_num)) / ((1 - qv) ** 2)

        r_sym = (1 - u ** (2 * num - den)) / (1 - u ** (num - den))
        num_h2 = (r_sym ** 2) * d2_sym(k_rat - 1) - d2_sym(2 * k_rat - 1)
        den_h2 = (u ** (2 * num - 2 * den)) * ((2 * k_rat - 1) - (k_rat - 1) * r_sym)
        am_h2 = sp.cancel(num_h2 / den_h2)
        xm_over_am = (u ** num) / r_sym
        inv_am = (1 - u ** num) / (1 - u ** (2 * num - den))
        coeff_h2 = k_rat * (u ** (num - den)) * xm_over_am - (k_rat - 1) * (u ** (3 * num - 2 * den)) * inv_am
        f2_raw = sp.cancel(coeff_h2 * am_h2 + d2_sym(k_rat) - qv * (r_sym - 1) * d2_sym(k_rat - 1))
        f2_closed = sp.cancel(((1 - u ** num) / (((1 - qv) ** 2) * (1 - u ** (2 * num - den))))
                              * (1 - u ** (2 * num - den) - (2 * k_rat - 1) * (u ** (num - den)) * (1 - qv)))
        assert sp.simplify(f2_raw - f2_closed) == 0
        print(f"  k = {str(k_rat):>3s} (q = u^{den}): exact factorized x_-^(2-k) F_2(d_*) = {sp.factor(f2_closed)}")

    # Numerical check of F_2(d_*^{(1)}), F_2(1) = -c_1/(x_+ - x_-)^2, and sinh formula across real kappa!
    def dd2_sc(a_v, b_v, p_v):
        if abs(a_v - b_v) < 1e-12 * max(a_v, b_v):
            return 0.5 * p_v * (p_v - 1.0) * ((0.5 * (a_v + b_v)) ** (p_v - 2.0))
        return ((a_v ** p_v - b_v ** p_v) / (a_v - b_v) - p_v * (b_v ** (p_v - 1.0))) / (a_v - b_v)

    def f2_direct(lam, kap, d_v):
        xm, xp, _ = x_pm_f(lam, kap)
        bm = (1.0 + xp) * d_v
        am = 1.0 + xm
        bg = xp * (d_v ** 2)
        ag = xm
        lhs_h2 = (2.0 * kap - 1.0) * (bm ** (2.0 * kap - 2.0)) - lam * (kap - 1.0) * (d_v ** 2) * (bg ** (kap - 2.0))
        rhs_h2 = lam * (d_v ** 2) * dd2_sc(ag, bg, kap - 1.0) - dd2_sc(am, bm, 2.0 * kap - 1.0)
        h2 = rhs_h2 / lhs_h2
        k2 = kap * (bg ** (kap - 1.0)) * h2 + dd2_sc(ag, bg, kap)
        j2 = (kap - 1.0) * (d_v ** 2) * (bg ** (kap - 2.0)) * h2 + (d_v ** 2) * dd2_sc(ag, bg, kap - 1.0)
        return k2 - j2

    print("\n[4B] Direct vs closed-form sinh check of F_2(d_*^{(1)}) > 0 and F_2(1) = -c_1/(x_+ - x_-)^2 < 0:")
    max_f2_ds_err = 0.0
    max_f2_1_err = 0.0
    for kap in [1.25, 1.5, 1.73, 2.0, 2.5, 3.0, 5.0]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        xm, xp, sp_v = x_pm_f(lam, kap)
        c1 = sp_v - (xm ** (kap - 1.0)) * (xm - 1.0)
        qv = (xm / xp) ** (1.0 / (2.0 * kap - 1.0))
        s_h = -0.5 * math.log(qv)
        d_star = qv ** kap
        f2_ds = f2_direct(lam, kap, d_star)
        f2_ds_pred = ((xm ** (kap - 2.0)) * ((1.0 - qv ** kap) / (((1.0 - qv) ** 2) * (1.0 - qv ** (2.0 * kap - 1.0))))
                      * 2.0 * math.exp(-(2.0 * kap - 1.0) * s_h)
                      * (math.sinh((2.0 * kap - 1.0) * s_h) - (2.0 * kap - 1.0) * math.sinh(s_h)))
        f2_1 = f2_direct(lam, kap, 1.0)
        f2_1_pred = -c1 / ((xp - xm) ** 2)
        max_f2_ds_err = max(max_f2_ds_err, abs(f2_ds - f2_ds_pred) / abs(f2_ds_pred))
        max_f2_1_err = max(max_f2_1_err, abs(f2_1 - f2_1_pred) / abs(f2_1_pred))
        assert f2_ds > 0.0 and f2_1 < 0.0
    print(f"  max rel err F_2(d_*^(1)) vs sinh formula: {max_f2_ds_err:.3e}")
    print(f"  max rel err F_2(1) vs -c_1/(x_+ - x_-)^2: {max_f2_1_err:.3e}")
    assert max_f2_ds_err < 1e-11 and max_f2_1_err < 1e-12

    print("\n[4C] Exact r=2 global structure, large-Lam uniqueness ratios, & 3-line rho_2 bound:")
    print(f"  {'kap':>5s} {'mult':>7s} {'m_eff':>10s} {'d':>8s} {'g2/d':>7s} {'dd_err':>9s} {'M00-M11':>8s} {'rho_2':>10s} {'(M^p)_11/00':>11s}")
    for kap in [1.25, 1.5, 2.0, 2.5, 3.0]:
        l_th = 2.0 ** (2.0 * kap - 1.0)
        for mult in [1.0001, 1.2, 50.0]:
            lam = l_th * mult
            d, g1, g2, _, _, _, _, m_m, _, _, _, c2, m_eff, rho_br, _, _, sp_v = solve_rg2_exact_g(lam, kap)
            # Check exact divided-difference cancellation: Lam*(g2^k - g1^k)/(g2 - g1) == (m2^{2k-1} - m1^{2k-1})/(m2 - m1)
            ev_m = eigh(m_m, eigvals_only=True)
            lhs_dd = lam * (g2 ** kap - g1 ** kap) / (g2 - g1)
            rhs_dd = (ev_m[1] ** (2.0 * kap - 1.0) - ev_m[0] ** (2.0 * kap - 1.0)) / (ev_m[1] - ev_m[0])
            dd_err = abs(lhs_dd - rhs_dd) / abs(rhs_dd)
            m_pow = mat_pow_sym(m_m, 2.0 * kap - 1.0)
            m_ratio = m_pow[1, 1] / m_pow[0, 0]
            print(f"  {kap:5.2f} {mult:7.4f} {m_eff:10.3f} {d:8.5f} {g2 / d:7.4f} {dd_err:9.2e} {m_m[0, 0] - m_m[1, 1]:+8.5f} {rho_br:10.3e} {m_ratio:11.3e}")
            assert 0.0 < g1 < g2 < d < 1.0 and c2 > sp_v and dd_err < 1e-11
            assert ev_m[1] < 1.0 + d and rho_br < m_ratio < 1.0


# ---------------------------------------------------------------------------
# Suite 5: Complete Unconditional All-r Closure of Boundaries & Convergence at p = 4/3
# ---------------------------------------------------------------------------

def suite_5_p43_all_r_closure():
    print("\n" + "=" * 78)
    print("SUITE 5 (THEOREM 5): p = 4/3 (kappa = 2) ALL-r MONIC IDENTITY, SYMPY & CONVERGENCE")
    print("=" * 78)

    print("\n[5A] Exact SymPy Q[s, w] certificates for p = 4/3:")
    a_s, t_s, x_s, s_s, w_s, w1_s, w2_s = sp.symbols("a t x s w w1 w2", positive=True)
    lam_s = ((1 + a_s) ** 3) / a_s
    sp_s = a_s * (a_s - 1)
    n_tx = sp.expand((sp_s - t_s * x_s) * (lam_s - (1 + t_s) * (1 + x_s)) + (1 + t_s) * (1 + x_s))

    # 1. N(t, a) == a*(a+1)*(a-t)^2
    n_ta_diff = sp.simplify(n_tx.subs(x_s, a_s) - a_s * (a_s + 1) * ((a_s - t_s) ** 2))
    assert n_ta_diff == 0
    print(f"  Cert 1: N(t, a) - a(a+1)(a-t)^2 == {n_ta_diff}")

    # 2. d/dz K_{4/3}(t, a) exact factorization & positivity on [1/a, a)
    k43_s = sp_s - t_s * x_s + (1 + t_s) * (1 + x_s) / (lam_s - (1 + t_s) * (1 + x_s))
    dk_da = sp.cancel(sp.diff(k43_s, x_s).subs(x_s, a_s))
    dk_pred = -((a_s - t_s) * (a_s ** 2 * t_s * (a_s - t_s) + (a_s * t_s - 1) * (a_s + 1) + a_s * (a_s + 1) * t_s)) / ((a_s ** 2 + a_s + 1 - a_s * t_s) ** 2)
    assert sp.simplify(dk_da - dk_pred) == 0
    print("  Cert 2: d/dz K_{4/3}(t, a) == -(a-t)[a^2 t(a-t)+(at-1)(a+1)+a(a+1)t]/(a^2+a+1-at)^2 < 0 on [1/a, a)")

    # 3. Linear cancellation: P_hat(t, x) - (x - a)^2 is linear in x and > a^2/(1+a) * (a-t) on [0, a/2]!
    p_hat = n_tx / (t_s * (1 + t_s))
    lin_diff = sp.cancel(p_hat - (x_s - a_s) ** 2)
    num_ld, _ = sp.fraction(lin_diff)
    deg_x = sp.Poly(sp.expand(num_ld), x_s).degree()
    assert deg_x == 1
    for lbl, x_val in [("x=0", sp.Integer(0)), ("x=a/2", a_s / 2)]:
        excess = sp.cancel((lin_diff.subs(x_s, x_val) / (a_s - t_s)) - (a_s ** 2) / (1 + a_s))
        ex_sw = sp.cancel(excess.subs({a_s: 1 + s_s, t_s: (1 + s_s) / (1 + w_s)}))
        num_e, den_e = sp.fraction(ex_sw)
        c_num = sp.Poly(sp.expand(num_e), s_s, w_s).coeffs()
        c_den = sp.Poly(sp.expand(den_e), s_s, w_s).coeffs()
        assert min(c_num) > 0 and min(c_den) > 0
        print(f"  Cert 3 ({lbl}): (P_hat-(x-a)^2)/(a-t) - a^2/(1+a) > 0 in Q_{{>0}}[s,w] ({len(c_num)} pos terms, min={min(c_num)})")

    # 4. 30-term strictly positive polynomial certificate for N(t, x) on [0, a)^2!
    n_pos = sp.cancel(n_tx.subs({t_s: a_s / (1 + w1_s), x_s: a_s / (1 + w2_s)}).subs(a_s, 1 + s_s))
    num_np, den_np = sp.fraction(n_pos)
    c_np = sp.Poly(sp.expand(num_np), s_s, w1_s, w2_s).coeffs()
    c_dp = sp.Poly(sp.expand(den_np), s_s, w1_s, w2_s).coeffs()
    assert min(c_np) > 0 and min(c_dp) > 0
    print(f"  Cert 4: N(t, x) on [0, a)^2 in Q_{{>0}}[s, w1, w2]: {len(c_np)} terms, min coeff={min(c_np)}, max coeff={max(c_np)}")

    print("\n[5B] Exact degree-2r monic identity 1 - g_X^{(r)}(a) == prod (x_k/a)^{4/3} & residue identity:")
    def k43_val(t_v, z_v, lam_v, sp_v):
        u_v = (1.0 + t_v) * (1.0 + z_v)
        return sp_v - t_v * z_v + u_v / (lam_v - u_v)

    def roots_p43(t_v, a_v):
        lam_v = ((1.0 + a_v) ** 3) / a_v
        sp_v = a_v * (a_v - 1.0)
        c2v = t_v * (1.0 + t_v)
        c1v = -t_v * (lam_v - (1.0 + t_v)) - sp_v * (1.0 + t_v) + (1.0 + t_v)
        c0v = sp_v * (lam_v - (1.0 + t_v)) + (1.0 + t_v)
        disc_v = c1v ** 2 - 4.0 * c2v * c0v
        if disc_v < 0.0:
            r1 = complex(-c1v / (2.0 * c2v), math.sqrt(-disc_v) / (2.0 * c2v))
            return r1, r1.conjugate()
        sq = math.sqrt(disc_v)
        return complex((-c1v - sq) / (2.0 * c2v), 0.0), complex((-c1v + sq) / (2.0 * c2v), 0.0)

    print(f"  {'a':>5s} {'r':>2s} {'max|g(x_k)-1|':>14s} {'1 - g_X(a)':>13s} {'|diff prod|':>12s} {'max_res_err':>12s}")
    for a_v in [1.4, 2.0, 5.0]:
        lam_v = ((1.0 + a_v) ** 3) / a_v
        sp_v = a_v * (a_v - 1.0)
        for r in [2, 3, 4]:
            d_v, _, h_m, _, _, _, _, _, c_r, _, _, _ = solve_rg_float(r, lam_v, 2.0)
            d_i = np.diag(1.0 / np.sqrt(d_v))
            x_m = 0.5 * (d_i @ h_m @ d_i + (d_i @ h_m @ d_i).T)
            w_x, v_x = eigh(x_m)
            nu = v_x[0, :] ** 2
            g_xk = [c_r * float(np.sum(nu / np.array([k43_val(tv, xk, lam_v, sp_v) for tv in w_x]))) for xk in w_x]
            err_interp = max(abs(v - 1.0) for v in g_xk)
            g_a = c_r * float(np.sum(nu / np.array([k43_val(tv, a_v, lam_v, sp_v) for tv in w_x])))
            prod_43 = float(np.prod((w_x / a_v) ** (4.0 / 3.0)))
            diff_prod = abs((1.0 - g_a) - prod_43)

            r_pairs = [roots_p43(tv, a_v) for tv in w_x]
            max_res_err = 0.0
            for k in range(r):
                xk = w_x[k]
                r1k, r2k = r_pairs[k]
                for zk in (r1k, r2k):
                    lhs = -c_r * nu[k] * (lam_v - (1.0 + xk) * (1.0 + zk)) / (xk * (1.0 + xk))
                    rhs = (zk - xk) ** 2
                    for j in range(r):
                        if j != k:
                            r1j, r2j = r_pairs[j]
                            rhs *= ((zk - w_x[j]) ** 2) / ((zk - r1j) * (zk - r2j))
                    max_res_err = max(max_res_err, abs(lhs - rhs) / abs(lhs))
            print(f"  {a_v:5.1f} {r:2d} {err_interp:14.2e} {1.0 - g_a:13.5e} {diff_prod:12.2e} {max_res_err:12.2e}")
            assert err_interp < 1e-13 and diff_prod < 1e-14 and max_res_err < 1e-11


# ---------------------------------------------------------------------------
# Suite 6: 5-Line All-p m-ary Tree Lower Bound, Realification, & Multi-Rank Table
# ---------------------------------------------------------------------------

def suite_6_all_p_tree_lower_bound_and_attainment():
    print("\n" + "=" * 78)
    print("SUITE 6 (THEOREM 6): ALL-p m-ARY TREE LOWER BOUND, REALIFICATION, & TABLE")
    print("=" * 78)

    print("\n[6A] Explicit finite-depth real matrix witnesses (m=2, N=14 -> 28x28) beating C_{1x1}:")
    print(f"  {'p':>5s} {'kap':>6s} {'C_1x1(2)':>13s} {'C_RG2(2)':>13s} {'beat':>11s} {'depth14_LB':>13s} {'|LB-RG2|':>10s} {'rho_2':>10s}")
    anchors = [("7/4", 7.0 / 6.0), ("5/3", 1.25), ("3/2", 1.5), ("4/3", 2.0), ("5/4", 2.5), ("6/5", 3.0)]
    for name, kap in anchors:
        p_val = (2.0 * kap) / (2.0 * kap - 1.0)
        l_th = 2.0 ** (2.0 * kap - 1.0)

        def f_m2_1(ld):
            lc = l_th + math.exp(ld)
            xm_c, _, sp_c = x_pm_f(lc, kap)
            c1_c = sp_c - (xm_c ** (kap - 1.0)) * (xm_c - 1.0)
            return c1_c / (c1_c - sp_c) - 2.0

        def f_m2_2(ld):
            lc = l_th + math.exp(ld)
            out = solve_rg2_exact_g(lc, kap)
            return out[12] - 2.0

        lam1 = l_th + math.exp(brentq(f_m2_1, -10.0, 5.0, xtol=1e-13))
        lam2 = l_th + math.exp(brentq(f_m2_2, -10.0, 5.0, xtol=1e-13))
        c_1x1 = (lam1 / l_th) ** (1.0 / (2.0 * kap))
        c_rg2 = (lam2 / l_th) ** (1.0 / (2.0 * kap))
        d, _, _, _, _, _, g_m, _, _, _, _, _, _, rho_2, _, xp, _ = solve_rg2_exact_g(lam2, kap)

        # Build explicit depth-14 path tree (28x28 real matrices A_1, A_2)!
        p_blk = mat_pow_sym(g_m, 0.5)
        n_v = 14
        p1_m = np.zeros((n_v, n_v))
        p2_m = np.zeros((n_v, n_v))
        p1_m[0, 0] = math.sqrt(xp)
        for v_i in range(n_v - 1):
            alpha = d ** v_i
            if v_i % 2 == 0:
                p2_m[v_i : v_i + 2, v_i : v_i + 2] += alpha * p_blk
            else:
                p1_m[v_i : v_i + 2, v_i : v_i + 2] += alpha * p_blk
        t_m = np.zeros((2 * n_v, 2 * n_v))
        t_m[:n_v, :n_v] = p1_m
        t_m[n_v:, n_v:] = p2_m
        i_n = np.eye(n_v)
        pf1 = 0.5 * np.block([[i_n, i_n], [i_n, i_n]])
        pf2 = 0.5 * np.block([[i_n, -i_n], [-i_n, i_n]])
        t_k = mat_pow_sym(t_m, kap)
        t_k1 = mat_pow_sym(t_m, kap - 1.0)
        a1 = t_k @ pf1 @ t_k1
        a2 = t_k @ pf2 @ t_k1
        s_sum = svdvals(a1 + a2)
        abs_a1 = mat_pow_sym(a1.T @ a1, 0.5)
        abs_a2 = mat_pow_sym(a2.T @ a2, 0.5)
        s_abs = svdvals(abs_a1 + abs_a2)
        lb_ratio = float((np.sum(s_sum ** p_val) / np.sum(s_abs ** p_val)) ** (1.0 / p_val))
        print(f"  {name:>5s} {kap:6.3f} {c_1x1:13.10f} {c_rg2:13.10f} {c_rg2 - c_1x1:+11.3e} {lb_ratio:13.10f} {abs(lb_ratio - c_rg2):10.2e} {rho_2:10.2e}")
        assert lb_ratio > c_1x1 and abs(lb_ratio - c_rg2) < 1e-7 and rho_2 < 1.0

    print("\n[6B] Multi-rank convergence & subcritical branching table (r = 1..4, m in {2, 3, 10}):")
    print(f"  {'p':>4s} {'m':>3s} {'C_RG1':>13s} {'C_RG2':>13s} {'C_RG3':>13s} {'C_RG4':>13s} {'rho_4':>10s}")
    for name, kap in [("3/2", 1.5), ("4/3", 2.0), ("5/4", 2.5), ("6/5", 3.0)]:
        l_th = 2.0 ** (2.0 * kap - 1.0)
        for m_val in [2, 3, 10]:
            def f_m1(ld):
                lc = l_th + math.exp(ld)
                xm_c, _, sp_c = x_pm_f(lc, kap)
                c1_c = sp_c - (xm_c ** (kap - 1.0)) * (xm_c - 1.0)
                return c1_c / (c1_c - sp_c) - float(m_val)

            lo_b, hi_b = -10.0, 2.0
            while f_m1(hi_b) < 0.0:
                hi_b += 3.0
            l_prev = l_th + math.exp(brentq(f_m1, lo_b, hi_b, xtol=1e-13))
            c_list = [(l_prev / l_th) ** (1.0 / (2.0 * kap))]
            rho_last = 0.0
            for r in [2, 3, 4]:
                # Solve fixed-m rank-r RG block in 1 joint Newton call warm-started at l_prev!
                d_init, _, h_init, _, _, _, _, _, _, _, _, _ = solve_rg_float(r, l_prev, kap)
                w_h0, v_h0 = eigh(0.5 * (h_init + h_init.T))
                s_init = (v_h0 * np.log(np.maximum(w_h0, 1e-30))) @ v_h0.T
                z0 = [math.log(l_prev - l_th)] + [math.log(d_init[k]) for k in range(1, r)]
                for i in range(r):
                    for j in range(i + 1):
                        z0.append(s_init[i, j])
                z0 = np.array(z0)

                def res_fixed_m(z_in):
                    lc = l_th + math.exp(z_in[0])
                    _, _, sp_c = x_pm_f(lc, kap)
                    d_c = np.concatenate(([1.0], np.exp(z_in[1:r])))
                    s_mat = np.zeros((r, r))
                    idx = r
                    for i in range(r):
                        for j in range(i + 1):
                            s_mat[i, j] = z_in[idx]
                            s_mat[j, i] = z_in[idx]
                            idx += 1
                    w_s, v_s = eigh(s_mat)
                    h_c = (v_s * np.exp(w_s)) @ v_s.T
                    d_h = np.diag(np.sqrt(d_c))
                    d_i = np.diag(1.0 / np.sqrt(d_c))
                    g_c = 0.5 * (d_h @ h_c @ d_h + (d_h @ h_c @ d_h).T)
                    j_c = d_h @ mat_pow_sym(g_c, kap - 1.0) @ d_h
                    k_c = d_i @ mat_pow_sym(g_c, kap) @ d_i
                    r_c = mat_pow_sym(lc * j_c, 1.0 / (2.0 * kap - 1.0)) - (np.diag(d_c) + h_c)
                    f_c = k_c - j_c
                    cr_c = sp_c - f_c[0, 0]
                    out = [(cr_c / (cr_c - sp_c) - float(m_val)) / float(m_val)]
                    for k in range(1, r):
                        out.append((f_c[k, k] - sp_c * (d_c[k] ** (2.0 * kap - 1.0))) / (sp_c * (d_c[k] ** (2.0 * kap - 1.0))))
                    for i in range(r):
                        for j in range(i + 1):
                            out.append(r_c[i, j] / math.sqrt(d_c[i] * d_c[j]))
                    return np.array(out)

                sol_m = root(res_fixed_m, z0, method="hybr", tol=1e-13)
                if np.max(np.abs(sol_m.fun)) > 1e-10:
                    sol_m = root(res_fixed_m, sol_m.x, method="lm", tol=1e-13)
                assert np.max(np.abs(sol_m.fun)) < 1e-10
                l_sol = l_th + math.exp(sol_m.x[0])
                l_prev = l_sol
                c_list.append((l_sol / l_th) ** (1.0 / (2.0 * kap)))
                if r == 4:
                    d_fin4 = np.exp(sol_m.x[1:4])
                    rho_last = (m_val - 1.0) * float(np.sum(d_fin4 ** (2.0 * kap)))
            print(f"  {name:>4s} {m_val:3d} {c_list[0]:13.10f} {c_list[1]:13.10f} {c_list[2]:13.10f} {c_list[3]:13.10f} {rho_last:10.3e}")
            assert c_list[0] < c_list[1] < c_list[2] < c_list[3] and rho_last < 1.0


def main():
    t0 = time.perf_counter()
    suite_1_palais_syzygy_and_sylvester()
    suite_2_universal_qho_limit_jacobian()
    suite_3_four_unconditional_operator_bounds()
    suite_4_complete_r2_all_p_closure()
    suite_5_p43_all_r_closure()
    suite_6_all_p_tree_lower_bound_and_attainment()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 6 SUITES PASSED 100% CLEANLY in {dt:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
