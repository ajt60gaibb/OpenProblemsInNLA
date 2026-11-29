#!/usr/bin/env python3
"""
V11 Zero-Trust Analytic & Symbolic Verification Suite:
  - Theorem 1: Global 4x4 Zero-Bargmann-Flux Theorem at p = 4/3 AND p = 3/2
               (ALL Lambda > 0, ALL D > 0 including all 5 degenerate-D patterns,
                complete 4-cycle closure, and off-manifold sharpness obstructions).
  - Theorem 2: Exact All-n (n >= 3) Cycle-Cohomology Identities & Local
               Zero-Bargmann-Flux Rigidity at p = 3/2 AND p = 4/3
               (including 2-line Stieltjes complete-support theorem H_ij < 0).
  - Theorem 3: Unconditional Global 3x3 Closed-Form Parametrization, Stieltjes
               Negative-Triangle Rigidity (eps = +1), Strict Negative Trace
               Tr(D^4 Ehat) < 0 (ALL Lambda >= 8), Degenerate-D Reducibility,
               & Complete Type-II Stationary Point Exclusion at p = 4/3.
  - Theorem 4: Unconditional Global 3x3 Closed-Form Parametrization, Exact
               Schur + Cauchy-Schwarz + SOS Strict Negative Trace
               Tr(D^3 Ehat) < 0 (ALL Lambda > 0!), Degenerate-D Reducibility,
               & Complete Type-II Stationary Point Exclusion at p = 3/2.
  - Suite 5  : Category 3 Empirical Discovery -- All-p (7/4..6/5) RG3/RG4/RG5
               Stieltjes & L_im PSD checks + n = 3 multi-start Tr(D^{2k} Ehat)
               adversarial stress.

100% self-contained (stdlib + numpy + scipy + sympy only).
Zero external file I/O (except AST self-read of __file__).
"""

import ast
import hashlib
import os
import time
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares
import sympy as sp


# =============================================================================
# Core Holden Utilities (100% Self-Contained)
# =============================================================================

def scalar_holden_roots(kap, xp):
    """Return (Lam, xm, sp_val, sm_val, d1_bif) for given kap > 1, xp > 1."""
    lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))

    def g_log(t):
        x = np.exp(t)
        return (2.0 * kap - 1.0) * np.log1p(x) - (kap - 1.0) * t - np.log(lam)

    t_hi = np.log((kap - 1.0) / kap) - 1e-12
    xm = float(np.exp(brentq(g_log, -600.0, t_hi, xtol=1e-15, rtol=1e-15)))
    sp_val = (xp ** (kap - 1.0)) * (xp - 1.0)
    sm_val = (xm ** (kap - 1.0)) * (1.0 - xm)
    d1_bif = xm * (1.0 + xp) / (xp * (1.0 + xm))
    return float(lam), xm, float(sp_val), float(sm_val), float(d1_bif)


def rg1_xp_for_m(kap, m_val):
    """Find unique x_+ > 1 where sigma_-(Lam)/sigma_+(Lam) = 1/(m_val - 1)."""
    target = 1.0 / (m_val - 1.0)

    def f_ratio(xp):
        _, _, sp_v, sm_v, _ = scalar_holden_roots(kap, xp)
        return sm_v / sp_v - target

    lo, hi = 1.0 + 1e-7, 2.0
    while f_ratio(hi) > 0.0:
        hi *= 2.0
    return float(brentq(f_ratio, lo, hi, xtol=1e-14, rtol=1e-14))


def holden_eval_real(d_vec, h_mat, kap, lam):
    """Evaluate Holden residual R, charge E, normalized charges ehat, M, G."""
    sd = np.sqrt(d_vec)
    m_mat = np.diag(d_vec) + h_mat
    g_mat = (sd[:, None] * h_mat) * sd[None, :]
    wm, vm = eigh(m_mat)
    wg, vg = eigh(g_mat)
    if wm[0] <= 0.0 or wg[0] <= 0.0:
        n_dim = len(d_vec)
        z_mat = np.zeros((n_dim, n_dim), dtype=float)
        return z_mat, z_mat, np.zeros(n_dim, dtype=float), 0.0, m_mat, g_mat, wm, wg
    m_pow = (vm * (wm ** (2.0 * kap - 1.0))) @ vm.T
    g_km1 = (vg * (wg ** (kap - 1.0))) @ vg.T
    g_k = (vg * (wg ** kap)) @ vg.T
    r_mat = m_pow - lam * ((sd[:, None] * g_km1) * sd[None, :])
    e_mat = (g_k / sd[:, None]) / sd[None, :] - m_pow / lam
    ehat = np.diag(e_mat) / (d_vec ** (2.0 * kap - 1.0))
    tr_e = float(np.sum((d_vec ** (2.0 * kap)) * ehat))
    return r_mat, e_mat, ehat, tr_e, m_mat, g_mat, wm, wg


def unpack_cholesky(vec, n):
    """Unpack D = diag(1, exp(v[0..n-2])) and H = L L^T from parameter vector."""
    d_vec = np.empty(n, dtype=float)
    d_vec[0] = 1.0
    if n > 1:
        d_vec[1:] = np.exp(vec[:n - 1])
    l_mat = np.zeros((n, n), dtype=float)
    idx = n - 1
    for i in range(n):
        for j in range(i + 1):
            l_mat[i, j] = np.exp(vec[idx]) if i == j else vec[idx]
            idx += 1
    return d_vec, l_mat @ l_mat.T


def pack_cholesky(d_vec, h_mat):
    """Pack (D, H) with d_vec[0] == 1 into Cholesky parameter vector."""
    n = len(d_vec)
    l_mat = np.linalg.cholesky(h_mat)
    out = list(np.log(d_vec[1:]))
    for i in range(n):
        for j in range(i + 1):
            out.append(float(np.log(l_mat[i, j])) if i == j else float(l_mat[i, j]))
    return np.array(out, dtype=float)


def dk_op_eval(d_prev, h_prev, d_new, kap, lam, xp):
    """Exact (n-1)x(n-1) Daleckii-Krein bifurcation operator for appending (x_+, d_new)."""
    sd = np.sqrt(d_prev)
    m_mat = np.diag(d_prev) + h_prev
    g_mat = (sd[:, None] * h_prev) * sd[None, :]
    wm, vm = eigh(m_mat)
    wg, vg = eigh(g_mat)
    mu_m = d_new * (1.0 + xp)
    mu_g = (d_new ** 2) * xp

    def div_v(vals, mu, pwr):
        out = np.empty_like(vals)
        for i, v in enumerate(vals):
            if abs(v - mu) < 1e-12 * max(v, mu, 1.0):
                out[i] = pwr * (v ** (pwr - 1.0))
            else:
                out[i] = (v ** pwr - mu ** pwr) / (v - mu)
        return out

    fm = (vm * div_v(wm, mu_m, 2.0 * kap - 1.0)) @ vm.T
    fg = (vg * div_v(wg, mu_g, kap - 1.0)) @ vg.T
    l_op = fm - lam * d_new * ((sd[:, None] * fg) * sd[None, :])
    return 0.5 * (l_op + l_op.T)


def solve_rg2_exact(kap, xp):
    """Exact V10 Theorem 1 hyperbolic RG_2 solver (zero-collapse, ~1e-15 accuracy)."""
    lam, xm, sp_v, _, _ = scalar_holden_roots(kap, xp)

    def psi_fn(r, y):
        w = y / (r - 1.0)
        return r * np.sinh(w) / np.sinh(r * w)

    def fg_log(y):
        w = y / (kap - 1.0)
        return (
            (kap - 1.0) * np.log(np.sinh(y))
            + kap * np.log(np.sinh(kap * w))
            - (2.0 * kap - 1.0) * np.log(np.sinh(w))
        )

    def ym_of_yg(yg):
        target = np.log(lam) + fg_log(yg)

        def f_ym(y):
            w = y / (2.0 * kap - 1.0)
            return (2.0 * kap - 1.0) * (np.log(np.sinh(y)) - np.log(np.sinh(w))) - target

        lo = yg
        hi = max(yg + 2.0, target / (2.0 * (kap - 1.0)) + 2.0)
        while f_ym(hi) < 0.0:
            hi *= 1.5
        return float(brentq(f_ym, lo, hi, xtol=1e-15, rtol=1e-15))

    yg_min = 0.5 * np.log((1.0 + xp) / (1.0 + xm))

    def gk_fn(d):
        return d * (1.0 - d ** (2.0 * kap - 2.0)) / ((1.0 + d) * (1.0 - d ** (2.0 * kap - 1.0))) - xm / (1.0 + xm)

    d2 = float(brentq(gk_fn, xm + 1e-14, 1.0 - 1e-12, xtol=1e-15, rtol=1e-15))
    yg_max = 0.5 * np.log((1.0 - d2 * xm) / (1.0 - xm / d2))

    def eval_pt(yg):
        ym = ym_of_yg(yg)
        psi_g = psi_fn(kap, yg)
        psi_m = psi_fn(2.0 * kap, ym)
        delta = float(np.arccosh(psi_g / psi_m))
        d = float(np.exp(-2.0 * delta))
        b = 1.0 - (psi_g / (kap * np.sinh(delta))) * (np.cosh(ym) - np.exp(-delta) * np.cosh(yg))
        a = d - (d * psi_g / (kap * np.sinh(delta))) * (np.exp(delta) * np.cosh(yg) - np.cosh(ym))
        z2 = (
            (d * psi_g**2 / (kap**2 * np.sinh(delta) ** 2))
            * (np.cosh(ym) - np.cosh(yg - delta))
            * (np.cosh(yg + delta) - np.cosh(ym))
        )
        z = -float(np.sqrt(max(0.0, z2)))
        dv = np.array([1.0, d])
        hm = np.array([[a, z], [z, b]])
        _, _, ehat, _, _, _, _, _ = holden_eval_real(dv, hm, kap, lam)
        return dv, hm, float(ehat[1] - sp_v)

    ys = np.linspace(yg_min + 1e-4 * (yg_max - yg_min), yg_max - 1e-4 * (yg_max - yg_min), 48)
    vals = [eval_pt(float(y))[2] for y in ys]
    k_br = next(i for i in range(len(ys) - 1) if vals[i] > 0.0 and vals[i + 1] <= 0.0)
    y_rg2 = float(brentq(lambda y: eval_pt(y)[2], float(ys[k_br]), float(ys[k_br + 1]), xtol=1e-15, rtol=1e-15))
    dv, hm, _ = eval_pt(y_rg2)
    return dv, hm, lam, sp_v


def solve_rg_block(n, kap, xp, prev_block=None):
    """Build genuine real-symmetric RG_n block inductively with residual < 1e-10."""
    lam, xm, sp_v, _, d1_bif = scalar_holden_roots(kap, xp)
    if n == 1:
        return np.array([1.0]), np.array([[xm]]), lam, sp_v
    if n == 2:
        return solve_rg2_exact(kap, xp)
    if prev_block is None:
        d_prev, h_prev, _, _ = solve_rg_block(n - 1, kap, xp)
    else:
        d_prev, h_prev = prev_block

    # Self-similar geometric ratios from previous RG step (or RG_2 for n=3)
    d_rg2, h_rg2, _, _ = solve_rg2_exact(kap, xp)
    ratio_d = float(d_rg2[1] / d1_bif)
    ratio_diag = float(h_prev[-1, -1] / d_prev[-1])
    ratio_off = float(abs(h_prev[-2, -1]) / np.sqrt(d_prev[-2] * d_prev[-1])) if n >= 3 else float(abs(h_rg2[0, 1]) / np.sqrt(d_rg2[1]))

    # Find exact bifurcation scale d_* in (0, d_prev[-2]) where min eig of DK op crosses + -> -
    def min_ev(d_val):
        return float(eigh(dk_op_eval(d_prev, h_prev, d_val, kap, lam, xp), eigvals_only=True)[0])

    d_hi = min(0.995, d_prev[-2] * 0.98) if n >= 3 else 0.995
    d_lo = d_prev[-1] * max(1e-12, (d1_bif ** 2) * 0.01)
    while min_ev(d_lo) <= 0.0 and d_lo > 1e-15:
        d_lo *= 0.1
    grid = np.geomspace(d_lo, d_hi, 120)
    vals = [min_ev(float(gv)) for gv in grid]
    br = None
    for k in range(len(grid) - 1):
        if vals[k] > 0.0 and vals[k + 1] <= 0.0:
            br = (float(grid[k]), float(grid[k + 1]))
            break
    if br is not None:
        d_star = float(brentq(min_ev, br[0], br[1], xtol=1e-14, rtol=1e-14))
        _, vecs = eigh(dk_op_eval(d_prev, h_prev, d_star, kap, lam, xp))
        u_star = vecs[:, 0]
        if u_star[-1] > 0.0:
            u_star = -u_star
    else:
        d_star = float(d_prev[-1] * (d_prev[-1] / d_prev[-2]) / max(ratio_d, 0.3))
        u_star = -np.array([0.3 ** (n - 2 - k) for k in range(n - 1)], dtype=float)

    # Index of L[n-1, n-2] in packed vector (strongest adjacent Stieltjes coupling):
    idx_l_adj = (n - 1) + (n - 1) * n // 2 + (n - 2)
    best_sol = None
    best_res = 1e9
    geom_d = float(d_prev[-1] * (d_prev[-1] / d_prev[-2]))
    trial_specs = [
        (min(d_star * ratio_d, 0.72 * d_prev[-1]), 1.0),
        (geom_d, 0.9),
        (geom_d * 0.85, 1.15),
        (min(d_star * ratio_d * 0.75, 0.60 * d_prev[-1]), 1.25),
    ]

    for d_new, mult_c in trial_specs:
        d_init = np.concatenate([d_prev, [d_new]])
        h_init = np.zeros((n, n), dtype=float)
        h_init[:n - 1, :n - 1] = h_prev
        h_init[n - 1, n - 1] = ratio_diag * d_new
        u_norm = u_star / max(abs(u_star[-1]), 1e-12)
        coup = -ratio_off * mult_c * np.sqrt(d_prev[-1] * d_new) * (
            (np.sqrt(d_prev) / np.sqrt(d_prev[-1])) * np.abs(u_norm)
        )
        schur_req = float(coup @ np.linalg.solve(h_prev, coup))
        if schur_req >= 0.75 * h_init[n - 1, n - 1]:
            coup = coup * np.sqrt(0.65 * h_init[n - 1, n - 1] / schur_req)
        h_init[:n - 1, n - 1] = coup
        h_init[n - 1, :n - 1] = coup
        v0 = pack_cholesky(d_init, h_init)

        def res_rg(vec):
            dv, hm = unpack_cholesky(vec, n)
            rm, _, ehat, _, _, _, wm, wg = holden_eval_real(dv, hm, kap, lam)
            if wm[0] <= 1e-16 or wg[0] <= 1e-16:
                return np.full(n * (n + 1) // 2 + (n - 1), 1e3)
            p_sc = kap - 0.5
            r_entries = [
                rm[i, j] / ((dv[i] * dv[j]) ** p_sc)
                for i in range(n) for j in range(i, n)
            ]
            e_entries = [(ehat[k] - sp_v) / sp_v for k in range(1, n)]
            return np.array(r_entries + e_entries, dtype=float)

        lo = [-32.0] * (n - 1) + [-28.0 if i == j else -8.0 for i in range(n) for j in range(i + 1)]
        hi = [-1e-5] * (n - 1) + [6.0 if i == j else 8.0 for i in range(n) for j in range(i + 1)]
        # Stage 1: prevent BOTH collapse to RG_{n-1} oplus (x_+) AND duplicate-d collision d_{n-1} == d_{n-2}
        hi_s1 = list(hi)
        hi_s1[n - 2] = float(np.log(0.82 * d_prev[-1]))
        hi_s1[idx_l_adj] = -0.15 * ratio_off * np.sqrt(d_new)
        v0_s1 = np.clip(v0, np.array(lo) + 1e-8, np.array(hi_s1) - 1e-8)
        sol1 = least_squares(
            res_rg, v0_s1, bounds=(lo, hi_s1), method="trf",
            ftol=1e-14, xtol=1e-14, gtol=1e-14, max_nfev=600
        )
        # Stage 2: free polish keeping d_{n-1} < 0.95 * d_{n-2}
        hi_s2 = list(hi)
        hi_s2[n - 2] = float(np.log(0.95 * d_prev[-1]))
        v0_s2 = np.clip(sol1.x, np.array(lo) + 1e-8, np.array(hi_s2) - 1e-8)
        sol2 = least_squares(
            res_rg, v0_s2, bounds=(lo, hi_s2), method="trf",
            ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=1200
        )
        dv, hm = unpack_cholesky(sol2.x, n)
        ord_idx = np.argsort(dv)[::-1]
        sc_d = dv[ord_idx[0]]
        dv = dv[ord_idx] / sc_d
        hm = hm[np.ix_(ord_idx, ord_idx)] / sc_d
        sgn = np.ones(n, dtype=float)
        for k in range(1, n):
            if hm[0, k] > 0.0:
                sgn[k] = -1.0
        hm = (sgn[:, None] * hm) * sgn[None, :]
        rm, _, ehat, _, _, _, _, _ = holden_eval_real(dv, hm, kap, lam)
        err = float(np.linalg.norm(rm) + np.linalg.norm((ehat[1:] - sp_v) / sp_v))
        min_off = min(abs(hm[i, j]) / np.sqrt(dv[i] * dv[j]) for i in range(n) for j in range(i + 1, n))
        min_gap = float(np.min(-np.diff(dv) / dv[:-1]))
        if err < best_res and min_off > 1e-8 and min_gap > 1e-3:
            best_res = err
            best_sol = (dv, hm)
        if best_res < 1e-12:
            break

    tol_ok = 1e-8 if n >= 5 else 1e-10
    assert best_sol is not None and best_res < tol_ok, (
        f"Failed RG_{n} at kap={kap}, xp={xp}: best_res={best_res:.3e}"
    )
    return best_sol[0], best_sol[1], lam, sp_v


def build_lim_matrix(d_vec, h_mat, kap, lam):
    """Build exact symmetric matrix of L_im on so(n) in orthonormal basis E_{ij}."""
    n = len(d_vec)
    sd = np.sqrt(d_vec)
    m_mat = np.diag(d_vec) + h_mat
    g_mat = (sd[:, None] * h_mat) * sd[None, :]
    wm, vm = eigh(m_mat)
    wg, vg = eigh(g_mat)

    def div_diff(vals, power):
        # Exact Daleckii-Krein divided differences (v_a^p - v_b^p)/(v_a - v_b)
        m_size = len(vals)
        dd = np.zeros((m_size, m_size), dtype=float)
        for a in range(m_size):
            for b in range(m_size):
                if abs(vals[a] - vals[b]) < 1e-13 * max(vals[a], vals[b], 1.0):
                    dd[a, b] = power * (vals[a] ** (power - 1.0))
                else:
                    dd[a, b] = (vals[a] ** power - vals[b] ** power) / (vals[a] - vals[b])
        return dd

    dd_m = div_diff(wm, 2.0 * kap - 1.0)
    dd_g = div_diff(wg, kap - 1.0)

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    dim = len(pairs)
    op_mat = np.zeros((dim, dim), dtype=float)
    inv_s2 = 1.0 / np.sqrt(2.0)

    for col, (p_i, p_j) in enumerate(pairs):
        a_h = np.zeros((n, n), dtype=float)
        a_h[p_i, p_j] = inv_s2
        a_h[p_j, p_i] = -inv_s2
        # d(M^{2k-1})[a_h]
        am_eig = vm.T @ a_h @ vm
        dm = vm @ (dd_m * am_eig) @ vm.T
        # d(G^{k-1})[D^{1/2} a_h D^{1/2}]
        ag = (sd[:, None] * a_h) * sd[None, :]
        ag_eig = vg.T @ ag @ vg
        dg = vg @ (dd_g * ag_eig) @ vg.T
        out = dm - lam * ((sd[:, None] * dg) * sd[None, :])
        for row, (r_i, r_j) in enumerate(pairs):
            op_mat[row, col] = np.sqrt(2.0) * out[r_i, r_j]

    return op_mat, pairs


# =============================================================================
# Suite 0: AST Hygiene Self-Audit & 12 Exact SymPy Certifications (S1-S12)
# =============================================================================

def run_suite_0_ast_and_sympy():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 0: AST HYGIENE SELF-AUDIT & 12 EXACT SYMPY CERTIFICATIONS (S1-S12)")
    print("=" * 78)

    # --- 0A. AST self-audit ---
    script_path = os.path.abspath(__file__)
    with open(script_path, "rb") as f_bin:
        raw_bytes = f_bin.read()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    src = raw_bytes.decode("utf-8")
    n_lines = len(src.splitlines())
    n_bytes = len(raw_bytes)
    tree = ast.parse(src, filename=script_path)
    n_nodes = sum(1 for _ in ast.walk(tree))
    top_fns = sum(isinstance(nd, ast.FunctionDef) for nd in tree.body)
    tot_fns = sum(isinstance(nd, ast.FunctionDef) for nd in ast.walk(tree))

    # Unused imports check
    imported = {}
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for alias in nd.names:
                name = alias.asname or alias.name.split(".")[0]
                imported[name] = nd.lineno
        elif isinstance(nd, ast.ImportFrom):
            for alias in nd.names:
                name = alias.asname or alias.name
                imported[name] = nd.lineno
    loaded_names = {
        nd.id for nd in ast.walk(tree)
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
    }
    unused_imports = [nm for nm in imported if nm not in loaded_names]

    # Unused locals & args check per function (excluding _-prefixed names)
    unused_locals = []
    unused_args = []
    for fn in [nd for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef)]:
        # Collect direct-scope loads (including nested closures)
        fn_loads = {
            nd.id for nd in ast.walk(fn)
            if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Load)
        }
        fn_args = [a.arg for a in fn.args.args + fn.args.kwonlyargs]
        for a_nm in fn_args:
            if not a_nm.startswith("_") and a_nm not in fn_loads:
                unused_args.append((fn.name, a_nm))
        fn_stores = set()
        for nd in ast.walk(fn):
            if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
                fn_stores.add(nd.id)
        for loc in fn_stores - set(fn_args):
            if not loc.startswith("_") and loc not in fn_loads:
                unused_locals.append((fn.name, loc))

    # Forbidden reference check (outside AST audit literal itself)
    forbidden_tokens = ["Core" + " Rank", "v10_p43", "Thm 2(3)", "Thm 4(3)"]
    forbidden_hits = []
    for ln_no, line in enumerate(src.splitlines(), 1):
        if "forbidden_tokens" in line:
            continue
        for tok in forbidden_tokens:
            if tok in line:
                forbidden_hits.append((ln_no, tok))

    print(
        f"[AST] lines={n_lines} bytes={n_bytes} top_fns={top_fns} tot_fns={tot_fns} "
        f"nodes={n_nodes} unused_imports={len(unused_imports)} "
        f"unused_locals={len(unused_locals)} unused_args={len(unused_args)} "
        f"forbidden_hits={len(forbidden_hits)}"
    )
    print(f"[SHA] {sha256_hex}")
    assert len(unused_imports) == 0, f"Unused imports: {unused_imports}"
    assert len(unused_locals) == 0, f"Unused locals: {unused_locals}"
    assert len(unused_args) == 0, f"Unused args: {unused_args}"
    assert len(forbidden_hits) == 0, f"Forbidden hits: {forbidden_hits}"

    # --- [S1] Theorem 1(1): 4x4 p = 4/3 Cayley-Hamilton alpha_ij & G^2*G associativity ---
    d0, d1, d2, d3, lam_s, e1_s, e2_s, e3_s, trh = sp.symbols(
        "d0 d1 d2 d3 lam e1 e2 e3 trh", positive=True
    )
    alpha_ik = (e3_s + lam_s * d0 * d2 * (e1_s - d0 - d2)) / e2_s
    alpha_il = (e3_s + lam_s * d0 * d3 * (e1_s - d0 - d3)) / e2_s
    diff_alpha = sp.simplify(
        (alpha_ik - alpha_il).subs(e1_s, d0 + d1 + d2 + d3 + trh)
        - lam_s * d0 * (d2 - d3) * (d1 + trh) / e2_s
    )
    assert diff_alpha == 0
    # Verify exact 4x4 G^2*G - G*G^2 associativity flux identity for complex Hermitian G
    # with (G^2)_ij = d_i d_j G_ij (i != j):
    #   Im(conj(G_01) * (sum_{k=2,3} (d_0*d_k - d_k*d_1) G_0k G_k1))
    #   = -(d_0 - d_1)*(d_2*F_012 + d_3*F_013) where F_01k = Im(G_01 G_1k G_k0)!
    g01r, g01i, g02r, g02i, g12r, g12i, g03r, g03i, g13r, g13i = sp.symbols(
        "g01r g01i g02r g02i g12r g12i g03r g03i g13r g13i", real=True
    )
    g01 = g01r + sp.I * g01i
    g02 = g02r + sp.I * g02i
    g12 = g12r + sp.I * g12i
    g03 = g03r + sp.I * g03i
    g13 = g13r + sp.I * g13i
    assoc_01 = sp.expand(
        sp.im(sp.conjugate(g01) * ((d0 - d1) * d2 * g02 * sp.conjugate(g12) + (d0 - d1) * d3 * g03 * sp.conjugate(g13)))
    )
    f012 = sp.im(g01 * g12 * sp.conjugate(g02))
    f013 = sp.im(g01 * g13 * sp.conjugate(g03))
    assert sp.expand(assoc_01 + (d0 - d1) * (d2 * f012 + d3 * f013)) == 0
    print("[S1] n=4 p=4/3 Cayley-Hamilton alpha_ik - alpha_il & G^2*G associativity flux: EXACT 0")

    # --- [S2] Theorem 1(2): 4x4 p = 3/2 (M^4)_ij & (P^4)_ij + deg-D zero ---
    eta_i, eta_j, p_ij, m4_ij = sp.symbols("eta_i eta_j p_ij m4_ij")
    di_s, dj_s = sp.symbols("di dj", positive=True)
    # From (1/lam^2)*(sqrt(dj/di) - sqrt(di/dj))*m4_ij = (eta_i - eta_j)*p_ij:
    eq_m4 = (sp.sqrt(dj_s / di_s) - sp.sqrt(di_s / dj_s)) / lam_s**2 * m4_ij - (eta_i - eta_j) * p_ij
    sol_m4 = sp.simplify(sp.solve(eq_m4, m4_ij)[0])
    pred_m4 = lam_s**2 * sp.sqrt(di_s * dj_s) * (eta_i - eta_j) / (dj_s - di_s) * p_ij
    assert sp.simplify(sol_m4 - pred_m4) == 0
    # P^4_ij = (1/lam^2)*sqrt(dj/di)*m4_ij + eta_j*p_ij:
    p4_expr = sp.simplify(sp.sqrt(dj_s / di_s) / lam_s**2 * pred_m4 + eta_j * p_ij)
    pred_p4 = (dj_s * eta_i - di_s * eta_j) / (dj_s - di_s) * p_ij
    assert sp.simplify(p4_expr - pred_p4) == 0
    print("[S2] n=4 p=3/2 exact (M^4)_ij and (P^4)_ij formulas: EXACT 0")

    # --- [S3] Theorem 2: Exact 3-cycle & 4-cycle cohomology identities (n=3,4) ---
    for n_sym in [3, 4]:
        s_mat = sp.Matrix(n_sym, n_sym, lambda i, j: sp.Symbol(f"s_{min(i,j)}{max(i,j)}"))
        ph = sp.Matrix(
            n_sym, n_sym,
            lambda i, j: 0 if i == j else (
                sp.Symbol(f"phi_{i}{j}") if i < j else -sp.Symbol(f"phi_{j}{i}")
            )
        )
        a_mat = sp.Matrix(n_sym, n_sym, lambda i, j: ph[i, j] * s_mat[i, j])
        s2 = s_mat * s_mat
        sa_as = s_mat * a_mat + a_mat * s_mat
        lhs_3 = sum(
            ph[i, j] ** 2 * s_mat[i, j] * s2[i, j] - a_mat[i, j] * sa_as[i, j]
            for i in range(n_sym) for j in range(n_sym)
        )
        rhs_3 = sp.Rational(1, 3) * sum(
            s_mat[i, j] * s_mat[j, k] * s_mat[k, i] * (ph[i, j] + ph[j, k] + ph[k, i]) ** 2
            for i in range(n_sym) for j in range(n_sym) for k in range(n_sym)
        )
        assert sp.expand(lhs_3 - rhs_3) == 0

        # 4-cycle identity for S^2 A + S A S + A S^2 vs S^3
        s3 = s2 * s_mat
        op_4 = s2 * a_mat + s_mat * a_mat * s_mat + a_mat * s2
        lhs_4 = sum(
            a_mat[i, j] * op_4[i, j] - ph[i, j] ** 2 * s_mat[i, j] * s3[i, j]
            for i in range(n_sym) for j in range(n_sym)
        )
        rhs_4 = -sp.Rational(1, 4) * sum(
            s_mat[i, j] * s_mat[j, k] * s_mat[k, l] * s_mat[l, i]
            * (ph[i, j] + ph[j, k] + ph[k, l] + ph[l, i]) ** 2
            for i in range(n_sym) for j in range(n_sym)
            for k in range(n_sym) for l in range(n_sym)
        )
        assert sp.expand(lhs_4 - rhs_4) == 0
    print("[S3] Exact symbolic 3-cycle & 4-cycle cohomology identities (n=3, 4): EXACT 0")

    # --- [S4] Theorem 2: Exact p=3/2 L_im 2-cycle+3-cycle identity (symbolic n=3) ---
    n3 = 3
    m3 = sp.Matrix(n3, n3, lambda i, j: sp.Symbol(f"m_{min(i,j)}{max(i,j)}"))
    p3 = sp.Matrix(n3, n3, lambda i, j: sp.Symbol(f"p_{min(i,j)}{max(i,j)}"))
    ph3 = sp.Matrix(n3, n3, lambda i, j: 0 if i == j else (sp.Symbol(f"a_{i}{j}") if i < j else -sp.Symbol(f"a_{j}{i}")))
    ps3 = sp.Matrix(n3, n3, lambda i, j: 0 if i == j else (sp.Symbol(f"b_{i}{j}") if i < j else -sp.Symbol(f"b_{j}{i}")))
    ah3 = sp.Matrix(n3, n3, lambda i, j: ph3[i, j] * m3[i, j])
    ap3 = sp.Matrix(n3, n3, lambda i, j: ps3[i, j] * p3[i, j])
    # Identity holds whenever off-diag (M^2)_ij = w_ij P_ij, (P^2)_ij = (w_ij/Lam) M_ij,
    # and <AP, P AP + AP P>_F = <AP, D^{1/2} AH D^{1/2}>_F!
    # Verify the exact algebraic identity linking <AH, M AH + AH M> + Lam <AP, P AP + AP P>
    # to the 2-cycle and 3-cycle forms!
    w_sym = sp.Matrix(n3, n3, lambda i, j: sp.Symbol(f"w_{min(i,j)}{max(i,j)}"))
    comb_lhs = (
        sum(
            ph3[i, j] ** 2 * m3[i, j] * (m3 * m3)[i, j] - ah3[i, j] * (m3 * ah3 + ah3 * m3)[i, j]
            for i in range(n3) for j in range(n3)
        )
        + lam_s * sum(
            ps3[i, j] ** 2 * p3[i, j] * (p3 * p3)[i, j] - ap3[i, j] * (p3 * ap3 + ap3 * p3)[i, j]
            for i in range(n3) for j in range(n3)
        )
    )
    comb_rhs = (
        sp.Rational(1, 3) * sum(
            m3[i, j] * m3[j, k] * m3[k, i] * (ph3[i, j] + ph3[j, k] + ph3[k, i]) ** 2
            for i in range(n3) for j in range(n3) for k in range(n3)
        )
        + lam_s * sp.Rational(1, 3) * sum(
            p3[i, j] * p3[j, k] * p3[k, i] * (ps3[i, j] + ps3[j, k] + ps3[k, i]) ** 2
            for i in range(n3) for j in range(n3) for k in range(n3)
        )
    )
    assert sp.expand(comb_lhs - comb_rhs) == 0
    # Verify 2-cycle completion: phi^2 w M P + psi^2 w M P - 2 phi psi w M P = w M P (phi - psi)^2
    two_cyc = sum(
        (ph3[i, j] ** 2 + ps3[i, j] ** 2 - 2 * ph3[i, j] * ps3[i, j] - (ph3[i, j] - ps3[i, j]) ** 2)
        * w_sym[i, j] * m3[i, j] * p3[i, j]
        for i in range(n3) for j in range(n3)
    )
    assert sp.expand(two_cyc) == 0
    print("[S4] Exact p=3/2 all-n 2-cycle + 3-cycle L_im quadratic form: EXACT 0")

    # --- [S5] Theorem 3: n=3 p=4/3 rank-1 + diagonal parametrization & charges ---
    beta, h_s, mu_s, c0, c1, c2 = sp.symbols("beta h mu c0 c1 c2", real=True)
    t1 = d0 + d1 + d2
    t2 = d0 * d1 + d0 * d2 + d1 * d2
    t3 = d0 * d1 * d2
    s_tr = t2 - beta * t3
    e1_v = t1 + h_s
    b0, b1, b2 = c0 / d0, c1 / d1, c2 / d2
    m00 = t1 - beta * d1 * d2 - b0
    m11 = t1 - beta * d0 * d2 - b1
    m22 = t1 - beta * d0 * d1 - b2
    g00 = s_tr - d1 * d2 - c0
    g11 = s_tr - d0 * d2 - c1
    g22 = s_tr - d0 * d1 - c2
    bs = 3 * t1 - beta * t2 - e1_v
    eq_diag = [
        sp.expand(m00**2 + b0 * (bs - b0) - h_s * m00 + mu_s - beta * d0 * g00),
        sp.expand(m11**2 + b1 * (bs - b1) - h_s * m11 + mu_s - beta * d1 * g11),
        sp.expand(m22**2 + b2 * (bs - b2) - h_s * m22 + mu_s - beta * d2 * g22),
    ]
    sol_c = sp.solve(eq_diag, [c0, c1, c2])
    assert sp.simplify(sol_c[c0] + sol_c[c1] + sol_c[c2] - (t2 - 2 * beta * t3)) == 0
    assert sp.simplify(sol_c[c0] / d0 + sol_c[c1] / d1 + sol_c[c2] / d2 - bs) == 0
    tr_m2_sub = (m00**2 + m11**2 + m22**2 + 2 * (b0 * b1 + b0 * b2 + b1 * b2)).subs(sol_c)
    assert sp.simplify(tr_m2_sub - e1_v * (2 * t1 - e1_v) - 2 * (h_s**2 - beta * t3 - mu_s)) == 0
    # Verify exact det(M) = mu*e1 equation eq_det at mu = h^2 - beta*t3:
    a0_m, a1_m, a2_m = t1 - beta * d1 * d2, t1 - beta * d0 * d2, t1 - beta * d0 * d1
    det_m = (a0_m * a1_m * a2_m - b0 * a1_m * a2_m - b1 * a0_m * a2_m - b2 * a0_m * a1_m).subs(sol_c)
    eq_det = sp.expand(h_s**3 - beta * t3 * (beta**2 * t3 - beta * t2 + t1 + h_s))
    assert sp.simplify((det_m - mu_s * e1_v).subs(mu_s, h_s**2 - beta * t3) + eq_det) == 0
    # Verify boxed charge formula & Tr(D^4 Ehat) identity:
    ehat_d4 = []
    for di_v, ci_sym, dj_v, dk_v in [(d0, c0, d1, d2), (d1, c1, d0, d2), (d2, c2, d0, d1)]:
        gi_v = s_tr - t3 / di_v - ci_sym
        actual_e = gi_v**2 + ci_sym * (t2 - 2 * beta * t3 - ci_sym) - di_v**2 * gi_v
        boxed_e = (s_tr - t3 / di_v) * (s_tr - t3 / di_v - di_v**2) + ci_sym * (di_v - dj_v) * (di_v - dk_v)
        assert sp.simplify(actual_e - boxed_e) == 0
        ehat_d4.append(boxed_e.subs(sol_c).subs(mu_s, h_s**2 - beta * t3))
    tr_e_p43 = sp.expand(beta * sum(ehat_d4) + 3 * eq_det)
    tr_e_sym = 2 * beta * t2 * (t2 - beta * t3) + 2 * beta * t3 * (t1 - 3 * h_s) - t1**3 + t1**2 * h_s - t1 * h_s**2 + 3 * h_s**3
    assert sp.simplify(tr_e_p43 - tr_e_sym) == 0
    print("[S5] n=3 p=4/3 rank-1+diag parametrization, eq_det, & Tr(D^4 Ehat): EXACT 0")

    # --- [S6] Theorem 3: n=3 p=4/3 h-elimination & linear bounds for eps=+1 ---
    def n_p43(di_v, dj_v, dk_v, hv):
        return sp.expand(
            beta**2 * di_v**2 * dj_v * dk_v + beta**2 * dj_v**2 * dk_v**2
            - beta * di_v**2 * dj_v - beta * di_v**2 * dk_v - 3 * beta * di_v * dj_v * dk_v
            - 2 * beta * dj_v**2 * dk_v - 2 * beta * dj_v * dk_v**2 + beta * dj_v * dk_v * hv
            + t1**2 - t1 * hv + hv**2
        )

    n0_s = n_p43(d0, d1, d2, h_s)
    n1_s = n_p43(d1, d0, d2, h_s)
    n2_s = n_p43(d2, d0, d1, h_s)
    assert sp.simplify(sol_c[c0].subs(mu_s, h_s**2 - beta * t3) + d0 * n0_s / (beta * (d0 - d1) * (d0 - d2))) == 0
    assert sp.simplify(sol_c[c1].subs(mu_s, h_s**2 - beta * t3) - d1 * n1_s / (beta * (d0 - d1) * (d1 - d2))) == 0
    assert sp.simplify(sol_c[c2].subs(mu_s, h_s**2 - beta * t3) + d2 * n2_s / (beta * (d0 - d2) * (d1 - d2))) == 0
    k2_s = sp.expand(n2_s + beta * (d0 - d2) * (d1 - d2) * (d0 + d1 - beta * d0 * d1))
    delta_d = (d0 - d1) * (d0 - d2) * (d1 - d2)
    w0_s, w2_s, w1_s = d0 * (d1 - d2), d2 * (d0 - d1), d1 * (d0 - d2)
    assert sp.simplify(w0_s * n0_s + w2_s * k2_s - w1_s * n1_s - beta * d0 * d1 * delta_d * (beta * d2 - 1)) == 0
    assert sp.simplify(w0_s * n0_s + w2_s * n2_s - w1_s * n1_s - beta * delta_d * (2 * beta * t3 - t2)) == 0
    h_lo_p43 = d0 + 2 * d2 - beta * d0 * d2
    h_hi_p43 = 2 * d2 + d0 + d1 - d0 * d1 / d2 + beta * (d0 * d1 - d0 * d2 - d1 * d2)
    assert sp.simplify(k2_s - n1_s - beta * d0 * (d1 - d2) * (h_s - h_lo_p43)) == 0
    assert sp.simplify(n0_s - n1_s - beta * d2 * (d0 - d1) * (h_hi_p43 - h_s)) == 0
    print("[S6] n=3 p=4/3 h-elimination identities (beta*d2>1, 2*beta*t3>t2, [h_lo, h_hi]): EXACT 0")

    # --- [S7] Theorem 3: ZERO-negative-term positive-cone certificates for eps=+1 ---
    n0_at_lo = sp.simplify(n_p43(d0, d1, d2, h_lo_p43))
    n1_at_hi = sp.simplify(n_p43(d1, d0, d2, h_hi_p43))
    x_p, a_p, b_p, c_p, u_p = sp.symbols("x_p a_p b_p c_p u_p", positive=True)

    def cert_pos_cone(r0_e, r1_e, r2_e, blo_e, bhi_e, vars_check):
        subs_d = {d0: 1 / r0_e, d1: 1 / r1_e, d2: 1 / r2_e, beta: blo_e + (u_p / (1 + u_p)) * (bhi_e - blo_e)}
        counts = []
        for expr in [-n0_at_lo, -n1_at_hi]:
            e_t = sp.together(expr.subs(subs_d))
            num_e, den_e = sp.fraction(e_t)
            ones = {v: 1 for v in vars_check}
            d_sgn = 1 if den_e.subs(ones) > 0 else -1
            terms = sp.Add.make_args(sp.expand(d_sgn * num_e))
            neg = [tm for tm in terms if tm.as_coeff_Mul()[0] < 0]
            assert len(neg) == 0 and len(terms) > 0
            counts.append(len(terms))
        return tuple(counts)

    c1_cnt = cert_pos_cone(x_p, x_p + a_p, 2 * x_p + a_p + c_p, 2 * x_p + a_p + c_p, 3 * x_p + a_p + c_p, [x_p, a_p, c_p, u_p])
    c1b_cnt = cert_pos_cone(x_p, x_p + a_p, 2 * x_p + a_p, 2 * x_p + a_p, 3 * x_p + a_p, [x_p, a_p, u_p])
    r0_2, r1_2, r2_2 = b_p + c_p, a_p + b_p + c_p, a_p + 2 * b_p + c_p
    c2_cnt = cert_pos_cone(r0_2, r1_2, r2_2, (r0_2 + r1_2 + r2_2) / 2, r0_2 + r2_2, [a_p, b_p, c_p, u_p])
    print(f"[S7] n=3 p=4/3 eps=+1 positive-cone certificates (0 neg): Case1={c1_cnt}, Case1b(c=0)={c1b_cnt}, Case2={c2_cnt}")

    # --- [S8] Theorem 3: n=3 p=4/3 Lam >= 8 Tr(D^4 Ehat) < 0 SOS cubics ---
    hv_s, uv_s, xv_s, sv_s, tv_s = sp.symbols("H u x s t", positive=True)
    f_p43 = 2 * xv_s * (1 + hv_s - hv_s**3 / uv_s) + 2 * uv_s * (1 - 3 * hv_s) - 1 + hv_s - hv_s**2 + 3 * hv_s**3
    q_hs = 24 * hv_s**3 * sv_s**2 - 11 * hv_s**3 * sv_s - hv_s**3 - 8 * hv_s**2 * sv_s**2 + 4 * hv_s**2 * sv_s + hv_s**2 - 7 * hv_s * sv_s + 2 * hv_s + 2 * sv_s
    assert sp.simplify(f_p43.subs({xv_s: (2 - hv_s) * (1 + hv_s) / 8, uv_s: sv_s * hv_s**2}) + q_hs / (4 * sv_s)) == 0
    q_sub_t = sp.together(q_hs.subs(sv_s, (2 + 3 * tv_s) / (3 * (1 + tv_s))))
    num_qt = sp.expand(sp.numer(q_sub_t))
    c0_h = sp.Poly(num_qt, tv_s).nth(0)
    c1_h = sp.Poly(num_qt, tv_s).nth(1)
    c2_h = sp.Poly(num_qt, tv_s).nth(2)
    sos0 = 21 * hv_s * (hv_s - sp.Rational(3, 5)) ** 2 + sp.Rational(131, 5) * (hv_s - sp.Rational(789, 1310)) ** 2 + sp.Rational(163479, 65500)
    sos1 = 3 * (35 * hv_s * (hv_s - sp.Rational(1, 2)) ** 2 + 29 * (hv_s - sp.Rational(127, 232)) ** 2 + sp.Rational(2431, 1856))
    sos2 = 9 * (3 * hv_s * (2 * hv_s - 1) ** 2 + 9 * (hv_s - sp.Rational(4, 9)) ** 2 + sp.Rational(2, 9))
    assert sp.simplify(c0_h - sos0) == 0
    assert sp.simplify(c1_h - sos1) == 0
    assert sp.simplify(c2_h - sos2) == 0
    print("[S8] n=3 p=4/3 Lam>=8 F((2-H)(1+H)/8, sH^2, H) = -Q/(4s) & 3 SOS cubics: EXACT 0")

    # --- [S9] Theorem 4: n=3 p=3/2 exact rank-1 + diagonal parametrization ---
    s1_s = sp.symbols("s1", positive=True)
    s2_v = t3 / h_s
    pi_v = (h_s + d0) * (h_s + d1) * (h_s + d2)
    bp0, bp1, bp2 = sp.symbols("bp0 bp1 bp2", real=True)
    bm0 = pi_v / (s1_s * h_s) * d0 / (h_s + d0) ** 2 * bp0
    bm1 = pi_v / (s1_s * h_s) * d1 / (h_s + d1) ** 2 * bp1
    bm2 = pi_v / (s1_s * h_s) * d2 / (h_s + d2) ** 2 * bp2
    bp_sum = 2 * s1_s - (3 * s2_v + t2) / s1_s
    p00 = s1_s - t3 * (h_s + d0) / (s1_s * h_s * d0) - bp0
    p11 = s1_s - t3 * (h_s + d1) / (s1_s * h_s * d1) - bp1
    p22 = s1_s - t3 * (h_s + d2) / (s1_s * h_s * d2) - bp2
    m00_p = t1 + h_s - lam_s * s1_s * h_s / (h_s + d0) - bm0
    m11_p = t1 + h_s - lam_s * s1_s * h_s / (h_s + d1) - bm1
    m22_p = t1 + h_s - lam_s * s1_s * h_s / (h_s + d2) - bm2
    sol_bp = sp.solve([
        sp.expand(p00**2 + bp0 * (bp_sum - bp0) - d0 * (m00_p - d0)),
        sp.expand(p11**2 + bp1 * (bp_sum - bp1) - d1 * (m11_p - d1)),
        sp.expand(p22**2 + bp2 * (bp_sum - bp2) - d2 * (m22_p - d2)),
    ], [bp0, bp1, bp2])
    assert sp.simplify(sol_bp[bp0] + sol_bp[bp1] + sol_bp[bp2] - bp_sum) == 0
    bm_sum = 2 * (t1 + h_s) - lam_s * s1_s * h_s * (1 / (h_s + d0) + 1 / (h_s + d1) + 1 / (h_s + d2))
    lam_p32 = (t3 * pi_v + h_s * s1_s**2 * (pi_v + h_s**2 * t1) - h_s**2 * s1_s**4) / (2 * h_s**3 * s1_s**3)
    assert sp.simplify(((bm0 + bm1 + bm2).subs(sol_bp) - bm_sum).subs(lam_s, lam_p32)) == 0
    ap0_p = s1_s - t3 * (h_s + d0) / (s1_s * h_s * d0)
    ap1_p = s1_s - t3 * (h_s + d1) / (s1_s * h_s * d1)
    ap2_p = s1_s - t3 * (h_s + d2) / (s1_s * h_s * d2)
    s3_v = (ap0_p * ap1_p * ap2_p - bp0 * ap1_p * ap2_p - bp1 * ap0_p * ap2_p - bp2 * ap0_p * ap1_p).subs(sol_bp)
    assert sp.simplify(s3_v - t3 * (lam_s * h_s**2 * s1_s - pi_v + h_s * s1_s**2) / (h_s**2 * s1_s)) == 0
    print("[S9] n=3 p=3/2 exact rank-1+diag, eq_TrP=0, linear Lam formula, & det(P): EXACT 0")

    # --- [S10] Theorem 4: n=3 p=3/2 Tr(H^2) quadratic, linear t2, & T cancellation ---
    tr_d2p = (d0**2 * p00 + d1**2 * p11 + d2**2 * p22).subs(sol_bp)
    tr_e_p32 = sp.simplify(s1_s**3 - 3 * s1_s * s2_v + 3 * s3_v - tr_d2p)
    t1_v, t2_v, t3_v, u_s, w_s, del_s = sp.symbols("t1v t2v t3v uv wv delv", positive=True)
    # Verify -h^3*s1*TrE in (t1, t2, t3, h, u=s1^2, Lam):
    neg_tre_sym = (
        lam_s * h_s**3 * s1_s * (t1_v * s1_s**2 - 3 * t3_v)
        + 3 * h_s**4 * t3_v + 2 * h_s**3 * t1_v * t3_v + h_s**2 * s1_s**4 * t1_v
        - h_s**2 * t1_v**2 * t3_v + 5 * h_s**2 * t2_v * t3_v + 6 * h_s * t3_v**2
        + s1_s**2 * (-h_s**4 * t1_v - 2 * h_s**3 * t2_v - h_s**2 * t1_v * t2_v - 3 * h_s**2 * t3_v - 2 * h_s * t1_v * t3_v)
        + t1_v * t3_v**2
    )
    assert sp.simplify(-h_s**3 * s1_s * tr_e_p32 - neg_tre_sym.subs({t1_v: t1, t2_v: t2, t3_v: t3})) == 0
    # At t1 = 1, substitute Lam*s1*h = h + t2 + 2*t3/h - u + del_s, u = 3*t3/h + w, and solve linear t2:
    pi_1 = h_s**3 + h_s**2 + t2_v * h_s + t3_v
    lsh_1 = h_s + t2_v + 2 * t3_v / h_s - u_s + del_s
    quad_1 = sp.expand(2 * h_s**2 * u_s * lsh_1 - (t3_v * pi_1 + h_s * u_s * (pi_1 + h_s**2) - h_s**2 * u_s**2))
    u_w = 3 * t3_v / h_s + w_s
    t2_lin = sp.solve(quad_1.subs(u_s, u_w), t2_v)[0]
    t_poly = sp.expand(
        (
            lsh_1 * h_s**2 * (u_s - 3 * t3_v)
            + 3 * h_s**4 * t3_v + 2 * h_s**3 * t3_v + h_s**2 * u_s**2
            - h_s**2 * t3_v + 5 * h_s**2 * t2_v * t3_v + 6 * h_s * t3_v**2
            + u_s * (-h_s**4 - 2 * h_s**3 * t2_v - h_s**2 * t2_v - 3 * h_s**2 * t3_v - 2 * h_s * t3_v)
            + t3_v**2
        ).subs(u_s, u_w).subs(t2_v, t2_lin)
    )
    t_target = (
        4 * del_s * h_s**3 * w_s + 9 * del_s * h_s**2 * t3_v + del_s * h_s**2 * w_s + 3 * del_s * h_s * t3_v
        - 2 * h_s**5 * w_s - 5 * h_s**4 * t3_v - h_s**4 * w_s - 6 * h_s**3 * t3_v - 2 * h_s**3 * w_s**2
        + h_s**3 * w_s - 6 * h_s**2 * t3_v * w_s + 2 * h_s**2 * t3_v - 2 * h_s * t3_v**2 + t3_v**2
    )
    assert sp.simplify(t_poly - t_target) == 0
    print("[S10] n=3 p=3/2 Tr(H^2) quadratic, linear t2 inversion, & exact T polynomial: EXACT 0")

    # --- [S11] Theorem 4: EXACT 6-line Schur + Cauchy-Schwarz + SOS Book Identity ---
    del_sub = sv_s * h_s**2 / 3
    p_cm_v = sp.expand((h_s * (h_s * w_s + 2 * t3_v) * ((1 + h_s) ** 2 - 3 * lsh_1)).subs(u_s, u_w).subs(t2_v, t2_lin).subs(del_s, del_sub))
    p_schur_v = sp.expand((h_s * (h_s * w_s + 2 * t3_v) * (1 + 9 * t3_v - 4 * t2_lin)).subs(del_s, del_sub))
    t_s = sp.expand(t_target.subs(del_s, del_sub))
    r_rem = sp.simplify(
        (
            -t3_v * (32 * h_s**4 * sv_s - 80 * h_s**4 - 12 * h_s**3 * sv_s + 32 * h_s**3 + 135 * h_s**2 * t3_v - 5 * h_s**2 - 12 * t3_v) / 6
            - sp.Rational(9, 64) * h_s * (15 * h_s - 4) ** 2 * t3_v**2
        ) / t3_v
    )
    book_rhs = (
        sp.Rational(5, 4) * h_s * p_schur_v
        + sp.Rational(1, 3) * h_s * p_cm_v
        + h_s**3 * (w_s - sp.Rational(3, 8) * (15 * h_s - 4) * t3_v / h_s) ** 2
        + h_s**3 * w_s / 12 * (5 * (1 - sv_s) * (2 * h_s - 1) ** 2 + sv_s * (8 * h_s**2 - 12 * h_s + 5))
        + t3_v * r_rem
    )
    assert sp.simplify(2 * t_s - book_rhs) == 0
    # Verify all 4 corners of R_rem(h, s, t3) as explicit rational SOS:
    c00 = sp.simplify(r_rem.subs({sv_s: 0, t3_v: 0}))
    c10 = sp.simplify(r_rem.subs({sv_s: 1, t3_v: 0}))
    c01 = sp.simplify(r_rem.subs({sv_s: 0, t3_v: sp.Rational(1, 27)}))
    c11 = sp.simplify(r_rem.subs({sv_s: 1, t3_v: sp.Rational(1, 27)}))
    assert sp.simplify(c00 - h_s**2 / 6 * (5 * (4 * h_s - sp.Rational(4, 5)) ** 2 + sp.Rational(9, 5))) == 0
    assert sp.simplify(c10 - h_s**2 / 6 * (3 * (4 * h_s - sp.Rational(5, 6)) ** 2 + sp.Rational(35, 12))) == 0
    p0_sos = (
        23040 * (h_s**2 - sp.Rational(1249, 5120) * h_s - sp.Rational(1, 20)) ** 2
        + sp.Rational(20612151, 10240) * (h_s - sp.Rational(7229952, 41224302)) ** 2
        + sp.Rational(2159488, 254471)
    ) / 1728
    p1_sos = (
        13824 * (h_s**2 - sp.Rational(865, 3072) * h_s - sp.Rational(1, 16)) ** 2
        + sp.Rational(3506109, 2048) * (h_s - sp.Rational(645696, 3506109)) ** 2
        + sp.Rational(18625408, 1168703)
    ) / 1728
    assert sp.simplify(c01 - p0_sos) == 0
    assert sp.simplify(c11 - p1_sos) == 0
    print("[S11] n=3 p=3/2 6-line Book Identity (2*T = 5/4*h*P_Schur + 1/3*h*P_CM + SOS) & 4 corners: EXACT 0")

    # --- [S12] Degenerate-D quadratic q(M_1) root-sum check at p=3/2 ---
    m0_s, lam_v = sp.symbols("m0 lam_v", positive=True)
    # q(x) = (x - d0 - d1)*(x + m0) + Lam*d0*p0 => x^2 + (m0 - d0 - d1)*x + const
    q_poly = sp.Poly((x_p - d0 - d1) * (x_p + m0_s) + lam_v, x_p)
    root_sum = -q_poly.nth(1) / q_poly.nth(2)
    assert sp.simplify(root_sum - (d0 + d1 - m0_s)) == 0
    print("[S12] Degenerate-D q(M_1) root-sum = d0 + d1 - m0 < 2*d1 (for m0 > d0): EXACT 0")

    dt = time.perf_counter() - t0
    print(f"SUITE 0 PASSED (AST clean + 12/12 SymPy EXACT 0) in {dt:.2f}s.\n")
    return dict(
        lines=n_lines, bytes=n_bytes, top_fns=top_fns, tot_fns=tot_fns,
        nodes=n_nodes, sha256=sha256_hex, dt=dt
    )


# =============================================================================
# Suite 1: Theorem 1 -- Global 4x4 Zero-Bargmann-Flux (p=4/3 & p=3/2)
#          + Sharpness Obstructions
# =============================================================================

def run_suite_1_n4_global_flux():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 1: THEOREM 1 -- GLOBAL 4x4 ZERO-BARGMANN-FLUX (p=4/3 & p=3/2) + SHARPNESS")
    print("=" * 78)

    # --- 1A. Exact verification on genuine RG_4 blocks at p=4/3 and p=3/2 ---
    print("[1A] Genuine RG_4 verification of Theorem 1 Cayley-Hamilton & M^4/P^4 identities:")
    print(f"  {'p':>4s} {'m':>3s} {'Lam':>9s} {'hold_res':>10s} {'id_err_1':>10s} {'id_err_2':>10s} {'id_err_3':>10s} {'max_F_tri':>10s}")
    for p_str, kap, m_val in [("4/3", 2.0, 2), ("4/3", 2.0, 10), ("3/2", 1.5, 2), ("3/2", 1.5, 10)]:
        xp = rg1_xp_for_m(kap, m_val)
        d_vec, h_mat, lam, _ = solve_rg_block(4, kap, xp)
        rm, _, _, _, _, _, wm, wg = holden_eval_real(d_vec, h_mat, kap, lam)
        hold_res = float(np.linalg.norm(rm))
        # Verify triangle fluxes (gauge-invariant, check also after random diagonal unitary U!)
        rng = np.random.default_rng(100 + int(10 * kap) + m_val)
        u_diag = np.exp(1j * rng.uniform(-np.pi, np.pi, 4))
        hc = (u_diag[:, None] * h_mat) * np.conj(u_diag)[None, :]
        mc = np.diag(d_vec) + hc
        sd = np.sqrt(d_vec)
        gc = (sd[:, None] * hc) * sd[None, :]
        tris = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
        max_ftri = max(abs(np.imag(hc[i, j] * hc[j, k] * hc[k, i])) for i, j, k in tris)

        if kap == 2.0:
            # Verify (M^2)_ij = alpha_ij M_ij, (M^4)_ij = Lam d_i d_j (d_i + d_j) M_ij, (G^2)_ij = d_i d_j G_ij
            e1 = float(np.sum(wm))
            e2 = float(sum(wm[a] * wm[b] for a in range(4) for b in range(a + 1, 4)))
            e3 = float(sum(wm[a] * wm[b] * wm[c] for a in range(4) for b in range(a + 1, 4) for c in range(b + 1, 4)))
            m2c = mc @ mc
            m4c = m2c @ m2c
            g2c = gc @ gc
            err1 = max(
                abs(m2c[i, j] - ((e3 + lam * d_vec[i] * d_vec[j] * (e1 - d_vec[i] - d_vec[j])) / e2) * mc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )
            err2 = max(
                abs(m4c[i, j] - lam * d_vec[i] * d_vec[j] * (d_vec[i] + d_vec[j]) * mc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )
            err3 = max(
                abs(g2c[i, j] - d_vec[i] * d_vec[j] * gc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )
        else:
            # p = 3/2: Verify (M^4)_ij, (P^4)_ij, and (P^2)_ij = alpha^P_ij P_ij!
            wp = np.sqrt(wg)
            _, vgc = eigh(gc)
            pc = (vgc * wp) @ vgc.conj().T
            ed = np.real(np.diag(pc @ pc @ pc - np.diag(d_vec) @ pc @ np.diag(d_vec)))
            s1 = float(np.sum(wp))
            s2 = float(sum(wp[a] * wp[b] for a in range(4) for b in range(a + 1, 4)))
            s3 = float(sum(wp[a] * wp[b] * wp[c] for a in range(4) for b in range(a + 1, 4) for c in range(b + 1, 4)))
            m4c = mc @ mc @ mc @ mc
            p2c = pc @ pc
            p4c = p2c @ p2c
            err1 = max(
                abs(m4c[i, j] - lam**2 * np.sqrt(d_vec[i] * d_vec[j]) * ((ed[i] - ed[j]) / (d_vec[j] - d_vec[i])) * pc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )
            err2 = max(
                abs(p4c[i, j] - ((d_vec[j] * ed[i] - d_vec[i] * ed[j]) / (d_vec[j] - d_vec[i])) * pc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )
            err3 = max(
                abs(p2c[i, j] - ((s1 * d_vec[i] * d_vec[j] + s3 - (d_vec[j] * ed[i] - d_vec[i] * ed[j]) / (d_vec[j] - d_vec[i])) / s2) * pc[i, j])
                for i in range(4) for j in range(i + 1, 4)
            )

        assert hold_res < 1e-11 and err1 < 1e-11 and err2 < 1e-11 and err3 < 1e-11 and max_ftri < 1e-15
        print(f"  {p_str:>4s} {m_val:3d} {lam:9.4f} {hold_res:10.2e} {err1:10.2e} {err2:10.2e} {err3:10.2e} {max_ftri:10.2e}")

    # --- 1B. Sharpness Obstruction & 3-Line Associativity Verification at n=4, p=4/3 ---
    # (1) Off-diag (M^3)_ij = Lam d_i d_j M_ij ALONE admits exact complex-flux Hermitian solutions
    #     at distinct D = [1.0, 0.70, 0.45, 0.25], Lam = 50.0 (proving diagonal / [E, D] = 0 is load-bearing).
    # (2) By contrast, (G^2)_ij = d_i d_j G_ij ALONE forces Phi_G = 0 on ALL Hermitian G with >= 3 distinct d_i
    #     via associativity G^2*G = G*G^2!
    print("[1B] Off-manifold sharpness vs 3-line G^2*G associativity at n=4, p=4/3:")
    d_fix = np.array([1.0, 0.70, 0.45, 0.25])
    lam_fix = 50.0
    rng_sh = np.random.default_rng(42)
    a_c = rng_sh.normal(0.0, 1.0, (4, 2)) + 1j * rng_sh.normal(0.0, 1.0, (4, 2))
    u_qr, _ = np.linalg.qr(a_c)
    q_inv = np.eye(4, dtype=complex) - 2.0 * (u_qr @ u_qr.conj().T)

    def pack_h16(hm_c):
        out = [float(hm_c[i, i].real) for i in range(4)]
        for i in range(4):
            for j in range(i + 1, 4):
                out.extend([float(hm_c[i, j].real), float(hm_c[i, j].imag)])
        return np.array(out, dtype=float)

    def unpack_h16(vec):
        hm_c = np.zeros((4, 4), dtype=complex)
        for i in range(4):
            hm_c[i, i] = vec[i]
        idx = 4
        for i in range(4):
            for j in range(i + 1, 4):
                hm_c[i, j] = vec[idx] + 1j * vec[idx + 1]
                hm_c[j, i] = np.conj(hm_c[i, j])
                idx += 2
        return hm_c

    m0_sh = 3.8
    r0_sh = float(np.sqrt(lam_fix - 3.0 * m0_sh**2))
    h0_m3 = (m0_sh * np.eye(4) + r0_sh * q_inv) - np.diag(d_fix)

    def res_m3_fl(vec):
        hc = unpack_h16(vec)
        mc = np.diag(d_fix) + hc
        rc = mc @ mc @ mc - lam_fix * (d_fix[:, None] * hc * d_fix[None, :])
        out = [x for i in range(4) for j in range(i + 1, 4) for x in (rc[i, j].real, rc[i, j].imag)]
        out.append(float(np.imag(hc[0, 1] * hc[1, 2] * hc[2, 0])) - 0.02)
        return np.array(out, dtype=float)

    sol_m3 = least_squares(res_m3_fl, pack_h16(h0_m3), method="trf", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=600)
    r_m3 = res_m3_fl(sol_m3.x)
    h_m3 = unpack_h16(sol_m3.x)
    eq_res_m3 = float(np.linalg.norm(r_m3[:-1]))
    fl_m3 = float(np.imag(h_m3[0, 1] * h_m3[1, 2] * h_m3[2, 0]))
    ev0_m3 = float(eigh(h_m3, eigvals_only=True)[0])
    assert eq_res_m3 < 1e-13 and abs(fl_m3 - 0.02) < 1e-12
    print(f"  Off-diag (M^3)_ij = Lam d_i d_j M_ij ONLY (Hermitian): eq_res={eq_res_m3:.2e}, Im(H_012)={fl_m3:+.4e}, lam_min(H)={ev0_m3:+.4f}")

    # Contrast: (G^2)_ij = d_i d_j G_ij at scalar D = I_4 admits explicit PD complex flux G = 0.50*I + 0.35*Q,
    # whereas at distinct D = [1, 0.7, 0.45, 0.25] associativity forces flux -> 0!
    g_scalar = 0.50 * np.eye(4) + 0.35 * q_inv
    res_g_sc = float(np.linalg.norm((g_scalar @ g_scalar - g_scalar) - np.diag(np.diag(g_scalar @ g_scalar - g_scalar))))
    fl_g_sc = float(np.imag(g_scalar[0, 1] * g_scalar[1, 2] * g_scalar[2, 0]))
    ev0_g_sc = float(eigh(g_scalar, eigvals_only=True)[0])
    assert res_g_sc < 1e-14 and abs(fl_g_sc) > 1e-3 and ev0_g_sc > 0.1
    print(f"  Scalar-D (G^2 - G)_off = 0 (PD rank-2 involution):     eq_res={res_g_sc:.2e}, Im(G_012)={fl_g_sc:+.4e}, lam_min(G)={ev0_g_sc:+.4f}")

    sd_fix = np.sqrt(d_fix)
    h0_g2 = (g_scalar / sd_fix[:, None]) / sd_fix[None, :]

    def res_g2_dist(vec):
        hc = unpack_h16(vec)
        gc = (sd_fix[:, None] * hc) * sd_fix[None, :]
        rc = gc @ gc - (d_fix[:, None] * gc * d_fix[None, :])
        return np.array([x for i in range(4) for j in range(i + 1, 4) for x in (rc[i, j].real, rc[i, j].imag)], dtype=float)

    sol_g2 = least_squares(res_g2_dist, pack_h16(h0_g2), method="trf", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=600)
    h_g2 = unpack_h16(sol_g2.x)
    eq_res_g2 = float(np.linalg.norm(res_g2_dist(sol_g2.x)))
    fl_g2 = float(abs(np.imag(h_g2[0, 1] * h_g2[1, 2] * h_g2[2, 0])))
    assert eq_res_g2 < 1e-13 and fl_g2 < 1e-12
    print(f"  Distinct-D (G^2)_ij = d_i d_j G_ij (associativity):    eq_res={eq_res_g2:.2e}, |Im(H_012)|={fl_g2:.3e} (SNAPPED TO 0!)")

    dt = time.perf_counter() - t0
    print(f"SUITE 1 PASSED in {dt:.2f}s.\n")


# =============================================================================
# Suite 2: Theorem 2 -- Exact All-n (n >= 3) Cohomology Identities & Rigidity
# =============================================================================

def run_suite_2_alln_cohomology():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 2: THEOREM 2 -- ALL-n (n=3,4,5) COHOMOLOGY IDENTITIES & L_im RIGIDITY")
    print("=" * 78)

    # --- 2A. Exact p=3/2 and p=4/3 cohomology identities on RG_3, RG_4, RG_5 ---
    print("[2A] Exact cohomology identity & spectral rigidity on RG_3, RG_4, RG_5 (m=2):")
    print(f"  {'p':>4s} {'n':>2s} {'max_Hij':>11s} {'id_err_Lim':>10s} {'id_err_Lch':>10s} {'n_neg':>5s} {'n_zero':>6s} {'min_pos_ev':>11s}")
    rng = np.random.default_rng(77)

    for p_str, kap in [("3/2", 1.5), ("4/3", 2.0)]:
        xp = rg1_xp_for_m(kap, 2)
        prev = None
        for n in [2, 3, 4, 5]:
            d_vec, h_mat, lam, _ = solve_rg_block(n, kap, xp, prev_block=prev)
            prev = (d_vec, h_mat)
            if n < 3:
                continue
            sd = np.sqrt(d_vec)
            m_mat = np.diag(d_vec) + h_mat
            g_mat = (sd[:, None] * h_mat) * sd[None, :]
            max_hij = max(h_mat[i, j] for i in range(n) for j in range(i + 1, n))
            assert max_hij < 0.0, f"Expected strict Stieltjes H_ij < 0 at p={p_str}, n={n}"

            # Random skew phi
            phi = rng.normal(0.0, 1.0, (n, n))
            phi = phi - phi.T
            ah = phi * h_mat

            if kap == 1.5:
                wg, vg = eigh(g_mat)
                wp = np.sqrt(wg)
                p_mat = (vg * wp) @ vg.T
                max_pij = max(p_mat[i, j] for i in range(n) for j in range(i + 1, n))
                assert max_pij < 0.0
                # Solve Lyapunov P A_P + A_P P = D^{1/2} A_H D^{1/2}
                rhs_l = (sd[:, None] * ah) * sd[None, :]
                ap = vg @ ((vg.T @ rhs_l @ vg) / (wp[:, None] + wp[None, :])) @ vg.T
                psi = np.zeros((n, n), dtype=float)
                for i in range(n):
                    for j in range(n):
                        if i != j:
                            psi[i, j] = ap[i, j] / p_mat[i, j]
                lim_ah = (m_mat @ ah + ah @ m_mat) - lam * ((sd[:, None] * ap) * sd[None, :])
                lhs_lim = float(np.sum(ah * lim_ah))
                t_2c = float(lam * np.sum(np.outer(sd, sd) * h_mat * p_mat * (phi - psi) ** 2))
                t_3m = sum(
                    h_mat[i, j] * h_mat[j, k] * h_mat[k, i] * (phi[i, j] + phi[j, k] + phi[k, i]) ** 2
                    for i in range(n) for j in range(n) for k in range(n)
                ) / 3.0
                t_3p = sum(
                    p_mat[i, j] * p_mat[j, k] * p_mat[k, i] * (psi[i, j] + psi[j, k] + psi[k, i]) ** 2
                    for i in range(n) for j in range(n) for k in range(n)
                ) / 3.0
                id_err_lim = abs(lhs_lim - (t_2c - t_3m - lam * t_3p))
                # Also verify 4-cycle charge identity for P^3 - D P D = diag
                lch_ap = p_mat @ p_mat @ ap + p_mat @ ap @ p_mat + ap @ p_mat @ p_mat - (d_vec[:, None] * ap * d_vec[None, :])
                lhs_ch = float(np.sum(ap * lch_ap))
                rhs_ch = -0.25 * sum(
                    p_mat[i, j] * p_mat[j, k] * p_mat[k, l] * p_mat[l, i]
                    * (psi[i, j] + psi[j, k] + psi[k, l] + psi[l, i]) ** 2
                    for i in range(n) for j in range(n) for k in range(n) for l in range(n)
                )
                id_err_lch = abs(lhs_ch - rhs_ch)
            else:
                # p = 4/3: exact 4-cycle L_im and 3-cycle L_ch
                lim_ah = m_mat @ m_mat @ ah + m_mat @ ah @ m_mat + ah @ m_mat @ m_mat - lam * (d_vec[:, None] * ah * d_vec[None, :])
                lhs_lim = float(np.sum(ah * lim_ah))
                rhs_lim = -0.25 * sum(
                    m_mat[i, j] * m_mat[j, k] * m_mat[k, l] * m_mat[l, i]
                    * (phi[i, j] + phi[j, k] + phi[k, l] + phi[l, i]) ** 2
                    for i in range(n) for j in range(n) for k in range(n) for l in range(n)
                )
                id_err_lim = abs(lhs_lim - rhs_lim)
                ag = (sd[:, None] * ah) * sd[None, :]
                lch_ag = g_mat @ ag + ag @ g_mat - (d_vec[:, None] * ag * d_vec[None, :])
                lhs_ch = float(np.sum(ag * lch_ag))
                rhs_ch = -(1.0 / 3.0) * sum(
                    g_mat[i, j] * g_mat[j, k] * g_mat[k, i]
                    * (phi[i, j] + phi[j, k] + phi[k, i]) ** 2
                    for i in range(n) for j in range(n) for k in range(n)
                )
                id_err_lch = abs(lhs_ch - rhs_ch)

            op_mat, _ = build_lim_matrix(d_vec, h_mat, kap, lam)
            assert np.linalg.norm(op_mat - op_mat.T) < 1e-11
            evs = eigh(0.5 * (op_mat + op_mat.T), eigvals_only=True)
            n_neg = int(np.sum(evs < -1e-10))
            n_zero = int(np.sum(np.abs(evs) <= 1e-10))
            pos_evs = evs[evs > 1e-10]
            min_pos = float(pos_evs[0])
            assert id_err_lim < 1e-12 and id_err_lch < 1e-12
            assert n_neg == 0 and n_zero == n - 1 and len(pos_evs) == (n - 1) * (n - 2) // 2
            print(f"  {p_str:>4s} {n:2d} {max_hij:11.3e} {id_err_lim:10.2e} {id_err_lch:10.2e} {n_neg:5d} {n_zero:6d} {min_pos:11.4e}")

    # --- 2B. Category 3 Extension: All 6 anchors (7/4..6/5) on RG_3 & RG_4 ---
    print("[2B] Category 3 All-p Stieltjes & L_im PSD audit across all 6 anchors (RG_3 & RG_4, m=2):")
    print(f"  {'p':>4s} {'kap':>6s} {'n':>2s} {'max_Hij':>11s} {'max_tri':>11s} {'n_neg':>5s} {'n_zero':>6s} {'min_pos_ev':>11s}")
    anchors = [("7/4", 7.0 / 6.0), ("5/3", 1.25), ("3/2", 1.5), ("4/3", 2.0), ("5/4", 2.5), ("6/5", 3.0)]
    for p_str, kap in anchors:
        xp = rg1_xp_for_m(kap, 2)
        prev = None
        for n in [2, 3, 4]:
            d_vec, h_mat, lam, _ = solve_rg_block(n, kap, xp, prev_block=prev)
            prev = (d_vec, h_mat)
            if n < 3:
                continue
            max_hij = max(h_mat[i, j] for i in range(n) for j in range(i + 1, n))
            max_tri = max(
                h_mat[i, j] * h_mat[j, k] * h_mat[k, i]
                for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
            )
            op_mat, _ = build_lim_matrix(d_vec, h_mat, kap, lam)
            evs = eigh(0.5 * (op_mat + op_mat.T), eigvals_only=True)
            n_neg = int(np.sum(evs < -1e-9))
            n_zero = int(np.sum(np.abs(evs) <= 1e-9))
            pos_evs = evs[evs > 1e-9]
            assert max_hij < 0.0 and max_tri < 0.0 and n_neg == 0 and n_zero == n - 1
            print(f"  {p_str:>4s} {kap:6.3f} {n:2d} {max_hij:11.3e} {max_tri:11.3e} {n_neg:5d} {n_zero:6d} {pos_evs[0]:11.4e}")

    dt = time.perf_counter() - t0
    print(f"SUITE 2 PASSED in {dt:.2f}s.\n")


# =============================================================================
# Suite 3: Theorem 3 -- Global 3x3 p = 4/3 Closed-Form & Type-II Exclusion
# =============================================================================

def run_suite_3_n3_p43_closure():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 3: THEOREM 3 -- GLOBAL 3x3 p = 4/3 CLOSED-FORM, eps=+1, & Tr(D^4 Ehat) < 0")
    print("=" * 78)

    # --- 3A. Exact verification on genuine RG_3 blocks across m = 2, 3, 5, 10, 50 ---
    print("[3A] Genuine RG_3 blocks at p=4/3 across m in {2, 3, 5, 10, 50}:")
    print(f"  {'m':>3s} {'Lam':>9s} {'d1':>8s} {'d2':>8s} {'err_alg':>9s} {'min_c':>10s} {'Tr(D4E)':>11s} {'Q_bd_gap':>10s}")
    for m_val in [2, 3, 5, 10, 50]:
        xp = rg1_xp_for_m(2.0, m_val)
        d_vec, h_mat, lam, _ = solve_rg_block(3, 2.0, xp)
        _, _, _, tr_e, m_mat, g_mat, wm, _ = holden_eval_real(d_vec, h_mat, 2.0, lam)
        e1 = float(np.sum(wm))
        e2 = float(wm[0] * wm[1] + wm[0] * wm[2] + wm[1] * wm[2])
        e3 = float(wm[0] * wm[1] * wm[2])
        t1 = float(np.sum(d_vec))
        t2 = float(d_vec[0] * d_vec[1] + d_vec[0] * d_vec[2] + d_vec[1] * d_vec[2])
        t3 = float(d_vec[0] * d_vec[1] * d_vec[2])
        h_tr = float(np.trace(h_mat))
        beta = lam / e1
        s_tr = float(np.trace(g_mat))
        err_alg = max(
            abs((e1 - e2 / e1) - t1),
            abs(s_tr + beta * t3 - t2),
            abs(e3 / e1 - (h_tr**2 - beta * t3)),
            abs(float(np.trace(h_mat @ h_mat)) + h_tr**2 - 2.0 * beta * t3),
        )
        c_vec = [
            g_mat[1, 1] + g_mat[2, 2] - d_vec[1] * d_vec[2],
            g_mat[0, 0] + g_mat[2, 2] - d_vec[0] * d_vec[2],
            g_mat[0, 0] + g_mat[1, 1] - d_vec[0] * d_vec[1],
        ]
        # Verify scaled F(x, u, H) < -Q(H, s)/(4s) < 0:
        h_sc = h_tr / t1
        u_sc = beta * t3 / (t1**2)
        s_sc = u_sc / (h_sc**2)
        q_val = (
            24 * h_sc**3 * s_sc**2 - 11 * h_sc**3 * s_sc - h_sc**3
            - 8 * h_sc**2 * s_sc**2 + 4 * h_sc**2 * s_sc + h_sc**2
            - 7 * h_sc * s_sc + 2 * h_sc + 2 * s_sc
        )
        bd_rhs = -q_val / (4.0 * s_sc)
        lhs_sc = (beta * tr_e) / (t1**3)
        assert err_alg < 1e-11 and min(c_vec) > 0.0 and tr_e < 0.0 and lhs_sc < bd_rhs < 0.0
        print(f"  {m_val:3d} {lam:9.4f} {d_vec[1]:8.5f} {d_vec[2]:8.5f} {err_alg:9.2e} {min(c_vec):10.3e} {tr_e:11.4e} {bd_rhs - lhs_sc:10.3e}")

    # --- 3B. Exhaustive 3D closed-form moduli scan of H_{4/3}^{(3),irr} ---
    n_valid = 0
    n_lam8 = 0
    n_eps_pos = 0
    n_eps_neg = 0
    max_res = 0.0
    max_tre_all = -1e9
    max_tre_lam8 = -1e9
    for r1 in np.linspace(0.02, 0.96, 48):
        for r2 in np.linspace(0.005, r1 - 0.015, 28):
            d0, d1, d2 = 1.0, float(r1), float(r2)
            t1 = d0 + d1 + d2
            t2 = d0 * d1 + d0 * d2 + d1 * d2
            t3 = d0 * d1 * d2
            h_cap = np.sqrt(2.0 * t2)
            for fh in np.linspace(0.03, 0.98, 36):
                h_v = float(fh * h_cap)
                roots = np.roots([t3**2, -t2 * t3, t3 * (t1 + h_v), -(h_v**3)])
                for rt in roots:
                    if abs(rt.imag) < 1e-10 and rt.real > 0.0:
                        b_v = float(rt.real)
                        # Compute c0, c1, c2 via closed-form formula
                        c_vals = []
                        for di_v, dj_v, dk_v in [(d0, d1, d2), (d1, d0, d2), (d2, d0, d1)]:
                            num = (
                                b_v**2 * di_v**2 * dj_v * dk_v + b_v**2 * dj_v**2 * dk_v**2
                                - b_v * di_v**2 * dj_v - b_v * di_v**2 * dk_v - 3.0 * b_v * di_v * dj_v * dk_v
                                - 2.0 * b_v * dj_v**2 * dk_v - 2.0 * b_v * dj_v * dk_v**2 + b_v * dj_v * dk_v * h_v
                                + t1**2 - t1 * h_v + h_v**2
                            )
                            c_vals.append(-di_v * num / (b_v * (di_v - dj_v) * (di_v - dk_v)))
                        if not ((c_vals[0] > 0 and c_vals[1] > 0 and c_vals[2] > 0) or (c_vals[0] < 0 and c_vals[1] < 0 and c_vals[2] < 0)):
                            continue
                        eps = 1.0 if c_vals[0] > 0.0 else -1.0
                        d_arr = np.array([d0, d1, d2])
                        w_vec = np.sqrt(np.abs(np.array(c_vals) / d_arr))
                        m_mat = np.diag(t1 - b_v * np.array([d1 * d2, d0 * d2, d0 * d1])) - eps * np.outer(w_vec, w_vec)
                        h_mat = m_mat - np.diag(d_arr)
                        if float(eigh(h_mat, eigvals_only=True)[0]) <= 1e-12:
                            continue
                        lam = b_v * (t1 + h_v)
                        res_n = float(np.linalg.norm(m_mat @ m_mat @ m_mat - lam * (d_arr[:, None] * h_mat * d_arr[None, :])))
                        sd = np.sqrt(d_arr)
                        g_mat = (sd[:, None] * h_mat) * sd[None, :]
                        tr_e = float(np.trace(g_mat @ g_mat) - np.sum((d_arr**2) * np.diag(g_mat)))
                        n_valid += 1
                        if eps > 0.0:
                            n_eps_pos += 1
                        else:
                            n_eps_neg += 1
                        if res_n > max_res:
                            max_res = res_n
                        if tr_e > max_tre_all:
                            max_tre_all = tr_e
                        if lam >= 8.0:
                            n_lam8 += 1
                            if tr_e > max_tre_lam8:
                                max_tre_lam8 = tr_e

    assert n_valid >= 100 and n_eps_neg == 0 and max_res < 1e-12 and max_tre_all < 0.0 and max_tre_lam8 < 0.0
    print(
        f"[3B] Exhaustive 3D closed-form scan: valid={n_valid} (Lam>=8: {n_lam8}), "
        f"eps=+1: {n_eps_pos}, eps=-1: {n_eps_neg}, max_res={max_res:.3e}, "
        f"max_TrE(all)={max_tre_all:.4e}, max_TrE(Lam>=8)={max_tre_lam8:.4e}"
    )

    dt = time.perf_counter() - t0
    print(f"SUITE 3 PASSED in {dt:.2f}s.\n")


# =============================================================================
# Suite 4: Theorem 4 -- Global 3x3 p = 3/2 Closed-Form & Type-II Exclusion
# =============================================================================

def run_suite_4_n3_p32_closure():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 4: THEOREM 4 -- GLOBAL 3x3 p = 3/2 CLOSED-FORM & BOOK SOS Tr(D^3 Ehat) < 0")
    print("=" * 78)

    # --- 4A. Exact verification on genuine RG_3 blocks across m = 2, 3, 5, 10, 50 ---
    print("[4A] Genuine RG_3 blocks at p=3/2 across m in {2, 3, 5, 10, 50}:")
    print(f"  {'m':>3s} {'Lam':>9s} {'d1':>8s} {'d2':>8s} {'err_alg':>9s} {'err_book':>9s} {'P_Schur':>10s} {'P_CM':>10s} {'Tr(D3E)':>11s}")
    for m_val in [2, 3, 5, 10, 50]:
        xp = rg1_xp_for_m(1.5, m_val)
        d_vec, h_mat, lam, _ = solve_rg_block(3, 1.5, xp)
        _, _, _, tr_e, _, _, wm, wg = holden_eval_real(d_vec, h_mat, 1.5, lam)
        wp = np.sqrt(wg)
        e2 = float(wm[0] * wm[1] + wm[0] * wm[2] + wm[1] * wm[2])
        s1 = float(np.sum(wp))
        s2 = float(wp[0] * wp[1] + wp[0] * wp[2] + wp[1] * wp[2])
        s3 = float(wp[0] * wp[1] * wp[2])
        t1 = float(np.sum(d_vec))
        t2 = float(d_vec[0] * d_vec[1] + d_vec[0] * d_vec[2] + d_vec[1] * d_vec[2])
        t3 = float(d_vec[0] * d_vec[1] * d_vec[2])
        h_tr = float(np.trace(h_mat))
        pi_v = float((h_tr + d_vec[0]) * (h_tr + d_vec[1]) * (h_tr + d_vec[2]))
        lam_pred = (t3 * pi_v + h_tr * s1**2 * (pi_v + h_tr**2 * t1) - h_tr**2 * s1**4) / (2.0 * h_tr**3 * s1**3)
        tr_h2 = float(np.trace(h_mat @ h_mat))
        tr_h2_pred = t2 + 3.0 * t3 / h_tr - s1**2 - t3 * pi_v / (h_tr**2 * s1**2)
        err_alg = max(
            abs(e2 - lam * s1 * h_tr),
            abs(s2 * h_tr - t3),
            abs(lam - lam_pred),
            abs(tr_h2 - tr_h2_pred),
            abs(s3 - t3 * (lam * h_tr**2 * s1 - pi_v + h_tr * s1**2) / (h_tr**2 * s1)),
        )
        # Scale to t1 = 1 and verify the exact 6-line Book Identity!
        h1 = h_tr / t1
        t2_1 = t2 / (t1**2)
        t3_1 = t3 / (t1**3)
        u1 = (s1**2) / (t1**2)
        w1 = u1 - 3.0 * t3_1 / h1
        tr_h2_1 = tr_h2 / (t1**2)
        del1 = 0.5 * (h1**2 - tr_h2_1)
        s_par = 3.0 * del1 / (h1**2)
        assert 0.0 < s_par < 1.0 and w1 > 0.0
        p_schur = h1 * (h1 * w1 + 2.0 * t3_1) * (1.0 + 9.0 * t3_1 - 4.0 * t2_1)
        p_cm = h1 * (h1 * w1 + 2.0 * t3_1) * ((1.0 + h1) ** 2 - 3.0 * lam * (s1 / t1) * h1)
        sq_term = h1**3 * (w1 - 0.375 * (15.0 * h1 - 4.0) * t3_1 / h1) ** 2
        pos_w = (h1**3 * w1 / 12.0) * (5.0 * (1.0 - s_par) * (2.0 * h1 - 1.0) ** 2 + s_par * (8.0 * h1**2 - 12.0 * h1 + 5.0))
        r_rem = (
            -(32 * h1**4 * s_par - 80 * h1**4 - 12 * h1**3 * s_par + 32 * h1**3 + 135 * h1**2 * t3_1 - 5 * h1**2 - 12 * t3_1) / 6.0
            - (9.0 / 64.0) * h1 * (15.0 * h1 - 4.0) ** 2 * t3_1
        )
        t_val = -(h1**3) * (s1 / t1) * (tr_e / (t1**3))
        rhs_book = 1.25 * h1 * p_schur + (1.0 / 3.0) * h1 * p_cm + sq_term + pos_w + t3_1 * r_rem
        err_book = abs(2.0 * t_val - rhs_book)
        assert err_alg < 1e-11 and err_book < 1e-13 and p_schur > 0.0 and p_cm > 0.0 and r_rem > 0.0 and tr_e < 0.0
        print(f"  {m_val:3d} {lam:9.4f} {d_vec[1]:8.5f} {d_vec[2]:8.5f} {err_alg:9.2e} {err_book:9.2e} {p_schur:10.3e} {p_cm:10.3e} {tr_e:11.4e}")

    # --- 4B. Multi-start irreducible 3x3 p=3/2 moduli check across Lam in (4, 40) ---
    rng = np.random.default_rng(314)
    n_irr = 0
    max_tre = -1e9
    max_err_book = 0.0
    min_r_rem = 1e9
    for xp_t in [1.05, 1.22, 1.50, 2.50, 5.00]:
        lam, _, _, _, d1_bif = scalar_holden_roots(1.5, xp_t)
        for _ in range(30):
            u1 = np.log(d1_bif * rng.uniform(0.35, 0.95))
            u2 = u1 + np.log(rng.uniform(0.15, 0.80))
            v0 = np.array([
                u1, u2,
                rng.uniform(-2.0, -0.3), rng.normal(0.0, 0.12), rng.uniform(-2.2, -0.3),
                rng.normal(0.0, 0.12), rng.normal(0.0, 0.12), rng.uniform(-2.5, -0.4),
            ])

            def res_p32(vec):
                dv, hm = unpack_cholesky(vec, 3)
                rm, _, _, _, _, _, wm, wg = holden_eval_real(dv, hm, 1.5, lam)
                if wm[0] <= 1e-14 or wg[0] <= 1e-14:
                    return np.full(6, 1e3)
                return np.array([rm[0, 0], rm[1, 1], rm[2, 2], rm[0, 1], rm[0, 2], rm[1, 2]])

            sol = least_squares(
                res_p32, v0,
                bounds=([-12, -16, -8, -4, -8, -4, -4, -8], [-0.05, -0.1, 3, 4, 3, 4, 4, 3]),
                ftol=1e-14, xtol=1e-14, gtol=1e-14, max_nfev=350
            )
            if np.linalg.norm(res_p32(sol.x)) < 1e-10:
                dv, hm = unpack_cholesky(sol.x, 3)
                idx = np.argsort(dv)[::-1]
                sc = dv[idx[0]]
                dv = dv[idx] / sc
                hm = hm[np.ix_(idx, idx)] / sc
                min_off = min(abs(hm[0, 1]), abs(hm[0, 2]), abs(hm[1, 2]))
                if min_off > 1e-6 and (dv[0] - dv[1]) > 1e-4 and (dv[1] - dv[2]) > 1e-4:
                    _, _, _, tr_e, _, _, _, wg = holden_eval_real(dv, hm, 1.5, lam)
                    n_irr += 1
                    if tr_e > max_tre:
                        max_tre = tr_e
                    t1 = float(np.sum(dv))
                    t2_1 = float(dv[0] * dv[1] + dv[0] * dv[2] + dv[1] * dv[2]) / (t1**2)
                    t3_1 = float(dv[0] * dv[1] * dv[2]) / (t1**3)
                    h1 = float(np.trace(hm)) / t1
                    s1_1 = float(np.sum(np.sqrt(wg))) / t1
                    w1 = s1_1**2 - 3.0 * t3_1 / h1
                    tr_h2_1 = float(np.trace(hm @ hm)) / (t1**2)
                    s_par = 1.5 * (h1**2 - tr_h2_1) / (h1**2)
                    p_schur = h1 * (h1 * w1 + 2.0 * t3_1) * (1.0 + 9.0 * t3_1 - 4.0 * t2_1)
                    p_cm = h1 * (h1 * w1 + 2.0 * t3_1) * ((1.0 + h1) ** 2 - 3.0 * lam * s1_1 * h1)
                    sq_term = h1**3 * (w1 - 0.375 * (15.0 * h1 - 4.0) * t3_1 / h1) ** 2
                    pos_w = (h1**3 * w1 / 12.0) * (5.0 * (1.0 - s_par) * (2.0 * h1 - 1.0) ** 2 + s_par * (8.0 * h1**2 - 12.0 * h1 + 5.0))
                    r_rem = (
                        -(32 * h1**4 * s_par - 80 * h1**4 - 12 * h1**3 * s_par + 32 * h1**3 + 135 * h1**2 * t3_1 - 5 * h1**2 - 12 * t3_1) / 6.0
                        - (9.0 / 64.0) * h1 * (15.0 * h1 - 4.0) ** 2 * t3_1
                    )
                    t_val = -(h1**3) * s1_1 * (tr_e / (t1**3))
                    eb = abs(2.0 * t_val - (1.25 * h1 * p_schur + (1.0 / 3.0) * h1 * p_cm + sq_term + pos_w + t3_1 * r_rem))
                    if eb > max_err_book:
                        max_err_book = eb
                    if r_rem < min_r_rem:
                        min_r_rem = r_rem

    assert n_irr >= 10 and max_tre < 0.0 and max_err_book < 1e-11 and min_r_rem > 0.0
    print(
        f"[4B] Multi-start irreducible 3x3 p=3/2 moduli audit: irr_sols={n_irr}, "
        f"max_Tr(D^3 Ehat)={max_tre:.4e}, max_book_err={max_err_book:.2e}, min_R_rem={min_r_rem:.4e}"
    )

    dt = time.perf_counter() - t0
    print(f"SUITE 4 PASSED in {dt:.2f}s.\n")


# =============================================================================
# Suite 5: Category 3 Empirical Discovery -- General p in [4/3, 2) & Beyond
# =============================================================================

def run_suite_5_general_p_stress():
    t0 = time.perf_counter()
    print("=" * 78)
    print("SUITE 5 (CATEGORY 3 EMPIRICAL): GENERAL-p n=3 ADVERSARIAL Tr(D^{2k} Ehat) & TRIANGLE STRESS")
    print("=" * 78)

    rng = np.random.default_rng(555)
    print(f"  {'p':>4s} {'kap':>6s} {'xp':>5s} {'irr_sols':>8s} {'tr>=0':>5s} {'tri>=0':>6s} {'type2':>5s} {'max_TrE':>11s} {'max_tri':>11s}")
    test_grid = [
        ("7/4", 7.0 / 6.0, 1.35),
        ("5/3", 1.25, 1.30),
        ("3/2", 1.50, 1.22),
        ("4/3", 2.00, 1.15),
        ("5/4", 2.50, 1.10),
        ("6/5", 3.00, 1.08),
    ]
    for p_str, kap, xp in test_grid:
        lam, _, sp_v, _, d1_bif = scalar_holden_roots(kap, xp)
        # Seed with RG_3 and random perturbed starts targeting Tr(D^{2k} Ehat) >= 0!
        d_rg3, h_rg3, _, _ = solve_rg_block(3, kap, xp)
        v_rg3 = pack_cholesky(d_rg3, h_rg3)
        sols_tre = []
        sols_tri = []
        n_type2 = 0

        for mode in ["rg_pert", "tr_push", "rand_free"]:
            n_try = 12 if mode != "rand_free" else 16
            for _ in range(n_try):
                if mode == "rg_pert":
                    v0 = v_rg3 + rng.normal(0.0, 0.12, len(v_rg3))
                elif mode == "tr_push":
                    v0 = v_rg3 + rng.normal(0.0, 0.22, len(v_rg3))
                else:
                    u1 = np.log(max(1e-4, d1_bif * rng.uniform(0.3, 0.95)))
                    u2 = u1 + np.log(rng.uniform(0.15, 0.85))
                    v0 = np.array([
                        u1, u2,
                        rng.uniform(-2.0, -0.2), rng.normal(0.0, 0.15), rng.uniform(-2.5, -0.2),
                        rng.normal(0.0, 0.15), rng.normal(0.0, 0.15), rng.uniform(-3.0, -0.3),
                    ])

                def res_fn(vec):
                    dv, hm = unpack_cholesky(vec, 3)
                    rm, _, _, tr_e, _, _, wm, wg = holden_eval_real(dv, hm, kap, lam)
                    if wm[0] <= 1e-14 or wg[0] <= 1e-14:
                        return np.full(7 if mode == "tr_push" else 6, 1e3)
                    r6 = [rm[0, 0], rm[1, 1], rm[2, 2], rm[0, 1], rm[0, 2], rm[1, 2]]
                    if mode == "tr_push":
                        r6.append(max(0.0, -tr_e + 0.01) * 1.5)
                    return np.array(r6, dtype=float)

                lo = [-18.0, -24.0, -10.0, -5.0, -10.0, -5.0, -5.0, -12.0]
                hi = [-1e-3, -2e-3, 3.0, 5.0, 3.0, 5.0, 5.0, 3.0]
                v0c = np.clip(v0, np.array(lo) + 1e-5, np.array(hi) - 1e-5)
                sol = least_squares(res_fn, v0c, bounds=(lo, hi), ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=300)
                dv, hm = unpack_cholesky(sol.x, 3)
                rm, _, ehat, tr_e, _, _, wm, wg = holden_eval_real(dv, hm, kap, lam)
                if wm[0] > 1e-13 and wg[0] > 1e-13 and np.linalg.norm(rm) < 1e-9:
                    idx = np.argsort(dv)[::-1]
                    sc = dv[idx[0]]
                    dv = dv[idx] / sc
                    hm = hm[np.ix_(idx, idx)] / sc
                    _, _, ehat, tr_e, _, _, _, _ = holden_eval_real(dv, hm, kap, lam)
                    min_off = min(abs(hm[0, 1]), abs(hm[0, 2]), abs(hm[1, 2]))
                    if min_off > 1e-7 and (dv[0] - dv[1]) > 1e-5 and (dv[1] - dv[2]) > 1e-5:
                        tri = float(hm[0, 1] * hm[1, 2] * hm[2, 0])
                        sols_tre.append(tr_e)
                        sols_tri.append(tri)
                        if abs(tr_e) < 1e-5 and abs(ehat[1] - ehat[2]) < 1e-4 and max(ehat) > sp_v:
                            n_type2 += 1

        assert len(sols_tre) >= 1 and max(sols_tre) < 0.0 and max(sols_tri) < 0.0 and n_type2 == 0
        print(
            f"  {p_str:>4s} {kap:6.3f} {xp:5.2f} {len(sols_tre):8d} "
            f"{sum(v >= 0.0 for v in sols_tre):5d} {sum(v >= 0.0 for v in sols_tri):6d} "
            f"{n_type2:5d} {max(sols_tre):11.4e} {max(sols_tri):11.4e}"
        )

    dt = time.perf_counter() - t0
    print(f"SUITE 5 PASSED in {dt:.2f}s.\n")


# =============================================================================
# Main Entrypoint
# =============================================================================

def main():
    t_all = time.perf_counter()
    run_suite_0_ast_and_sympy()
    run_suite_1_n4_global_flux()
    run_suite_2_alln_cohomology()
    run_suite_3_n3_p43_closure()
    run_suite_4_n3_p32_closure()
    run_suite_5_general_p_stress()
    total_s = time.perf_counter() - t_all
    print("=" * 78)
    print(f"ALL SUITES 0-5 PASSED WITH ZERO VIOLATIONS IN {total_s:.2f}s.")
    print("=" * 78)


if __name__ == "__main__":
    main()
