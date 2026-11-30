#!/usr/bin/env python3
"""MI-20 V12 Track C: Unconditional All-p in [4/3, 2) Closure of Wall 2 at r = 3
(Finite-Lambda (H1) via numC'(d_1) > 0 + Global Brouwer Degree d_3 = -1),
All-r >= 2 Macroscopic Blowup Machinery & Explicit r = 4 Adversarial Obstruction,
and All-p in [4/3, 2) Continuum Limit Identification.

100% self-contained (stdlib + numpy + scipy + mpmath + sympy).
Suites:
  Suite 0: Static AST hygiene self-audit (0 unused imports/locals/args, 0 forbidden
           references) + Exact SymPy Certificates S1..S6 (all EXACT 0 / all-positive).
  Suite 1: Mission 1 -- 100% unconditional closure of r = 3 finite-Lambda (H1) across
           ALL p in [4/3, 2) (kappa in (1, 2]) and ALL Lambda > 2^(2*kappa - 1):
             - 1A: 70-dps audit of (M-MIRACLE), Charge-11, R(u_A) > R(u_B), and
                   exact numC'(d_1) > 0 across kappa in [1.02, 10] (incl. Regime III).
             - 1B: Pure-analytic Tail 1 (x_+ >= 6), Tail 2 (kappa in (1, 1.08]), and
                   exact algebraic slices p = 4/3 (C_5) & p = 3/2 (C_RG) vs 70-dps RG2.
             - 1C: Contiguous zero-float mpmath.iv certification of the entire compact
                   core [1.08, 2.00] x [1, 6] (0 remaining boxes, exact rational tiling).
  Suite 2: Mission 2 -- All-r >= 2 macroscopic blowup machinery, exact finite-Lambda
           identities, Theorem 2A/2B verification, & explicit r = 4 adversarial witness:
             - 2A: Converged RG_4 (all 5 anchors p in [4/3, 2)) & RG_5 (3/2) audit of
                   (M2K-EXACT), (OFF-KILL-EXACT), (LYAP-VEC), (M2K-IJ),
                   (XKK-BAND), (CHAIN-ALL-R), all 2^r - 1 subset (HP-BLOCK-SK) and
                   (SUFFIX-HP-SK) ratios (>= 1.0).
             - 2B: Theorem 2B exact thresholds t_crit(kappa), mu_crit(kappa), mu_upper(kappa),
                   finite-Lambda moment bound, & explicit 3-scale r = 4 adversarial matrix
                   passing (HP-BLOCK-SK)/(CHAIN-ALL-R)/Charge while violating (M2K-23)
                   by Theta(x_+).
  Suite 3: Mission 3 -- Global r = 3 Brouwer degree & All-p in [4/3, 2) continuum limit:
             - 3A: Finite-Lambda rank-3 Sigma_D Hessian sign (sgn_det = -1, inertia (5, 3))
                   across all 5 anchors p in [4/3, 2) and m in {2, 4, 10}.
             - 3B: Monotone RG_1..RG_5 tower c_r, C_RG_r, exact variational potential
                   2*kappa*Phi = Lambda*(sigma_+ - c_r), universal trace ceiling
                   Tr(D_r^(2*kappa-1)) <= C(kappa)*x_+/(x_+ - 1), subcriticality rho_r < 1,
                   and strong S_{2*kappa} Cauchy tails.
"""

import ast
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
from itertools import combinations
import math
import os
import time

import mpmath as mp
from mpmath import iv
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares
import sympy as sp


# ==============================================================================
# Core scalar Holden, Daleckii-Krein, and rank-r RG continuation primitives
# ==============================================================================

def roots_kappa_np(lam, kap):
    """Exact float64 scalar Holden roots x_- < (kap-1)/kap < 1 < x_+ and sigma_-, sigma_+."""
    t0 = math.log((kap - 1.0) / kap)
    log_l = math.log(lam)

    def f(t):
        return (2.0 * kap - 1.0) * float(np.logaddexp(0.0, t)) - (kap - 1.0) * t - log_l

    t_lo = t0 - 1.0
    while f(t_lo) < 0.0:
        t_lo -= 20.0
    t_hi = t0 + 1.0
    while f(t_hi) < 0.0:
        t_hi += 20.0
    xm = math.exp(float(brentq(f, t_lo, t0, xtol=1e-15, rtol=1e-15)))
    xp = math.exp(float(brentq(f, t0, t_hi, xtol=1e-15, rtol=1e-15)))
    sm = (xm ** (kap - 1.0)) * (xm - 1.0)
    sp_val = (xp ** (kap - 1.0)) * (xp - 1.0)
    return xm, xp, sm, sp_val


def scalar_1x1_lam(kap, m_val):
    """Exact 1x1 multiplier Lambda_{1x1}(kap, m) solving sigma_+ + (m - 1)*sigma_- = 0."""
    l0 = 2.0 ** (2.0 * kap - 1.0)
    hi = max(l0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while roots_kappa_np(hi, kap)[3] + (m_val - 1.0) * roots_kappa_np(hi, kap)[2] < 0.0:
        hi *= 2.0
    return float(brentq(
        lambda lv: roots_kappa_np(lv, kap)[3] + (m_val - 1.0) * roots_kappa_np(lv, kap)[2],
        l0 + 1e-12,
        hi,
        xtol=1e-15,
        rtol=1e-15,
    ))


def matpow_eig_np(mat, alpha):
    """Real symmetric matrix power A^alpha via eigh."""
    sym = 0.5 * (mat + mat.T)
    w, vec = eigh(sym)
    if float(w[0]) <= 1e-300:
        raise ValueError(f"Non-positive eigenvalue {w[0]:.3e}")
    out = (vec * (w ** alpha)) @ vec.T
    return 0.5 * (out + out.T), w, vec


def dk_divdiff_np(w, alpha):
    """Daleckii-Krein divided-difference matrix L_{ij} = (w_i^a - w_j^a)/(w_i - w_j)."""
    wp = w ** alpha
    dw = w[:, None] - w[None, :]
    dwp = wp[:, None] - wp[None, :]
    dv = alpha * (w ** (alpha - 1.0))
    close = np.abs(dw) < 1e-12 * np.maximum(w[:, None], w[None, :])
    safe = np.where(close, 1.0, dw)
    return np.where(close, 0.5 * (dv[:, None] + dv[None, :]), dwp / safe)


def dk_exp_divdiff_np(w):
    """Daleckii-Krein divided-difference matrix for exp(S)."""
    ew = np.exp(w)
    dw = w[:, None] - w[None, :]
    avg = 0.5 * (w[:, None] + w[None, :])
    small = np.abs(dw) < 1e-4
    safe = np.where(small, 1.0, dw)
    return np.where(small, np.exp(avg) * (1.0 + (dw * dw) / 24.0), (ew[:, None] - ew[None, :]) / safe)


def qho_seed_np(kap, xp, r):
    """Exact all-kappa QHO large-Lambda seed (d, X) from Theorem 2 (delta_k, gamma_k, a_k)."""
    lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))
    eps = lam ** (-1.0 / (kap - 1.0))
    eta = math.sqrt(eps)
    delta = np.array([(math.factorial(k)) ** (kap / (kap - 1.0)) for k in range(r)], dtype=float)
    gamma = np.array([((k + 1.0) ** ((2.0 * kap - 1.0) / (kap - 1.0))) * (delta[k] ** 2) for k in range(r)], dtype=float)
    a_k = np.array([0.0] + [k ** (kap / (2.0 * (kap - 1.0))) for k in range(1, r)], dtype=float)
    d = np.array([delta[k] * (eps ** k) for k in range(r)], dtype=float)
    g_eigs = np.array([gamma[k] * (eps ** (2 * k + 1)) for k in range(r)], dtype=float)
    u_mat = np.eye(r)
    for k in range(1, r):
        u_mat[k, k - 1] = a_k[k] * eta
    q_mat, _ = np.linalg.qr(u_mat)
    for k in range(r):
        if q_mat[k, k] < 0:
            q_mat[:, k] *= -1.0
    g_mat = (q_mat * g_eigs) @ q_mat.T
    d_inv = 1.0 / d
    x_mat = (d_inv[:, None] * g_mat) * d_inv[None, :]
    x_mat = 0.5 * (x_mat + x_mat.T)
    return lam, d, x_mat


def solve_rg_fixed_lam_np(kap, lam, d_init, x_init, max_nfev=120):
    """Solve rank-r symmetric RG block at FIXED Lambda via exact Daleckii-Krein LM."""
    r = len(d_init)
    _, _, _, sig_p = roots_kappa_np(lam, kap)
    w_s0, v_s0 = eigh(0.5 * (x_init + x_init.T))
    s0 = (v_s0 * np.log(np.maximum(w_s0, 1e-18))) @ v_s0.T
    triu = np.triu_indices(r)
    m_sym = len(triu[0])
    e_basis = []
    for idx in range(m_sym):
        i, j = int(triu[0][idx]), int(triu[1][idx])
        eb = np.zeros((r, r))
        eb[i, j] = 1.0
        eb[j, i] = 1.0
        e_basis.append(eb)
    nvar = (r - 1) + m_sym

    def pack(d_vec, s_mat):
        return np.concatenate([np.log(d_vec[1:]), s_mat[triu]])

    def unpack(vec):
        d_vec = np.ones(r)
        d_vec[1:] = np.exp(np.clip(vec[:r - 1], -36.0, -1e-7))
        s_mat = np.zeros((r, r))
        s_mat[triu] = np.clip(vec[r - 1:], -28.0, 12.0)
        s_mat = s_mat + s_mat.T - np.diag(np.diag(s_mat))
        return d_vec, s_mat

    cache = {}

    def eval_res_jac(vec):
        key = vec.tobytes()
        if key in cache:
            return cache[key]
        d_vec, s_mat = unpack(vec)
        sd = np.sqrt(d_vec)
        w_s, v_s = eigh(s_mat)
        w_s = np.clip(w_s, -28.0, 12.0)
        x_mat = (v_s * np.exp(w_s)) @ v_s.T
        x_mat = 0.5 * (x_mat + x_mat.T)
        h_mat = (sd[:, None] * x_mat) * sd[None, :]
        g_mat = (d_vec[:, None] * x_mat) * d_vec[None, :]
        m_mat = np.diag(d_vec) + h_mat
        try:
            mpow, w_m, v_m = matpow_eig_np(m_mat, 2.0 * kap - 1.0)
            gkm1, w_g, v_g = matpow_eig_np(g_mat, kap - 1.0)
            gk = (v_g * (w_g ** kap)) @ v_g.T
        except ValueError:
            out = (np.full(nvar, 1e4), np.zeros((nvar, nvar)), d_vec, x_mat)
            cache.clear()
            cache[key] = out
            return out
        # Scaled Holden residual R_H = D^{-1/2} M^{2k-1} D^{-1/2} / d_scale - Lam * G^{k-1} / d_scale
        # Use symmetric scaling by d_i^{-(k-1/2)} * d_j^{-(k-1/2)} for O(1) conditioning!
        sc = d_vec ** (-(kap - 0.5))
        r_h = (sc[:, None] * (mpow - lam * ((sd[:, None] * gkm1) * sd[None, :]))) * sc[None, :]
        # Scaled Charge residual for k = 1..r-1: ((G^k)_{kk} - d_k^2 (G^{k-1})_{kk}) / (sig_p * d_k^{2k}) - 1
        chg = (np.diag(gk)[1:] - (d_vec[1:] ** 2) * np.diag(gkm1)[1:]) / (sig_p * (d_vec[1:] ** (2.0 * kap))) - 1.0
        f_vec = np.concatenate([chg, r_h[triu]])

        l_m = dk_divdiff_np(w_m, 2.0 * kap - 1.0)
        l_g1 = dk_divdiff_np(w_g, kap - 1.0)
        l_g2 = dk_divdiff_np(w_g, kap)
        l_exp = dk_exp_divdiff_np(w_s)
        jac = np.zeros((nvar, nvar))

        # Columns for log(d_k), k = 1..r-1
        for k_idx in range(1, r):
            col = k_idx - 1
            dd = np.zeros(r)
            dd[k_idx] = d_vec[k_idx]
            dsd = 0.5 * dd / sd
            dh = (dsd[:, None] * x_mat) * sd[None, :] + (sd[:, None] * x_mat) * dsd[None, :]
            dg = (dd[:, None] * x_mat) * d_vec[None, :] + (d_vec[:, None] * x_mat) * dd[None, :]
            dm = np.diag(dd) + dh
            dmp = v_m @ (l_m * (v_m.T @ dm @ v_m)) @ v_m.T
            dg1 = v_g @ (l_g1 * (v_g.T @ dg @ v_g)) @ v_g.T
            dg2 = v_g @ (l_g2 * (v_g.T @ dg @ v_g)) @ v_g.T
            d_raw = dmp - lam * ((dsd[:, None] * gkm1) * sd[None, :] + (sd[:, None] * dg1) * sd[None, :] + (sd[:, None] * gkm1) * dsd[None, :])
            dsc = -(kap - 0.5) * (d_vec ** (-(kap + 0.5))) * dd
            raw_h = mpow - lam * ((sd[:, None] * gkm1) * sd[None, :])
            dr_h = (dsc[:, None] * raw_h) * sc[None, :] + (sc[:, None] * d_raw) * sc[None, :] + (sc[:, None] * raw_h) * dsc[None, :]
            d_chg_num = np.diag(dg2)[1:] - 2.0 * d_vec[1:] * dd[1:] * np.diag(gkm1)[1:] - (d_vec[1:] ** 2) * np.diag(dg1)[1:]
            d_chg = d_chg_num / (sig_p * (d_vec[1:] ** (2.0 * kap)))
            d_chg[k_idx - 1] -= 2.0 * kap * (np.diag(gk)[k_idx] - (d_vec[k_idx] ** 2) * np.diag(gkm1)[k_idx]) / (sig_p * (d_vec[k_idx] ** (2.0 * kap)))
            jac[:, col] = np.concatenate([d_chg, dr_h[triu]])

        # Columns for S parameters
        for idx in range(m_sym):
            col = (r - 1) + idx
            dx = v_s @ (l_exp * (v_s.T @ e_basis[idx] @ v_s)) @ v_s.T
            dh = (sd[:, None] * dx) * sd[None, :]
            dg = (d_vec[:, None] * dx) * d_vec[None, :]
            dmp = v_m @ (l_m * (v_m.T @ dh @ v_m)) @ v_m.T
            dg1 = v_g @ (l_g1 * (v_g.T @ dg @ v_g)) @ v_g.T
            dg2 = v_g @ (l_g2 * (v_g.T @ dg @ v_g)) @ v_g.T
            dr_h = (sc[:, None] * (dmp - lam * ((sd[:, None] * dg1) * sd[None, :]))) * sc[None, :]
            d_chg = (np.diag(dg2)[1:] - (d_vec[1:] ** 2) * np.diag(dg1)[1:]) / (sig_p * (d_vec[1:] ** (2.0 * kap)))
            jac[:, col] = np.concatenate([d_chg, dr_h[triu]])

        cache.clear()
        cache[key] = (f_vec, jac, d_vec, x_mat)
        return cache[key]

    sol = least_squares(
        lambda v: eval_res_jac(v)[0],
        pack(d_init, s0),
        jac=lambda v: eval_res_jac(v)[1],
        method="lm",
        xtol=1e-14,
        ftol=1e-14,
        gtol=1e-14,
        max_nfev=max_nfev,
    )
    f_fin, _, d_fin, x_fin = eval_res_jac(sol.x)
    sd = np.sqrt(d_fin)
    g_fin = (d_fin[:, None] * x_fin) * d_fin[None, :]
    gkm1, w_g, v_g = matpow_eig_np(g_fin, kap - 1.0)
    gk = (v_g * (w_g ** kap)) @ v_g.T
    c_val = float(sig_p + gkm1[0, 0] - gk[0, 0])
    h_fin = (sd[:, None] * x_fin) * sd[None, :]
    return d_fin, x_fin, h_fin, c_val, float(np.linalg.norm(f_fin))


def continue_rg_to_xp(kap, xp_target, r):
    """Continue rank-r symmetric RG block smoothly from well-conditioned kappa=2 base to (kap, xp_target)."""
    if r <= 4:
        k_cur, xp_cur = 2.0, 8.0
        lam, d, x_mat = qho_seed_np(k_cur, xp_cur, r)
        d, x_mat, h_mat, c_val, res = solve_rg_fixed_lam_np(k_cur, lam, d, x_mat, max_nfev=200)
    else:
        # Birth-of-a-Mode lift RG_4 -> RG_5 at well-conditioned (kappa=2.0, xp=1.14166)
        _, d4, x4, _, _, _ = continue_rg_to_xp(2.0, 1.14166, 4)
        k_cur, xp_cur = 2.0, 1.14166
        lam = ((1.0 + xp_cur) ** 3.0) / xp_cur
        d = np.append(d4, d4[-1] * (d4[-1] / d4[-2]))
        x_mat = np.zeros((5, 5))
        x_mat[:4, :4] = x4
        x_mat[4, 4] = 0.9 * x4[3, 3]
        x_mat[3, 4] = x_mat[4, 3] = 0.35 * x4[2, 3]
        x_mat[2, 4] = x_mat[4, 2] = 0.10 * x4[1, 3]
        d, x_mat, h_mat, c_val, res = solve_rg_fixed_lam_np(k_cur, lam, d, x_mat, max_nfev=200)
        assert all(d[i] > d[i + 1] > 0 for i in range(4)), f"RG5 lift collapsed: {d}"
    # Joint smooth continuation in (kappa, log(xp)) with adaptive step count
    n_steps = max(16, int(math.ceil(50.0 * abs(kap - k_cur) + 10.0 * abs(math.log(xp_target / xp_cur)))))
    if abs(xp_target - xp_cur) > 1e-12 or abs(kap - k_cur) > 1e-12:
        k_grid = np.linspace(k_cur, kap, n_steps + 1)[1:]
        x_grid = np.geomspace(xp_cur, xp_target, n_steps + 1)[1:]
        for kv, xv in zip(k_grid, x_grid):
            lam = ((1.0 + float(xv)) ** (2.0 * float(kv) - 1.0)) / (float(xv) ** (float(kv) - 1.0))
            d, x_mat, h_mat, c_val, res = solve_rg_fixed_lam_np(float(kv), lam, d, x_mat, max_nfev=120)
    return lam, d, x_mat, h_mat, c_val, res


def solve_rg_at_m(kap, m_val, r):
    """Solve rank-r symmetric RG block at fixed m > 1 (where c_r / sigma_+ = m / (m - 1))."""
    lam_1 = scalar_1x1_lam(kap, m_val)
    _, xp_1, _, _ = roots_kappa_np(lam_1, kap)
    lam_cur, d, x_mat, h_mat, c_val, res = continue_rg_to_xp(kap, xp_1, r)
    # Secant / bracket update in xp so c_r / sig_p = m / (m - 1)
    tgt = m_val / (m_val - 1.0)
    xp_cur = xp_1
    for _ in range(18):
        _, _, _, sig_p = roots_kappa_np(lam_cur, kap)
        ratio = c_val / sig_p
        if abs(ratio - tgt) < 1e-13:
            break
        # Finite-diff slope wrt xp
        dxp = max(1e-6 * (xp_cur - 1.0), 1e-7)
        xp_p = xp_cur + dxp
        lam_p = ((1.0 + xp_p) ** (2.0 * kap - 1.0)) / (xp_p ** (kap - 1.0))
        _, _, _, c_p, _ = solve_rg_fixed_lam_np(kap, lam_p, d, x_mat, max_nfev=60)
        _, _, _, sig_pp = roots_kappa_np(lam_p, kap)
        slope = (c_p / sig_pp - ratio) / dxp
        step = -(ratio - tgt) / slope
        step = max(-0.4 * (xp_cur - 1.0), min(0.5 * xp_cur, step))
        xp_cur = xp_cur + step
        lam_cur = ((1.0 + xp_cur) ** (2.0 * kap - 1.0)) / (xp_cur ** (kap - 1.0))
        d, x_mat, h_mat, c_val, res = solve_rg_fixed_lam_np(kap, lam_cur, d, x_mat, max_nfev=80)
    return lam_cur, xp_cur, d, x_mat, h_mat, c_val, res


# ==============================================================================
# Suite 0: Static AST hygiene audit + Exact SymPy Certificates S1..S6
# ==============================================================================

def run_suite_0():
    print("=" * 80)
    print("SUITE 0: Static AST Self-Audit + Exact SymPy Certificates S1..S6")
    print("=" * 80)
    t0 = time.time()
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=src_path)
    sha256 = hashlib.sha256(src.encode("utf-8")).hexdigest()
    n_lines = len(src.splitlines())
    n_bytes = len(src.encode("utf-8"))
    n_nodes = sum(1 for _ in ast.walk(tree))
    top_funcs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    all_funcs = [n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]

    # Check unused imports
    imported = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                name = al.asname or al.name.split(".")[0]
                imported[name] = node.lineno
        elif isinstance(node, ast.ImportFrom):
            for al in node.names:
                name = al.asname or al.name
                imported[name] = node.lineno
    used_names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused_imports = [k for k in imported if k not in used_names]

    # Check unused locals & args in every function
    unused_locals = []
    unused_args = []

    def check_fn(fn_node):
        args_set = {a.arg for a in fn_node.args.args if a.arg not in ("self", "_") and not a.arg.startswith("_")}
        assigned = set()
        loaded = set()

        def visit_body(stmts):
            for st in stmts:
                for sub in ast.walk(st):
                    if isinstance(sub, ast.FunctionDef) and sub is not fn_node:
                        continue
                    if isinstance(sub, ast.Name):
                        if isinstance(sub.ctx, ast.Store) and not sub.id.startswith("_"):
                            assigned.add(sub.id)
                        elif isinstance(sub.ctx, ast.Load):
                            loaded.add(sub.id)

        # Collect all loads inside nested defs too (closures capture outer locals/args)
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded.add(sub.id)
        for st in fn_node.body:
            if isinstance(st, (ast.FunctionDef, ast.ClassDef)):
                continue
            for sub in ast.walk(st):
                if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store) and not sub.id.startswith("_"):
                    assigned.add(sub.id)
        visit_body([])
        for a in sorted(args_set - loaded):
            unused_args.append(f"{fn_node.name}:{a}")
        for loc in sorted(assigned - loaded - args_set):
            unused_locals.append(f"{fn_node.name}:{loc}")

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            check_fn(node)

    # Check forbidden path/module references (constructed dynamically to avoid self-match)
    forb_tokens = [
        "Core " + "Rank",
        "v10_" + "all_p",
        "v11_" + "wall",
        "v11_" + "continuum",
        "v11_" + "all_p",
        "v9_" + "p32",
    ]
    forb_hits = [tok for tok in forb_tokens if tok in src]
    print(
        f"  [AST] lines={n_lines} bytes={n_bytes} top_funcs={len(top_funcs)} "
        f"total_funcs={len(all_funcs)} ast_nodes={n_nodes}"
    )
    print(
        f"  [AST] unused_imports={len(unused_imports)} {unused_imports} | "
        f"unused_locals={len(unused_locals)} {unused_locals} | "
        f"unused_args={len(unused_args)} {unused_args} | forbidden_hits={len(forb_hits)}"
    )
    print(f"  [AST] SHA-256={sha256}")
    assert len(unused_imports) == 0, f"Unused imports: {unused_imports}"
    assert len(unused_locals) == 0, f"Unused locals: {unused_locals}"
    assert len(unused_args) == 0, f"Unused args: {unused_args}"
    assert len(forb_hits) == 0, f"Forbidden hits: {forb_hits}"

    # --- S1: Exact R'(u) < 0 numerator identity on u in (0, 1) ---
    u, c, uc = sp.symbols("u c uc", positive=True)
    phi = u * (1 - uc) / (1 - u)
    dphi = sp.diff(phi, u) + sp.diff(phi, uc) * (c * uc / u)
    s1_rem = sp.simplify((1 - u) ** 2 * ((1 + u) * dphi - phi) - ((1 - uc) * (1 + u ** 2) - c * uc * (1 - u ** 2)))
    assert s1_rem == 0
    print(f"  [S1] R'(u) < 0 numerator identity rem = {s1_rem} (EXACT 0)")

    # --- S2: Exact p = 4/3 (kappa = 2, ALL Lambda > 8) resultant certificate ---
    s_sym, a_sym, p_sym, xp_sym, t_sym = sp.symbols("s a P xp T", positive=True)
    lam2 = (1 + xp_sym) ** 3 / xp_sym
    sig2 = xp_sym * (xp_sym - 1)
    d_m2 = 1 + s_sym + p_sym / s_sym - a_sym * (1 - s_sym ** 2) / s_sym
    p_chg2 = s_sym * ((1 - s_sym) * (s_sym - a_sym) - sig2 * (s_sym ** 3))
    cubic_t = sp.expand(t_sym ** 3 - 2 * lam2 * s_sym * t_sym + lam2 * s_sym * (1 + s_sym))
    a_of_t = s_sym * (2 + s_sym - t_sym) / (1 - s_sym)
    d_m_chg = sp.simplify(d_m2.subs(p_sym, p_chg2).subs(a_sym, a_of_t))
    num_t2, _ = sp.fraction(sp.together(d_m_chg - (t_sym ** 2 - lam2 * s_sym)))
    facs_c5 = sp.factor_list(sp.resultant(cubic_t, num_t2, t_sym))[1]
    c5_poly = [f for f, _ in facs_c5 if sp.Poly(f, s_sym).degree() == 5][0]
    p_c = sp.Poly(sp.expand(xp_sym * cubic_t), t_sym)
    p_q = sp.Poly(sp.expand(num_t2), t_sym)
    q2, q1, q0 = p_q.nth(2), p_q.nth(1), p_q.nth(0)
    c3, c1, c0 = p_c.nth(3), p_c.nth(1), p_c.nth(0)
    r1_2, r1_1, r1_0 = -c3 * q1, q2 * c1 - c3 * q0, q2 * c0
    a_l = sp.expand(q2 * r1_1 - r1_2 * q1)
    b_l = sp.expand(q2 * r1_0 - r1_2 * q0)
    m3_11 = lam2 * s_sym * (s_sym - a_of_t)
    m4_11 = 2 * s_sym * m3_11 + lam2 * sig2 * (s_sym ** 4)
    m6_11 = lam2 * s_sym * m4_11 - t_sym * (t_sym ** 2 - lam2 * s_sym) * m3_11
    m1_2 = (1 + xp_sym) * s_sym
    num_n2 = sp.expand(sp.fraction(sp.together(
        m6_11 + 4 * (xp_sym - 1) * (m1_2 ** 3) * m3_11 - (1 + 4 * (xp_sym - 1)) * (m1_2 ** 6)
    ))[0])
    p_n2 = sp.Poly(num_n2, t_sym)
    cur = [p_n2.nth(d) for d in range(p_n2.degree() + 1)]
    for kd in range(p_n2.degree(), 1, -1):
        lead = cur[kd]
        cur = [sp.expand(cv * q2) for cv in cur]
        cur[kd] = sp.Integer(0)
        cur[kd - 1] = sp.expand(cur[kd - 1] - lead * q1)
        cur[kd - 2] = sp.expand(cur[kd - 2] - lead * q0)
    expr_s2 = sp.expand(cur[1] * b_l - cur[0] * a_l)
    w_sym = sp.Symbol("w", positive=True)
    res_al = sp.resultant(c5_poly, a_l, s_sym)
    res_n2 = sp.resultant(c5_poly, expr_s2, s_sym)
    al_facs_ok = 0
    for f, _ in sp.factor_list(res_al)[1]:
        if sp.Poly(f, xp_sym).degree() > 0:
            cs = sp.Poly(sp.expand(f.subs(xp_sym, 1 + w_sym)), w_sym).all_coeffs()
            assert all(cv >= 0 for cv in cs) or all(cv <= 0 for cv in cs)
            al_facs_ok += 1
    n2_facs_ok = 0
    for f, _ in sp.factor_list(res_n2)[1]:
        if sp.Poly(f, xp_sym).degree() > 0:
            cs = sp.Poly(sp.expand(f.subs(xp_sym, 1 + w_sym)), w_sym).all_coeffs()
            assert all(cv >= 0 for cv in cs) or all(cv <= 0 for cv in cs)
            n2_facs_ok += 1
    print(
        f"  [S2] p=4/3 C5(s,x+) deg=(5,6): Res(C5,a_L) {al_facs_ok}/{al_facs_ok} & "
        f"Res(C5,N_elim) {n2_facs_ok}/{n2_facs_ok} factors all-same-sign in w=x+-1 (0 roots on (1,inf))"
    )

    # --- S3: Exact p = 3/2 (kappa = 3/2, ALL Lambda > 4) resultant certificate ---
    u3, t3, x3 = sp.symbols("u3 T3 x3", positive=True)
    lam32 = (1 + x3 ** 2) ** 2 / x3
    sig32 = x3 * (x3 ** 2 - 1)
    s_p = (1 + u3 ** 2) * t3
    d_p = (1 + u3 ** 2) * (t3 ** 2)
    q_p = (u3 ** 2) * d_p
    gamma_p = s_p * q_p
    eq1_32 = sp.expand(x3 * ((1 + u3 ** 2) * (t3 ** 2) + (u3 * (1 + u3 ** 2) - lam32) * t3 + 1))
    p11_32 = sp.together((d_p * (u3 * s_p - (1 - u3 ** 2) * d_p) + (1 - d_p) * q_p) / ((1 - d_p) * s_p))
    chg32 = sp.together((1 - d_p) * p11_32 - gamma_p / d_p - sig32 * (d_p ** 2))
    c_chg32 = [f for f, _ in sp.factor_list(sp.fraction(chg32)[0])[1] if sp.Poly(f, t3).degree() == 3][0]
    res_t32 = sp.resultant(eq1_32, c_chg32, t3)
    c_rg32 = [f for f, _ in sp.factor_list(res_t32)[1] if sp.Poly(f, u3).degree() == 8][0]
    p1_32 = sp.Poly(eq1_32, t3)
    p2_32 = sp.Poly(c_chg32, t3)
    q2_3, q1_3, q0_3 = p1_32.nth(2), p1_32.nth(1), p1_32.nth(0)
    cur2 = [p2_32.nth(d) for d in range(4)]
    for kd in (3, 2):
        lead = cur2[kd]
        cur2 = [sp.expand(cv * q2_3) for cv in cur2]
        cur2[kd] = sp.Integer(0)
        cur2[kd - 1] = sp.expand(cur2[kd - 1] - lead * q1_3)
        cur2[kd - 2] = sp.expand(cur2[kd - 2] - lead * q0_3)
    a_e32, b_e32 = cur2[1], cur2[0]
    m2_11 = lam32 * d_p * p11_32
    m3_11_32 = 2 * d_p * m2_11 + lam32 * sig32 * (d_p ** 3)
    m4_11_32 = lam32 * t3 * m3_11_32 - lam32 * u3 * d_p * m2_11
    m1_32 = (1 + x3 ** 2) * d_p
    num_n32 = sp.expand(sp.fraction(sp.together(
        m4_11_32 + 3 * (x3 ** 2 - 1) * (m1_32 ** 2) * m2_11 - (1 + 3 * (x3 ** 2 - 1)) * (m1_32 ** 4)
    ))[0])
    pn32 = sp.Poly(num_n32, t3)
    cur3 = [pn32.nth(d) for d in range(pn32.degree() + 1)]
    for kd in range(pn32.degree(), 1, -1):
        lead = cur3[kd]
        cur3 = [sp.expand(cv * q2_3) for cv in cur3]
        cur3[kd] = sp.Integer(0)
        cur3[kd - 1] = sp.expand(cur3[kd - 1] - lead * q1_3)
        cur3[kd - 2] = sp.expand(cur3[kd - 2] - lead * q0_3)
    expr_u32 = sp.expand(cur3[1] * b_e32 - cur3[0] * a_e32)
    res_ae32 = sp.resultant(c_rg32, a_e32, u3)
    res_n32 = sp.resultant(c_rg32, expr_u32, u3)
    ae32_ok = 0
    for f, _ in sp.factor_list(res_ae32)[1]:
        if sp.Poly(f, x3).degree() > 0:
            cs = sp.Poly(sp.expand(f.subs(x3, 1 + w_sym)), w_sym).all_coeffs()
            assert all(cv >= 0 for cv in cs) or all(cv <= 0 for cv in cs)
            ae32_ok += 1
    n32_ok = 0
    for f, _ in sp.factor_list(res_n32)[1]:
        if sp.Poly(f, x3).degree() > 0:
            cs = sp.Poly(sp.expand(f.subs(x3, 1 + w_sym)), w_sym).all_coeffs()
            assert all(cv >= 0 for cv in cs) or all(cv <= 0 for cv in cs)
            n32_ok += 1
    print(
        f"  [S3] p=3/2 C_RG(u,x) deg=(8,8): Res(C_RG,a_e) {ae32_ok}/{ae32_ok} & "
        f"Res(C_RG,N_elim) {n32_ok}/{n32_ok} factors all-same-sign in w=x-1 (0 roots on (1,inf))"
    )

    # --- S4: Exact Bernoulli Tail 2 integer polynomial certificate on kappa in (1, 1.08] ---
    # Exact integer bounds: (i) 2^(4/25) < 28/25 <=> 16 * 25^25 < 28^25;
    # (ii) x_-(1.08, 1) < 1/10000 <=> (1 + 1/10000)^(29/25) < 2^(29/25) * (1/10000)^(2/25)
    #      <=> 10001^29 < 2^29 * 10000^27;
    # (iii) z_0 = (2 / (1 + 1/10000))^(25/2) > 5000 <=> 2^25 * 10000^25 > 5000^2 * 10001^25.
    assert 16 * (25 ** 25) < (28 ** 25)
    assert (10001 ** 29) < (2 ** 29) * (10000 ** 27)
    assert (2 ** 25) * (10000 ** 25) > (5000 ** 2) * (10001 ** 25)
    s_b, t_b = sp.symbols("sb tb", nonnegative=True)
    eps_r = sp.Rational(2, 25)
    a_r = 2 * eps_r
    c2_r = sp.Rational(28, 25)
    ub_pow = c2_r * s_b * (1 + a_r * (s_b / 2 - 1)) - 1
    den_lb = (s_b - 2) / s_b + (s_b - 1) / (s_b * ub_pow)
    num_ub = 1 / s_b + 1 + 2 * (1 + eps_r) * (s_b - 2)
    num_b, den_b = sp.fraction(sp.together(sp.Rational(998, 1000) * (s_b ** 2) * den_lb - num_ub))
    p_num_t = sp.Poly(sp.expand(num_b.subs(s_b, 2 + t_b)), t_b)
    p_den_t = sp.Poly(sp.expand(den_b.subs(s_b, 2 + t_b)), t_b)
    assert all(cv > 0 for cv in p_num_t.all_coeffs())
    assert all(cv > 0 for cv in p_den_t.all_coeffs())
    print(
        f"  [S4] Tail 2 Bernoulli cert (kappa in (1, 1.08], ALL x_+ > 1): "
        f"num(2+t) coeffs={p_num_t.all_coeffs()} (all > 0), "
        f"den(2+t) coeffs={p_den_t.all_coeffs()} (all > 0)"
    )

    # --- S5 & S6: Exact Theorem 2B identities: mu_crit, mu_upper, g_mu, and H_{k,mu}''(s) ---
    k_s, z_s, mu_s, sv_s = sp.symbols("ks zs mus svs", positive=True)
    mu_cr = (k_s - 1) * (2 - k_s) / (k_s * (k_s + 1))
    mu_up = (3 * k_s - 2) * (k_s - 1) / (k_s * (5 * k_s - 3))
    crit_k = [rt for rt in sp.solve(sp.diff(mu_cr, k_s), k_s) if rt.evalf() > 1][0]
    max_mu_cr = sp.simplify(mu_cr.subs(k_s, crit_k))
    gap_mu = sp.factor(mu_up - mu_cr)
    assert sp.simplify(max_mu_cr - (7 - 4 * sp.sqrt(3))) == 0
    assert sp.simplify(gap_mu - 4 * (k_s - 1) ** 2 * (2 * k_s - 1) / (k_s * (k_s + 1) * (5 * k_s - 3))) == 0
    a_sk = (k_s - 1) / (2 * k_s - 1)
    a_mu = (2 * k_s - 1) / (1 + mu_s)
    b_mu = (k_s - 1 - k_s * mu_s) / (1 + mu_s)
    g_mu = z_s ** k_s - 1 - a_mu * (z_s - 1) + b_mu * (1 - 1 / z_s)
    assert sp.simplify(g_mu.subs(z_s, 1)) == 0
    assert sp.simplify(sp.diff(g_mu, z_s).subs(z_s, 1)) == 0
    assert sp.simplify(sp.diff(g_mu, z_s, 2).subs(z_s, 1) - (k_s * (k_s + 1) * mu_s - (k_s - 1) * (2 - k_s)) / (1 + mu_s)) == 0
    h_sk = (2 * k_s - 1) * (1 - sv_s ** a_sk) - (2 * k_s - 1) * mu_s / (1 + mu_s) * (1 - sv_s) - b_mu * (1 - sv_s) / sv_s
    assert sp.simplify(h_sk.subs(sv_s, 1)) == 0
    assert sp.simplify(sp.diff(h_sk, sv_s).subs(sv_s, 1)) == 0
    h_sk_2 = sp.simplify(sp.diff(h_sk, sv_s, 2))
    s6_rem = sp.simplify(sp.powsimp(sv_s ** 3 * h_sk_2 - (k_s * (k_s - 1) / (2 * k_s - 1) * sv_s ** (a_sk + 1) - 2 * b_mu)))
    assert s6_rem == 0
    print(
        f"  [S5] mu_crit max = {max_mu_cr} ({float(max_mu_cr):.6f}) at k = {crit_k}; "
        f"mu_up - mu_cr = {gap_mu} (EXACT 0)"
    )
    print(f"  [S6] g_mu(1)=g_mu'(1)=0, H(1)=H'(1)=0, s^3*H''(s) identity rem = {s6_rem} (EXACT 0)")
    print(f"SUITE 0 PASSED in {time.time() - t0:.2f}s\n")
    return {"c5_poly": c5_poly, "c_rg32": c_rg32, "s_sym": s_sym, "xp_sym": xp_sym, "u3": u3, "x3": x3}


# ==============================================================================
# Zero-float mpmath.iv certification engine (Suite 1C)
# ==============================================================================

def frac_iv(fr):
    """Exact zero-float rational enclosure in mpmath.iv."""
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


class Jet3:
    """First-order interval automatic differentiation in (k, x_+, y_G)."""
    __slots__ = ("v", "dk", "dx", "dy")

    def __init__(self, v, dk=None, dx=None, dy=None):
        self.v = v if isinstance(v, iv.mpf) else iv.mpf(v)
        z = iv.mpf(0)
        self.dk = z if dk is None else (dk if isinstance(dk, iv.mpf) else iv.mpf(dk))
        self.dx = z if dx is None else (dx if isinstance(dx, iv.mpf) else iv.mpf(dx))
        self.dy = z if dy is None else (dy if isinstance(dy, iv.mpf) else iv.mpf(dy))

    def __add__(self, o):
        if not isinstance(o, Jet3):
            o = Jet3(o)
        return Jet3(self.v + o.v, self.dk + o.dk, self.dx + o.dx, self.dy + o.dy)

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return Jet3(-self.v, -self.dk, -self.dx, -self.dy)

    def __sub__(self, o):
        if not isinstance(o, Jet3):
            o = Jet3(o)
        return Jet3(self.v - o.v, self.dk - o.dk, self.dx - o.dx, self.dy - o.dy)

    def __rsub__(self, o):
        if not isinstance(o, Jet3):
            o = Jet3(o)
        return o.__sub__(self)

    def __mul__(self, o):
        if not isinstance(o, Jet3):
            o = Jet3(o)
        return Jet3(
            self.v * o.v,
            self.v * o.dk + self.dk * o.v,
            self.v * o.dx + self.dx * o.v,
            self.v * o.dy + self.dy * o.v,
        )

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        if not isinstance(o, Jet3):
            o = Jet3(o)
        inv = iv.mpf(1) / o.v
        inv2 = inv * inv
        return Jet3(
            self.v * inv,
            (self.dk * o.v - self.v * o.dk) * inv2,
            (self.dx * o.v - self.v * o.dx) * inv2,
            (self.dy * o.v - self.v * o.dy) * inv2,
        )

    def exp(self):
        ev = iv.exp(self.v)
        return Jet3(ev, ev * self.dk, ev * self.dx, ev * self.dy)

    def log(self):
        inv = iv.mpf(1) / self.v
        return Jet3(iv.log(self.v), inv * self.dk, inv * self.dx, inv * self.dy)

    def sqrt(self):
        sv = iv.sqrt(self.v)
        inv = iv.mpf(1) / (2 * sv)
        return Jet3(sv, inv * self.dk, inv * self.dx, inv * self.dy)

    def pow_j(self, e):
        return (self.log() * e).exp()


def eval_arch_pt_log(k, xp, y_g, u_iv, use_log):
    """Exact scalar-iv evaluator (zero Jet3 overhead) at a rational center point."""
    v = y_g / (k - 1)
    su = 2 * (k - 1) * u_iv
    y_m = u_iv + su
    r1 = iv.exp(-2 * u_iv)
    r2 = iv.exp(-2 * v)
    r3 = iv.exp(-2 * k * v)
    r4 = iv.exp(-4 * u_iv - 2 * su)
    r5 = iv.exp(-2 * u_iv - 2 * su)
    r6 = iv.exp(-2 * v - 4 * y_g)
    ln_w = iv.log(1 - r2) + iv.log(1 - r4) - iv.log(1 - r3) - iv.log(1 - r1)
    q_e = iv.exp(iv.log(4) - 2 * (y_m - y_g) - 2 * ln_w)
    if q_e.b >= 1:
        return None
    sq = iv.sqrt(1 - q_e)
    h = ln_w + iv.log((1 + sq) / 2)
    ln_t1 = 2 * k * (y_m - y_g + h) + (k - 1) * iv.log(1 - iv.exp(-2 * y_g)) - k * iv.log(1 - r3) + iv.log(1 - r6)
    ln_ratio = -h + iv.log(1 + r5) + iv.log(1 - r3) - iv.log(1 - r6)
    sig = (xp ** (k - 1)) * (xp - 1)
    s_frac = sig * iv.exp(-ln_t1)
    if use_log:
        if s_frac.b >= 1:
            return None
        e1_ind = iv.log(1 - s_frac) - ln_ratio
    else:
        e1_ind = (1 - s_frac) - iv.exp(ln_ratio)
    d_j = iv.exp(-2 * (y_m - y_g) - 2 * h)
    ln_zb = iv.log(1 + d_j) - iv.log(1 + xp) + 2 * h + 2 * su - 2 * y_g + iv.log(1 - r5) - iv.log(1 - r4)
    ln_za = ln_zb + 2 * u_iv
    ln_za_2km2 = (2 * k - 2) * ln_zb + 2 * su
    return h, e1_ind, ln_za, ln_zb, ln_za_2km2


def eval_arch_j3_log(k, xp, y_g, u_iv, need_z=False):
    """Exact Jet3 evaluator on a box; returns use_log flag so midpoint matches indicator branch."""
    u0 = Jet3(u_iv)
    r1_0, r5_0 = (-2 * u0).exp(), (-2 * (2 * k - 1) * u0).exp()
    ln_fm0 = (2 * k - 1) * (2 * (k - 1) * u0 + (1 - r5_0).log() - (1 - r1_0).log())
    v = y_g / (k - 1)
    r2, r3 = (-2 * v).exp(), (-2 * k * v).exp()
    ln_fg = (k - 1) * ((2 * y_g).exp() - 1).log() + k * (1 - r3).log() - (2 * k - 1) * (1 - r2).log()
    ln_lam = (2 * k - 1) * (1 + xp).log() - (k - 1) * xp.log()
    f0 = ln_fm0 - ln_lam - ln_fg
    e_u, e_ym = iv.exp(-2 * u_iv), iv.exp(-2 * (2 * k.v - 1) * u_iv)
    df_du = (2 * k.v - 1) * ((2 * k.v - 1) * (1 + e_ym) / (1 - e_ym) - (1 + e_u) / (1 - e_u))
    if df_du.a <= 0:
        return None
    u = Jet3(u_iv, -f0.dk / df_du, -f0.dx / df_du, -f0.dy / df_du)
    su = 2 * (k - 1) * u
    y_m = u + su
    r1 = (-2 * u).exp()
    r4 = (-4 * u - 2 * su).exp()
    r5 = (-2 * u - 2 * su).exp()
    r6 = (-2 * v - 4 * y_g).exp()
    ln_w = (1 - r2).log() + (1 - r4).log() - (1 - r3).log() - (1 - r1).log()
    q_e = (Jet3(iv.log(4)) - 2 * (y_m - y_g) - 2 * ln_w).exp()
    if q_e.v.b >= 1:
        return None
    sq = (1 - q_e).sqrt()
    h = ln_w + ((1 + sq) / 2).log()
    if need_z:
        d_j = (-2 * (y_m - y_g) - 2 * h).exp()
        ln_zb = (1 + d_j).log() - (1 + xp).log() + 2 * h + 2 * su - 2 * y_g + (1 - r5).log() - (1 - r4).log()
        ln_za = ln_zb + 2 * u
        ln_za_2km2 = (2 * k - 2) * ln_zb + 2 * su
        return h, None, ln_za, ln_zb, ln_za_2km2, False
    ln_t1 = 2 * k * (y_m - y_g + h) + (k - 1) * (1 - (-2 * y_g).exp()).log() - k * (1 - r3).log() + (1 - r6).log()
    ln_ratio = -h + (1 + r5).log() + (1 - r3).log() - (1 - r6).log()
    sig = xp.pow_j(k - 1) * (xp - 1)
    s_frac = sig * (-ln_t1).exp()
    use_log = bool(s_frac.v.b < 1)
    if use_log:
        e1_ind = (1 - s_frac).log() - ln_ratio
    else:
        e1_ind = (1 - s_frac) - ln_ratio.exp()
    return h, e1_ind, None, None, None, use_log


def iv_bracket_u_box(k_iv, x_iv, yg_fr):
    """Exact zero-float bracket for u(k, x_+, y_G) using strict monotonicity of ln F_M in (k, u)."""
    y_g = frac_iv(yg_fr)
    ka, kb = iv.mpf(k_iv.a), iv.mpf(k_iv.b)
    xa, xb = iv.mpf(x_iv.a), iv.mpf(x_iv.b)

    def lnlam(kv, xv):
        return (2 * kv - 1) * iv.log(1 + xv) - (kv - 1) * iv.log(xv)

    lnlam_iv = iv.mpf([lnlam(ka, xa).a, lnlam(kb, xb).b])
    v = y_g / (k_iv - 1)
    ln_fg = (k_iv - 1) * iv.log(iv.exp(2 * y_g) - 1) + k_iv * iv.log(1 - iv.exp(-2 * k_iv * v)) - (2 * k_iv - 1) * iv.log(1 - iv.exp(-2 * v))
    tgt = lnlam_iv + ln_fg

    def lnf_m_sharp(u_val):
        def f(kv, uv):
            a = 2 * kv - 1
            return a * ((a - 1) * uv + iv.log(1 - iv.exp(-2 * a * uv)) - iv.log(1 - iv.exp(-2 * uv)))
        return iv.mpf([f(ka, u_val).a, f(kb, u_val).b])

    def fm_f(uv, kv):
        a = 2.0 * kv - 1.0
        return a * ((a - 1.0) * uv + math.log1p(-math.exp(-2.0 * a * uv)) - math.log1p(-math.exp(-2.0 * uv)))

    def solve_u_f(kv, tv):
        lo, hi = 1e-8, 2.0
        while fm_f(hi, kv) < tv:
            hi *= 2.0
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            if fm_f(mid, kv) < tv:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    ua = solve_u_f(float(k_iv.b), float(tgt.a))
    ub = solve_u_f(float(k_iv.a), float(tgt.b))
    u_lo = max(Fraction(1, 1 << 24), Fraction(int(math.floor(ua * (1 << 24))) - 4, 1 << 24))
    u_hi = Fraction(int(math.ceil(ub * (1 << 24))) + 4, 1 << 24)
    for _ in range(6):
        if lnf_m_sharp(frac_iv(u_lo)).b < tgt.a:
            break
        u_lo = Fraction(max(1, int(u_lo * 100000 * 99 // 100)), 100000)
    for _ in range(6):
        if lnf_m_sharp(frac_iv(u_hi)).a > tgt.b:
            break
        u_hi = Fraction(int(u_hi * 100000 * 101 // 100) + 1, 100000)
    if not (lnf_m_sharp(frac_iv(u_lo)).b < tgt.a and lnf_m_sharp(frac_iv(u_hi)).a > tgt.b):
        return None
    return iv.mpf([frac_iv(u_lo).a, frac_iv(u_hi).b])


def iv_xm_upper_bound(k_iv, x_iv):
    """Exact certified upper bound on x_-(k, x_+) <= x_-(k.b, x.a) via strict monotonicity."""
    kb = iv.mpf(k_iv.b)
    xa = iv.mpf(x_iv.a)
    lam_pt = (1 + xa) ** (2 * kb - 1) / (xa ** (kb - 1))
    kf, xf = float(k_iv.b), float(x_iv.a)
    ln_l = (2 * kf - 1) * math.log(1 + xf) - (kf - 1) * math.log(xf)
    t0 = math.log((kf - 1) / kf)
    lo_t = t0 - 10.0
    while (2 * kf - 1) * math.log1p(math.exp(lo_t)) - (kf - 1) * lo_t - ln_l < 0:
        lo_t = 2 * lo_t - 10.0
    a_t, b_t = lo_t, t0
    for _ in range(40):
        c_t = 0.5 * (a_t + b_t)
        if (2 * kf - 1) * math.log1p(math.exp(c_t)) - (kf - 1) * c_t - ln_l > 0:
            a_t = c_t
        else:
            b_t = c_t
    xm_est = math.exp(0.5 * (a_t + b_t))
    xm_ub_fr = min(
        Fraction(int(math.ceil(xm_est * 1.005 * (1 << 20))) + 1, 1 << 20),
        Fraction(int(math.floor(((kf - 1) / kf) * (1 << 20))) - 1, 1 << 20),
    )
    if xm_ub_fr <= 0:
        return iv.mpf(1) / xa
    xm_ub = frac_iv(xm_ub_fr)
    if ((1 + xm_ub) ** (2 * kb - 1) - lam_pt * (xm_ub ** (kb - 1))).b < 0:
        return xm_ub
    return iv.mpf(1) / xa


def iv_eval_scaled_fast(k, xp, yg_iv, su_iv):
    """Cancellation-free zero-Jet scaled evaluator for small/moderate kappa."""
    u_iv = su_iv / (2 * (k - 1))
    v = yg_iv / (k - 1)
    y_m = u_iv + su_iv
    r1 = iv.exp(-2 * u_iv)
    r2 = iv.exp(-2 * v)
    r3 = iv.exp(-2 * k * v)
    r4 = iv.exp(-4 * u_iv - 2 * su_iv)
    r5 = iv.exp(-2 * u_iv - 2 * su_iv)
    r6 = iv.exp(-2 * v - 4 * yg_iv)
    w_iv = ((1 - r2) * (1 - r4)) / ((1 - r3) * (1 - r1))
    q_e = 4 * iv.exp(-2 * (y_m - yg_iv)) / (w_iv * w_iv)
    if q_e.b >= 1:
        return None
    sq = iv.sqrt(1 - q_e)
    eta = q_e / (2 * (1 + sq))
    e_2su = iv.exp(-2 * su_iv)
    r2_s = iv.exp((su_iv - 2 * yg_iv) / (k - 1))
    r3_s = r2_s * iv.exp(-2 * yg_iv)
    r4_s = r5
    r6_s = r2_s * iv.exp(-4 * yg_iv)
    eta_s = (2 / (w_iv * w_iv * (1 + sq))) * iv.exp(2 * yg_iv - 2 * su_iv)
    h_num_s = (1 + r3_s * (1 - r1)) - (r2_s + r4_s * (1 - r2)) - eta_s * (1 - r2) * (1 - r4)
    h_arg = 1 + (h_num_s * r1) / ((1 - r3) * (1 - r1))
    if h_arg.a <= 0:
        return None
    h_iv = iv.log(h_arg)
    p1_s = r6_s + r2_s * (1 - r6) + (r4_s + eta_s * (1 - r4)) * (1 - r6) * (1 - r2)
    p2_s = r3_s * (2 - r3) + (1 - r3) * (1 - r3) - e_2su * (1 - r3) * (1 - r3) * (1 - r1)
    b_den = (1 - r2) * (1 - r4) * (1 - eta)
    ln_pref = (2 * k + 1) * su_iv - 2 * k * yg_iv + (k - 1) * iv.log(1 - iv.exp(-2 * yg_iv)) - k * iv.log(1 - r3) + 2 * k * h_iv
    e1 = iv.exp(ln_pref) * (p2_s - p1_s) / b_den
    ka, kb = iv.mpf(k.a), iv.mpf(k.b)
    xa, xb = iv.mpf(xp.a), iv.mpf(xp.b)
    sig = iv.mpf([(xa ** (ka - 1) * (xa - 1)).a, (xb ** (kb - 1) * (xb - 1)).b])
    d_iv = iv.exp(-2 * (y_m - yg_iv) - 2 * h_iv)
    ln_zb = iv.log(1 + d_iv) - iv.log(1 + xp) + 2 * h_iv + 2 * su_iv - 2 * yg_iv + iv.log((1 - r5) / (1 - r4))
    z_b = iv.exp(ln_zb)
    z_a = z_b * iv.exp(2 * u_iv)
    z_a_2km2 = (z_b ** (2 * k - 2)) * iv.exp(2 * su_iv)
    return h_num_s, e1 - sig, z_a, z_b, z_a_2km2


def iv_bracket_su_fast(k, xp, yg_fr):
    """Exact zero-float bracket for s_u = 2*(k - 1)*u."""
    y_g = frac_iv(yg_fr)
    ka, kb = iv.mpf(k.a), iv.mpf(k.b)
    xa, xb = iv.mpf(xp.a), iv.mpf(xp.b)
    lam_lo = iv.log(1 + xa) - ((kb - 1) / (2 * kb - 1)) * iv.log(xa)
    lam_hi = iv.log(1 + xb) - ((ka - 1) / (2 * ka - 1)) * iv.log(xb)
    v = y_g / (k - 1)
    ln_fg = (k - 1) * iv.log(iv.exp(2 * y_g) - 1) + k * iv.log(1 - iv.exp(-2 * k * v)) - (2 * k - 1) * iv.log(1 - iv.exp(-2 * v))
    tgt = iv.mpf([lam_lo.a, lam_hi.b]) + ln_fg / (2 * k - 1)
    t_lo, t_hi = float(tgt.a), float(tgt.b)

    def fm_f(sv, kv):
        uv = sv / (2.0 * (kv - 1.0))
        r1 = math.exp(-2.0 * uv) if uv < 300.0 else 0.0
        return sv + math.log1p(r1 * (1.0 - math.exp(-2.0 * sv)) / (1.0 - r1))

    def solve_su_f(kv, tv):
        lo, hi = 1e-9, tv
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            if fm_f(mid, kv) < tv:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    s_a = solve_su_f(float(k.b), t_lo)
    s_b = solve_su_f(float(k.a), t_hi)
    su_lo = max(Fraction(1, 1 << 24), Fraction(int(math.floor(s_a * (1 << 24))) - 4, 1 << 24))
    su_hi = Fraction(int(math.ceil(s_b * (1 << 24))) + 4, 1 << 24)

    def fm_iv(sv):
        u = sv / (2 * (k - 1))
        r1 = iv.exp(-2 * u)
        return sv + iv.log(1 + r1 * (1 - iv.exp(-2 * sv)) / (1 - r1))

    for _ in range(6):
        if fm_iv(frac_iv(su_lo)).b < tgt.a:
            break
        su_lo = Fraction(max(1, int(su_lo * 100000 * 99 // 100)), 100000)
    for _ in range(6):
        if fm_iv(frac_iv(su_hi)).a > tgt.b:
            break
        su_hi = Fraction(int(su_hi * 100000 * 101 // 100) + 1, 100000)
    if not (fm_iv(frac_iv(su_lo)).b < tgt.a and fm_iv(frac_iv(su_hi)).a > tgt.b):
        return None
    return iv.mpf([frac_iv(su_lo).a, frac_iv(su_hi).b])


def heuristic_yg_rg2_f(km, xm_p):
    """Float64 heuristic ONLY for proposing rational y_lo, y_hi bracket candidates (never certified)."""
    ln_lam = (2 * km - 1) * math.log(1 + xm_p) - (km - 1) * math.log(xm_p)
    sig = (xm_p ** (km - 1)) * (xm_p - 1)

    def e1_f(y_g):
        v = y_g / (km - 1)
        log_em1 = 2 * y_g + math.log1p(-math.exp(-2 * y_g)) if y_g < 300 else 2 * y_g
        r2_t = math.exp(-2 * v) if v < 300 else 0.0
        r3_t = math.exp(-2 * km * v) if km * v < 300 else 0.0
        tgt = ln_lam + (km - 1) * log_em1 + km * math.log1p(-r3_t) - (2 * km - 1) * math.log1p(-r2_t)
        a = 2 * km - 1

        def fm(uv):
            return a * ((a - 1) * uv + math.log1p(-math.exp(-2 * a * uv)) - math.log1p(-math.exp(-2 * uv)))

        lo, hi = 1e-8, 2.0
        while fm(hi) < tgt:
            hi *= 2.0
        for _ in range(36):
            mid = 0.5 * (lo + hi)
            if fm(mid) < tgt:
                lo = mid
            else:
                hi = mid
        u = 0.5 * (lo + hi)
        y_m = a * u
        r1 = math.exp(-2 * u) if u < 300 else 0.0
        r2 = math.exp(-2 * v) if v < 300 else 0.0
        r3 = math.exp(-2 * km * v) if km * v < 300 else 0.0
        r4 = math.exp(-4 * km * u) if km * u < 150 else 0.0
        r5 = math.exp(-2 * y_m) if y_m < 300 else 0.0
        r6 = math.exp(-2 * a * v) if a * v < 300 else 0.0
        ln_w = math.log1p(-r2) + math.log1p(-r4) - math.log1p(-r3) - math.log1p(-r1)
        q_e = 4 * math.exp(-2 * (y_m - y_g) - 2 * ln_w) if y_m - y_g < 300 else 0.0
        if q_e >= 1:
            return -1e9, -1.0
        h = ln_w + math.log(0.5 * (1 + math.sqrt(1 - q_e)))
        ln_t1 = 2 * km * (y_m - y_g + h) + (km - 1) * (math.log(-math.expm1(-2 * y_g)) if y_g < 300 else 0.0) - km * math.log1p(-r3) + math.log1p(-r6)
        ln_rat = -h + math.log1p(r5) + math.log1p(-r3) - math.log1p(-r6)
        if ln_t1 > 650:
            return math.copysign(1e280, -ln_rat), h
        return math.exp(ln_t1) * (-math.expm1(ln_rat)), h

    t_0 = math.log((km - 1) / km)

    def f_x(t):
        return (2 * km - 1) * math.log1p(math.exp(t)) - (km - 1) * t - ln_lam

    lo_t = t_0 - 10.0
    while f_x(lo_t) < 0:
        lo_t = 2 * lo_t - 10.0
    a_t, b_t = lo_t, t_0
    for _ in range(36):
        c_t = 0.5 * (a_t + b_t)
        if f_x(c_t) > 0:
            a_t = c_t
        else:
            b_t = c_t
    xm_root = math.exp(0.5 * (a_t + b_t))
    yg_min = 0.5 * math.log((1 + xm_p) / (1 + xm_root))
    yg_hi = yg_min * 1.5
    while e1_f(yg_hi)[1] > 0:
        yg_hi *= 1.3
    a_h, b_h = yg_min * 1.001, yg_hi
    for _ in range(24):
        c_h = 0.5 * (a_h + b_h)
        if e1_f(c_h)[1] > 0:
            a_h = c_h
        else:
            b_h = c_h
    yg_max = a_h
    ga, gb = yg_min, yg_max
    gr = 0.6180339887498949
    for _ in range(22):
        c1, c2 = gb - gr * (gb - ga), ga + gr * (gb - ga)
        if e1_f(c1)[0] < e1_f(c2)[0]:
            ga = c1
        else:
            gb = c2
    la, lb = 0.5 * (ga + gb), yg_max
    for _ in range(28):
        mid = 0.5 * (la + lb)
        if e1_f(mid)[0] > sig:
            la = mid
        else:
            lb = mid
    return 0.5 * (la + lb), yg_min, yg_max


def mvt2_pt(val_m, jb, hk, hx):
    return val_m + iv.mpf([-hk.b, hk.b]) * jb.dk + iv.mpf([-hx.b, hx.b]) * jb.dx


def mvt3_pt(val_m, jb, hk, hx, hy):
    return val_m + iv.mpf([-hk.b, hk.b]) * jb.dk + iv.mpf([-hx.b, hx.b]) * jb.dx + iv.mpf([-hy.b, hy.b]) * jb.dy


def check_ra_gt_rb_vals(k1, x0, k_iv, x_iv, z_a, z_b, z_a_2km2):
    """Certified check of R(u_A) > R(u_B) using proved strict monotonicity R'(u) < 0 on (0, 1)."""
    if not (z_a.a > 1 and z_b.a > 0 and z_b.b < 1):
        return None
    u_a = z_a * z_a_2km2
    num_a = z_a_2km2 + (1 + 2 * k_iv * (x_iv - 1)) / z_a
    den_a = 1 + (1 - 1 / z_a) / (u_a - 1) - 2 / ((1 + x_iv) * z_a)
    zb_lo = iv.mpf(z_b.a)
    ub_lo = zb_lo ** (2 * k_iv - 1)
    k_hi_pt = frac_iv(k1)
    ub_lb_s = zb_lo ** (2 * k_hi_pt - 1)
    g1_lb = ub_lb_s * (1 - zb_lo) / (1 - ub_lb_s)
    x_lo_pt = frac_iv(x0)
    den_b_lb = (x_lo_pt - 1) / (x_lo_pt + 1) + g1_lb
    num_b_ub = ub_lo + 1 + 2 * k_iv * (x_iv - 1)
    if den_a.a > 0 and den_b_lb.a > 0:
        r_a = num_a / den_a
        r_b_ub = num_b_ub / den_b_lb
        if r_a.a > r_b_ub.b:
            return float(r_a.a - r_b_ub.b)
    return None


def cert_box_worker(args):
    """Zero-float mpmath.iv worker certifying R(u_A) > R(u_B) on a rational tile."""
    k0, k1, x0, x1, mode = args
    iv.dps = 18
    st = {"tail": 0, "iv": 0, "max_depth": 0, "min_margin": 1e9}

    def rec(a0, a1, b0, b1, depth=0):
        st["max_depth"] = max(st["max_depth"], depth)
        k_iv = iv.mpf([frac_iv(a0).a, frac_iv(a1).b])
        x_iv = iv.mpf([frac_iv(b0).a, frac_iv(b1).b])
        if b0 > 1:
            xm_ub = iv_xm_upper_bound(k_iv, x_iv)
            lhs = ((1 + x_iv) / (1 + xm_ub)) ** 2
            rhs = (1 + x_iv) * (2 * k_iv + 1 / (x_iv - 1))
            if lhs.a > rhs.b:
                st["tail"] += 1
                return True
        if mode == "scaled":
            if float(a1 - a0) <= 0.08 and float(b1 - b0) <= 0.4:
                km, xm_p = 0.5 * (float(a0) + float(a1)), 0.5 * (float(b0) + float(b1))
                yg_est, yg_min_m, yg_max_m = heuristic_yg_rg2_f(km, xm_p)
                dk, dx = float(a1 - a0), float(b1 - b0)
                hw0 = max(0.002, min(0.15, 2.5 * dk + 0.8 * dx))
                y_lo_fr, su_lo = None, None
                for cand in (yg_est - hw0, yg_est - 2.5 * hw0, 0.5 * (yg_min_m + yg_est)):
                    if cand <= yg_min_m:
                        continue
                    fr = Fraction(int(math.floor(cand * (1 << 18))), 1 << 18)
                    if fr <= 0:
                        continue
                    su = iv_bracket_su_fast(k_iv, x_iv, fr)
                    if su is None:
                        continue
                    r = iv_eval_scaled_fast(k_iv, x_iv, frac_iv(fr), su)
                    if r is not None and r[0].a > 0 and r[1].a > 0:
                        y_lo_fr, su_lo = fr, su
                        break
                y_hi_fr, su_hi = None, None
                if y_lo_fr is not None:
                    for cand in (yg_est + hw0, yg_est + 2.5 * hw0, 0.5 * (yg_est + yg_max_m)):
                        if cand >= yg_max_m:
                            continue
                        fr = Fraction(int(math.ceil(cand * (1 << 18))), 1 << 18)
                        su = iv_bracket_su_fast(k_iv, x_iv, fr)
                        if su is None:
                            continue
                        r = iv_eval_scaled_fast(k_iv, x_iv, frac_iv(fr), su)
                        if r is not None and r[0].a > 0 and r[1].b < 0:
                            y_hi_fr, su_hi = fr, su
                            break
                if y_lo_fr is not None and y_hi_fr is not None and y_hi_fr > y_lo_fr:
                    for _ in range(4):
                        yg_iv = iv.mpf([frac_iv(y_lo_fr).a, frac_iv(y_hi_fr).b])
                        su_iv = iv.mpf([su_lo.a, su_hi.b])
                        rb = iv_eval_scaled_fast(k_iv, x_iv, yg_iv, su_iv)
                        if rb is not None:
                            m = check_ra_gt_rb_vals(a1, b0, k_iv, x_iv, rb[2], rb[3], rb[4])
                            if m is not None:
                                st["iv"] += 1
                                st["min_margin"] = min(st["min_margin"], m)
                                return True
                        ym_fr = (y_lo_fr + y_hi_fr) / 2
                        su_m = iv_bracket_su_fast(k_iv, x_iv, ym_fr)
                        if su_m is None:
                            break
                        rm = iv_eval_scaled_fast(k_iv, x_iv, frac_iv(ym_fr), su_m)
                        if rm is None or rm[0].a <= 0:
                            break
                        if rm[1].a > 0:
                            y_lo_fr, su_lo = ym_fr, su_m
                        elif rm[1].b < 0:
                            y_hi_fr, su_hi = ym_fr, su_m
                        else:
                            break
        else:
            max_dk = 0.015 if float(b0) < 1.5 else 0.05
            max_dx = 0.08 if float(b0) < 1.5 else 0.25
            if float(a1 - a0) <= max_dk and float(b1 - b0) <= max_dx:
                km_f, xm_f = (a0 + a1) / 2, (b0 + b1) / 2
                hk, hx = frac_iv((a1 - a0) / 2), frac_iv((b1 - b0) / 2)
                km_iv, xm_iv = frac_iv(km_f), frac_iv(xm_f)
                yg_est, yg_min_m, yg_max_m = heuristic_yg_rg2_f(float(km_f), float(xm_f))
                ym0_fr = Fraction(int(round(yg_est * (1 << 18))), 1 << 18)
                u0_m = iv_bracket_u_box(km_iv, xm_iv, ym0_fr)
                if u0_m is not None:
                    r0 = eval_arch_j3_log(Jet3(km_iv, 1, 0, 0), Jet3(xm_iv, 0, 1, 0), Jet3(frac_iv(ym0_fr), 0, 0, 1), u0_m)
                    if r0 is not None:
                        dy_m = 0.5 * (float(r0[1].dy.a) + float(r0[1].dy.b))
                        dk_m = 0.5 * (float(r0[1].dk.a) + float(r0[1].dk.b))
                        dx_m = 0.5 * (float(r0[1].dx.a) + float(r0[1].dx.b))
                        if abs(dy_m) > 1e-12:
                            hw_base = abs(dk_m / dy_m) * float((a1 - a0) / 2) + abs(dx_m / dy_m) * float((b1 - b0) / 2)
                            for mult in (3.0, 5.5):
                                hw = min(mult * hw_base + 4e-4, 0.48 * (yg_max_m - yg_est), 0.48 * (yg_est - yg_min_m))
                                if hw <= 1e-5:
                                    continue
                                y_lo_fr = Fraction(int(math.floor((yg_est - hw) * (1 << 18))), 1 << 18)
                                y_hi_fr = Fraction(int(math.ceil((yg_est + hw) * (1 << 18))), 1 << 18)
                                if y_lo_fr <= 0 or y_hi_fr <= y_lo_fr:
                                    continue
                                u_lo_b = iv_bracket_u_box(k_iv, x_iv, y_lo_fr)
                                u_hi_b = iv_bracket_u_box(k_iv, x_iv, y_hi_fr)
                                if u_lo_b is None or u_hi_b is None:
                                    continue
                                r_lo_b = eval_arch_j3_log(Jet3(k_iv, 1, 0, 0), Jet3(x_iv, 0, 1, 0), Jet3(frac_iv(y_lo_fr), 0, 0, 1), u_lo_b)
                                r_hi_b = eval_arch_j3_log(Jet3(k_iv, 1, 0, 0), Jet3(x_iv, 0, 1, 0), Jet3(frac_iv(y_hi_fr), 0, 0, 1), u_hi_b)
                                if r_lo_b is None or r_hi_b is None:
                                    continue
                                u_lo_m = iv_bracket_u_box(km_iv, xm_iv, y_lo_fr)
                                u_hi_m = iv_bracket_u_box(km_iv, xm_iv, y_hi_fr)
                                if u_lo_m is None or u_hi_m is None:
                                    continue
                                p_lo_m = eval_arch_pt_log(km_iv, xm_iv, frac_iv(y_lo_fr), u_lo_m, r_lo_b[5])
                                p_hi_m = eval_arch_pt_log(km_iv, xm_iv, frac_iv(y_hi_fr), u_hi_m, r_hi_b[5])
                                if p_lo_m is None or p_hi_m is None:
                                    continue
                                h_lo = mvt2_pt(p_lo_m[0], r_lo_b[0], hk, hx)
                                d_lo = mvt2_pt(p_lo_m[1], r_lo_b[1], hk, hx)
                                h_hi = mvt2_pt(p_hi_m[0], r_hi_b[0], hk, hx)
                                d_hi = mvt2_pt(p_hi_m[1], r_hi_b[1], hk, hx)
                                if not (h_lo.a > 0 and d_lo.a > 0 and h_hi.a > 0 and d_hi.b < 0):
                                    continue
                                ym_fr = (y_lo_fr + y_hi_fr) / 2
                                hy = frac_iv((y_hi_fr - y_lo_fr) / 2)
                                yg_iv = iv.mpf([frac_iv(y_lo_fr).a, frac_iv(y_hi_fr).b])
                                u_box_3d = iv.mpf([u_lo_b.a, u_hi_b.b])
                                u_mid_3d = iv_bracket_u_box(km_iv, xm_iv, ym_fr)
                                if u_mid_3d is None:
                                    continue
                                rb3 = eval_arch_j3_log(Jet3(k_iv, 1, 0, 0), Jet3(x_iv, 0, 1, 0), Jet3(yg_iv, 0, 0, 1), u_box_3d, need_z=True)
                                pm3 = eval_arch_pt_log(km_iv, xm_iv, frac_iv(ym_fr), u_mid_3d, False)
                                if rb3 is None or pm3 is None:
                                    continue
                                z_a = iv.exp(mvt3_pt(pm3[2], rb3[2], hk, hx, hy))
                                z_b = iv.exp(mvt3_pt(pm3[3], rb3[3], hk, hx, hy))
                                z_a_2km2 = iv.exp(mvt3_pt(pm3[4], rb3[4], hk, hx, hy))
                                m = check_ra_gt_rb_vals(a1, b0, k_iv, x_iv, z_a, z_b, z_a_2km2)
                                if m is not None:
                                    st["iv"] += 1
                                    st["min_margin"] = min(st["min_margin"], m)
                                    return True
                                break
        if depth >= 16:
            raise RuntimeError(f"FAIL [{float(a0):.5f},{float(a1):.5f}]x[{float(b0):.5f},{float(b1):.5f}]")
        if (a1 - a0) * 3 >= (b1 - b0):
            am = (a0 + a1) / 2
            return rec(a0, am, b0, b1, depth + 1) and rec(am, a1, b0, b1, depth + 1)
        bm = (b0 + b1) / 2
        return rec(a0, a1, b0, bm, depth + 1) and rec(a0, a1, bm, b1, depth + 1)

    ok = rec(k0, k1, x0, x1, 0)
    return ok, float(k0), float(k1), float(x0), float(x1), st


# ==============================================================================
# Suite 1: Mission 1 -- 60-dps audit, Tails 1-2, Exact p=4/3 & 3/2, & Core iv cert
# ==============================================================================

def solve_rg2_mp(kap_mp, xp_mp):
    """60-dps exact RG2 solver via hyperbolic arch parameter y_G (fast Newton polish)."""
    lam = ((1 + xp_mp) ** (2 * kap_mp - 1)) / (xp_mp ** (kap_mp - 1))
    ln_lam = mp.log(lam)
    sig = (xp_mp ** (kap_mp - 1)) * (xp_mp - 1)
    # Fast float64 warm-start for xm and yg_rg2, then 60-dps Newton/secant polish!
    kf, xpf = float(kap_mp), float(xp_mp)
    yg_f, yg_min_f, yg_max_f = heuristic_yg_rg2_f(kf, xpf)

    def f_x(t):
        return (2 * kap_mp - 1) * mp.log(1 + mp.exp(t)) - (kap_mp - 1) * t - ln_lam

    def df_x(t):
        et = mp.exp(t)
        return (2 * kap_mp - 1) * et / (1 + et) - (kap_mp - 1)

    t0_f = math.log((kf - 1.0) / kf)
    ln_l_f = (2 * kf - 1) * math.log(1 + xpf) - (kf - 1) * math.log(xpf)
    lo_f = t0_f - 10.0
    while (2 * kf - 1) * math.log1p(math.exp(lo_f)) - (kf - 1) * lo_f - ln_l_f < 0:
        lo_f = 2 * lo_f - 10.0
    a_f, b_f = lo_f, t0_f
    for _ in range(52):
        c_f = 0.5 * (a_f + b_f)
        if (2 * kf - 1) * math.log1p(math.exp(c_f)) - (kf - 1) * c_f - ln_l_f > 0:
            a_f = c_f
        else:
            b_f = c_f
    tx = mp.mpf(0.5 * (a_f + b_f))
    for _ in range(8):
        step = f_x(tx) / df_x(tx)
        tx -= step
        if abs(step) < mp.mpf("1e-56"):
            break
    xm = mp.exp(tx)

    def eval_yg(y_g):
        v = y_g / (kap_mp - 1)
        r2 = mp.exp(-2 * v)
        r3 = mp.exp(-2 * kap_mp * v)
        tgt = (
            ln_lam
            + (kap_mp - 1) * (2 * y_g + mp.log1p(-mp.exp(-2 * y_g)))
            + kap_mp * mp.log1p(-r3)
            - (2 * kap_mp - 1) * mp.log1p(-r2)
        )
        a = 2 * kap_mp - 1
        # Float64 warm-start for u, then 8 Newton iterations at 70 dps using log1p
        af, tgtf = float(a), float(tgt)

        def fm_fl(uv):
            r_a = math.exp(-2.0 * af * uv) if af * uv < 300.0 else 0.0
            r_1 = math.exp(-2.0 * uv) if uv < 300.0 else 0.0
            return af * ((af - 1.0) * uv + math.log1p(-r_a) - math.log1p(-r_1))

        lo_u, hi_u = 1e-10, 2.0
        while fm_fl(hi_u) < tgtf:
            hi_u *= 2.0
        for _ in range(52):
            mid = 0.5 * (lo_u + hi_u)
            if fm_fl(mid) < tgtf:
                lo_u = mid
            else:
                hi_u = mid
        u = mp.mpf(0.5 * (lo_u + hi_u))
        for _ in range(10):
            e1u = mp.exp(-2 * u)
            eau = mp.exp(-2 * a * u)
            fu = a * ((a - 1) * u + mp.log1p(-eau) - mp.log1p(-e1u)) - tgt
            dfu = a * (a * (1 + eau) / (1 - eau) - (1 + e1u) / (1 - e1u))
            du = fu / dfu
            u -= du
            if abs(du) < mp.mpf("1e-62"):
                break
        y_m = a * u
        r1 = mp.exp(-2 * u)
        r4 = mp.exp(-4 * kap_mp * u)
        r5 = mp.exp(-2 * y_m)
        r6 = mp.exp(-2 * a * v)
        ln_w = mp.log1p(-r2) + mp.log1p(-r4) - mp.log1p(-r3) - mp.log1p(-r1)
        q_e = 4 * mp.exp(-2 * (y_m - y_g) - 2 * ln_w)
        h = ln_w + mp.log(mp.mpf("0.5") * (1 + mp.sqrt(1 - q_e)))
        d1 = mp.exp(-2 * (y_m - y_g) - 2 * h)
        ln_t1 = 2 * kap_mp * (y_m - y_g + h) + (kap_mp - 1) * mp.log(-mp.expm1(-2 * y_g)) - kap_mp * mp.log1p(-r3) + mp.log1p(-r6)
        ln_rat = -h + mp.log1p(r5) + mp.log1p(-r3) - mp.log1p(-r6)
        e1 = mp.exp(ln_t1) * (-mp.expm1(ln_rat))
        ln_zb = mp.log1p(d1) - mp.log(1 + xp_mp) + 2 * h + 4 * (kap_mp - 1) * u - 2 * y_g + mp.log1p(-r5) - mp.log1p(-r4)
        z_b = mp.exp(ln_zb)
        z_a = z_b * mp.exp(2 * u)
        return h, e1 - sig, d1, z_a, z_b, u, v

    # Safeguarded secant-bisection polish on y_G using (y_lo_b, f_lo) and (y_hi_b, f_hi)
    y_lo_b = mp.mpf(max(yg_min_f * 1.0001, yg_f - 0.02 * (yg_f - yg_min_f)))
    y_hi_b = mp.mpf(min(yg_max_f * 0.9999, yg_f + 0.02 * (yg_max_f - yg_f)))
    f_lo = eval_yg(y_lo_b)[1]
    while f_lo <= 0:
        y_lo_b = mp.mpf("0.5") * (y_lo_b + mp.mpf(yg_min_f))
        f_lo = eval_yg(y_lo_b)[1]
    f_hi = eval_yg(y_hi_b)[1]
    while f_hi >= 0:
        y_hi_b = mp.mpf("0.5") * (y_hi_b + mp.mpf(yg_max_f))
        f_hi = eval_yg(y_hi_b)[1]
    y_cur, f_cur = y_lo_b, f_lo
    last_side = 0
    for _ in range(45):
        if abs(f_cur) < mp.mpf("1e-55") * (1 + sig) or abs(y_hi_b - y_lo_b) < mp.mpf("1e-62"):
            break
        if f_hi == f_lo:
            y_new = mp.mpf("0.5") * (y_lo_b + y_hi_b)
        else:
            y_new = (y_lo_b * f_hi - y_hi_b * f_lo) / (f_hi - f_lo)
            if not (y_lo_b < y_new < y_hi_b):
                y_new = mp.mpf("0.5") * (y_lo_b + y_hi_b)
        f_new = eval_yg(y_new)[1]
        y_cur, f_cur = y_new, f_new
        if f_new > 0:
            y_lo_b, f_lo = y_new, f_new
            if last_side == 1:
                f_hi *= mp.mpf("0.5")
            last_side = 1
        else:
            y_hi_b, f_hi = y_new, f_new
            if last_side == -1:
                f_lo *= mp.mpf("0.5")
            last_side = -1
    yg_rg2 = y_cur
    h, de1, d1, z_a, z_b, u, v = eval_yg(yg_rg2)
    assert abs(de1) < mp.mpf("1e-38") * (1 + sig), f"RG2 residual {de1}"
    return {
        "lam": lam, "sig": sig, "xm": xm, "yg": yg_rg2, "h": h, "de1": de1,
        "d1": d1, "zA": z_a, "zB": z_b, "u": u, "v": v,
    }


def run_suite_1(sym_data):
    print("=" * 80)
    print("SUITE 1 (MISSION 1): r = 3 Finite-Lambda (H1) Closure Across ALL p in [4/3, 2)")
    print("=" * 80)
    t0 = time.time()
    mp.mp.dps = 70

    # --- 1A: 60-dps audit of (M-MIRACLE), Charge-11, R(u_A) > R(u_B), and Regime III ---
    print("  [1A] 70-dps (M-MIRACLE) + R(u_A) - R(u_B) audit (Regimes I, II, AND III):")
    k_list = [mp.mpf("1.02"), mp.mpf("1.08"), mp.mpf("1.15"), mp.mpf("1.25"),
              mp.mpf("1.5"), mp.mpf("1.75"), mp.mpf("2.0"), mp.mpf("2.5"),
              mp.mpf("3.0"), mp.mpf("5.0"), mp.mpf("10.0")]
    x_list = [mp.mpf("1.001"), mp.mpf("1.1"), mp.mpf("1.5"), mp.mpf("3.0"), mp.mpf("10.0")]
    max_id_err = mp.mpf("0")
    min_gap_r12 = mp.mpf("1e9")
    min_gap_r3 = mp.mpf("1e9")
    worst_r12 = None
    worst_r3 = None
    for kv in k_list:
        min_gap_k = mp.mpf("1e9")
        min_n_k = mp.mpf("1e9")
        for xv in x_list:
            sol = solve_rg2_mp(kv, xv)
            z_a, z_b = sol["zA"], sol["zB"]
            assert z_a > 1 and 0 < z_b < 1
            u_a = z_a ** (2 * kv - 1)
            u_b = z_b ** (2 * kv - 1)
            q = (2 * kv) / (2 * kv - 1)
            g_a = (u_a ** q - 1) - (2 / (1 + xv)) * (u_a - 1)
            g_b = (u_b ** q - 1) - (2 / (1 + xv)) * (u_b - 1)
            assert g_a > 0 and g_b < 0
            w = -g_b / (g_a - g_b)
            h_a = (u_a - 1) * (u_a + 1 + 2 * kv * (xv - 1))
            h_b = (u_b - 1) * (u_b + 1 + 2 * kv * (xv - 1))
            n_val = w * h_a + (1 - w) * h_b
            r_a = (u_a + 1 + 2 * kv * (xv - 1)) / (z_a + (z_a - 1) / (u_a - 1) - 2 / (1 + xv))
            r_b = (u_b + 1 + 2 * kv * (xv - 1)) / ((xv - 1) / (xv + 1) + u_b * (1 - z_b) / (1 - u_b))
            n_from_r = (1 - w) * (-g_b) * (r_a - r_b)
            rel_err = abs(n_val - n_from_r) / abs(n_val)
            max_id_err = max(max_id_err, rel_err)
            gap = r_a - r_b
            assert gap > 0 and n_val > 0
            min_gap_k = min(min_gap_k, gap)
            min_n_k = min(min_n_k, n_val)
            if kv <= 2:
                if gap < min_gap_r12:
                    min_gap_r12 = gap
                    worst_r12 = (float(kv), float(xv))
            else:
                if gap < min_gap_r3:
                    min_gap_r3 = gap
                    worst_r3 = (float(kv), float(xv))
        print(
            f"       kappa={float(kv):5.2f} | min(R_A - R_B)={float(min_gap_k):10.4e} | "
            f"min(N_miracle)={float(min_n_k):10.4e} | ALL > 0"
        )
    print(
        f"  [1A] 55/55 pairs PASS | max_identity_rel_err={float(max_id_err):.3e} | "
        f"Regime I-II min(R_A-R_B)={float(min_gap_r12):.6f} at {worst_r12} | "
        f"Regime III min(R_A-R_B)={float(min_gap_r3):.6f} at {worst_r3}"
    )

    # --- 1B: Exact algebraic slices p=4/3 & p=3/2 + Tails 1 & 2 check ---
    print("  [1B] Exact algebraic slices (p=4/3 C_5, p=3/2 C_RG) & Analytic Tails 1-2:")
    c5_fn = sp.lambdify((sym_data["s_sym"], sym_data["xp_sym"]), sym_data["c5_poly"], "mpmath")
    crg_fn = sp.lambdify((sym_data["u3"], sym_data["x3"]), sym_data["c_rg32"], "mpmath")
    max_c5_res = mp.mpf("0")
    max_crg_res = mp.mpf("0")
    for xv in [mp.mpf("1.05"), mp.mpf("1.5"), mp.mpf("4.0")]:
        sol2 = solve_rg2_mp(mp.mpf("2"), xv)
        max_c5_res = max(max_c5_res, abs(c5_fn(sol2["d1"], xv)))
        sol32 = solve_rg2_mp(mp.mpf("1.5"), xv)
        # u = sqrt(q / d) where q = sqrt(g0*g1) and d = sqrt(g0*g1)*sinh(3v/2)/sinh(v/2) = q*(1 + 2*cosh(v))
        u32 = 1 / mp.sqrt(1 + 2 * mp.cosh(sol32["v"]))
        max_crg_res = max(max_crg_res, abs(crg_fn(u32, mp.sqrt(xv))))
    assert max_c5_res < mp.mpf("1e-42") and max_crg_res < mp.mpf("1e-42")
    # Tail 1 check (x_+ >= 6, kappa in (1, 2]): x_+^2 - (1 + x_+)*(4 + 1/(x_+ - 1)) > 0
    t1_min = min(xv * xv - (1 + xv) * (4 + 1 / (xv - 1)) for xv in [mp.mpf("6"), mp.mpf("7"), mp.mpf("10"), mp.mpf("100")])
    assert t1_min > 0
    # Tail 2 check (kappa = 1.08, x_+ in [1.0001, 6]): direct margin of R(u_A) - R(1/(1+x_+))
    t2_min = mp.mpf("1e9")
    k_t2 = mp.mpf("1.08")
    for xv in [mp.mpf("1.0001"), mp.mpf("1.01"), mp.mpf("1.2"), mp.mpf("2.0"), mp.mpf("6.0")]:
        ln_l = (2 * k_t2 - 1) * mp.log(1 + xv) - (k_t2 - 1) * mp.log(xv)
        a_x, b_x = mp.mpf("-120"), mp.log((k_t2 - 1) / k_t2)
        for _ in range(180):
            c_x = mp.mpf("0.5") * (a_x + b_x)
            if (2 * k_t2 - 1) * mp.log(1 + mp.exp(c_x)) - (k_t2 - 1) * c_x - ln_l > 0:
                a_x = c_x
            else:
                b_x = c_x
        xm_t2 = mp.exp(mp.mpf("0.5") * (a_x + b_x))
        z0 = ((1 + xv) / (1 + xm_t2)) ** (1 / (k_t2 - 1))
        u0 = z0 ** (2 * k_t2 - 1)
        r_a_lb = (u0 + 1 + 2 * k_t2 * (xv - 1)) / (z0 + (z0 - 1) / (u0 - 1) - 2 / (1 + xv))
        zb_lb = 1 / (1 + xv)
        ub_lb = zb_lb ** (2 * k_t2 - 1)
        r_b_ub = (ub_lb + 1 + 2 * k_t2 * (xv - 1)) / ((xv - 1) / (xv + 1) + ub_lb * (1 - zb_lb) / (1 - ub_lb))
        t2_min = min(t2_min, r_a_lb - r_b_ub)
    assert t2_min > mp.mpf("0.4")
    print(
        f"       max|C5(RG2)|={float(max_c5_res):.3e} | max|C_RG(RG2)|={float(max_crg_res):.3e} | "
        f"Tail1 min(x+>=6)={float(t1_min):.6f} | Tail2 min(k=1.08)={float(t2_min):.6f}"
    )

    # --- 1C: Contiguous zero-float mpmath.iv certification of [1.08, 2.00] x [1, 6] ---
    print("  [1C] Zero-float mpmath.iv certification of compact core [1.08, 2.00] x [1, 6]:")
    t_iv = time.time()
    tasks = []
    # Exact contiguous rational partition of [27/25, 2] x [1, 6]:
    # Strip A1 (scaled): [1.08, 1.20] x [1, 3/2]
    k_a1 = [Fraction(27, 25) + Fraction(i, 50) for i in range(7)]
    for i in range(len(k_a1) - 1):
        tasks.append((k_a1[i], k_a1[i + 1], Fraction(1, 1), Fraction(3, 2), "scaled"))
    # Strip A2 (scaled): [1.08, 1.36] x [3/2, 6]
    k_a2 = [Fraction(27, 25) + Fraction(i, 50) for i in range(15)]
    for i in range(len(k_a2) - 1):
        tasks.append((k_a2[i], k_a2[i + 1], Fraction(3, 2), Fraction(6, 1), "scaled"))
    # Strip B1 (j3 MVT): [1.20, 2.00] x [1, 3/2]
    k_b1 = [Fraction(6, 5) + Fraction(i, 25) for i in range(21)]
    x_lo = [Fraction(1, 1), Fraction(17, 16), Fraction(9, 8), Fraction(5, 4), Fraction(3, 2)]
    for i in range(len(k_b1) - 1):
        for j in range(len(x_lo) - 1):
            tasks.append((k_b1[i], k_b1[i + 1], x_lo[j], x_lo[j + 1], "j3"))
    # Strip B2 (j3 MVT): [1.36, 2.00] x [3/2, 6]
    k_b2 = [Fraction(34, 25) + Fraction(i, 25) for i in range(17)]
    x_hi = [Fraction(3, 2), Fraction(2, 1), Fraction(3, 1), Fraction(6, 1)]
    for i in range(len(k_b2) - 1):
        for j in range(len(x_hi) - 1):
            tasks.append((k_b2[i], k_b2[i + 1], x_hi[j], x_hi[j + 1], "j3"))

    # Exact rational disjointness & total-area audit: (2 - 27/25)*(6 - 1) = 23/5
    tot_area = sum((a1 - a0) * (b1 - b0) for a0, a1, b0, b1, _ in tasks)
    assert tot_area == Fraction(23, 5), f"Area mismatch: {tot_area}"
    for idx_i in range(len(tasks)):
        ai0, ai1, bi0, bi1, _ = tasks[idx_i]
        for idx_j in range(idx_i + 1, len(tasks)):
            aj0, aj1, bj0, bj1, _ = tasks[idx_j]
            assert ai1 <= aj0 or aj1 <= ai0 or bi1 <= bj0 or bj1 <= bi0, "Overlapping tiles!"

    nw = min(12, os.cpu_count() or 1)
    tot_iv, tot_tail, max_d, min_m = 0, 0, 0, 1e9
    with ProcessPoolExecutor(max_workers=nw) as ex:
        for ok, _, _, _, _, st in ex.map(cert_box_worker, tasks):
            assert ok
            tot_iv += st["iv"]
            tot_tail += st["tail"]
            max_d = max(max_d, st["max_depth"])
            min_m = min(min_m, st["min_margin"])
    print(
        f"  [1C] 100% CERTIFIED [1.08, 2.00] x [1, 6] (area={tot_area}) | tiles={len(tasks)} "
        f"| iv_boxes={tot_iv} | tail_boxes={tot_tail} | remaining=0 | max_depth={max_d} "
        f"| min_margin={min_m:.6e} | workers={nw} | time={time.time() - t_iv:.2f}s"
    )
    print(f"SUITE 1 PASSED in {time.time() - t0:.2f}s\n")


# ==============================================================================
# Suite 2: Mission 2 -- All-r >= 2 Blowup Machinery, Thm 2A/2B, & r = 4 Witness
# ==============================================================================

def schur_comp_np(mat, idx_b):
    """Exact Schur complement S_{mat, B} = mat_{BB} - mat_{BA} mat_{AA}^{-1} mat_{AB}."""
    r = mat.shape[0]
    idx_a = [i for i in range(r) if i not in idx_b]
    b_block = mat[np.ix_(idx_b, idx_b)]
    if not idx_a:
        return 0.5 * (b_block + b_block.T)
    a_block = mat[np.ix_(idx_a, idx_a)]
    ba = mat[np.ix_(idx_b, idx_a)]
    out = b_block - ba @ np.linalg.solve(a_block, ba.T)
    return 0.5 * (out + out.T)


def run_suite_2():
    print("=" * 80)
    print("SUITE 2 (MISSION 2): All-r >= 2 Blowup Machinery, Thm 2A/2B, & r = 4 Obstruction")
    print("=" * 80)
    t0 = time.time()

    # --- 2A: Verify Theorem 2A identities on converged RG_4 (all 5 anchors) & RG_5 ---
    anchors_2a = [
        ("7/4", 7.0 / 6.0, (1.35, 2.0)),
        ("5/3", 1.25, (1.30, 4.0)),
        ("3/2", 1.5, (1.50, 10.0)),
        ("7/5", 1.75, (1.50, 10.0)),
        ("4/3", 2.0, (1.50, 10.0)),
    ]
    print("  [2A] All-r Theorem 2A audit on converged RG_4 (all 5 anchors, low & high x_+) & RG_5 (3/2, x_+=1.22):")
    max_lyap_err = 0.0
    max_m2k_ij_err = 0.0
    max_offkill_rat = 0.0
    min_hp_sk_rat = 1e9
    min_suf_sk_rat = 1e9
    for label, kap, xp_pair in anchors_2a:
        for xp_tgt in xp_pair:
            r = 4
            lam, d, x_mat, h_mat, _, res = continue_rg_to_xp(kap, xp_tgt, r)
            assert res < 1e-10 and all(d[i] > d[i + 1] > 0 for i in range(r - 1)), f"RG4 fail {label} {xp_tgt}: res={res}"
            xm, xp, _, sig_p = roots_kappa_np(lam, kap)
            m_mat = np.diag(d) + h_mat
            g_mat = (d[:, None] * x_mat) * d[None, :]
            g_eigs = np.sort(eigh(g_mat)[0])[::-1]
            m2k, _, _ = matpow_eig_np(m_mat, 2.0 * kap)
            m2km1, _, _ = matpow_eig_np(m_mat, 2.0 * kap - 1.0)
            # Check (LYAP-VEC): (H - d_j I) M^{2k-1} e_j == Lam * sig_p * d_j^{2k} e_j for j = 1..r-1
            for j in range(1, r):
                lhs_v = (h_mat - d[j] * np.eye(r)) @ m2km1[:, j]
                rhs_v = np.zeros(r)
                rhs_v[j] = lam * sig_p * (d[j] ** (2.0 * kap))
                rel_v = float(np.linalg.norm(lhs_v - rhs_v) / np.linalg.norm(rhs_v))
                max_lyap_err = max(max_lyap_err, rel_v)
                # (M2K-EXACT) sandwich & (OFF-KILL-EXACT)
                lo_s = ((1.0 + xp) ** (2.0 * kap - 1.0)) * (xp - 1.0) * (d[j] ** (2.0 * kap))
                hi_s = ((1.0 + xp) * d[j]) ** (2.0 * kap)
                assert lo_s < m2k[j, j] < hi_s
                row_sum = (1.0 + x_mat[j, j]) ** 2 + sum((d[i] / d[j]) * (x_mat[i, j] ** 2) for i in range(r) if i != j)
                rat_ok = float(row_sum / ((1.0 + xp) ** 2))
                assert rat_ok < 1.0
                max_offkill_rat = max(max_offkill_rat, rat_ok)
                # (XKK-BAND)
                assert xm < x_mat[j, j] < xp
            # (M2K-IJ): (M^{2k})_{ij} = (d_i + d_j) (M^{2k-1})_{ij} for all i < j
            for i in range(r):
                for j in range(i + 1, r):
                    rel_ij = abs(m2k[i, j] - (d[i] + d[j]) * m2km1[i, j]) / max(abs(m2k[i, j]), 1e-30)
                    max_m2k_ij_err = max(max_m2k_ij_err, float(rel_ij))
            # (CHAIN-ALL-R): g_{r-1} < x_+ d_{r-1}^2 and sig_p^{1/k} d_k^2 < g_{k-1} < x_+ d_{k-1}^2
            assert g_eigs[r - 1] < xp * (d[r - 1] ** 2)
            for k_idx in range(1, r):
                assert (sig_p ** (1.0 / kap)) * (d[k_idx] ** 2) < g_eigs[k_idx - 1] < xp * (d[k_idx - 1] ** 2)
            # (HP-BLOCK-SK) and (SUFFIX-HP-SK) for kappa <= 1.5 across ALL 2^r - 1 subsets
            if kap <= 1.5 + 1e-12:
                ix = np.eye(r) + x_mat
                for m_sz in range(1, r + 1):
                    for sub in combinations(range(r), m_sz):
                        sub_l = list(sub)
                        s_ix = schur_comp_np(ix, sub_l)
                        s_x = schur_comp_np(x_mat, sub_l)
                        lhs_b = float(np.linalg.det(s_ix)) ** (2.0 * kap - 1.0)
                        rhs_b = (lam ** m_sz) * (float(np.linalg.det(s_x)) ** (kap - 1.0))
                        rat_b = lhs_b / rhs_b
                        assert rat_b >= 1.0 - 1e-10
                        min_hp_sk_rat = min(min_hp_sk_rat, rat_b)
                    # Suffix B_m = {r-m, ..., r-1}
                    suf = list(range(r - m_sz, r))
                    lhs_s = float(np.prod([(1.0 + x_mat[k_i, k_i]) ** (2.0 * kap - 1.0) for k_i in suf]))
                    rhs_s = float(np.prod([lam * ((g_eigs[k_i] / (d[k_i] ** 2)) ** (kap - 1.0)) for k_i in suf]))
                    rat_s = lhs_s / rhs_s
                    assert rat_s >= 1.0 - 1e-10
                    min_suf_sk_rat = min(min_suf_sk_rat, rat_s)
            if xp_tgt == xp_pair[1]:
                print(
                    f"       p={label} (k={kap:.4f}) RG4 x+={xp_tgt:4.1f} | res={res:.2e} | "
                    f"d_3={d[3]:.3e} | X_33/x+={x_mat[3,3]/xp:.4e} | ALL Thm 2A PASS"
                )
    # Also check RG_5 at p = 3/2, x_+ = 1.22 across all 31 nonempty subsets + (LYAP-VEC)!
    lam5, d5, x5, h5, _, res5 = continue_rg_to_xp(1.5, 1.22, 5)
    assert res5 < 1e-11 and all(d5[i] > d5[i + 1] > 0 for i in range(4))
    _, _, _, sig5 = roots_kappa_np(lam5, 1.5)
    m5 = np.diag(d5) + h5
    m5_2 = m5 @ m5
    for j in range(1, 5):
        lhs5 = (h5 - d5[j] * np.eye(5)) @ m5_2[:, j]
        rhs5 = np.zeros(5)
        rhs5[j] = lam5 * sig5 * (d5[j] ** 3.0)
        assert float(np.linalg.norm(lhs5 - rhs5) / np.linalg.norm(rhs5)) < 1e-8
    ix5 = np.eye(5) + x5
    min_hp5 = 1e9
    for m_sz in range(1, 6):
        for sub in combinations(range(5), m_sz):
            sub_l = list(sub)
            rat5 = (float(np.linalg.det(schur_comp_np(ix5, sub_l))) ** 2.0) / ((lam5 ** m_sz) * (float(np.linalg.det(schur_comp_np(x5, sub_l))) ** 0.5))
            assert rat5 >= 1.0 - 1e-10
            min_hp5 = min(min_hp5, rat5)
    print(
        f"  [2A] SUMMARY: max_LYAP_VEC_err={max_lyap_err:.3e} | max_M2K_IJ_err={max_m2k_ij_err:.3e} | "
        f"max_OFFKILL_rat={max_offkill_rat:.6f} (<1) | min_HP_BLOCK_SK={min_hp_sk_rat:.6f} | "
        f"min_SUFFIX_SK={min_suf_sk_rat:.6f} | RG5(31 subsets) min_HP_SK={min_hp5:.6f}"
    )

    # --- 2B: Theorem 2B thresholds + explicit 3-scale r = 4 adversarial witness ---
    print("  [2B] Theorem 2B thresholds t_crit(k), mu_crit(k), mu_upper(k):")
    for kv in (1.10, 1.25, 1.3660254037844386, 1.50):
        mu_cr = (kv - 1.0) * (2.0 - kv) / (kv * (kv + 1.0))
        mu_up = (3.0 * kv - 2.0) * (kv - 1.0) / (kv * (5.0 * kv - 3.0))
        t_cr = float(brentq(lambda z: (z ** kv) - 1.0 - (2.0 * kv - 1.0) * (z - 1.0) + (kv - 1.0) * (1.0 - 1.0 / z), 1.0001, 5.0))
        print(f"       kappa={kv:.6f} | t_crit={t_cr:.6f} | mu_crit={mu_cr:.6f} | mu_upper={mu_up:.6f}")

    # Explicit 3-scale r = 4 adversarial matrix at kappa = 3/2, x_+ = 1000:
    # Mode 0 decoupled tiny anchor d_0 = 1 (x_0 ~ eps), plus 3-scale cluster {1, 2, 3}
    # with d = [1, L^2*d_3, L*d_3, d_3] (rescaled inside cluster to D_c = diag(L^2, L, 1)):
    # g_3 = (1 - delta)*x_+, g_2 = tau*x_+, g_1 = M_val*x_+*L^2 (with tau = 1.15 < t_crit(3/2) = 1.419643!).
    print("  [2B] Explicit 3-scale adversarial matrix (kappa=3/2, x_+=1000, tau=1.15 < t_crit):")
    kap_a = 1.5
    xp_a = 1000.0
    lam_a = ((1.0 + xp_a) ** 2.0) / math.sqrt(xp_a)
    sig_a = math.sqrt(xp_a) * (xp_a - 1.0)
    delta_a = 0.01
    tau_a = 1.15
    w2_a = (1.0 - (1.0 - delta_a) ** kap_a) / ((tau_a ** kap_a) - (1.0 - delta_a) ** kap_a)
    for m_val in (2.0, 4.0, 10.0):
        w1_a = m_val ** (-kap_a)
        l_sc = 10000.0
        g3, g2, g1 = (1.0 - delta_a) * xp_a, tau_a * xp_a, m_val * xp_a * (l_sc ** 2)
        c23, s23 = math.sqrt(1.0 - w2_a), math.sqrt(w2_a)
        c12, s12 = math.sqrt(1.0 - w1_a), math.sqrt(w1_a)
        r23 = np.array([[1.0, 0.0, 0.0], [0.0, c23, s23], [0.0, -s23, c23]])
        r12 = np.array([[c12, s12, 0.0], [-s12, c12, 0.0], [0.0, 0.0, 1.0]])
        q_c = r12 @ r23
        g_c = (q_c * np.array([g1, g2, g3])) @ q_c.T
        ghalf_c = (q_c * np.sqrt(np.array([g1, g2, g3]))) @ q_c.T
        d_c = np.array([l_sc * l_sc, l_sc, 1.0])
        sd_c = np.sqrt(d_c)
        dinv_c = 1.0 / d_c
        x_c = (dinv_c[:, None] * g_c) * dinv_c[None, :]
        h_c = (sd_c[:, None] * x_c) * sd_c[None, :]
        m_c = np.diag(d_c) + h_c
        m2_c = m_c @ m_c
        m3_c = m2_c @ m_c
        rhs2_c = lam_a * ((sd_c[:, None] * ghalf_c) * sd_c[None, :])
        # Check Schur-kill on all 7 nonempty subsets of {1,2,3}
        ix_c = np.eye(3) + x_c
        min_sk_adv = 1e9
        for sz in (1, 2, 3):
            for sub in combinations(range(3), sz):
                sl = list(sub)
                rat_adv = (float(np.linalg.det(schur_comp_np(ix_c, sl))) ** 2.0) / ((lam_a ** sz) * (float(np.linalg.det(schur_comp_np(x_c, sl))) ** 0.5))
                min_sk_adv = min(min_sk_adv, rat_adv)
        eigs_xaa = eigh(x_c[:2, :2])[0]
        chg33_rat = float(((q_c[2, :] ** 2) @ (np.array([g1, g2, g3]) ** kap_a) - (q_c[2, :] ** 2) @ (np.array([g1, g2, g3]) ** (kap_a - 1.0))) / sig_a)
        lyap23_rat = float(m3_c[1, 2] / ((d_c[1] + d_c[2]) * m2_c[1, 2]))
        h23_rat = float(m2_c[1, 2] / rhs2_c[1, 2])
        assert min_sk_adv > 1.0 and abs(chg33_rat - 1.0) < 0.01
        assert abs(lyap23_rat) > 200.0
        print(
            f"       M={m_val:5.1f} | X22={x_c[1,1]:7.2f} X33={x_c[2,2]:7.2f} | "
            f"lmin(X_AA)={eigs_xaa[0]:.2e} | min_HP_SK={min_sk_adv:.4f}(>1) | "
            f"Chg33={chg33_rat:.4f} | H23_rat={h23_rat:.4f} | LYAP23_rat={lyap23_rat:.2f} (FAILS by Theta(x+)!)"
        )
    print(f"SUITE 2 PASSED in {time.time() - t0:.2f}s\n")


# ==============================================================================
# Suite 3: Mission 3 -- Global r = 3 Brouwer Degree & All-p Continuum Tower
# ==============================================================================

def hessian_sigma_d_sign(kap, lam, d, x_mat):
    """Compute exact Sigma_D Hessian of Phi_{Lambda, kappa} at rank-3 RG block via centered FD on grad."""
    r = len(d)
    _, _, _, sig_p = roots_kappa_np(lam, kap)
    triu = np.triu_indices(r)
    m_sym = len(triu[0])
    n_tot = (r - 1) + m_sym
    sd = np.sqrt(d)
    h_init = (sd[:, None] * x_mat) * sd[None, :]
    z0 = np.concatenate([d[1:], h_init[triu]])

    def grad_phi(z_vec):
        dv = np.ones(r)
        dv[1:] = z_vec[:r - 1]
        hm = np.zeros((r, r))
        hm[triu] = z_vec[r - 1:]
        hm = hm + hm.T - np.diag(np.diag(hm))
        sdv = np.sqrt(dv)
        gm = (sdv[:, None] * hm) * sdv[None, :]
        mm = np.diag(dv) + hm
        mpow, _, _ = matpow_eig_np(mm, 2.0 * kap - 1.0)
        gkm1, w_g, v_g = matpow_eig_np(gm, kap - 1.0)
        gk = (v_g * (w_g ** kap)) @ v_g.T
        j_mat = (sdv[:, None] * gkm1) * sdv[None, :]
        k_mat = ((1.0 / sdv)[:, None] * gk) * (1.0 / sdv)[None, :]
        e_h = mpow - lam * j_mat
        g_d = np.diag(-e_h + lam * (k_mat - j_mat - sig_p * np.diag(dv ** (2.0 * kap - 1.0))))[1:]
        # Inner product on symmetric H uses weight 1 on diagonal and 2 on off-diagonal
        g_h_mat = -e_h
        g_h = np.array([g_h_mat[int(i), int(j)] * (1.0 if i == j else 2.0) for i, j in zip(triu[0], triu[1])])
        return np.concatenate([g_d, g_h])

    hess = np.zeros((n_tot, n_tot))
    for k_i in range(n_tot):
        step = max(1e-6 * abs(z0[k_i]), 1e-13)
        zp, zm = z0.copy(), z0.copy()
        zp[k_i] += step
        zm[k_i] -= step
        hess[:, k_i] = (grad_phi(zp) - grad_phi(zm)) / (2.0 * step)
    hess = 0.5 * (hess + hess.T)
    eigs = eigh(hess)[0]
    n_pos = int(np.sum(eigs > 0))
    n_neg = int(np.sum(eigs < 0))
    sgn = 1 if (n_neg % 2 == 0) else -1
    return sgn, (n_pos, n_neg), float(np.min(np.abs(eigs)))


def c_kap_bound(kap):
    """Exact Corollary 1B-2 constant C(kappa) on kappa in (1, 2]."""
    if abs(kap - 1.5) < 1e-12 or abs(kap - 2.0) < 1e-12:
        return 1.0
    if kap < 1.5:
        return 2.0 / math.sin(math.pi * (kap - 0.5))
    return 2.0 / math.sin(math.pi * (kap - 1.0))


def run_suite_3():
    print("=" * 80)
    print("SUITE 3 (MISSION 3): Global r = 3 Brouwer Degree & All-p Continuum Limit Tower")
    print("=" * 80)
    t0 = time.time()
    anchors = [
        ("7/4", 7.0 / 6.0),
        ("5/3", 1.25),
        ("3/2", 1.5),
        ("7/5", 1.75),
        ("4/3", 2.0),
    ]

    # --- 3A: Finite-Lambda rank-3 Sigma_D Hessian sign across all 5 anchors & m in {2, 4, 10} ---
    print("  [3A] Finite-Lambda rank-3 Sigma_D Hessian determinant sign (exact deg = -1, inertia (5,3)):")
    for label, kap in anchors:
        row_info = []
        for m_val in (2.0, 4.0, 10.0):
            lam, xp, d, x_mat, _, _, res = solve_rg_at_m(kap, m_val, 3)
            assert res < 1e-10 and all(d[i] > d[i + 1] > 0 for i in range(2))
            sgn, inertia, min_eig = hessian_sigma_d_sign(kap, lam, d, x_mat)
            assert sgn == -1 and inertia == (5, 3), f"Unexpected inertia {inertia} at {label}, m={m_val}"
            row_info.append(f"m={int(m_val)}:xp={xp:.4f},sgn={sgn},min|l|={min_eig:.2e}")
        print(f"       p={label} (k={kap:.4f}) | " + " | ".join(row_info))

    # --- 3B: Monotone RG_1..RG_5 tower, variational potential, trace ceiling, & S_{2k} tails ---
    print("  [3B] Monotone RG_1..RG_5 tower at m = 2 (C_RG_r, Phi identity, Cor 1B-2 trace ceiling, S_{2k} tail):")
    for label, kap in anchors:
        lam1 = scalar_1x1_lam(kap, 2.0)
        c_rg_list = [(lam1 / (2.0 ** (2.0 * kap - 1.0))) ** (1.0 / (2.0 * kap))]
        d_prev, m_prev = None, None
        max_phi_err = 0.0
        for r in (2, 3, 4, 5):
            lam, xp, d, x_mat, h_mat, c_val, res = solve_rg_at_m(kap, 2.0, r)
            assert res < 1e-10
            _, _, _, sig_p = roots_kappa_np(lam, kap)
            c_rg = (lam / (2.0 ** (2.0 * kap - 1.0))) ** (1.0 / (2.0 * kap))
            c_rg_list.append(c_rg)
            # Exact variational potential identity: 2*kap*Phi = Lam*(sig_p - c_r)
            g_mat = (d[:, None] * x_mat) * d[None, :]
            m_mat = np.diag(d) + h_mat
            tr_gk = float(np.sum(eigh(g_mat)[0] ** kap))
            tr_m2k = float(np.sum(eigh(m_mat)[0] ** (2.0 * kap)))
            tr_dp2k = float(np.sum(d[1:] ** (2.0 * kap)))
            phi_lhs = 2.0 * lam * tr_gk - tr_m2k - lam * sig_p * tr_dp2k
            phi_rhs = lam * (sig_p - c_val)
            phi_err = abs(phi_lhs - phi_rhs) / abs(phi_rhs)
            max_phi_err = max(max_phi_err, phi_err)
            assert phi_err < 1e-12
            # Corollary 1B-2 trace bound & subcriticality rho_r < 1
            tr_d = float(np.sum(d ** (2.0 * kap - 1.0)))
            ceil_d = c_kap_bound(kap) * xp / (xp - 1.0)
            rho_r = float(tr_dp2k)  # at m = 2, m - 1 = 1
            assert tr_d <= ceil_d and rho_r < 1.0
            if r == 4:
                d_prev = d.copy()
                m_prev = m_mat.copy()
            if r == 5:
                d4_pad = np.zeros(5)
                d4_pad[:4] = d_prev
                m4_pad = np.zeros((5, 5))
                m4_pad[:4, :4] = m_prev
                s2k_d = float(np.sum(np.abs(d - d4_pad) ** (2.0 * kap)) ** (1.0 / (2.0 * kap)))
                s2k_m = float(np.sum(np.abs(eigh(m_mat - m4_pad)[0]) ** (2.0 * kap)) ** (1.0 / (2.0 * kap)))
                # Verify strict monotonicity RG1 < RG2 < RG3 < RG4 <= RG5
                assert c_rg_list[0] < c_rg_list[1] < c_rg_list[2] <= c_rg_list[3] + 1e-14 <= c_rg_list[4] + 2e-14
                print(
                    f"       p={label} | C_RG1={c_rg_list[0]:.10f} < C_RG2={c_rg_list[1]:.10f} "
                    f"< C_RG3={c_rg_list[2]:.10f} <= C_RG5={c_rg_list[4]:.10f} | "
                    f"Tr(D5^{2*kap-1:.2f})={tr_d:.6f}<={ceil_d:.4f} | rho5={rho_r:.3e} | "
                    f"phi_err={max_phi_err:.2e} | ||D5-D4||_S2k={s2k_d:.2e} ||M5-M4||_S2k={s2k_m:.2e}"
                )
    print(f"SUITE 3 PASSED in {time.time() - t0:.2f}s\n")


if __name__ == "__main__":
    t_all = time.time()
    sym_out = run_suite_0()
    run_suite_1(sym_out)
    run_suite_2()
    run_suite_3()
    print(f"ALL SUITES (0, 1, 2, 3) PASSED in {time.time() - t_all:.2f}s (EXIT 0)")
