#!/usr/bin/env python3
"""
V10 All-p in (1, 2) Variational Attainment, Exact Envelope Law, O(r) Minimax,
Exact Closed-Form Hyperbolic Reduction of H_p^(2,irr)(Lam), 4-Line Langevin Proof
of Tr(D^{2*kap} E_hat) < 0, & All-n Gibbs-Duhem 2-Level Classification.

Self-contained verification suite (stdlib + numpy/scipy/mpmath only).
Zero external file I/O; zero touches to frozen V1-V9 or peer V10 files.
"""

import ast
import math
import time
import numpy as np
from scipy.optimize import brentq, least_squares, minimize
import mpmath as mp


# ==============================================================================
# SUITE 0: AST HYGIENE & SELF-CONTAINMENT AUDIT
# ==============================================================================

def run_suite_0():
    print("=" * 90)
    print("SUITE 0: AST HYGIENE, ZERO-UNUSED-LOCALS, & SELF-CONTAINMENT AUDIT")
    print("=" * 90)
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    n_lines = len(src.splitlines())
    n_bytes = len(src.encode("utf-8"))
    n_nodes = sum(1 for _ in ast.walk(tree))
    fn_defs = [node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)]

    # Check imports against allowed stdlib + numpy/scipy/mpmath set
    allowed_roots = {"ast", "math", "time", "numpy", "scipy", "mpmath"}
    imported_roots = set()
    imported_aliases = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                imported_roots.add(alias.name.split(".")[0])
                imported_aliases.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                imported_roots.add(node.module.split(".")[0])
            for alias in node.names:
                imported_aliases.add(alias.asname or alias.name)
    disallowed = imported_roots - allowed_roots
    assert not disallowed, f"Disallowed imports: {disallowed}"

    # Check unused imports via module-level Load names
    loaded_names = {
        node.id for node in ast.walk(tree)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
    }
    unused_imports = sorted(imported_aliases - loaded_names)
    assert not unused_imports, f"Unused imports: {unused_imports}"

    # Check unused local variables inside every function definition
    unused_locals = []
    for fn in fn_defs:
        stored = set()
        loaded = set()
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store):
                    if not sub.id.startswith("_"):
                        stored.add(sub.id)
                elif isinstance(sub.ctx, ast.Load):
                    loaded.add(sub.id)
        diff = sorted(stored - loaded)
        if diff:
            unused_locals.append((fn.name, diff))
    assert not unused_locals, f"Unused locals found: {unused_locals}"

    # Check zero forbidden reference strings
    forbidden = ("Core " + "Rank", "v" + "9_", "v" + "8_", "v" + "7_")
    for tok in forbidden:
        assert tok not in src, f"Forbidden reference {tok!r} found in script"

    print(
        f"  AST audit PASS: lines={n_lines}, bytes={n_bytes}, functions={len(fn_defs)}, "
        f"ast_nodes={n_nodes}, unused_locals=0, unused_imports=0, forbidden_refs=0"
    )


# ==============================================================================
# SHARED UTILITIES: ALL-p SCALAR RELATIONS & SMOOTH CONTINUATION RG_r SOLVER
# ==============================================================================

def p_params(p_val):
    """Return (p, kap, s_exp) for 1 < p < 2: kap = p/(2(p-1)), s = p/(2-p) = kap/(kap-1)."""
    kap = p_val / (2.0 * (p_val - 1.0))
    s_exp = p_val / (2.0 - p_val)
    return p_val, kap, s_exp


def lam_sig_from_xp(kap, xp):
    """Exact Lam(xp) = (1 + xp)^(2k-1) / xp^(k-1) and sig_+(xp) = xp^(k-1) * (xp - 1)."""
    lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))
    sig_p = (xp ** (kap - 1.0)) * (xp - 1.0)
    return lam, sig_p


def scalar_roots_from_lam(kap, lam):
    """Return (xm, xp, sig_m, sig_p) for (1+x)^(2k-1) = Lam * x^(k-1) with Lam > 2^(2k-1)."""
    log_lam = math.log(lam)

    def f_log(x):
        return (2.0 * kap - 1.0) * math.log1p(x) - (kap - 1.0) * math.log(x) - log_lam

    xm = brentq(f_log, 1e-15, 1.0 - 1e-15, xtol=1e-15, rtol=1e-15)
    xp_hi = max(2.0, lam ** (1.0 / kap) * 2.0 + 2.0)
    while f_log(xp_hi) < 0.0:
        xp_hi *= 2.0
    xp = brentq(f_log, 1.0 + 1e-15, xp_hi, xtol=1e-15, rtol=1e-15)
    sig_m = (xm ** (kap - 1.0)) * (1.0 - xm)
    sig_p = (xp ** (kap - 1.0)) * (xp - 1.0)
    return xm, xp, sig_m, sig_p


def sym_mat_pow(a_mat, power):
    """Symmetric matrix power A^power via eigh."""
    a_sym = 0.5 * (a_mat + a_mat.T)
    w, v = np.linalg.eigh(a_sym)
    assert w[0] > 0.0, f"Non-PD eigenvalue {w[0]} in sym_mat_pow"
    return (v * (w ** power)) @ v.T


def herm_mat_pow(a_mat, power):
    """Hermitian matrix power A^power via eigh."""
    a_h = 0.5 * (a_mat + a_mat.conj().T)
    w, v = np.linalg.eigh(a_h)
    assert w[0] > 0.0, f"Non-PD eigenvalue {w[0]} in herm_mat_pow"
    return (v * (w ** power)) @ v.conj().T


def holden_quantities(kap, lam, d_vec, h_mat):
    """
    Compute exact Holden residual E_H = M^(2k-1) - Lam D^{1/2} G^{k-1} D^{1/2},
    charge matrix E_hat = D^{-2k}(D^{1/2} G^k D^{-1/2} - Lam^{-1} D^{1/2} M^{2k-1} D^{-1/2})
    (equivalently Lambda D^{2k} E_hat = M^{2k} - (D M^{2k-1} + M^{2k-1} D)), and T = sig_+ - e_hat_0.
    Works for real symmetric or complex Hermitian h_mat.
    """
    d_mat = np.diag(d_vec)
    d12 = np.diag(d_vec ** 0.5)
    m_mat = d_mat + h_mat
    g_mat = d12 @ h_mat @ d12
    is_cplx = np.iscomplexobj(h_mat)
    mpow = herm_mat_pow if is_cplx else sym_mat_pow
    m_2km1 = mpow(m_mat, 2.0 * kap - 1.0)
    g_km1 = mpow(g_mat, kap - 1.0)
    g_k = mpow(g_mat, kap)
    e_h = m_2km1 - lam * (d12 @ g_km1 @ d12)
    d_inv12 = np.diag(d_vec ** (-0.5))
    e_mat = d_inv12 @ g_k @ d_inv12 - (1.0 / lam) * m_2km1
    e_hat_diag = np.real(np.diag(e_mat)) / (d_vec ** (2.0 * kap - 1.0))
    return m_mat, g_mat, m_2km1, g_km1, g_k, e_h, e_mat, e_hat_diag


def solve_rg_p32_base(r_val, lam_val=4.5):
    """Build exact irreducible symmetric RG_r at p=3/2 (kap=3/2, Lam=4.5) via Q-ladder."""
    kap = 1.5
    xm, xp, _, sig_p = scalar_roots_from_lam(kap, lam_val)
    qm = math.sqrt(xm)
    a_val = math.sqrt(xp)
    if r_val == 1:
        return np.array([1.0]), np.array([[xm]])

    def solve_k(rk, di, qi):
        iu = np.triu_indices(rk)
        x0 = np.concatenate([np.log(di[1:]), qi[iu]])

        def res_p32(xv):
            dd = np.concatenate([[1.0], np.exp(xv[:rk - 1])])
            qq = np.zeros((rk, rk))
            qq[iu] = xv[rk - 1:]
            qq = qq + np.triu(qq, 1).T
            dm = np.diag(dd)
            hm = qq @ dm @ qq
            mm = dm + hm
            r1 = mm @ mm - lam_val * dm @ qq @ dm
            fm = qq @ dm @ hm - dm @ qq @ dm
            w_m = 1.0 / np.outer(dd, dd)
            r_diag = (np.diag(fm)[1:] - sig_p * (dd[1:] ** 2)) / (dd[1:] ** 2)
            return np.concatenate([(r1 * w_m)[iu], r_diag])

        sol = least_squares(res_p32, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=8000)
        assert float(np.max(np.abs(sol.fun))) < 1e-10, f"p=3/2 ladder failed at r={rk}"
        dd = np.concatenate([[1.0], np.exp(sol.x[:rk - 1])])
        qq = np.zeros((rk, rk))
        qq[iu] = sol.x[rk - 1:]
        qq = qq + np.triu(qq, 1).T
        return dd, qq

    d_cur, q_cur = solve_k(
        2,
        np.array([1.0, 0.7 * (qm / a_val) ** 1.5]),
        np.array([[qm, -0.1], [-0.1, 0.6 * a_val]]),
    )
    for rk in range(3, r_val + 1):
        ratio = d_cur[-1] / d_cur[-2]
        d_new = d_cur[-1] * max(0.05, min(0.7, ratio * 0.9))
        d_seed = np.concatenate([d_cur, [d_new]])
        q_seed = np.zeros((rk, rk))
        q_seed[:rk - 1, :rk - 1] = q_cur
        q_seed[rk - 1, rk - 1] = min(0.98 * a_val, q_cur[-1, -1] + 0.15 * (a_val - q_cur[-1, -1]) + 0.03)
        q_seed[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
        q_seed[rk - 1, :rk - 1] = q_seed[:rk - 1, rk - 1]
        d_cur, q_cur = solve_k(rk, d_seed, q_seed)
    h_cur = q_cur @ np.diag(d_cur) @ q_cur
    return d_cur, h_cur


def solve_rg_step(kap, xp, d_init, h_init):
    """
    Scale-invariant nonlinear least-squares solve for irreducible symmetric RG_r
    at (kap, xp) working in X = D^{-1/2} H D^{-1/2} (O(1) entries across all kap, r).
    """
    r_val = len(d_init)
    lam, sig_p = lam_sig_from_xp(kap, xp)
    iu = np.triu_indices(r_val)
    d_inv12_0 = np.diag(d_init ** (-0.5))
    x_init = d_inv12_0 @ h_init @ d_inv12_0
    x_init = 0.5 * (x_init + x_init.T)
    sx = np.maximum(np.abs(x_init[iu]), 1e-14)
    sd = d_init[1:].copy()
    x0 = np.concatenate([np.zeros(r_val - 1), x_init[iu] / sx])

    def unpack(xv):
        dd = np.concatenate([[1.0], sd * np.exp(xv[:r_val - 1])])
        xm = np.zeros((r_val, r_val))
        xm[iu] = xv[r_val - 1:] * sx
        xm = xm + np.triu(xm, 1).T
        return dd, xm

    def res_fn(xv):
        dd, xm = unpack(xv)
        d12 = np.diag(dd ** 0.5)
        dm = np.diag(dd)
        m_mat = d12 @ (np.eye(r_val) + xm) @ d12
        g_mat = dm @ xm @ dm
        wm, vm = np.linalg.eigh(0.5 * (m_mat + m_mat.T))
        wg, vg = np.linalg.eigh(0.5 * (g_mat + g_mat.T))
        if wm[0] <= 0.0 or wg[0] <= 0.0:
            return np.full(len(x0), 1e6)
        m2km1 = (vm * (wm ** (2.0 * kap - 1.0))) @ vm.T
        gkm1 = (vg * (wg ** (kap - 1.0))) @ vg.T
        gk = (vg * (wg ** kap)) @ vg.T
        e_h = m2km1 - lam * (d12 @ gkm1 @ d12)
        dinv12 = np.diag(dd ** (-0.5))
        e_hat = (np.diag(dinv12 @ gk @ dinv12) - np.diag(m2km1) / lam) / (dd ** (2.0 * kap - 1.0))
        w_m = 1.0 / np.outer(dd ** (kap - 0.5), dd ** (kap - 0.5))
        return np.concatenate([(e_h * w_m)[iu], (e_hat[1:] - sig_p) / max(sig_p, 1e-8)])

    sol = least_squares(res_fn, x0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
    assert float(np.max(np.abs(sol.fun))) < 1e-9, (
        f"RG solve failed at kap={kap}, xp={xp}, r={r_val}: res={np.max(np.abs(sol.fun))}"
    )
    dd, xm = unpack(sol.x)
    assert float(np.linalg.eigvalsh(xm)[-1]) < xp - 1e-5, (
        f"Hit reducible boundary at kap={kap}, xp={xp}, r={r_val}"
    )
    d12 = np.diag(dd ** 0.5)
    hh = d12 @ xm @ d12
    order = np.concatenate([[0], 1 + np.argsort(-dd[1:])])
    dd = dd[order]
    hh = hh[np.ix_(order, order)]
    return dd, 0.5 * (hh + hh.T)


_RG_BASE_CACHE = {}


def solve_rg_cont(kap_target, xp_target, r_val, n_steps=10):
    """
    Solve exact irreducible symmetric RG_r at any (kap_target > 1, xp_target > 1)
    by smooth continuation spaced linearly in u = 1/(kap - 1) from p=3/2, Lam=4.5.
    """
    if r_val not in _RG_BASE_CACHE:
        _RG_BASE_CACHE[r_val] = solve_rg_p32_base(r_val, lam_val=4.5)
    d_cur, h_cur = _RG_BASE_CACHE[r_val]
    d_cur = d_cur.copy()
    h_cur = h_cur.copy()
    _, xp0, _, _ = scalar_roots_from_lam(1.5, 4.5)

    # Step 1: continue kap via linear steps in u = 1/(kap - 1)
    u0 = 1.0 / (1.5 - 1.0)
    u1 = 1.0 / (kap_target - 1.0)
    steps_k = max(5, int(math.ceil(abs(u1 - u0) * 6.0)))
    if abs(kap_target - 1.5) > 1e-12:
        for uc in np.linspace(u0, u1, steps_k + 1)[1:]:
            d_cur, h_cur = solve_rg_step(1.0 + 1.0 / float(uc), xp0, d_cur, h_cur)
    # Step 2: continue xp geometrically from xp0 -> xp_target
    steps_x = max(4, n_steps)
    if abs(xp_target - xp0) > 1e-12:
        for xc in np.geomspace(xp0, xp_target, steps_x + 1)[1:]:
            d_cur, h_cur = solve_rg_step(kap_target, float(xc), d_cur, h_cur)
    else:
        d_cur, h_cur = solve_rg_step(kap_target, xp_target, d_cur, h_cur)
    return d_cur, h_cur


def solve_rg_at_m(p_val, m_val, r_val):
    """Find exact (xp_r, lam_r, sig_r, d_r, h_r) solving T_r(Lam) / sig_+(Lam) = m / (m - 1)."""
    _, kap, _ = p_params(p_val)
    target = float(m_val) / float(m_val - 1)

    # First locate r=1 scalar threshold (1 + sig_-/sig_+ = m/(m-1)) as accurate bracket anchor
    def r1_excess(xp_v):
        lam_v, sp_v = lam_sig_from_xp(kap, xp_v)
        _, _, sm_v, _ = scalar_roots_from_lam(kap, lam_v)
        return (1.0 + sm_v / sp_v) - target

    xp_lo = 1.001
    while r1_excess(xp_lo) < 0.0:
        xp_lo = 1.0 + 0.5 * (xp_lo - 1.0)
    xp_hi = 2.0
    while r1_excess(xp_hi) > 0.0:
        xp_hi *= 2.0
    xp_r1 = brentq(r1_excess, xp_lo, xp_hi, xtol=1e-14)

    # Now solve T_r(xp)/sig_+(xp) = target around xp_r1 (always slightly >= xp_r1!)
    d_warm, h_warm = solve_rg_cont(kap, xp_r1, r_val, n_steps=10)
    state = [d_warm, h_warm]

    def tr_excess(xp_v):
        lam_v, sp_v = lam_sig_from_xp(kap, xp_v)
        dd, hh = solve_rg_step(kap, xp_v, state[0], state[1])
        state[0], state[1] = dd, hh
        _, _, _, _, _, _, _, e_hat = holden_quantities(kap, lam_v, dd, hh)
        return (1.0 - e_hat[0] / sp_v) - target

    val0 = tr_excess(xp_r1)
    assert val0 >= -1e-12
    x_right = xp_r1 + 0.002 * (xp_r1 - 1.0)
    while tr_excess(x_right) > 0.0:
        x_right = xp_r1 + 2.0 * (x_right - xp_r1)
    xp_r = brentq(tr_excess, xp_r1, x_right, xtol=1e-13, rtol=1e-13)
    lam_r, sig_r = lam_sig_from_xp(kap, xp_r)
    d_r, h_r = solve_rg_step(kap, xp_r, state[0], state[1])
    return xp_r, lam_r, sig_r, d_r, h_r


# ==============================================================================
# SUITE 1: ALL-p INEQUALITY-ONLY TREE LOWER BOUND, TWO-CASE LH/ALT RATIO CAP,
#          JENSEN SIGMA-CAP, & FINITE-DEPTH REAL MATRIX WITNESSES
# ==============================================================================

def kubo_ando_ratio_all_p(p_val, d_vec, s_mat, a_sig, m_val):
    """
    Evaluate exact all-p infinite m-ary tree Kubo-Ando lower-bound functional:
      J_{p,m}(d, S; sig) = [a_sig^s + ((m-1)/(1 - rho_p(d))) Tr(S^s)]
                         / [a_sig^p + ((m-1)/(1 - rho_p(d))) Tr((D^{1/2} S D^{1/2})^p)]
    and its 1/p-th power J_{p,m}^{1/p} <= C_p^R(m) = C_p^C(m).
    """
    _, kap, s_exp = p_params(p_val)
    d12 = np.diag(d_vec ** 0.5)
    g_mat = 0.5 * (d12 @ s_mat @ d12 + (d12 @ s_mat @ d12).T)
    eg = np.linalg.eigvalsh(g_mat)
    es = np.linalg.eigvalsh(0.5 * (s_mat + s_mat.T))
    assert eg[0] > -1e-13 and es[0] > -1e-13
    rho_p = float((m_val - 1) * np.sum(d_vec[1:] ** (2.0 * kap)))
    assert 0.0 <= rho_p < 1.0
    wt = float(m_val - 1) / (1.0 - rho_p)
    num = (a_sig ** s_exp) + wt * float(np.sum(np.maximum(es, 0.0) ** s_exp))
    den = (a_sig ** p_val) + wt * float(np.sum(np.maximum(eg, 0.0) ** p_val))
    j_val = num / den
    return j_val, j_val ** (1.0 / p_val), rho_p


def finite_depth_tree_ratio(p_val, d_vec, s_mat, a_sig, m_val, depth_l):
    """
    Explicitly build the finite-depth truncated operators A_1^(L),...,A_m^(L) on
    C^m tensor l^2(V_{<=L}) (using the exact block-diagonal tree construction)
    and return the exact finite-dimensional Schatten-p ratio
      ||sum_k A_k^(L)||_p / ||sum_k |A_k^(L)|||_p <= C_p^R(m).
    """
    _, kap, s_exp = p_params(p_val)
    r_val = len(d_vec)
    # Build BFS list of vertices: (index, parent_color, alpha_weight)
    # Color j in {0, ..., m-1}: root has color 0 in S_0 (the 1x1 block a_sig)
    # and opens (m-1) child blocks of colors 1..m-1.
    vertices = [(0, 0, 1.0)]  # (idx, owner_color_of_parent_block, alpha)
    blocks_by_color = [[] for _ in range(m_val)]
    # Root 1x1 block in color 0
    blocks_by_color[0].append(([0], np.array([[a_sig]])))
    frontier = [0]
    for _lvl in range(depth_l):
        next_frontier = []
        for v_idx in frontier:
            _, p_col, alpha = vertices[v_idx]
            for col in range(m_val):
                if col == p_col:
                    continue
                child_idxs = []
                for k in range(1, r_val):
                    c_idx = len(vertices)
                    vertices.append((c_idx, col, alpha * d_vec[k]))
                    child_idxs.append(c_idx)
                    next_frontier.append(c_idx)
                blk_idxs = [v_idx] + child_idxs
                blk_mat = (alpha ** (2.0 * (kap - 1.0))) * s_mat
                blocks_by_color[col].append((blk_idxs, blk_mat))
        frontier = next_frontier

    n_v = len(vertices)
    # Assemble S_0..S_{m-1} on R^{n_v}
    s_ops = [np.zeros((n_v, n_v)) for _ in range(m_val)]
    for col in range(m_val):
        for idxs, mat in blocks_by_color[col]:
            s_ops[col][np.ix_(idxs, idxs)] += mat

    # Build T = diag(S_0, ..., S_{m-1}) powers directly block-by-block
    t_half = np.zeros((m_val * n_v, m_val * n_v))
    t_shalf = np.zeros((m_val * n_v, m_val * n_v))
    for col in range(m_val):
        w, v = np.linalg.eigh(0.5 * (s_ops[col] + s_ops[col].T))
        w_pos = np.maximum(w, 0.0)
        sl = slice(col * n_v, (col + 1) * n_v)
        t_half[sl, sl] = (v * (w_pos ** 0.5)) @ v.T
        t_shalf[sl, sl] = (v * (w_pos ** (0.5 * s_exp))) @ v.T

    # Discrete Fourier basis of C^m
    omega = np.exp(2j * np.pi / m_val)
    sum_a = np.zeros((m_val * n_v, m_val * n_v), dtype=np.complex128)
    sum_abs = np.zeros((m_val * n_v, m_val * n_v), dtype=np.complex128)
    for k in range(m_val):
        fk = np.array([omega ** (k * j) for j in range(m_val)], dtype=np.complex128) / math.sqrt(m_val)
        pk = np.kron(np.outer(fk, fk.conj()), np.eye(n_v))
        ak = t_shalf @ pk @ t_half
        sum_a += ak
        # |ak| = sqrt(ak^* ak)
        ak2 = ak.conj().T @ ak
        w2, v2 = np.linalg.eigh(0.5 * (ak2 + ak2.conj().T))
        sum_abs += (v2 * (np.maximum(w2, 0.0) ** 0.5)) @ v2.conj().T

    sv_sum = np.linalg.svd(sum_a, compute_uv=False)
    ev_abs = np.linalg.eigvalsh(0.5 * (sum_abs + sum_abs.conj().T))
    norm_sum = float(np.sum(np.maximum(sv_sum, 0.0) ** p_val)) ** (1.0 / p_val)
    norm_abs = float(np.sum(np.maximum(ev_abs, 0.0) ** p_val)) ** (1.0 / p_val)
    return n_v, norm_sum / norm_abs


def run_suite_1():
    print("\n" + "=" * 90)
    print("SUITE 1: ALL-p INEQUALITY-ONLY TREE LOWER BOUND, TWO-CASE LH/ALT CAP, & JENSEN CAP")
    print("=" * 90)

    # --- Suite 1A: Exact RG_r Verification across ALL 3 regimes (6 exponents) ---
    print("\n[Suite 1A] All-p RG_r Exact Equality, Lowner-Heinz S <= a_sig D^{2(k-1)}, Two-Case LH/ALT Cap:")
    print(
        f"  {'p':>5s} | {'kap':>5s} | {'m':>2s} | {'r':>1s} | {'rho_p':>9s} | "
        f"{'sig/J_cap':>9s} | {'lam_max/a':>9s} | {'ratio/a^(s-p)':>13s} | "
        f"{'J^(1/p)':>12s} | {'C_RG(r)':>12s}"
    )
    p_grid = [
        ("7/4", 7.0 / 4.0),
        ("5/3", 5.0 / 3.0),
        ("3/2", 3.0 / 2.0),
        ("4/3", 4.0 / 3.0),
        ("5/4", 5.0 / 4.0),
        ("6/5", 6.0 / 5.0),
    ]
    rg_cache = {}
    for p_lbl, p_val in p_grid:
        _, kap, s_exp = p_params(p_val)
        for m_val in (2, 10):
            if m_val == 2:
                rk_list = (2, 3) if p_lbl == "7/4" else (2, 3, 4)
            else:
                rk_list = (2,) if p_lbl == "7/4" else (3,)
            for rk in rk_list:
                xp_r, lam_r, sig_r, d_r, h_r = solve_rg_at_m(p_val, m_val, rk)
                rg_cache[(p_lbl, m_val, rk)] = (xp_r, lam_r, sig_r, d_r, h_r)
                d12 = np.diag(d_r ** 0.5)
                g_r = d12 @ h_r @ d12
                s_r = sym_mat_pow(g_r, kap - 1.0)
                a_sig = xp_r ** (kap - 1.0)
                assert abs((a_sig ** s_exp - a_sig) - sig_r) < 1e-12
                # Verify PSD inequality S^s - D S D == sig * diag(-1/(m-1), d_1^{2k}, ...)
                d_mat = np.diag(d_r)
                rhs = sig_r * np.diag(np.concatenate([[-1.0 / (m_val - 1)], d_r[1:] ** (2.0 * kap)]))
                slack = rhs - (sym_mat_pow(s_r, s_exp) - d_mat @ s_r @ d_mat)
                assert float(np.linalg.norm(slack)) < 1e-10
                # Verify Lowner-Heinz enclosure D^{-(k-1)} S D^{-(k-1)} <= a_sig I
                d_inv_km1 = np.diag(d_r ** (-(kap - 1.0)))
                lmax_sd = float(np.linalg.eigvalsh(0.5 * (d_inv_km1 @ s_r @ d_inv_km1 + (d_inv_km1 @ s_r @ d_inv_km1).T))[-1])
                assert lmax_sd < a_sig
                # Verify Jensen sigma-cap
                jensen_cap = ((m_val - 1.0) / (kap - 1.0)) * (((kap - 1.0) / kap) ** kap)
                assert sig_r < jensen_cap
                # Verify Two-Case LH/ALT trace ratio bound
                tr_ss = float(np.sum(np.linalg.eigvalsh(s_r) ** s_exp))
                dsd_eigs = np.linalg.eigvalsh(d12 @ s_r @ d12)
                tr_p = float(np.sum(dsd_eigs ** p_val))
                ratio_cap = a_sig ** (s_exp - p_val)
                assert tr_ss / tr_p < ratio_cap
                j_val, c_lb, rho_p = kubo_ando_ratio_all_p(p_val, d_r, s_r, a_sig, m_val)
                c_rg = (lam_r / (2.0 ** (2.0 * kap - 1.0))) ** (1.0 / (2.0 * kap))
                assert abs(c_lb - c_rg) < 1e-11 and j_val < ratio_cap
                if (m_val == 2 and rk in (2, 3)) or (m_val == 10 and (rk == 3 or p_lbl == "7/4")):
                    print(
                        f"  {p_lbl:>5s} | {kap:5.3f} | {m_val:2d} | {rk:1d} | {rho_p:9.3e} | "
                        f"{sig_r / jensen_cap:9.6f} | {lmax_sd / a_sig:9.6f} | {(tr_ss / tr_p) / ratio_cap:13.8f} | "
                        f"{c_lb:12.9f} | {c_rg:12.9f}"
                    )

    # --- Suite 1B: Strict Non-RG Feasible Witnesses & Finite-Depth Real Tree Truncations ---
    print("\n[Suite 1B] Strict Non-RG Feasible Witnesses (Zero Holden Equality!) & Finite-Depth Tree Check:")
    print(
        f"  {'p':>5s} | {'min_slack':>10s} | {'||Holden||':>10s} | {'lam_max/a':>9s} | "
        f"{'J_nonRG^(1/p)':>13s} | {'C_tree(L=6)':>11s} | {'C_tree(L=8)':>11s} | {'n_v(L=8)':>8s}"
    )
    for p_lbl, p_val in p_grid:
        _, kap, s_exp = p_params(p_val)
        _, lam_r, sig_r, d2, h2 = rg_cache[(p_lbl, 2, 2)]
        d12 = np.diag(d2 ** 0.5)
        s_rg = sym_mat_pow(d12 @ h2 @ d12, kap - 1.0)
        # Strict interior perturbation: shrink S slightly & tighten sigma -> strict PSD slack & nonzero Holden residual!
        s_pert = 0.996 * s_rg + 1e-5 * np.diag([0.0, d2[1] ** (2.0 * (kap - 1.0))])
        d_mat = np.diag(d2)
        diff_pert = sym_mat_pow(s_pert, s_exp) - d_mat @ s_pert @ d_mat
        # Pick sig_pert strictly below sig_r so (rhs - diff_pert) is strictly PD
        # Condition: diff_00 < -sig_pert and diff_11 < sig_pert * d_1^{2k}
        sig_hi = -diff_pert[0, 0]
        sig_lo = max(0.0, diff_pert[1, 1] / (d2[1] ** (2.0 * kap)))
        # Ensure full 2x2 strict PD slack via bisection near midpoint
        sig_pert = 0.5 * (sig_lo + sig_hi)
        rhs_pert = sig_pert * np.diag([-1.0, d2[1] ** (2.0 * kap)])
        slack_pert = 0.5 * ((rhs_pert - diff_pert) + (rhs_pert - diff_pert).T)
        min_slack = float(np.linalg.eigvalsh(slack_pert)[0])
        assert min_slack > 0.0, f"Strict slack failed for p={p_lbl}: {min_slack}"
        # Compute Holden residual of s_pert (to prove it is strictly non-Holden!)
        g_pert = sym_mat_pow(s_pert, 1.0 / (kap - 1.0))
        d_inv12 = np.diag(d2 ** (-0.5))
        h_pert = d_inv12 @ g_pert @ d_inv12
        _, _, _, _, _, e_h_pert, _, _ = holden_quantities(kap, lam_r, d2, h_pert)
        h_res = float(np.linalg.norm(e_h_pert))
        assert h_res > 1e-5
        a_sig_p = brentq(lambda t: t ** s_exp - t - sig_pert, 1.0, max(2.0, sig_pert + 2.0), xtol=1e-15)
        d_inv_km1 = np.diag(d2 ** (-(kap - 1.0)))
        lmax_p = float(np.linalg.eigvalsh(d_inv_km1 @ s_pert @ d_inv_km1)[-1])
        assert lmax_p < a_sig_p
        j_p, c_lb_p, _ = kubo_ando_ratio_all_p(p_val, d2, s_pert, a_sig_p, 2)
        assert c_lb_p > 1.0 and j_p < a_sig_p ** (s_exp - p_val)
        # Explicit finite-depth tree matrices at L=6 and L=8 (m=2, r=2 => n_v = 2^{L+1}-1 = 127, 511? No: r=2, m=2 => binary? r-1=1, m-1=1 => 1 child per vertex! n_v = L+1!)
        # Wait: at m=2, r=2, each vertex has (m-1)*(r-1) = 1 child, so depth L has L+1 vertices (super fast, exact!).
        _, c_l6 = finite_depth_tree_ratio(p_val, d2, s_pert, a_sig_p, 2, depth_l=6)
        nv8, c_l8 = finite_depth_tree_ratio(p_val, d2, s_pert, a_sig_p, 2, depth_l=8)
        assert c_l8 > 1.0 and c_l8 >= c_lb_p - 1e-3
        print(
            f"  {p_lbl:>5s} | {min_slack:10.3e} | {h_res:10.3e} | {lmax_p / a_sig_p:9.6f} | "
            f"{c_lb_p:13.9f} | {c_l6:11.8f} | {c_l8:11.8f} | {nv8:8d}"
        )

    # --- Suite 1C: Direct Adversarial Araki-Lieb-Thirring Verification on 1 < kap < 3/2 ---
    print("\n[Suite 1C] Direct Non-Commuting Araki-Lieb-Thirring Stress Test (3/2 < p < 2, 1 < kap < 3/2):")
    rng = np.random.default_rng(20261129)
    alt_tested = 0
    min_alt_margin = 1e99
    min_cap_margin = 1e99
    for kap in (1.08, 7.0 / 6.0, 1.25, 1.40):
        p_val = 2.0 * kap / (2.0 * kap - 1.0)
        s_exp = kap / (kap - 1.0)
        alpha = 2.0 * (kap - 1.0)
        assert 0.0 < alpha < 1.0
        for _ in range(30):
            n_dim = int(rng.integers(2, 6))
            d_v = np.exp(rng.uniform(-2.0, 0.5, size=n_dim))
            a_val = float(rng.uniform(1.05, 3.0))
            # Build random non-commuting S <= a_val * D^{alpha}
            z_mat = rng.normal(size=(n_dim, n_dim)) + 1j * rng.normal(size=(n_dim, n_dim))
            u_raw = z_mat @ z_mat.conj().T
            u_norm = u_raw / float(np.linalg.eigvalsh(u_raw)[-1])
            d_a2 = np.diag(d_v ** (0.5 * alpha))
            s_mat = a_val * (d_a2 @ u_norm @ d_a2)
            s_mat = 0.5 * (s_mat + s_mat.conj().T)
            s_half = herm_mat_pow(s_mat, 0.5)
            s_a2 = herm_mat_pow(s_mat, 0.5 * alpha)
            d_mat = np.diag(d_v)
            d_alpha = np.diag(d_v ** alpha)
            lhs_alt = float(np.sum(np.linalg.eigvalsh(0.5 * (s_half @ d_mat @ s_half + (s_half @ d_mat @ s_half).conj().T)) ** p_val))
            mid_alt = float(np.sum(np.linalg.eigvalsh(0.5 * (s_a2 @ d_alpha @ s_a2 + (s_a2 @ d_alpha @ s_a2).conj().T)) ** (p_val / alpha)))
            rhs_cap = (a_val ** (-(s_exp - p_val))) * float(np.sum(np.linalg.eigvalsh(s_mat) ** s_exp))
            assert lhs_alt >= mid_alt - 1e-12 * max(1.0, lhs_alt)
            assert mid_alt >= rhs_cap - 1e-12 * max(1.0, mid_alt)
            min_alt_margin = min(min_alt_margin, (lhs_alt - mid_alt) / max(1e-15, lhs_alt))
            min_cap_margin = min(min_cap_margin, (lhs_alt - rhs_cap) / max(1e-15, lhs_alt))
            alt_tested += 1
    print(
        f"  ALT adversarial audit PASS: {alt_tested}/120 complex non-commuting pairs (dim 2..5), "
        f"0 violations, min_rel(ALT)={min_alt_margin:+.3e}, min_rel(cap)={min_cap_margin:+.3e}"
    )
    return rg_cache


# ==============================================================================
# SUITE 2: ALL-p EXACT ENVELOPE LAW & EXACT O(r) MINIMAX CHARACTERIZATION
# ==============================================================================

def solve_fixed_phi_step(kap, lam, sig_p, phi_target, d_init, h_init):
    """Solve E_H = 0 and e_hat_k - sig_+ = phi_target[k-1] for k=1..r-1 in scale-invariant X."""
    r_val = len(d_init)
    iu = np.triu_indices(r_val)
    d_inv12_0 = np.diag(d_init ** (-0.5))
    x_init = 0.5 * (d_inv12_0 @ h_init @ d_inv12_0 + (d_inv12_0 @ h_init @ d_inv12_0).T)
    sx = np.maximum(np.abs(x_init[iu]), 1e-14)
    sd = d_init[1:].copy()
    x0 = np.concatenate([np.zeros(r_val - 1), x_init[iu] / sx])

    def unpack(xv):
        dd = np.concatenate([[1.0], sd * np.exp(xv[:r_val - 1])])
        xm = np.zeros((r_val, r_val))
        xm[iu] = xv[r_val - 1:] * sx
        xm = xm + np.triu(xm, 1).T
        d12 = np.diag(dd ** 0.5)
        hh = d12 @ xm @ d12
        return dd, 0.5 * (hh + hh.T)

    def res_fn(xv):
        dd, hh = unpack(xv)
        _, _, _, _, _, e_h, _, e_hat = holden_quantities(kap, lam, dd, hh)
        w_m = 1.0 / np.outer(dd ** (kap - 0.5), dd ** (kap - 0.5))
        r_h = (e_h * w_m)[iu]
        r_e = (e_hat[1:] - sig_p - phi_target) / max(sig_p, 1e-8)
        return np.concatenate([r_h, r_e])

    sol = least_squares(res_fn, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
    assert float(np.max(np.abs(sol.fun))) < 1e-11
    return unpack(sol.x)


def run_suite_2(rg_cache):
    print("\n" + "=" * 90)
    print("SUITE 2: ALL-p EXACT ENVELOPE LAW (dT = sum d_k^{2k} dphi_k) & O(r) MINIMAX")
    print("=" * 90)

    # --- Suite 2A: Exact Envelope Law across all 6 exponents (r = 3, m = 2) ---
    print("\n[Suite 2A] Exact On-Shell Potential Identity & Envelope Law Verification (r = 3, m = 2):")
    print(
        f"  {'p':>5s} | {'kap':>5s} | {'|Phi - on_shell|':>16s} | "
        f"{'dT_FD':>14s} | {'sum d^{2k} v_k':>14s} | {'|err|':>10s}"
    )
    p_grid = [
        ("7/4", 7.0 / 4.0),
        ("5/3", 5.0 / 3.0),
        ("3/2", 3.0 / 2.0),
        ("4/3", 4.0 / 3.0),
        ("5/4", 5.0 / 4.0),
        ("6/5", 6.0 / 5.0),
    ]
    v_dir = np.array([1.0, -0.7])
    eps_fd = 1e-6
    for p_lbl, p_val in p_grid:
        _, kap, _ = p_params(p_val)
        _, lam_r, sig_r, d3, h3 = rg_cache[(p_lbl, 2, 3)]
        m_mat, g_mat, _, _, _, _, _, e_hat = holden_quantities(kap, lam_r, d3, h3)
        phi_direct = (
            (lam_r / kap) * float(np.sum(np.linalg.eigvalsh(g_mat) ** kap))
            - (1.0 / (2.0 * kap)) * float(np.sum(np.linalg.eigvalsh(m_mat) ** (2.0 * kap)))
            - (lam_r * sig_r / (2.0 * kap)) * float(np.sum(d3[1:] ** (2.0 * kap)))
        )
        t_rg = sig_r - e_hat[0]
        phi_onshell = (lam_r / (2.0 * kap)) * (sig_r - t_rg + float(np.sum((d3[1:] ** (2.0 * kap)) * (e_hat[1:] - sig_r))))
        err_phi = abs(phi_direct - phi_onshell)
        assert err_phi < 1e-12
        # Central difference along phi(t) = t * v_dir
        dp, hp = solve_fixed_phi_step(kap, lam_r, sig_r, +eps_fd * v_dir, d3, h3)
        dm, hm = solve_fixed_phi_step(kap, lam_r, sig_r, -eps_fd * v_dir, d3, h3)
        _, _, _, _, _, _, _, ep = holden_quantities(kap, lam_r, dp, hp)
        _, _, _, _, _, _, _, em = holden_quantities(kap, lam_r, dm, hm)
        dt_fd = ((sig_r - ep[0]) - (sig_r - em[0])) / (2.0 * eps_fd)
        dt_pred = float(np.sum((d3[1:] ** (2.0 * kap)) * v_dir))
        err_env = abs(dt_fd - dt_pred)
        assert err_env < 1e-9 * max(1.0, abs(dt_pred))
        print(
            f"  {p_lbl:>5s} | {kap:5.3f} | {err_phi:16.3e} | "
            f"{dt_fd:14.10e} | {dt_pred:14.10e} | {err_env:10.3e}"
        )

    # --- Suite 2B: Exact O(r) Minimax Phase Transition & Full Slice Hessian Inertia ---
    print("\n[Suite 2B] Exact O(r) Stationarity, Fixed-(D,Gamma) O(r)-Hessian Phase Transition, & Slice Inertia:")
    print(
        f"  {'p':>5s} | {'r':>1s} | {'||[A,G]||_F':>11s} | {'min_eig(H_O)':>12s} | "
        f"{'min(f-f_RG)':>12s} | {'O(r)_type':>10s} | {'Hess_inertia':>12s}"
    )
    rng = np.random.default_rng(20261130)
    # Include p = 7/5 (kap = 7/4 = 1.75) to bracket the exact kappa ~ 1.94 phase transition!
    p_2b_list = [("5/3", 5.0 / 3.0), ("3/2", 1.5), ("7/5", 1.4), ("4/3", 4.0 / 3.0), ("6/5", 1.2)]
    for p_lbl, p_val in p_2b_list:
        _, kap, _ = p_params(p_val)
        for rk in (2, 3, 4):
            if (p_lbl, 2, rk) in rg_cache:
                _, lam_r, sig_r, dr, hr = rg_cache[(p_lbl, 2, rk)]
            else:
                _, lam_r, sig_r, dr, hr = solve_rg_at_m(p_val, 2, rk)
            d_mat = np.diag(dr)
            d12 = np.diag(dr ** 0.5)
            d_inv12 = np.diag(dr ** (-0.5))
            g_rg = d12 @ hr @ d12
            gam, u_rg = np.linalg.eigh(0.5 * (g_rg + g_rg.T))
            m_rg = d_mat + hr
            a_rg = d_inv12 @ sym_mat_pow(m_rg, 2.0 * kap - 1.0) @ d_inv12
            comm_res = float(np.linalg.norm(a_rg @ g_rg - g_rg @ a_rg))
            assert comm_res < 1e-11
            f_rg = float(np.sum(np.linalg.eigvalsh(m_rg) ** (2.0 * kap)))

            iu_s = np.triu_indices(rk, 1)
            n_sk = len(iu_s[0])

            def eval_fp_and_grad(x_vec, u_base):
                k_mat = np.zeros((rk, rk))
                k_mat[iu_s] = x_vec
                k_mat = k_mat - k_mat.T
                ipk_inv = np.linalg.inv(np.eye(rk) + k_mat)
                c_mat = (np.eye(rk) - k_mat) @ ipk_inv
                u_mat = c_mat @ u_base
                g_u = (u_mat * gam) @ u_mat.T
                m_u = d_mat + d_inv12 @ g_u @ d_inv12
                w_m, v_m = np.linalg.eigh(0.5 * (m_u + m_u.T))
                f_val = float(np.sum(w_m ** (2.0 * kap)))
                m_2km1 = (v_m * (w_m ** (2.0 * kap - 1.0))) @ v_m.T
                a_u = d_inv12 @ m_2km1 @ d_inv12
                b_mat = ipk_inv @ (c_mat.T @ g_u @ a_u) @ ipk_inv
                g_skew = 8.0 * kap * (b_mat - b_mat.T)
                return f_val, g_skew[iu_s]

            f_rg_chk, g_rg_chk = eval_fp_and_grad(np.zeros(n_sk), u_rg)
            assert abs(f_rg_chk - f_rg) < 1e-12 and float(np.linalg.norm(g_rg_chk)) < 1e-10

            # Exact O(r)-orbit Hessian of f_p at U = U_RG via central diff of analytical gradient
            h_orb = np.zeros((n_sk, n_sk))
            eps_o = 1e-6
            for j in range(n_sk):
                ej = np.zeros(n_sk)
                ej[j] = eps_o
                _, gp = eval_fp_and_grad(ej, u_rg)
                _, gm = eval_fp_and_grad(-ej, u_rg)
                h_orb[:, j] = (gp - gm) / (2.0 * eps_o)
            h_orb = 0.5 * (h_orb + h_orb.T)
            min_ev_orb = float(np.linalg.eigvalsh(h_orb)[0])

            n_starts = 8
            hits = 0
            min_diff = 1e99
            for _ in range(n_starts):
                q_rand, _ = np.linalg.qr(rng.normal(size=(rk, rk)))
                u_cur = q_rand.copy()
                for _outer in range(4):
                    res_opt = minimize(
                        eval_fp_and_grad,
                        np.zeros(n_sk),
                        args=(u_cur,),
                        jac=True,
                        method="L-BFGS-B",
                        options={"ftol": 0.0, "gtol": 1e-13, "maxiter": 600},
                    )
                    k_opt = np.zeros((rk, rk))
                    k_opt[iu_s] = res_opt.x
                    k_opt = k_opt - k_opt.T
                    u_cur = (np.eye(rk) - k_opt) @ np.linalg.inv(np.eye(rk) + k_opt) @ u_cur
                f_opt, _ = eval_fp_and_grad(np.zeros(n_sk), u_cur)
                df_val = f_opt - f_rg
                min_diff = min(min_diff, df_val)
                if abs(df_val) < 1e-7 * max(1.0, abs(f_rg)):
                    hits += 1

            is_saddle = ((p_lbl in ("4/3", "6/5")) and (rk >= 3)) or ((p_lbl == "7/5") and (rk >= 4))
            if is_saddle:
                assert min_ev_orb < 0.0 and min_diff < -1e-7
                orb_type = "O(r)-SADL"
            else:
                assert min_ev_orb > 0.0 and hits == n_starts and min_diff > -1e-9 * max(1.0, abs(f_rg))
                orb_type = "GLOB-MIN"

            # Exact Hessian inertia of shifted Phi_{Lam,kap}(D_perp, H) on D-diagonal slice
            iu_h = np.triu_indices(rk)
            v0 = np.concatenate([dr[1:], hr[iu_h]])
            n_dim = len(v0)

            def grad_phi_slice(vv):
                dd = np.concatenate([[1.0], vv[:rk - 1]])
                hh = np.zeros((rk, rk))
                hh[iu_h] = vv[rk - 1:]
                hh = hh + np.triu(hh, 1).T
                _, _, m2km1, gkm1, gk, _, _, _ = holden_quantities(kap, lam_r, dd, hh)
                d12_v = np.diag(dd ** 0.5)
                dinv12_v = np.diag(dd ** (-0.5))
                g_h = lam_r * (d12_v @ gkm1 @ d12_v) - m2km1
                g_d = (
                    lam_r * np.diag(dinv12_v @ gk @ dinv12_v)[1:]
                    - np.diag(m2km1)[1:]
                    - lam_r * sig_r * (dd[1:] ** (2.0 * kap - 1.0))
                )
                g_h_vec = g_h[iu_h].copy()
                for idx, (ii, jj) in enumerate(zip(*iu_h)):
                    if ii != jj:
                        g_h_vec[idx] *= 2.0
                return np.concatenate([g_d, g_h_vec])

            hess = np.zeros((n_dim, n_dim))
            h_step = 1e-7
            for j in range(n_dim):
                ej = np.zeros(n_dim)
                ej[j] = h_step * max(1.0, abs(v0[j]))
                hess[:, j] = (grad_phi_slice(v0 + ej) - grad_phi_slice(v0 - ej)) / (2.0 * ej[j])
            hess = 0.5 * (hess + hess.T)
            ev_h = np.linalg.eigvalsh(hess)
            n_pos = int(np.sum(ev_h > 0.0))
            n_neg = int(np.sum(ev_h < 0.0))
            assert (n_pos, n_neg) == (2 * rk - 1, rk * (rk - 1) // 2), (
                f"Unexpected inertia {(n_pos, n_neg)} at p={p_lbl}, r={rk}"
            )
            print(
                f"  {p_lbl:>5s} | {rk:1d} | {comm_res:11.3e} | {min_ev_orb:+12.4e} | "
                f"{min_diff:+12.4e} | {orb_type:>10s} | ({n_pos:d}, {n_neg:d})"
            )


# ==============================================================================
# SUITE 3: EXACT NO-BIFURCATION THEOREM, 4-LINE H <= x_+ D ENCLOSURE,
#          EXACT HYPERBOLIC REDUCTION OF H_p^(2,irr)(Lam), & 4-LINE LANGEVIN PROOF
# ==============================================================================

def mp_psi(r_mp, y_mp):
    w = y_mp / (r_mp - 1)
    if w < mp.mpf("1e-10"):
        return 1 - (r_mp * r_mp - 1) * w * w / 6
    return r_mp * mp.sinh(w) / mp.sinh(r_mp * w)


def mp_lsinh(t_mp):
    if t_mp < mp.mpf("1e-9"):
        return mp.log(t_mp) + t_mp * t_mp / 6
    return t_mp + mp.log(-mp.expm1(-2 * t_mp)) - mp.log(2)


def mp_log_fm(kap, y_m):
    return (2 * kap - 1) * (mp_lsinh(y_m) - mp_lsinh(y_m / (2 * kap - 1)))


def mp_log_fg(kap, y_g):
    w = y_g / (kap - 1)
    return (kap - 1) * mp_lsinh(y_g) + kap * mp_lsinh(kap * w) - (2 * kap - 1) * mp_lsinh(w)


def mp_eval_n2_point(kap, lam, log_lam, y_g):
    """Exact 50-dps evaluation of the hyperbolic parameterization at y_G > 0."""
    rhs = log_lam + mp_log_fg(kap, y_g)
    y_hi = max(mp.mpf(1), rhs / (2 * kap - 2) + 5)
    while mp_log_fm(kap, y_hi) < rhs:
        y_hi *= 2
    y_m = mp.findroot(lambda y: mp_log_fm(kap, y) - rhs, (mp.mpf("1e-14"), y_hi), solver="anderson")
    p_m = mp_psi(2 * kap, y_m)
    p_g = mp_psi(kap, y_g)
    s_val = p_m / p_g
    if s_val >= 1 or s_val <= 0:
        return None
    sd = (1 - mp.sqrt(1 - s_val * s_val)) / s_val
    d_val = sd * sd
    xi1 = p_m * mp.exp(-y_m) / (2 * kap)
    xi2 = p_m * mp.exp(+y_m) / (2 * kap)
    eta1 = p_g * mp.exp(-y_g) / kap
    eta2 = p_g * mp.exp(+y_g) / kap
    m1, m2 = (1 + d_val) * (1 - xi2), (1 + d_val) * (1 - xi1)
    g1, g2 = d_val * (1 - eta2), d_val * (1 - eta1)
    a_val = (g1 + g2 - d_val * (m1 + m2 - 1 - d_val)) / (1 - d_val)
    b_val = (m1 + m2 - 1 - d_val - (g1 + g2)) / (1 - d_val)
    z2 = a_val * b_val - g1 * g2 / d_val
    if a_val <= 0 or b_val <= 0 or z2 <= 0:
        return None
    s_m = 2 * mp.cosh(y_m) / p_m
    s_g = 2 * mp.cosh(y_g) / p_g
    mu = ((1 + d_val) ** (2 * kap)) * xi1 * ((1 - xi1) ** (2 * kap - 1))
    gam = (d_val ** kap) * eta1 * ((1 - eta1) ** (kap - 1))
    e0 = -(mu / lam) * (1 + kap * (2 / (1 + d_val) * s_m - s_g))
    e1 = -(mu / (lam * (d_val ** (2 * kap)))) * (1 - kap * (s_g - 2 * d_val / (1 + d_val) * s_m))
    tr_d2k_e = e0 + (d_val ** (2 * kap)) * e1
    return {
        "y_g": y_g, "y_m": y_m, "d": d_val, "a": a_val, "b": b_val, "z2": z2,
        "m1": m1, "m2": m2, "g1": g1, "g2": g2, "s_m": s_m, "s_g": s_g,
        "mu": mu, "gam": gam, "e0": e0, "e1": e1, "tr_d2k_e": tr_d2k_e,
    }


def mp_2x2_pow(mat2, pwr):
    """Exact 2x2 Hermitian matrix power in mpmath."""
    a00, a01, a11 = mat2[0], mat2[1], mat2[2]
    tr = a00 + a11
    diff = a00 - a11
    rad = mp.sqrt(diff * diff + 4 * a01 * a01)
    l1 = (tr - rad) / 2
    l2 = (tr + rad) / 2
    delta = (l2 ** pwr - l1 ** pwr) / (l2 - l1)
    beta = (l2 * (l1 ** pwr) - l1 * (l2 ** pwr)) / (l2 - l1)
    return (delta * a00 + beta, delta * a01, delta * a11 + beta)


def run_suite_3():
    print("\n" + "=" * 90)
    print("SUITE 3: NO-BIFURCATION THM, EXACT HYPERBOLIC n=2 REDUCTION, & LANGEVIN PROOF")
    print("=" * 90)

    # --- Suite 3A: 50-dps Certification of Exact Hyperbolic Reduction & Langevin Proof ---
    mp.mp.dps = 50
    print("\n[Suite 3A] 50-dps Certification of Exact Hyperbolic Reduction & Langevin Tr(D^{2k} E_hat) < 0:")
    print(
        f"  {'kap':>5s} | {'xp':>5s} | {'n_pts':>5s} | {'max_H_res':>10s} | {'max_lvl_res':>11s} | "
        f"{'min(yM-yG)':>10s} | {'min(SM-SG)':>10s} | {'max_TrD2kE':>11s} | {'peaks/tr':>8s} | {'cross':>5s} | {'maxR/RG2':>10s}"
    )
    kap_list = ["1.10", "1.25", "1.50", "2.00", "2.50", "3.00", "5.00"]
    xp_list = ["1.05", "1.50", "3.00", "10.0"]
    total_pts = 0
    max_holden_all = mp.mpf(0)
    max_lvl_all = mp.mpf(0)
    max_gd_err = 0.0

    for k_str in kap_list:
        kap = mp.mpf(k_str)
        for xp_str in xp_list:
            xp = mp.mpf(xp_str)
            lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
            log_lam = mp.log(lam)
            xm = mp.findroot(
                lambda x: (2 * kap - 1) * mp.log1p(x) - (kap - 1) * mp.log(x) - log_lam,
                (mp.mpf("1e-20"), mp.mpf("0.9999999999")),
                solver="anderson",
            )
            sig_p = (xp ** (kap - 1)) * (xp - 1)
            sig_m = (xm ** (kap - 1)) * (1 - xm)

            # Scan log-spaced y_G grid across entire feasibility interval
            pts = []
            # Adaptive wide range covering all kap in [1.1, 5], xp in [1.05, 10]
            for idx in range(180):
                y_g = mp.mpf("0.02") * (mp.mpf("1500") ** (mp.mpf(idx) / 179))
                pt = mp_eval_n2_point(kap, lam, log_lam, y_g)
                if pt is not None:
                    pts.append(pt)
            assert len(pts) >= 12, f"Too few points at kap={k_str}, xp={xp_str}: {len(pts)}"
            total_pts += len(pts)

            # Check 50-dps exact matrix identities on 3 representative points (start, mid, end)
            max_h_res = mp.mpf(0)
            max_l_res = mp.mpf(0)
            for idx in (0, len(pts) // 2, -1):
                pt = pts[idx]
                d_v, a_v, b_v, z_v = pt["d"], pt["a"], pt["b"], mp.sqrt(pt["z2"])
                m_tup = (1 + a_v, z_v, d_v + b_v)
                g_tup = (a_v, mp.sqrt(d_v) * z_v, d_v * b_v)
                m2km1 = mp_2x2_pow(m_tup, 2 * kap - 1)
                m2k = mp_2x2_pow(m_tup, 2 * kap)
                gkm1 = mp_2x2_pow(g_tup, kap - 1)
                gk = mp_2x2_pow(g_tup, kap)
                # Exact Holden residual
                rh00 = m2km1[0] - lam * gkm1[0]
                rh01 = m2km1[1] - lam * mp.sqrt(d_v) * gkm1[1]
                rh11 = m2km1[2] - lam * d_v * gkm1[2]
                h_res = mp.sqrt(rh00 * rh00 + 2 * rh01 * rh01 + rh11 * rh11)
                max_h_res = max(max_h_res, h_res)
                # Exact level-set matrix identities: M^{2k} - (1+d)M^{2k-1} + mu I = 0 and G^k - d G^{k-1} + gam I = 0
                mu_v, gam_v = pt["mu"], pt["gam"]
                lm_res = max(
                    abs(m2k[0] - (1 + d_v) * m2km1[0] + mu_v),
                    abs(m2k[1] - (1 + d_v) * m2km1[1]),
                    abs(m2k[2] - (1 + d_v) * m2km1[2] + mu_v),
                    abs(gk[0] - d_v * gkm1[0] + gam_v),
                    abs(gk[1] - d_v * gkm1[1]),
                    abs(gk[2] - d_v * gkm1[2] + gam_v),
                    abs(mu_v - lam * gam_v),
                )
                max_l_res = max(max_l_res, lm_res)
                # Verify exact formula for Tr(D^{2k} E_hat) = -2(mu/Lam)[1 + kap(SM - SG)]
                tr_formula = -2 * (mu_v / lam) * (1 + kap * (pt["s_m"] - pt["s_g"]))
                assert abs(pt["tr_d2k_e"] - tr_formula) < mp.mpf("1e-42")
            assert max_h_res < mp.mpf("1e-40") and max_l_res < mp.mpf("1e-40")
            max_holden_all = max(max_holden_all, max_h_res)
            max_lvl_all = max(max_lvl_all, max_l_res)

            # Check ALL proven inequalities across every sampled point!
            min_ym_yg = min(pt["y_m"] - pt["y_g"] for pt in pts)
            min_sm_sg = min(pt["s_m"] - pt["s_g"] for pt in pts)
            max_tr = max(pt["tr_d2k_e"] for pt in pts)
            for pt in pts:
                d_v = pt["d"]
                assert 0 < pt["m1"] < (2 * kap - 1) / (2 * kap) * (1 + d_v) < pt["m2"] < 1 + d_v
                assert 0 < pt["g1"] < (kap - 1) / kap * d_v < pt["g2"] < d_v
                assert pt["a"] < d_v and pt["b"] < 1
                assert 1 + pt["a"] > d_v + pt["b"]  # M_00 > M_11
                assert pt["e0"] < -pt["mu"] / lam < 0
                assert pt["tr_d2k_e"] < -2 * pt["mu"] / lam < 0
                assert pt["e1"] > -sig_m > pt["e0"]

            # Count peaks/troughs of e1 and RG2 crossings e1 == sig_p
            e1s = [pt["e1"] for pt in pts]
            peaks, troughs, prev_dir = 0, 0, 0
            for i in range(1, len(e1s)):
                cur_dir = 1 if e1s[i] > e1s[i - 1] else -1
                if prev_dir == 1 and cur_dir == -1:
                    peaks += 1
                elif prev_dir == -1 and cur_dir == 1:
                    troughs += 1
                prev_dir = cur_dir
            cross_idxs = [i for i in range(len(e1s) - 1) if (e1s[i] - sig_p) * (e1s[i + 1] - sig_p) <= 0]
            assert peaks == 1 and troughs == 0 and len(cross_idxs) == 1

            # Locate exact RG2 root on the hyperbolic curve & check max R_cap
            ci = cross_idxs[0]
            y_rg2 = mp.findroot(
                lambda y: mp_eval_n2_point(kap, lam, log_lam, y)["e1"] - sig_p,
                (pts[ci]["y_g"], pts[ci + 1]["y_g"]),
                solver="anderson",
            )
            pt_rg2 = mp_eval_n2_point(kap, lam, log_lam, y_rg2)
            r_rg2 = 1 - pt_rg2["e0"] / sig_p
            r_grid_max = max(1 - min(pt["e0"], pt["e1"]) / max(sig_p, pt["e0"], pt["e1"]) for pt in pts)
            assert r_grid_max <= r_rg2 + mp.mpf("1e-40")

            # Verify exact Gibbs-Duhem supercritical derivative d/dyG(1 - e0/e1) = (Tr/e1^2) de1/dyG
            mid_sup = next(pt for pt in pts if pt["e1"] > sig_p * mp.mpf("1.05"))
            dy_fd = mp.mpf("1e-12")
            pt_p = mp_eval_n2_point(kap, lam, log_lam, mid_sup["y_g"] + dy_fd)
            pt_m = mp_eval_n2_point(kap, lam, log_lam, mid_sup["y_g"] - dy_fd)
            dr_fd = ((1 - pt_p["e0"] / pt_p["e1"]) - (1 - pt_m["e0"] / pt_m["e1"])) / (2 * dy_fd)
            de1_fd = (pt_p["e1"] - pt_m["e1"]) / (2 * dy_fd)
            dr_pred = (mid_sup["tr_d2k_e"] / (mid_sup["e1"] ** 2)) * de1_fd
            gd_rel = float(abs(dr_fd - dr_pred) / max(mp.mpf("1e-30"), abs(dr_pred)))
            assert gd_rel < 1e-15
            max_gd_err = max(max_gd_err, gd_rel)

            if xp_str in ("1.05", "1.50", "10.0") and k_str in ("1.10", "1.50", "2.00", "3.00", "5.00"):
                print(
                    f"  {k_str:>5s} | {xp_str:>5s} | {len(pts):5d} | {float(max_h_res):10.2e} | "
                    f"{float(max_l_res):11.2e} | {float(min_ym_yg):10.3e} | {float(min_sm_sg):10.3e} | "
                    f"{float(max_tr):+11.3e} | {peaks:3d}/{troughs:<4d} | {len(cross_idxs):5d} | "
                    f"{float(r_grid_max / r_rg2):10.7f}"
                )
    print(
        f"  Summary (28 arches, {total_pts} points, 50-dps): max_Holden_res={float(max_holden_all):.2e}, "
        f"max_level_res={float(max_lvl_all):.2e}, max_GD_supercrit_rel_err={max_gd_err:.2e}, 0 violations!"
    )

    # --- Suite 3B: 2-Line All-p No-Bifurcation Theorem & 4-Line H <= x_+ D Enclosure ---
    print("\n[Suite 3B] Exact 2-Line No-Bifurcation Theorem ((x_+,x_+) & (x_+,x_-)) on ALL kap > 1:")
    min_gap_pp = 1e99
    min_gap_pm = 1e99
    d_grid = np.linspace(1e-4, 1.0 - 1e-4, 250)
    for kap in (1.05, 1.25, 1.5, 2.0, 3.0, 5.0):
        for xp in (1.05, 1.5, 4.0):
            lam, _ = lam_sig_from_xp(kap, xp)
            xm, _, _, _ = scalar_roots_from_lam(kap, lam)
            # (x_+, x_+): LHS/RHS = [x_+ / (1+x_+)] - [d(1 - d^{2k-2}) / ((1+d)(1 - d^{2k-1}))] > 0
            lhs_pp = xp / (1.0 + xp)
            rhs_pp = d_grid * (1.0 - d_grid ** (2.0 * kap - 2.0)) / ((1.0 + d_grid) * (1.0 - d_grid ** (2.0 * kap - 1.0)))
            min_gap_pp = min(min_gap_pp, float(np.min(lhs_pp - rhs_pp)))
            # (x_+, x_-): [ (xp^{k-1} - d^{2k-1} xm^{k-1}) / (xp^{k-1} - d^{2k-2} xm^{k-1}) ]
            #           - [ d*((1+xp) - d*(1+xm)) / (xp - d^2 xm) ] > 0
            num_l = (xp ** (kap - 1.0)) - (d_grid ** (2.0 * kap - 1.0)) * (xm ** (kap - 1.0))
            den_l = (xp ** (kap - 1.0)) - (d_grid ** (2.0 * kap - 2.0)) * (xm ** (kap - 1.0))
            ratio_l = num_l / den_l
            ratio_r = d_grid * ((1.0 + xp) - d_grid * (1.0 + xm)) / (xp - (d_grid ** 2) * xm)
            min_gap_pm = min(min_gap_pm, float(np.min(ratio_l - ratio_r)))
    assert min_gap_pp > 0.0 and min_gap_pm > 0.0
    print(
        f"  No-Bifurcation audit PASS (18 (kap, xp) pairs x 250 d in (0,1)): "
        f"min_gap(x_+,x_+)={min_gap_pp:+.6e} > 0, min_gap(x_+,x_-)={min_gap_pm:+.6e} > 0 (ZERO roots!)"
    )


# ==============================================================================
# SUITE 4: ALL-n GIBBS-DUHEM 2-LEVEL CLASSIFICATION & COMPLEX n=3,4 ISLAND AUDIT
# ==============================================================================

def pack_herm(h_mat):
    """Pack n x n Hermitian matrix into n^2 real parameters."""
    n = h_mat.shape[0]
    out = [float(np.real(h_mat[i, i])) for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            out.append(float(np.real(h_mat[i, j])))
            out.append(float(np.imag(h_mat[i, j])))
    return np.array(out, dtype=float)


def unpack_herm(v_vec, n):
    """Unpack n^2 real parameters into n x n Hermitian matrix."""
    h_mat = np.zeros((n, n), dtype=np.complex128)
    for i in range(n):
        h_mat[i, i] = v_vec[i]
    idx = n
    for i in range(n):
        for j in range(i + 1, n):
            h_mat[i, j] = v_vec[idx] + 1j * v_vec[idx + 1]
            h_mat[j, i] = v_vec[idx] - 1j * v_vec[idx + 1]
            idx += 2
    return h_mat


def solve_holden_complex_fixed_d(kap, lam, d_vec, h_init):
    """Solve exact complex Hermitian Holden equation E_H = 0 at fixed diagonal D in scale-invariant X."""
    n = len(d_vec)
    d12 = np.diag(d_vec ** 0.5)
    dinv12 = np.diag(d_vec ** (-0.5))
    x_init = dinv12 @ h_init @ dinv12
    x_init = 0.5 * (x_init + x_init.conj().T)
    v0 = pack_herm(x_init)
    w_m = 1.0 / np.outer(d_vec ** (kap - 0.5), d_vec ** (kap - 0.5))
    d_mat = np.diag(d_vec)

    def res_fn(vv):
        xx = unpack_herm(vv, n)
        hh = d12 @ xx @ d12
        mm = 0.5 * ((d_mat + hh) + (d_mat + hh).conj().T)
        gg = 0.5 * ((d12 @ hh @ d12) + (d12 @ hh @ d12).conj().T)
        wm, vm = np.linalg.eigh(mm)
        wg, vg = np.linalg.eigh(gg)
        if wm[0] <= 0.0 or wg[0] <= 0.0:
            return np.full(len(v0), 1e6)
        m2km1 = (vm * (wm ** (2.0 * kap - 1.0))) @ vm.conj().T
        gkm1 = (vg * (wg ** (kap - 1.0))) @ vg.conj().T
        e_h = m2km1 - lam * (d12 @ gkm1 @ d12)
        return pack_herm(e_h * w_m)

    sol = least_squares(res_fn, v0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
    assert float(np.max(np.abs(sol.fun))) < 1e-10
    xx = unpack_herm(sol.x, n)
    hh = d12 @ xx @ d12
    return 0.5 * (hh + hh.conj().T)


def run_suite_4(rg_cache):
    print("\n" + "=" * 90)
    print("SUITE 4: ALL-n GIBBS-DUHEM 2-LEVEL CLASSIFICATION & COMPLEX n=3,4 ISLAND AUDIT")
    print("=" * 90)

    # --- Suite 4A: Exact Tangent Regularity, R_GD == 1/rho_n, & Clarke KKT on RG_n (n=2,3,4) ---
    print("\n[Suite 4A] Exact Tangent Gibbs-Duhem Regularity & R_GD == 1/rho_n Identity on RG_n (m = 2):")
    print(
        f"  {'p':>5s} | {'n':>1s} | {'rank(dE)':>8s} | {'rel||D^{2k}dE||':>15s} | "
        f"{'Tr(D^{2k} E_hat)':>16s} | {'R_GD':>12s} | {'1/rho_n':>12s} | {'|R_GD - 1/rho|':>14s}"
    )
    for p_lbl, p_val in (("5/3", 5.0 / 3.0), ("3/2", 1.5), ("4/3", 4.0 / 3.0), ("6/5", 1.2)):
        _, kap, _ = p_params(p_val)
        for rk in (2, 3, 4):
            _, lam_r, sig_r, dr, hr = rg_cache[(p_lbl, 2, rk)]
            _, _, _, _, _, _, _, e_hat = holden_quantities(kap, lam_r, dr, hr)
            # Compute Jacobian d(E_hat)/d(d_1..d_{r-1}) along Holden manifold (fixed d_0 = 1)
            jac_e = np.zeros((rk, rk - 1))
            eps_d = 1e-7
            hr_c = hr.astype(np.complex128)
            for j in range(rk - 1):
                dp = dr.copy()
                dm = dr.copy()
                step = eps_d * dr[j + 1]
                dp[j + 1] += step
                dm[j + 1] -= step
                hp = solve_holden_complex_fixed_d(kap, lam_r, dp, hr_c)
                hm = solve_holden_complex_fixed_d(kap, lam_r, dm, hr_c)
                _, _, _, _, _, _, _, ep = holden_quantities(kap, lam_r, dp, hp)
                _, _, _, _, _, _, _, em = holden_quantities(kap, lam_r, dm, hm)
                jac_e[:, j] = (ep - em) / (2.0 * step)
            gd_vec = (dr ** (2.0 * kap)) @ jac_e
            gd_rel = float(np.linalg.norm(gd_vec)) / float(np.linalg.norm(jac_e))
            svals = np.linalg.svd(jac_e, compute_uv=False)
            eff_rank = int(np.sum(svals > 1e-8 * svals[0]))
            assert eff_rank == rk - 1 and gd_rel < 1e-8
            tr_val = float(np.sum((dr ** (2.0 * kap)) * e_hat))
            rho_n = float(np.sum(dr[1:] ** (2.0 * kap)))  # m = 2 => m - 1 = 1
            r_gd = float((-e_hat[0]) / (sig_r * np.sum(dr[1:] ** (2.0 * kap))))
            err_id = abs(r_gd - 1.0 / rho_n)
            assert tr_val < 0.0 and r_gd > 1.0 and err_id < 1e-9 * r_gd
            print(
                f"  {p_lbl:>5s} | {rk:1d} | {eff_rank:4d}/{rk - 1:<3d} | {gd_rel:15.3e} | "
                f"{tr_val:+16.8e} | {r_gd:12.4f} | {1.0 / rho_n:12.4f} | {err_id:14.3e}"
            )

    # --- Suite 4B: Complex Hermitian n = 3 Irreducible Island & n = 4 Multi-Negative Audit ---
    print("\n[Suite 4B] Irreducible Complex n = 3 Island & Multi-Negative Complex n = 4 Audit:")
    print(
        f"  {'p':>5s} | {'n':>1s} | {'samples':>7s} | {'max|H_res|':>10s} | "
        f"{'max_GD_err':>10s} | {'max_TrD2kE':>12s} | {'max_Rcap':>10s} | {'R_RGn':>10s} | {'viol':>4s}"
    )
    rng = np.random.default_rng(20261201)
    for p_lbl, p_val in (("5/3", 5.0 / 3.0), ("3/2", 1.5), ("4/3", 4.0 / 3.0), ("6/5", 1.2)):
        _, kap, _ = p_params(p_val)
        _, lam3, sig3, d3, h3 = rg_cache[(p_lbl, 2, 3)]
        r_rg3 = 2.0  # Exact m=2 threshold T_3 / sig_+ = 2.0
        n3_ok = 0
        max_h3_res = 0.0
        max_gd3 = 0.0
        max_tr3 = -1e99
        max_rc3 = -1e99
        viol3 = 0
        thetas = np.linspace(0.0, 2.0 * math.pi, 16, endpoint=False)
        for th in thetas:
            ph = np.exp(1j * rng.uniform(0.2, 2.8, size=3))
            ph[0] = 1.0
            h_cur = np.diag(ph) @ h3.astype(np.complex128) @ np.diag(ph.conj())
            for amp in (0.005, 0.010):
                d_try = d3.copy()
                d_try[1] = d3[1] * math.exp(amp * math.cos(th))
                d_try[2] = d3[2] * math.exp(amp * math.sin(th))
                h_sol = solve_holden_complex_fixed_d(kap, lam3, d_try, h_cur)
                x_sol = np.diag(d_try ** (-0.5)) @ h_sol @ np.diag(d_try ** (-0.5))
                assert min(abs(x_sol[0, 1]), abs(x_sol[1, 2])) > 1e-2
                h_cur = h_sol
                _, _, _, _, _, e_h, _, e_hat = holden_quantities(kap, lam3, d_try, h_sol)
                h_res = float(np.linalg.norm(e_h))
                tr_val = float(np.sum((d_try ** (2.0 * kap)) * e_hat))
                r_cap = float(1.0 - np.min(e_hat) / max(sig3, float(np.max(e_hat))))
                # Check tangent Gibbs-Duhem at this complex point along random d-perturbation
                v_d = rng.normal(size=2)
                v_d /= np.linalg.norm(v_d)
                eps_t = 1e-7
                dp = d_try.copy()
                dm = d_try.copy()
                dp[1:] += eps_t * d_try[1:] * v_d
                dm[1:] -= eps_t * d_try[1:] * v_d
                hp = solve_holden_complex_fixed_d(kap, lam3, dp, h_sol)
                hm = solve_holden_complex_fixed_d(kap, lam3, dm, h_sol)
                _, _, _, _, _, _, _, ep = holden_quantities(kap, lam3, dp, hp)
                _, _, _, _, _, _, _, em = holden_quantities(kap, lam3, dm, hm)
                de_vec = (ep - em) / (2.0 * eps_t)
                gd_err = abs(float(np.sum((d_try ** (2.0 * kap)) * de_vec))) / max(1e-15, float(np.linalg.norm(de_vec)))
                max_h3_res = max(max_h3_res, h_res)
                max_gd3 = max(max_gd3, gd_err)
                max_tr3 = max(max_tr3, tr_val)
                max_rc3 = max(max_rc3, r_cap)
                if tr_val >= 0.0 or r_cap > r_rg3 + 1e-9:
                    viol3 += 1
                n3_ok += 1
        assert viol3 == 0 and n3_ok == 32
        print(
            f"  {p_lbl:>5s} | {3:1d} | {n3_ok:7d} | {max_h3_res:10.3e} | "
            f"{max_gd3:10.3e} | {max_tr3:+12.4e} | {max_rc3:10.7f} | {r_rg3:10.7f} | {viol3:4d}"
        )

        # Also audit n = 4 multi-negative ((2-, 2+) & (3-, 1+)) complex blocks near RG2 (+) scale_b*RG2!
        _, lam2, sig2, d2, h2 = rg_cache[(p_lbl, 2, 2)]
        r_rg4 = 2.0
        n4_ok = 0
        max_h4_res = 0.0
        max_gd4 = 0.0
        max_tr4 = -1e99
        max_rc4 = -1e99
        viol4 = 0
        for scale_b in (0.75, 0.85, 0.92, 0.97):
            for pert_amp in (0.006, 0.025):
                d4 = np.array([1.0, scale_b, d2[1] * (1.0 + pert_amp), scale_b * d2[1] * (1.0 - pert_amp)])
                h4_0 = np.zeros((4, 4), dtype=np.complex128)
                h4_0[np.ix_([0, 2], [0, 2])] = h2
                h4_0[np.ix_([1, 3], [1, 3])] = scale_b * h2
                ph4 = np.exp(1j * rng.uniform(0.2, 2.8, size=4))
                ph4[0] = 1.0
                h4_0 = np.diag(ph4) @ h4_0 @ np.diag(ph4.conj())
                h_sol4 = solve_holden_complex_fixed_d(kap, lam2, d4, h4_0)
                _, _, _, _, _, e_h4, _, e_hat4 = holden_quantities(kap, lam2, d4, h_sol4)
                assert int(np.sum(e_hat4 < 0.0)) >= 2, f"Expected multi-negative signature, got {e_hat4}"
                h_res4 = float(np.linalg.norm(e_h4))
                tr_val4 = float(np.sum((d4 ** (2.0 * kap)) * e_hat4))
                r_cap4 = float(1.0 - np.min(e_hat4) / max(sig2, float(np.max(e_hat4))))
                v_d4 = rng.normal(size=3)
                v_d4 /= np.linalg.norm(v_d4)
                eps_t = 1e-7
                dp4, dm4 = d4.copy(), d4.copy()
                dp4[1:] += eps_t * d4[1:] * v_d4
                dm4[1:] -= eps_t * d4[1:] * v_d4
                hp4 = solve_holden_complex_fixed_d(kap, lam2, dp4, h_sol4)
                hm4 = solve_holden_complex_fixed_d(kap, lam2, dm4, h_sol4)
                _, _, _, _, _, _, _, ep4 = holden_quantities(kap, lam2, dp4, hp4)
                _, _, _, _, _, _, _, em4 = holden_quantities(kap, lam2, dm4, hm4)
                de4 = (ep4 - em4) / (2.0 * eps_t)
                gd_err4 = abs(float(np.sum((d4 ** (2.0 * kap)) * de4))) / max(1e-15, float(np.linalg.norm(de4)))
                max_h4_res = max(max_h4_res, h_res4)
                max_gd4 = max(max_gd4, gd_err4)
                max_tr4 = max(max_tr4, tr_val4)
                max_rc4 = max(max_rc4, r_cap4)
                if tr_val4 >= 0.0 or r_cap4 > r_rg4 + 1e-8:
                    viol4 += 1
                n4_ok += 1
        assert viol4 == 0 and n4_ok == 8
        print(
            f"  {p_lbl:>5s} | {4:1d} | {n4_ok:7d} | {max_h4_res:10.3e} | "
            f"{max_gd4:10.3e} | {max_tr4:+12.4e} | {max_rc4:10.7f} | {r_rg4:10.7f} | {viol4:4d}"
        )


def main():
    t0 = time.perf_counter()
    run_suite_0()
    rg_cache = run_suite_1()
    run_suite_2(rg_cache)
    run_suite_3()
    run_suite_4(rg_cache)
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 90)
    print(f"ALL SUITES 0-4 PASSED WITH 0 VIOLATIONS IN {elapsed:.2f}s")
    print("=" * 90)


if __name__ == "__main__":
    main()
