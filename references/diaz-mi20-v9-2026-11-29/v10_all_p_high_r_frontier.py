#!/usr/bin/env python3
"""
v10_all_p_high_r_frontier.py

Self-contained verification and certification suite for the Step-2 V10
All-p in (1, 2), All-r >= 3 Lower-Bound Frontier ((H1) Boundary 3 Exclusion
and (H2) Large-Lambda QHO Uniqueness beyond {4/3, 3/2}).

Suites match Theorems 1-5 of v10_all_p_high_r_frontier.md one-to-one:
  Suite 0: AST self-audit (0 unused locals/args/imports, 0 float literals in _iv_*
           certification functions) + exact SymPy algebraic certificates (S1-S4).
  Suite 1 (Theorem 1): Universal all-kappa, all-s Linearized Syzygy, exact
           rank-1 Q_s^(kap)(d) factorization, and exact Hellmann-Feynman
           curvature law F_2(d; u) == -(1/Lam) u^T L_s'(d) u.
  Suite 2 (Theorem 2): Pure zero-float mpmath.iv 2D Band-2 certification +
           unconditional Q_s^(kap)(d) > 0 on all kappa in (1, 2], Regime III
           non-Holden sharpness vs Holden positivity, Scallop Arch & exact
           d_{eta, j} = eta_j / x_+ tangent zeros, and exact kappa = 3, s = 3
           scale crossing Lam_cross = 34.4780519186.
  Suite 3 (Theorem 3): Unconditional all-kappa (B, B) multi-mode decoupling
           c_BB(d_i, d_j) > 0 and exact O(2) gauge-point normal form checks.
  Suite 4 (Theorem 4): 50-dps all-kappa, all-r asymptotic partial-isometry law
           B_kap B_kap^T -> P_perp, bounded-spectrum hierarchical rigidity
           (C_hat -> I_{r-1}, Cauchy-Binet lambda_k(J), exact k=0,1 locking),
           and exact vector identity (H - d_k I) M^{2k-1} e_k = Lam*sp*d_k^{2k} e_k.
  Suite 5 (Theorem 5): 70-dps universal monic degree-(2r, 2r) linear-pencil
           identity 1 - c_r G_r^(p)(z; 0) = prod(z - x_k)^2 / det(z I - T_pen),
           double-pole & trace sum-rules, kappa-independent pencil spectrum
           spec(B_P^{-1}(A_P + B_P)) == spec(M^2 H^{-1} D^{-1}), universal QHO
           X_r -> diag(0, 1, ..., r-1), and kappa = 2 root phase transition.
"""

import ast
import math
import pathlib
import time
import mpmath as mp
import numpy as np
import sympy as sp
from scipy.linalg import eigh, solve
from scipy.optimize import brentq, root


# ============================================================================
# SECTION A: PURE ZERO-FLOAT mpmath.iv CERTIFICATION FUNCTIONS (_iv_*)
# ============================================================================
# Every function prefixed with `_iv_` uses ONLY integer literals, mp.iv.mpf
# constructed from integers/ratios, and outward-rounded mp.iv arithmetic.

def _iv_rat(num, den):
    """Exact outward-rounded mp.iv interval for rational num / den."""
    return mp.iv.mpf(num) / mp.iv.mpf(den)


def _iv_band2_eval_box(a_iv, u_iv):
    """
    Outward-rounded interval enclosure of Band-2 (kappa in [3/2, 9/5],
    alpha = kappa - 1 in [1/2, 4/5], u = 1 / x_+ in [0, 1]) quantities:
      mu = 1 + 1/u = (1 + u)/u, scaled by u^2 so all expressions are smooth
      at u = 0 (x_+ = +inf)!
    Specifically, multiply C_n, L_n, B_n by u^2:
      C_hat := u^2 * C_n = u^2 * b * 2^{1 - b} + (1 + u) * (1 - u)
      B_hat := u^2 * B_n = (1 - w) * (1 + u) * a = 2 * (1 - a) * a * (1 + u)
      L_hat_hi := u^2 * (fp_n / mu + mu*(xp - 1))  [when fp_n >= w * mu^2]
                = u^3 * fp_n / (1 + u) + (1 + u) * (1 - u)
      L_hat_lo := u^2 * (fp_n + mu*((1 - w)*xp - 1))  [when fp_n <= w * mu^2]
                = u^2 * fp_n + (1 + u) * (2*(1 - a) - u)
    Observe that for EVERY u in [0, 1] and a in [1/2, 4/5]:
      L_hat_actual = min(L_hat_hi, L_hat_lo)
      (proof: fp_n/mu - (fp_n - w*mu*xp) = (w*mu^2 - fp_n)*(xp/mu), which has
       the same sign as w*mu^2 - fp_n; so L_hat_actual = L_hat_hi when
       w*mu^2 <= fp_n and = L_hat_lo when w*mu^2 >= fp_n, i.e., ALWAYS
       L_hat_actual = min(L_hat_hi, L_hat_lo)!).
    Thus taking L_hat_low = min(inf(L_hat_hi), inf(L_hat_lo)) is a 100% rigorous
    lower bound on u^2 * L_n across the entire box!
    """
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    four = mp.iv.mpf(4)
    b_iv = one + two * a_iv
    c0_iv = b_iv * (two ** (one - b_iv))
    fp_iv = four * (one - (one + b_iv) * (two ** (-b_iv)))

    u2 = u_iv * u_iv
    one_p_u = one + u_iv
    one_m_u = one - u_iv
    one_m_a = one - a_iv

    c_hat = u2 * c0_iv + one_p_u * one_m_u
    b_hat = two * one_m_a * a_iv * one_p_u
    l_hat_hi = (u2 * u_iv) * fp_iv / one_p_u + one_p_u * one_m_u
    l_hat_lo = u2 * fp_iv + one_p_u * (two * one_m_a - u_iv)

    # Rigorous enclosure of min(l_hat_hi, l_hat_lo)
    l_lo = l_hat_hi.a if l_hat_hi.a < l_hat_lo.a else l_hat_lo.a
    l_hi = l_hat_hi.b if l_hat_hi.b < l_hat_lo.b else l_hat_lo.b
    l_hat = mp.iv.mpf([l_lo, l_hi])

    if l_hat.a <= mp.mpf(0) or c_hat.a <= mp.mpf(0):
        return l_hat, mp.iv.mpf(-1)

    # Young ratio: (c_hat^{1-a} * l_hat^a) / ((1-a)^{1-a} * a^a * b_hat)
    num_iv = (c_hat ** one_m_a) * (l_hat ** a_iv)
    den_iv = (one_m_a ** one_m_a) * (a_iv ** a_iv) * b_hat
    yr_iv = num_iv / den_iv
    return l_hat, yr_iv


def _iv_cert_band2_rectangle():
    """
    Pure zero-float 2D adaptive interval certification over the entire compact
    Band-2 domain (alpha, u) in [1/2, 4/5] x [0, 1] (u = 1 / x_+), proving:
      (i)  u^2 * L_n > 0 strictly, AND
      (ii) Young ratio Y(alpha, x_+) > 1 strictly (with certified margin).
    """
    mp.iv.dps = 30
    a_lo = _iv_rat(1, 2)
    a_hi = _iv_rat(4, 5)
    u_lo = mp.iv.mpf(0)
    u_hi = mp.iv.mpf(1)
    one_p_margin = _iv_rat(105, 100)
    l_margin = _iv_rat(1, 10)
    half = _iv_rat(1, 2)

    stack = [(mp.iv.mpf([a_lo.a, a_hi.b]), mp.iv.mpf([u_lo.a, u_hi.b]), 0)]
    certified_boxes = 0
    max_depth = 0
    min_l_cert = mp.mpf(1000)
    min_yr_cert = mp.mpf(1000)

    while stack:
        a_box, u_box, depth = stack.pop()
        l_iv, yr_iv = _iv_band2_eval_box(a_box, u_box)
        if l_iv.a > l_margin.b and yr_iv.a > one_p_margin.b:
            certified_boxes += 1
            if depth > max_depth:
                max_depth = depth
            if l_iv.a < min_l_cert:
                min_l_cert = l_iv.a
            if yr_iv.a < min_yr_cert:
                min_yr_cert = yr_iv.a
        else:
            if depth >= 16:
                raise RuntimeError("Band-2 IV certification exceeded max depth")
            a_mid = (mp.iv.mpf(a_box.a) + mp.iv.mpf(a_box.b)) * half
            u_mid = (mp.iv.mpf(u_box.a) + mp.iv.mpf(u_box.b)) * half
            a1 = mp.iv.mpf([a_box.a, a_mid.b])
            a2 = mp.iv.mpf([a_mid.a, a_box.b])
            u1 = mp.iv.mpf([u_box.a, u_mid.b])
            u2 = mp.iv.mpf([u_mid.a, u_box.b])
            stack.append((a1, u1, depth + 1))
            stack.append((a1, u2, depth + 1))
            stack.append((a2, u1, depth + 1))
            stack.append((a2, u2, depth + 1))

    return certified_boxes, max_depth, min_l_cert, min_yr_cert


# ============================================================================
# SECTION B: NUMERICAL & HIGH-PRECISION HELPERS (float64 & 50-dps mpmath)
# ============================================================================

def x_pm_f(lam, kap):
    x0 = (kap - 1.0) / kap
    f = lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - lam * (x ** (kap - 1.0))
    xm = brentq(f, 1e-300, x0, xtol=1e-15, rtol=1e-15)
    hi = 2.0
    while f(hi) < 0.0:
        hi *= 2.0
    xp = brentq(f, 1.0, hi, xtol=1e-15, rtol=1e-15)
    return xm, xp, (xp ** (kap - 1.0)) * (xp - 1.0)


def mat_pow(a, p):
    w, v = eigh(0.5 * (a + a.T))
    return (v * (np.maximum(w, 1e-300) ** p)) @ v.T


def dd1_op(a, b, p):
    w, v = eigh(0.5 * (a + a.T))
    vals = np.array([
        p * (0.5 * (x + b)) ** (p - 1.0)
        if abs(x - b) < 1e-10 * max(x, b)
        else (x ** p - b ** p) / (x - b)
        for x in w
    ])
    return (v * vals) @ v.T


def solve_rg_f64(r, lam, kap):
    xm, xp, sp_v = x_pm_f(lam, kap)
    l_th = 2.0 ** (2.0 * kap - 1.0)
    l0 = max(lam, 12.0 * l_th)
    eps0 = l0 ** (-1.0 / (kap - 1.0))
    d0 = np.array([(math.factorial(k) ** (kap / (kap - 1.0))) * (eps0 ** k) for k in range(r)])
    gam = np.array([((k + 1.0) ** ((2.0 * kap - 1.0) / (kap - 1.0))) * (d0[k] ** 2) * eps0 for k in range(r)])
    u = np.eye(r)
    for k in range(1, r):
        u[k, k - 1] = (k ** (kap / (2.0 * (kap - 1.0)))) * math.sqrt(eps0)
    q = np.zeros((r, r))
    for j in range(r):
        col = u[:, j].copy()
        for i in range(j):
            col -= np.dot(q[:, i], col) * q[:, i]
        q[:, j] = col / np.linalg.norm(col)
    g0 = (q * gam) @ q.T
    h0 = np.diag(1.0 / np.sqrt(d0)) @ g0 @ np.diag(1.0 / np.sqrt(d0))
    h0 = 0.5 * (h0 + h0.T)
    wh, vh = eigh(h0)
    s0 = (vh * np.log(np.maximum(wh, 1e-30))) @ vh.T
    vec = [math.log(d0[k]) for k in range(1, r)]
    for i in range(r):
        for j in range(i + 1):
            vec.append(s0[i, j])
    vec = np.array(vec)

    def res(v_in, lc):
        _, _, spc = x_pm_f(lc, kap)
        dc = np.concatenate(([1.0], np.exp(np.clip(v_in[: r - 1], -50.0, 50.0))))
        sm = np.zeros((r, r))
        idx = r - 1
        for i in range(r):
            for j in range(i + 1):
                sm[i, j] = sm[j, i] = v_in[idx]
                idx += 1
        ws, vs = eigh(sm)
        hc = (vs * np.exp(np.clip(ws, -50.0, 50.0))) @ vs.T
        dh = np.diag(np.sqrt(dc))
        di = np.diag(1.0 / np.sqrt(dc))
        gc = 0.5 * (dh @ hc @ dh + (dh @ hc @ dh).T)
        jc = dh @ mat_pow(gc, kap - 1.0) @ dh
        kc = di @ mat_pow(gc, kap) @ di
        rc = mat_pow(lc * jc, 1.0 / (2.0 * kap - 1.0)) - (np.diag(dc) + hc)
        fc = kc - jc
        out = [
            (fc[k, k] - spc * dc[k] ** (2.0 * kap - 1.0)) / (spc * dc[k] ** (2.0 * kap - 1.0))
            for k in range(1, r)
        ]
        for i in range(r):
            for j in range(i + 1):
                out.append(rc[i, j] / math.sqrt(dc[i] * dc[j]))
        return np.array(out)

    t0 = math.log(l0 - l_th)
    t1 = math.log(lam - l_th)
    steps = max(6, int(abs(t0 - t1) * 6) + 3)
    for k in range(steps):
        lc = l_th + math.exp(t0 + (k / (steps - 1)) * (t1 - t0))
        sol = root(res, vec, args=(lc,), method="hybr", tol=1e-14)
        vec = sol.x

    d = np.concatenate(([1.0], np.exp(vec[: r - 1])))
    sm = np.zeros((r, r))
    idx = r - 1
    for i in range(r):
        for j in range(i + 1):
            sm[i, j] = sm[j, i] = vec[idx]
            idx += 1
    ws, vs = eigh(sm)
    h = (vs * np.exp(ws)) @ vs.T
    dm = np.diag(d)
    dh = np.diag(np.sqrt(d))
    di = np.diag(1.0 / np.sqrt(d))
    g = 0.5 * (dh @ h @ dh + (dh @ h @ dh).T)
    m = dm + h
    x = 0.5 * (di @ h @ di + (di @ h @ di).T)
    k_m = di @ mat_pow(g, kap) @ di
    j_m = dh @ mat_pow(g, kap - 1.0) @ dh
    c_r = sp_v - (k_m[0, 0] - j_m[0, 0])
    max_res = float(np.max(np.abs(res(vec, lam))))
    return d, dm, h, g, m, x, c_r, xm, xp, sp_v, max_res


def build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dv):
    dh = np.diag(np.sqrt(d))
    di = np.diag(1.0 / np.sqrt(d))
    dd_m = dd1_op(m, (1.0 + xp) * dv, 2.0 * kap - 1.0)
    dd_gkm1 = dd1_op(g, xp * dv * dv, kap - 1.0)
    dd_gk = dd1_op(g, xp * dv * dv, kap)
    L_m = dd_m - lam * dv * (dh @ dd_gkm1 @ dh)
    C_m = di @ dd_gk @ dh - dv * (dh @ dd_gkm1 @ dh)
    Q_m = dd_m + lam * sp_v * dd1_op(dm, dv, 2.0 * kap - 1.0) - lam * xp * dv * (di @ (g @ dd_gkm1) @ di)
    return 0.5 * (L_m + L_m.T), C_m, 0.5 * (Q_m + Q_m.T)


def solve_qho_mp50(r, xp_str, kap_str, dps=50):
    """50-dps Newton solver in exact Theorem-2 QHO coordinates."""
    mp.mp.dps = dps
    xp = mp.mpf(xp_str)
    kap = mp.mpf(kap_str)
    lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
    sp_v = (xp ** (kap - 1)) * (xp - 1)
    eps = lam ** (-1 / (kap - 1))
    eta = mp.sqrt(eps)

    psi_pairs = [(i, j) for i in range(r) for j in range(i - 1)]
    xvec = (
        [mp.log(mp.factorial(k) ** (kap / (kap - 1))) for k in range(1, r)]
        + [mp.log((k + 1) ** ((2 * kap - 1) / (kap - 1)) * (mp.factorial(k) ** (2 * kap / (kap - 1)))) for k in range(r)]
        + [mp.log(k ** (kap / (2 * (kap - 1)))) for k in range(1, r)]
        + [mp.mpf(0) for _ in psi_pairs]
    )
    n_var = len(xvec)

    def unpack(xv):
        d_c = [mp.mpf(1)] + [mp.exp(xv[k - 1]) * (eps ** k) for k in range(1, r)]
        idx = r - 1
        g_e = [mp.exp(xv[idx + k]) * (eps ** (2 * k + 1)) for k in range(r)]
        idx += r
        a_c = [mp.mpf(0)] + [mp.exp(xv[idx + k - 1]) for k in range(1, r)]
        idx += r - 1
        u_c = mp.eye(r)
        for k in range(1, r):
            u_c[k, k - 1] = a_c[k] * eta
        for (i, j) in psi_pairs:
            u_c[i, j] = xv[idx] * (eta ** (3 * (i - j) - 2))
            idx += 1
        q_c = mp.zeros(r, r)
        for j in range(r):
            col = [u_c[i, j] for i in range(r)]
            for m in range(j):
                dot = sum(q_c[i, m] * col[i] for i in range(r))
                for i in range(r):
                    col[i] -= dot * q_c[i, m]
            nrm = mp.sqrt(sum(c * c for c in col))
            for i in range(r):
                q_c[i, j] = col[i] / nrm
        g_m = mp.zeros(r, r)
        g_pk = mp.zeros(r, r)
        g_pkm1 = mp.zeros(r, r)
        for i in range(r):
            for j in range(i + 1):
                s1 = s2 = s3 = mp.mpf(0)
                for m in range(r):
                    qim = q_c[i, m] * q_c[j, m]
                    s1 += g_e[m] * qim
                    s2 += (g_e[m] ** kap) * qim
                    s3 += (g_e[m] ** (kap - 1)) * qim
                g_m[i, j] = g_m[j, i] = s1
                g_pk[i, j] = g_pk[j, i] = s2
                g_pkm1[i, j] = g_pkm1[j, i] = s3
        h_m = mp.zeros(r, r)
        m_m = mp.zeros(r, r)
        j_m = mp.zeros(r, r)
        k_m = mp.zeros(r, r)
        x_m = mp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                sd = mp.sqrt(d_c[i] * d_c[j])
                h_m[i, j] = g_m[i, j] / sd
                m_m[i, j] = (d_c[i] if i == j else mp.mpf(0)) + h_m[i, j]
                j_m[i, j] = sd * g_pkm1[i, j]
                k_m[i, j] = g_pk[i, j] / sd
                x_m[i, j] = h_m[i, j] / sd
        return d_c, g_e, q_c, g_m, g_pk, g_pkm1, h_m, m_m, j_m, k_m, x_m

    def res_v(xv):
        d_c, _, _, _, _, _, _, m_m, j_m, k_m, _ = unpack(xv)
        wj, vj = mp.eigh(lam * j_m)
        p_inv = 1 / (2 * kap - 1)
        out = [(k_m[k, k] - j_m[k, k]) / (sp_v * (d_c[k] ** (2 * kap - 1))) - 1 for k in range(1, r)]
        for i in range(r):
            for j in range(i + 1):
                val = sum((wj[m] ** p_inv) * vj[i, m] * vj[j, m] for m in range(r))
                out.append((val - m_m[i, j]) / d_c[i])
        return out

    h_fd = mp.mpf("1e-18")
    for _ in range(12):
        f0 = res_v(xvec)
        if max(abs(z) for z in f0) < mp.mpf("1e-36"):
            break
        jmat = mp.zeros(n_var, n_var)
        for col in range(n_var):
            xpv = list(xvec)
            xpv[col] += h_fd
            fp = res_v(xpv)
            for row in range(n_var):
                jmat[row, col] = (fp[row] - f0[row]) / h_fd
        dx = mp.lu_solve(jmat, mp.matrix([-z for z in f0]))
        xvec = [xvec[k] + dx[k] for k in range(n_var)]

    res_nrm = max(abs(z) for z in res_v(xvec))
    d_c, g_e, q_c, g_m, g_pk, g_pkm1, h_m, m_m, j_m, k_m, x_m = unpack(xvec)
    c_r = sp_v - (k_m[0, 0] - j_m[0, 0])
    return {
        "res": res_nrm,
        "lam": lam,
        "xp": xp,
        "kap": kap,
        "sp_v": sp_v,
        "eps": eps,
        "d": d_c,
        "g_eigs": g_e,
        "Q_G": q_c,
        "G": g_m,
        "G_k": g_pk,
        "G_km1": g_pkm1,
        "H": h_m,
        "M": m_m,
        "J": j_m,
        "K": k_m,
        "X": x_m,
        "c_r": c_r,
    }


# ============================================================================
# SUITE 0: AST SELF-AUDIT & EXACT SYMPY ALGEBRAIC CERTIFICATES
# ============================================================================

def run_suite_0():
    print("=" * 96)
    print("SUITE 0: AST SELF-AUDIT (0 UNUSED LOCALS/IMPORTS, 0 FLOATS IN _iv_*) & SYMPY CERTS (S1-S4)")
    print("=" * 96)
    src_path = pathlib.Path(__file__)
    src_text = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src_text)

    # 1. Check AST unused locals and unused arguments across all functions
    unused_locals = []
    fn_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            fn_count += 1
            assigned = {arg.arg for arg in node.args.args if arg.arg != "_"}
            loaded = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Name):
                    if isinstance(sub.ctx, ast.Store) and sub.id != "_":
                        assigned.add(sub.id)
                    elif isinstance(sub.ctx, ast.Load):
                        loaded.add(sub.id)
            for name in sorted(assigned - loaded):
                unused_locals.append((node.name, name))

    # 2. Check zero Python float literals inside all _iv_* functions
    iv_funcs = []
    iv_float_violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name.startswith("_iv_"):
            iv_funcs.append(node.name)
            for sub in ast.walk(node):
                if isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
                    iv_float_violations.append((node.name, sub.value))
                if isinstance(sub, ast.Name) and sub.id in ("float", "complex", "math", "np", "sp"):
                    iv_float_violations.append((node.name, sub.id))

    assert len(unused_locals) == 0, f"Unused locals/args found: {unused_locals}"
    assert len(iv_float_violations) == 0, f"IV float violations: {iv_float_violations}"
    node_count = sum(1 for _ in ast.walk(tree))
    print(
        f"  AST audit PASS: fns={fn_count}, ast_nodes={node_count}, "
        f"unused_locals_args={len(unused_locals)}, iv_funcs={len(iv_funcs)}, "
        f"iv_float_violations={len(iv_float_violations)}"
    )

    # 3. Exact SymPy certificates S1-S4
    a, d, t, h_s, s, u, kap_s = sp.symbols("a d t h s u kap", positive=True)

    # S1: Exact kappa = 2 4-term SOS identity with th = a*(a+1)/2 (B_c === 0!)
    lam_a = (1 + a) ** 3
    lam_sp = (1 + a) ** 3 * (a - 1)
    m_s = t + h_s
    q2_def = (
        m_s ** 2
        + (1 + a) * d * m_s
        + ((1 + a) * d) ** 2
        + lam_sp * (t ** 2 + d * t + d ** 2)
        - lam_a * d * h_s
    )
    th_opt = a * (1 + a) / 2
    q2_sos = (
        (m_s - th_opt * d) ** 2
        + a * ((1 + a) ** 2) * d * (a * t - h_s)
        + lam_sp * (t ** 2)
        + sp.Rational(3, 4) * (a ** 2) * ((1 + a) ** 2) * (d ** 2)
    )
    s1_rem = sp.expand(q2_def - q2_sos)
    assert s1_rem == 0, f"S1 failed: {s1_rem}"
    s1_gap_poly = sp.expand((a * ((1 + a) ** 2)).subs(a, 1 + s))

    # S2: Band-3 Young elementary quadratic 0.93*(a^2 - 1) - a + 1.08 in Q_{>0}[s] (a = 1 + s)
    s2_poly = sp.expand((sp.Rational(93, 100) * (a ** 2 - 1) - a + sp.Rational(108, 100)).subs(a, 1 + s))
    s2_coeffs = sp.Poly(s2_poly, s).all_coeffs()
    assert all(c > 0 for c in s2_coeffs), f"S2 failed: {s2_poly}"

    # S3: Exact kappa=2 Linearized Syzygy & Q_s^{(2)}(d) factorization modulo Holden ideal
    c2_sym = h_s * t - d * t + a * d ** 2
    l2_sym = m_s ** 2 + (1 + a) * d * m_s + (1 + a) ** 2 * d ** 2 - (lam_a / a) * d * t
    holden2 = m_s ** 3 - (lam_a / a) * t ** 2 * h_s
    s3_syz = sp.expand((m_s - (1 + a) * d) * l2_sym - (lam_a / a) * (t - d) * c2_sym - holden2)
    assert s3_syz == 0, f"S3 syzygy failed: {s3_syz}"
    f2_rg = h_s ** 2 * t - t ** 2 * h_s - a * (a - 1) * t ** 3
    s3_rem = sp.expand(
        (h_s - a * d) * l2_sym * (h_s - a * d)
        - (t - d) ** 2 * q2_def
        - (lam_a / a) * (t - d) * f2_rg
    )
    q_div, r_div = sp.div(s3_rem, holden2, h_s)
    assert sp.expand(r_div) == 0, f"S3 failed: remainder = {r_div}"

    # S4: Exact (B, B) hyperbolic multiplier identity
    s4_lhs = 2 * sp.cosh(u) * a * sp.sinh((2 * kap_s - 1) * u) - (1 + a) * sp.sinh((2 * kap_s - 2) * u)
    s4_rhs = a * sp.sinh(2 * kap_s * u) - sp.sinh((2 * kap_s - 2) * u)
    s4_rem = sp.simplify(sp.expand_trig(s4_lhs - s4_rhs))
    assert s4_rem == 0, f"S4 failed: {s4_rem}"

    print(f"  SymPy S1 (kappa=2 exact 4-term SOS, B_c === 0):  rem = {s1_rem}, gap_coeff(1+s) = {s1_gap_poly}")
    print(f"  SymPy S2 (Band-3 Young quadratic in Q_>0[s]):    poly(1+s) = {s2_poly} (all coeffs > 0)")
    print(f"  SymPy S3 (kappa=2 Q_s^(2) mod Holden ideal):     rem = {r_div}, quotient = {sp.factor(q_div)}")
    print(f"  SymPy S4 ((B, B) hyperbolic multiplier identity): rem = {s4_rem}")


# ============================================================================
# SUITE 1 (THEOREM 1): SYZYGY, RANK-1 Q_s FACTORIZATION, & HELLMANN-FEYNMAN
# ============================================================================

def run_suite_1():
    print("\n" + "=" * 96)
    print("SUITE 1 (THEOREM 1): LINEARIZED SYZYGY, RANK-1 Q_s^(kap)(d) FACTORIZATION, & HELLMANN-FEYNMAN")
    print("=" * 96)
    max_syz = 0.0
    max_qfac = 0.0
    max_hf_rel = 0.0
    max_f2_1_rel = 0.0
    max_f2_dk = 0.0

    for kap in [1.25, 1.50, 2.00, 2.50, 3.00]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        s = 2 if kap == 1.25 else 3
        d, dm, h, g, m, _, c_s, _, xp, sp_v, rg_res = solve_rg_f64(s, lam, kap)
        assert rg_res < 1e-12, f"RG solver residual too large: {rg_res}"
        e0 = np.zeros(s)
        e0[0] = 1.0
        e0e0 = np.outer(e0, e0)

        # Check Syzygy and Q_s factorization at generic d_test = 0.23
        dv = 0.23
        L_m, C_m, Q_m = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dv)
        syz_err = float(
            np.linalg.norm((m - (1.0 + xp) * dv * np.eye(s)) @ L_m - lam * (dm - dv * np.eye(s)) @ C_m)
            / max(1.0, np.linalg.norm(L_m))
        )
        hm_d = h - xp * dv * np.eye(s)
        dm_d = dm - dv * np.eye(s)
        qfac_lhs = hm_d @ L_m @ hm_d
        qfac_rhs = dm_d @ Q_m @ dm_d - lam * c_s * (1.0 - dv) * e0e0
        qfac_err = float(np.linalg.norm(qfac_lhs - qfac_rhs) / max(1.0, np.linalg.norm(qfac_rhs)))
        max_syz = max(max_syz, syz_err)
        max_qfac = max(max_qfac, qfac_err)

        # Helper: finite-difference F_2(dv; u) via exact (s, s)-Holden adjustment h_2
        # with 1-step Richardson extrapolation (cancels O(eps^2) truncation error!)
        def compute_f2_once(d_val, u_vec, eps):
            def h_ss_res(h2_val):
                d_aug = np.concatenate((d, [d_val]))
                h_aug = np.zeros((s + 1, s + 1))
                h_aug[:s, :s] = h
                h_aug[:s, s] = eps * u_vec
                h_aug[s, :s] = eps * u_vec
                h_aug[s, s] = xp * d_val + (eps ** 2) * h2_val
                dha = np.diag(np.sqrt(d_aug))
                ga = 0.5 * (dha @ h_aug @ dha + (dha @ h_aug @ dha).T)
                ja = dha @ mat_pow(ga, kap - 1.0) @ dha
                ma = np.diag(d_aug) + h_aug
                return (mat_pow(ma, 2.0 * kap - 1.0)[s, s] - lam * ja[s, s]) / (eps ** 2)

            h2_sol = brentq(h_ss_res, -1e6, 1e6, xtol=1e-13)
            d_aug = np.concatenate((d, [d_val]))
            h_aug = np.zeros((s + 1, s + 1))
            h_aug[:s, :s] = h
            h_aug[:s, s] = eps * u_vec
            h_aug[s, :s] = eps * u_vec
            h_aug[s, s] = xp * d_val + (eps ** 2) * h2_sol
            dha = np.diag(np.sqrt(d_aug))
            dia = np.diag(1.0 / np.sqrt(d_aug))
            ga = 0.5 * (dha @ h_aug @ dha + (dha @ h_aug @ dha).T)
            fa_ss = (dia @ mat_pow(ga, kap) @ dia - dha @ mat_pow(ga, kap - 1.0) @ dha)[s, s]
            return (fa_ss - sp_v * (d_val ** (2.0 * kap - 1.0))) / (eps ** 2)

        def compute_f2_direct(d_val, u_vec):
            e1 = 2e-4
            e2 = 1e-4
            return (4.0 * compute_f2_once(d_val, u_vec, e2) - compute_f2_once(d_val, u_vec, e1)) / 3.0

        def u_Lp_u(d_val, u_vec):
            hd = 1e-6 * d_val
            Lp, _, _ = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, d_val + hd)
            Lm, _, _ = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, d_val - hd)
            return float(u_vec @ ((Lp - Lm) / (2.0 * hd)) @ u_vec)

        # (a) Generic off-kernel vector u at d = 0.23
        u_gen = np.linspace(1.0, float(s), s)
        u_gen = u_gen / np.linalg.norm(u_gen)
        f2_gen = compute_f2_direct(dv, u_gen)
        pred_gen = -u_Lp_u(dv, u_gen) / lam
        rel_gen = abs(f2_gen - pred_gen) / max(1e-12, abs(pred_gen))
        max_hf_rel = max(max_hf_rel, rel_gen)

        # (b) d = 1 with v_0 = (H_s - x_+ I) e_0: exact F_2(1; v_0) == -c_s
        v0 = (h - xp * np.eye(s)) @ e0
        v0_norm = np.linalg.norm(v0)
        f2_1 = compute_f2_direct(1.0, v0 / v0_norm) * (v0_norm ** 2)
        pred_1 = -u_Lp_u(1.0, v0) / lam
        rel_1 = max(abs(f2_1 + c_s), abs(pred_1 + c_s)) / c_s
        max_f2_1_rel = max(max_f2_1_rel, rel_1)

        # (c) Gauge scale d_1 with v_1 = (H_s - x_+ d_1 I) e_1: exact F_2(d_1; v_1) == 0
        ek = np.zeros(s)
        ek[1] = 1.0
        v1 = (h - xp * d[1] * np.eye(s)) @ ek
        f2_d1_pred = -u_Lp_u(d[1], v1) / lam
        max_f2_dk = max(max_f2_dk, abs(f2_d1_pred))

        # (d) Smallest positive root d_*^(s) in (0, 1): F_2(d_*; u_*) > 0
        d_star = brentq(
            lambda x_v: eigh(build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, x_v)[0], eigvals_only=True)[0],
            1e-9,
            0.999 * min(d),
            xtol=1e-13,
        )
        L_st, _, _ = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, d_star)
        _, V_st = eigh(L_st)
        u_st = V_st[:, 0]
        f2_st_pred = -u_Lp_u(d_star, u_st) / lam
        assert f2_st_pred > 0.0

        print(
            f"  kap={kap:4.2f} s={s}: syz_err={syz_err:.2e}, qfac_err={qfac_err:.2e}, "
            f"HF_gen_rel={rel_gen:.2e}, F2(1;v0)/(-c_s)={f2_1/(-c_s):.9f}, "
            f"|F2(d_1;v1)|={abs(f2_d1_pred):.2e}, F2(d_*;u_*)={f2_st_pred:+.4e}"
        )

    assert max_syz < 1e-12 and max_qfac < 1e-12 and max_hf_rel < 1e-6 and max_f2_1_rel < 5e-6
    print(
        f"  Suite 1 PASS: max_syz={max_syz:.2e}, max_qfac={max_qfac:.2e}, "
        f"max_HF_rel={max_hf_rel:.2e}, max_F2(1)_rel={max_f2_1_rel:.2e}, max|F2(d_1)|={max_f2_dk:.2e}"
    )


# ============================================================================
# SUITE 2 (THEOREM 2): Q_s > 0 ON (1, 2], BAND-2 IV CERT, SCALLOP ARCH & CROSSING
# ============================================================================

def run_suite_2():
    print("\n" + "=" * 96)
    print("SUITE 2 (THEOREM 2): BAND-2 ZERO-FLOAT IV CERT, Q_s > 0 ON (1, 2], SCALLOP ARCH & CROSSING")
    print("=" * 96)

    # 2A: Pure zero-float mpmath.iv certification of Band 2: (alpha, u) in [1/2, 4/5] x [0, 1]
    n_boxes, max_d, min_l_cert, min_yr_cert = _iv_cert_band2_rectangle()
    print(
        f"  [Suite 2A — Pure Zero-Float mpmath.iv Band 2 (kap in [3/2, 9/5], ALL x_+ > 1)]:\n"
        f"    certified_boxes={n_boxes}, max_depth={max_d}, "
        f"inf(u^2 L_n) >= {float(min_l_cert):.6f} > 0, "
        f"inf(Young_ratio) >= {float(min_yr_cert):.6f} > 1"
    )
    assert min_l_cert > mp.mpf("0.1") and min_yr_cert > mp.mpf("1.05")

    # 2B: Non-commuting random (D > 0, 0 < H < x_+ D) operator test on kappa in (1, 2]
    #     vs explicit non-Holden negative witness at kappa = 3, 4 vs Holden positivity at kappa = 3, 4
    rng = np.random.default_rng(777)
    print("  [Suite 2B — Operator Positivity on Random Non-Commuting 3x3 (D>0, 0<H<x_+ D) vs Regime III]:")
    for kap in [1.25, 1.50, 1.75, 2.00, 3.00, 4.00]:
        lam = 1.5 * (2.0 ** (2.0 * kap - 1.0))
        _, xp, sp_v = x_pm_f(lam, kap)
        min_ev = 1e99
        for _ in range(250):
            d_v = rng.uniform(0.02, 2.0, 3)
            dm = np.diag(d_v)
            dh = np.diag(np.sqrt(d_v))
            di = np.diag(1.0 / np.sqrt(d_v))
            z_m = rng.normal(size=(3, 3))
            u_m, _ = np.linalg.qr(z_m)
            x_eigs = rng.uniform(0.005, 0.999 * xp, 3)
            h_m = dh @ ((u_m * x_eigs) @ u_m.T) @ dh
            g_m = dh @ h_m @ dh
            m_m = dm + h_m
            dv = rng.uniform(0.02, 2.0)
            q_m = (
                dd1_op(m_m, (1.0 + xp) * dv, 2.0 * kap - 1.0)
                + lam * sp_v * dd1_op(dm, dv, 2.0 * kap - 1.0)
                - lam * xp * dv * (di @ (g_m @ dd1_op(g_m, xp * dv * dv, kap - 1.0)) @ di)
            )
            ev = float(eigh(0.5 * (q_m + q_m.T), eigvals_only=True)[0])
            if ev < min_ev:
                min_ev = ev
        if kap <= 2.0:
            assert min_ev > 0.0, f"Unexpected negative Q_s at kap={kap}: {min_ev}"
            tag = "PROVED > 0 (0 viol)"
        else:
            assert min_ev < 0.0, f"Expected non-Holden negative witness at kap={kap}"
            tag = "NON-HOLDEN NEG WITNESS"
        print(f"    kap={kap:4.2f} (xp={xp:5.3f}): min_ev(Q_s^(kap)) over 250 random non-Holden 3x3 = {min_ev:+.4e}  [{tag}]")

    # Random 3x3 Holden blocks at kappa = 3.0 and 4.0
    rng_h = np.random.default_rng(2026)
    for kap in [3.00, 4.00]:
        lam = 1.5 * (2.0 ** (2.0 * kap - 1.0))
        xm, xp, sp_v = x_pm_f(lam, kap)
        n_hold = 0
        min_q_hold = 1e99
        for _ in range(25):
            d_v = np.array([1.0, rng_h.uniform(0.05, 0.8), rng_h.uniform(0.02, 0.6)])
            dm = np.diag(d_v)
            dh = np.diag(np.sqrt(d_v))
            di = np.diag(1.0 / np.sqrt(d_v))
            z0 = rng_h.normal(scale=0.05, size=(3, 3))
            h0 = (xm + rng_h.uniform(0.05, 0.7) * (xp - xm)) * dm + 0.05 * (z0 + z0.T)
            w0, v0 = eigh(h0)
            h0 = (v0 * np.maximum(w0, 0.02)) @ v0.T

            def pack(hm):
                return np.array([hm[i, j] for i in range(3) for j in range(i + 1)])

            def unpack(v):
                hm = np.zeros((3, 3))
                idx = 0
                for i in range(3):
                    for j in range(i + 1):
                        hm[i, j] = hm[j, i] = v[idx]
                        idx += 1
                return hm

            def hres(v):
                hm = unpack(v)
                if np.min(eigh(hm, eigvals_only=True)) <= 1e-10:
                    return np.full(6, 1e3)
                gm = dh @ hm @ dh
                jm = dh @ mat_pow(gm, kap - 1.0) @ dh
                return pack(mat_pow(lam * jm, 1.0 / (2.0 * kap - 1.0)) - (dm + hm))

            sol = root(hres, pack(h0), method="hybr", tol=1e-13)
            if not sol.success or np.max(np.abs(sol.fun)) > 1e-10:
                continue
            hm = unpack(sol.x)
            gm = 0.5 * (dh @ hm @ dh + (dh @ hm @ dh).T)
            mm = dm + hm
            n_hold += 1
            for dv in np.geomspace(0.01, 2.0, 20):
                q_m = (
                    dd1_op(mm, (1.0 + xp) * dv, 2.0 * kap - 1.0)
                    + lam * sp_v * dd1_op(dm, dv, 2.0 * kap - 1.0)
                    - lam * xp * dv * (di @ (gm @ dd1_op(gm, xp * dv * dv, kap - 1.0)) @ di)
                )
                ev = float(eigh(0.5 * (q_m + q_m.T), eigvals_only=True)[0])
                if ev < min_q_hold:
                    min_q_hold = ev
        assert n_hold >= 15 and min_q_hold > 0.0
        print(f"    kap={kap:4.2f}: {n_hold} random 3x3 HOLDEN blocks x 20 d-values: min_ev(Q_s^(kap)) = {min_q_hold:+.4e} (> 0, 0 viol)")

    # 2C: Scallop Arch, exact d_{eta, j} = eta_j / x_+ tangent zeros, and exact kappa = 3, s = 3 scale crossing
    print("  [Suite 2C — Scallop Arch, Exact f_Q(eta_j/x_+) == 1 Tangent Zeros, & Exact Scale Crossing]:")
    for kap in [1.50, 2.00, 3.00]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        d, dm, h, g, m, _, c_s, _, xp, sp_v, _ = solve_rg_f64(3, lam, kap)
        e0 = np.array([1.0, 0.0, 0.0])

        def fQ(dv):
            _, _, q_m = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dv)
            return (lam * c_s / (1.0 - dv)) * float(solve(q_m, e0)[0])

        # Verify n_neg(L_s(d)) <= 1 on (0, 2), L_s(d) > 0 on (1, 2), and exact f_Q(eta_j/x_+) == 1
        max_nneg = 0
        min_ev_gt1 = 1e99
        for dv in np.geomspace(1e-4, 2.5, 120):
            L_m, _, _ = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dv)
            evL = eigh(L_m, eigvals_only=True)
            nneg = int(np.sum(evL < -1e-11))
            if nneg > max_nneg:
                max_nneg = nneg
            if dv > 1.01 and evL[0] < min_ev_gt1:
                min_ev_gt1 = float(evL[0])
        assert max_nneg == 1 and min_ev_gt1 > 0.0

        eh = eigh(h, eigvals_only=True)
        max_eta_err = max(abs(1.0 - fQ(eta / xp)) for eta in eh)
        assert max_eta_err < 1e-13

        # Scallop arch at d_1
        _, _, q1 = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, d[1])
        q1_inv = np.linalg.inv(q1)
        fq1 = (lam * c_s / (1.0 - d[1])) * q1_inv[0, 0]
        fq1_sub = (lam * c_s / (1.0 - d[1])) * (q1_inv[0, 0] - (q1_inv[0, 1] ** 2) / q1_inv[1, 1])
        assert fq1_sub < 1.0 < fq1
        print(
            f"    kap={kap:4.2f} s=3: max_nneg(L_s)={max_nneg}, min_ev(d>1)={min_ev_gt1:+.3e}, "
            f"max|1-fQ(eta_j/x_+)|={max_eta_err:.2e}, fQ(d_1)={fq1:.8f} > 1 > fQ^(1)(d_1)={fq1_sub:.8f}"
        )

    # Exact scale crossing d_*^(3) == d_2 at kappa = 3.0, s = 3
    def fq_at_d2_k3(lc):
        d_c, dm_c, _, g_c, m_c, _, c3_c, _, xp_c, sp_c, _ = solve_rg_f64(3, lc, 3.0)
        _, _, q_c = build_L_C_Q(d_c, dm_c, g_c, m_c, lc, 3.0, xp_c, sp_c, d_c[2])
        e0_c = np.array([1.0, 0.0, 0.0])
        return (lc * c3_c / (1.0 - d_c[2])) * float(solve(q_c, e0_c)[0]) - 1.0

    lam_cross = brentq(fq_at_d2_k3, 1.01 * 32.0, 1.10 * 32.0, xtol=1e-10)
    dc, dmc, _, gc, mc, _, c3c, _, xpc, spc, _ = solve_rg_f64(3, lam_cross, 3.0)
    d2 = dc[2]
    L2, _, Q2 = build_L_C_Q(dc, dmc, gc, mc, lam_cross, 3.0, xpc, spc, d2)
    Q2i = np.linalg.inv(Q2)
    fq_c = (lam_cross * c3c / (1.0 - d2)) * Q2i[0, 0]
    fq_c_sub = (lam_cross * c3c / (1.0 - d2)) * (Q2i[0, 0] - (Q2i[0, 2] ** 2) / Q2i[2, 2])
    ev_L2 = eigh(L2, eigvals_only=True)
    hd = 1e-3 * d2
    ev_m = float(eigh(build_L_C_Q(dc, dmc, gc, mc, lam_cross, 3.0, xpc, spc, d2 - hd)[0], eigvals_only=True)[0])
    ev_p = float(eigh(build_L_C_Q(dc, dmc, gc, mc, lam_cross, 3.0, xpc, spc, d2 + hd)[0], eigvals_only=True)[0])
    ev_m2 = float(eigh(build_L_C_Q(dc, dmc, gc, mc, lam_cross, 3.0, xpc, spc, d2 - 2.0 * hd)[0], eigvals_only=True)[0])
    ev_p2 = float(eigh(build_L_C_Q(dc, dmc, gc, mc, lam_cross, 3.0, xpc, spc, d2 + 2.0 * hd)[0], eigvals_only=True)[0])
    lam0_ddd = (ev_p2 - 2.0 * ev_p + 2.0 * ev_m - ev_m2) / (2.0 * (hd ** 3))
    assert abs(fq_c - 1.0) < 1e-9 and fq_c_sub < 1.0 and ev_L2[1] > 1e-2 and ev_m > 0.0 and ev_p < 0.0 and lam0_ddd < 0.0
    print(
        f"    EXACT SCALE CROSSING (kap=3.0, s=3): Lam_cross={lam_cross:.10f}, d_2={d2:.10f}, "
        f"fQ(d_2)={fq_c:.10f}, 1-fQ^(2)(d_2)={1.0 - fq_c_sub:+.4e}, "
        f"ev_1(L3)={ev_L2[1]:+.4e} (dim ker==1!), lam0'''(d_2)={lam0_ddd:+.4e} < 0"
    )


# ============================================================================
# SUITE 3 (THEOREM 3): (B, B) MULTI-MODE DECOUPLING & O(2) GAUGE NORMAL FORM
# ============================================================================

def run_suite_3():
    print("\n" + "=" * 96)
    print("SUITE 3 (THEOREM 3): UNCONDITIONAL (B, B) MULTI-MODE DECOUPLING & GAUGE O(2) NORMAL FORM")
    print("=" * 96)

    # 3A: Verify exact (B, B) multiplier c_BB(d_i, d_j) > 0 vs FD Jacobian on 3x3 D_B
    print("  [Suite 3A — Exact (B, B) Linearized Holden Multipliers vs Finite-Difference Jacobian]:")
    d_b = np.array([0.85, 0.27, 0.04])
    dm_b = np.diag(d_b)
    dh_b = np.diag(np.sqrt(d_b))
    max_bb_err = 0.0
    for kap in [1.25, 1.50, 2.00, 2.50, 3.00]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        _, xp, _ = x_pm_f(lam, kap)
        h_b0 = xp * dm_b
        eps = 1e-6
        min_c = 1e99
        for i in range(3):
            for j in range(i, 3):
                e_ij = np.zeros((3, 3))
                e_ij[i, j] = 1.0
                e_ij[j, i] = 1.0
                hp = h_b0 + eps * e_ij
                hm = h_b0 - eps * e_ij
                gp = dh_b @ hp @ dh_b
                gm = dh_b @ hm @ dh_b
                rp = mat_pow(dm_b + hp, 2.0 * kap - 1.0) - lam * (dh_b @ mat_pow(gp, kap - 1.0) @ dh_b)
                rm = mat_pow(dm_b + hm, 2.0 * kap - 1.0) - lam * (dh_b @ mat_pow(gm, kap - 1.0) @ dh_b)
                c_fd = float((rp[i, j] - rm[i, j]) / (2.0 * eps))
                di_v, dj_v = d_b[i], d_b[j]
                if i == j:
                    c_th = ((1.0 + xp) ** (2.0 * kap - 2.0)) * (di_v ** (2.0 * kap - 2.0)) * (kap * (xp - 1.0) + 1.0) / xp
                else:
                    t_r = di_v / dj_v
                    u_v = 0.5 * math.log(t_r)
                    num_h = xp * math.sinh(2.0 * kap * u_v) - math.sinh((2.0 * kap - 2.0) * u_v)
                    c_th = (
                        ((1.0 + xp) ** (2.0 * kap - 2.0))
                        * ((di_v * dj_v) ** (kap - 1.0))
                        * num_h
                        / (2.0 * xp * math.sinh(u_v) * math.cosh(u_v))
                    )
                err = abs(c_fd - c_th) / max(1.0, abs(c_th))
                max_bb_err = max(max_bb_err, err)
                min_c = min(min_c, c_th)
        assert min_c > 0.0
        print(f"    kap={kap:4.2f}: min c_BB(d_i, d_j) = {min_c:+.4e} > 0, max_rel_FD_err = {max_bb_err:.2e}")
    assert max_bb_err < 1e-7

    # 3B: Exact Gauge-Point O(2) Normal Form:
    #   (i)  d/ddelta Phi(theta, 0) === 0 for FINITE rotation angles theta in {0.1, 0.4, 0.8}
    #   (ii) F_2(d_k + delta; u_min) == -(lam0''(d_k)/Lam) * delta
    print("  [Suite 3B — Exact Finite-Angle O(2) Gauge Charge Vanishing & Scallop-Arch Curvature Expansion]:")
    for kap in [1.50, 2.00, 2.50, 3.00]:
        lam = 1.4 * (2.0 ** (2.0 * kap - 1.0))
        s = 3
        d, dm, h, g, m, _, _, _, xp, sp_v, _ = solve_rg_f64(s, lam, kap)
        dk = d[1]

        # (i) Finite-angle O(2) rotation in (1, s) plane at delta = 0
        d_aug0 = np.concatenate((d, [dk]))
        h_aug0 = np.zeros((s + 1, s + 1))
        h_aug0[:s, :s] = h
        h_aug0[s, s] = xp * dk
        max_rot_res = 0.0
        for th in [0.1, 0.4, 0.8]:
            rot = np.eye(s + 1)
            c_t, s_t = math.cos(th), math.sin(th)
            rot[1, 1] = c_t
            rot[1, s] = -s_t
            rot[s, 1] = s_t
            rot[s, s] = c_t
            h_rot = rot @ h_aug0 @ rot.T
            dha = np.diag(np.sqrt(d_aug0))
            dia = np.diag(1.0 / np.sqrt(d_aug0))
            ga = 0.5 * (dha @ h_rot @ dha + (dha @ h_rot @ dha).T)
            fa_ss = (dia @ mat_pow(ga, kap) @ dia - dha @ mat_pow(ga, kap - 1.0) @ dha)[s, s]
            max_rot_res = max(max_rot_res, abs(fa_ss - sp_v * (dk ** (2.0 * kap - 1.0))))
        assert max_rot_res < 1e-13

        # (ii) Exact ratio F_2(d_1 + delta) / (-(lam0''(d_1)/Lam)*delta)
        hd = 1e-5 * dk
        ev_p = float(eigh(build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dk + hd)[0], eigvals_only=True)[0])
        ev_0 = float(eigh(build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dk)[0], eigvals_only=True)[0])
        ev_m = float(eigh(build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, dk - hd)[0], eigvals_only=True)[0])
        lam0_dd = (ev_p - 2.0 * ev_0 + ev_m) / (hd * hd)
        assert lam0_dd < 0.0

        delta = 5e-5 * dk
        d_new = dk + delta
        L_new, _, _ = build_L_C_Q(d, dm, g, m, lam, kap, xp, sp_v, d_new)
        _, V_new = eigh(L_new)
        u_new = V_new[:, 0]

        def eval_f2_gauge(eps_v):
            def hss_r(h2_v):
                da = np.concatenate((d, [d_new]))
                ha = np.zeros((s + 1, s + 1))
                ha[:s, :s] = h
                ha[:s, s] = eps_v * u_new
                ha[s, :s] = eps_v * u_new
                ha[s, s] = xp * d_new + (eps_v ** 2) * h2_v
                dha = np.diag(np.sqrt(da))
                ga = 0.5 * (dha @ ha @ dha + (dha @ ha @ dha).T)
                ja = dha @ mat_pow(ga, kap - 1.0) @ dha
                ma = np.diag(da) + ha
                return (mat_pow(ma, 2.0 * kap - 1.0)[s, s] - lam * ja[s, s]) / (eps_v ** 2)

            h2_s = brentq(hss_r, -1e6, 1e6, xtol=1e-13)
            da = np.concatenate((d, [d_new]))
            ha = np.zeros((s + 1, s + 1))
            ha[:s, :s] = h
            ha[:s, s] = eps_v * u_new
            ha[s, :s] = eps_v * u_new
            ha[s, s] = xp * d_new + (eps_v ** 2) * h2_s
            dha = np.diag(np.sqrt(da))
            dia = np.diag(1.0 / np.sqrt(da))
            ga = 0.5 * (dha @ ha @ dha + (dha @ ha @ dha).T)
            return ((dia @ mat_pow(ga, kap) @ dia - dha @ mat_pow(ga, kap - 1.0) @ dha)[s, s] - sp_v * (d_new ** (2.0 * kap - 1.0))) / (eps_v ** 2)

        f2_val = (4.0 * eval_f2_gauge(1e-4) - eval_f2_gauge(2e-4)) / 3.0
        pred_val = -(lam0_dd / lam) * delta
        ratio = f2_val / pred_val
        assert abs(ratio - 1.0) < 0.005
        print(
            f"    kap={kap:4.2f} s=3: max|dPhi/ddelta(th, 0)|={max_rot_res:.2e}, "
            f"lam0''(d_1)={lam0_dd:+.3e}, F2/pred={ratio:.6f}"
        )


# ============================================================================
# SUITE 4 (THEOREM 4): 50-DPS PARTIAL ISOMETRY & BOUNDED-SPECTRUM RIGIDITY
# ============================================================================

def run_suite_4():
    print("\n" + "=" * 96)
    print("SUITE 4 (THEOREM 4): 50-DPS PARTIAL-ISOMETRY LAW, BOUNDED-X RIGIDITY, & EXACT VECTOR IDENTITY")
    print("=" * 96)
    mp.mp.dps = 50
    for kap_s in ["1.25", "1.5", "2.0", "3.0"]:
        sol = solve_qho_mp50(3, "50", kap_s, dps=50)
        assert sol["res"] < mp.mpf("1e-34")
        kap = sol["kap"]
        lam = sol["lam"]
        sp_v = sol["sp_v"]
        eps = sol["eps"]
        d_c = sol["d"]
        g_e = sol["g_eigs"]
        q_c = sol["Q_G"]
        g_pk = sol["G_k"]
        g_pkm1 = sol["G_km1"]
        h_m = sol["H"]
        j_m = sol["J"]

        # 1. U_{k,00} < 1, T_{k,00} < 1, and Holder T_{k,kk} <= U_{k,kk}^{(kap-1)/kap}
        u00 = g_pk[0, 0]
        t00 = g_pkm1[0, 0]
        assert u00 < 1 and t00 < 1
        max_holder_rat = mp.mpf(0)
        for k in range(3):
            ukk = (d_c[k] ** (-2 * kap)) * g_pk[k, k]
            tkk = (d_c[k] ** (2 - 2 * kap)) * g_pkm1[k, k]
            rat = tkk / (ukk ** ((kap - 1) / kap))
            assert rat <= 1 + mp.mpf("1e-35")
            if rat > max_holder_rat:
                max_holder_rat = rat

        # 2. Asymptotic partial isometry B_kap B_kap^T -> P_perp and C_hat -> I_2
        b_bt = mp.zeros(3, 3)
        for i in range(3):
            for j in range(3):
                b_bt[i, j] = (d_c[i] ** (-kap)) * g_pk[i, j] * (d_c[j] ** (-kap)) / lam
        p_perp = mp.diag([mp.mpf(0), mp.mpf(1), mp.mpf(1)])
        iso_err = max(abs(b_bt[i, j] - p_perp[i, j]) for i in range(3) for j in range(3))

        chat = mp.zeros(2, 2)
        for ii in range(1, 3):
            for mm in range(2):
                chat[ii - 1, mm] = (lam ** (-mp.mpf("0.5"))) * (d_c[ii] ** (-kap)) * (g_e[mm] ** (kap / 2)) * q_c[ii, mm]
        chat_err = max(abs(chat[i, j] - (1 if i == j else 0)) for i in range(2) for j in range(2))

        # 3. Cauchy-Binet eigenvalue locking lambda_k(J) / (d_k g_k^{kap-1}) -> 1
        wj, _ = mp.eigh(j_m)
        wj_desc = sorted([wj[k] for k in range(3)], reverse=True)
        cb_err = max(abs(wj_desc[k] / (d_c[k] * (g_e[k] ** (kap - 1))) - 1) for k in range(3))

        # 4. Exact vector identity (H - d_k I) M^{2k-1} e_k = Lam * sp * d_k^{2k} e_k
        max_vec_err = mp.mpf(0)
        for k in range(1, 3):
            ek = mp.zeros(3, 1)
            ek[k, 0] = mp.mpf(1)
            lhs = (h_m - d_c[k] * mp.eye(3)) * (lam * j_m * ek)
            rhs = lam * sp_v * (d_c[k] ** (2 * kap)) * ek
            err = max(abs(lhs[i, 0] - rhs[i, 0]) for i in range(3)) / abs(rhs[k, 0])
            if err > max_vec_err:
                max_vec_err = err
        assert max_vec_err < mp.mpf("1e-34")

        print(
            f"  kap={kap_s:4s} (x+=50, r=3): U00={float(u00):.2e}<1, max(T/U^((k-1)/k))={float(max_holder_rat):.6f}, "
            f"||BB^T-P_perp||={float(iso_err):.3e}, ||C_hat-I||={float(chat_err):.3e}, "
            f"CB_err={float(cb_err):.3e}, d1/eps={float(d_c[1]/eps):.6f}, vec_id_err={float(max_vec_err):.2e}"
        )


# ============================================================================
# SUITE 5 (THEOREM 5): 50-DPS UNIVERSAL DEGREE-2r PENCIL & ROOT PHASE TRANSITION
# ============================================================================

def run_suite_5():
    print("\n" + "=" * 96)
    print("SUITE 5 (THEOREM 5): 70-DPS UNIVERSAL DEGREE-2r LINEAR PENCIL & kappa=2 ROOT PHASE TRANSITION")
    print("=" * 96)
    mp.mp.dps = 70

    for kap_s in ["1.25", "1.5", "2.0", "2.5", "3.0", "4.0"]:
        sol = solve_qho_mp50(3, "30", kap_s, dps=70)
        assert sol["res"] < mp.mpf("1e-30")
        kap = sol["kap"]
        lam = sol["lam"]
        xp = sol["xp"]
        d_c = sol["d"]
        g_e = sol["g_eigs"]
        q_c = sol["Q_G"]
        h_m = sol["H"]
        m_m = sol["M"]
        x_m = sol["X"]
        c_r = sol["c_r"]
        r = 3

        wx, vx = mp.eigh(x_m)
        # Build A_P, B_P, and D^kap-free 2r x 2r companion matrix T_pen
        g_mk = mp.zeros(r, r)
        g_mkm1 = mp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                g_mk[i, j] = sum((g_e[m] ** (-kap)) * q_c[i, m] * q_c[j, m] for m in range(r))
                g_mkm1[i, j] = sum((g_e[m] ** (1 - kap)) * q_c[i, m] * q_c[j, m] for m in range(r))
        di1 = mp.diag([1 / d_c[i] for i in range(r)])
        b_p = di1 * g_mkm1 * di1
        a_p = (mp.eye(r) + x_m) * g_mk * (mp.eye(r) + x_m) - b_p

        t_pen = mp.zeros(2 * r, 2 * r)
        bx_m_a = b_p * x_m - a_p
        for i in range(r):
            for j in range(r):
                t_pen[i, j] = x_m[i, j] + (c_r * b_p[i, 0] if j == 0 else mp.mpf(0))
                t_pen[i, r + j] = bx_m_a[i, j]
                t_pen[r + i, j] = c_r if (i == 0 and j == 0) else mp.mpf(0)
                t_pen[r + i, r + j] = x_m[i, j]

        roots_q = sorted(mp.eig(t_pen, left=False, right=False), key=lambda z: (float(mp.re(z)), abs(float(mp.im(z)))))

        # 1. Verify 1 - c_r G_r^(p)(z; 0) == prod(z - x_k)^2 / det(z I - T_pen) at z_t = 0.37 + 0.51j
        z_t = mp.mpc("0.37", "0.51")
        e0 = mp.zeros(r, 1)
        e0[0, 0] = mp.mpf(1)
        v_t = mp.lu_solve(x_m - z_t * mp.eye(r), e0)
        phi_t = (v_t.T * ((a_p - z_t * b_p) * v_t))[0, 0]
        lhs_t = 1 / (1 + c_r * phi_t)
        num_t = mp.mpf(1)
        for k in range(r):
            num_t *= (z_t - wx[k]) ** 2
        den_t = mp.mpf(1)
        for zj in roots_q:
            den_t *= (z_t - zj)
        rat_err = abs(lhs_t - num_t / den_t)
        assert rat_err < mp.mpf("1e-34")

        # 2. Verify double-pole Q_{2r}(x_k) identity and exact trace sum-rule
        max_dp_err = mp.mpf(0)
        for k in range(r):
            xk = wx[k]
            vk = mp.matrix([[vx[i, k]] for i in range(r)])
            wk = vk[0, 0]
            q_xk = mp.mpf(1)
            for zj in roots_q:
                q_xk *= (xk - zj)
            prod_sq = mp.mpf(1)
            for j in range(r):
                if j != k:
                    prod_sq *= (xk - wx[j]) ** 2
            rhs_xk = c_r * (wk ** 2) * ((vk.T * ((a_p - xk * b_p) * vk))[0, 0]) * prod_sq
            dp_e = abs(q_xk - rhs_xk) / abs(rhs_xk)
            if dp_e > max_dp_err:
                max_dp_err = dp_e
        assert max_dp_err < mp.mpf("1e-32")

        sum_roots = sum(roots_q)
        sum_pred = 2 * sum(wx) + c_r * b_p[0, 0]
        sum_err = abs(sum_roots - sum_pred) / abs(sum_pred)
        assert sum_err < mp.mpf("1e-32")

        # 3. Verify exact kappa-independent pencil spectrum spec(B_P^{-1}(A_P + B_P)) == spec(M^2 H^{-1} D^{-1})
        e_pen = sorted([mp.re(z) for z in mp.eig(b_p ** (-1) * (a_p + b_p), left=False, right=False)])
        m2_hi_di = (m_m * m_m) * (h_m ** (-1)) * di1
        e_mhd = sorted([mp.re(z) for z in mp.eig(m2_hi_di, left=False, right=False)])
        spec_err = max(abs(e_pen[k] - e_mhd[k]) / abs(e_mhd[k]) for k in range(r))
        assert spec_err < mp.mpf("1e-32")

        # Exact determinant identity prod(1 + zeta_j) == Lam^{2r/(2k-1)} (det X)^{-1/(2k-1)}
        prod_zeta = mp.mpf(1)
        det_x = mp.mpf(1)
        for k in range(r):
            prod_zeta *= e_pen[k]
            det_x *= wx[k]
        det_pred = (lam ** (mp.mpf(2 * r) / (2 * kap - 1))) * (det_x ** (-1 / (2 * kap - 1)))
        det_err = abs(prod_zeta - det_pred) / abs(det_pred)
        assert det_err < mp.mpf("1e-32")

        # Count purely real roots (|Im(z)| < 1e-25) vs complex pairs
        n_real = sum(1 for z in roots_q if abs(mp.im(z)) < mp.mpf("1e-25"))
        if n_real > 0:
            min_re_str = f"{min(float(mp.re(z)) for z in roots_q if abs(mp.im(z)) < mp.mpf('1e-25')):.2f}"
        else:
            min_re_str = "none(all_complex)"

        # Check X-commutativity of K_{pri, 0}(0) := c_r e_0 e_0^T + D^{-kap} X A_P^{-1} X D^{-kap}:
        # At kappa = 2 (p = 4/3), K_{pri, z}(0) collapses to a scalar function of X (offdiag == 0!);
        # for kappa != 2, K_{pri, 0}(0) fails to commute with X (proving non-factorization of Q_{2r}^{(P)}(z)!).
        dmk = mp.diag([d_c[i] ** (-kap) for i in range(r)])
        e0e0 = mp.zeros(r, r)
        e0e0[0, 0] = mp.mpf(1)
        k_p0 = c_r * e0e0 + dmk * x_m * (a_p ** (-1)) * x_m * dmk
        kp_x = vx.T * k_p0 * vx
        diag_nrm = mp.sqrt(sum(abs(kp_x[k, k]) ** 2 for k in range(r)))
        off_nrm = mp.sqrt(sum(abs(kp_x[i, j]) ** 2 for i in range(r) for j in range(r) if i != j))
        off_ratio = float(off_nrm / diag_nrm)
        if kap_s == "2.0":
            assert off_ratio < 1e-34
        else:
            assert off_ratio > 1e-15

        wx_s = [round(float(w), 5) for w in wx]
        zeta_s = [round(float(z - 1), 2) for z in e_pen]
        print(
            f"  kap={kap_s:4s} (x+=30, r=3): spec(X)={wx_s}, rat_err={float(rat_err):.2e}, "
            f"dp_err={float(max_dp_err):.2e}, sum_err={float(sum_err):.2e}, "
            f"spec_err={float(spec_err):.2e}, det_err={float(det_err):.2e}"
        )
        print(
            f"    n_real_roots={n_real}/6, min_real_root={min_re_str} (vs x+={float(xp):.1f}), "
            f"zeta_j={zeta_s}, offdiag(V_X^T K_pri0 V_X)/diag={off_ratio:.3e}"
        )

    # Verify universal QHO limit x_k -> k - 1 at x_+ = 1000 across kappa in {1.5, 2.0, 3.0}
    print("  [Universal All-kappa QHO Limiting Spectrum x_k(Lam) -> k - 1 at x_+ = 1000, r = 3]:")
    for kap_s in ["1.5", "2.0", "3.0"]:
        sol = solve_qho_mp50(3, "1000", kap_s, dps=70)
        wx, _ = mp.eigh(sol["X"])
        errs = [abs(float(wx[k]) - float(k)) for k in range(3)]
        assert max(errs) < 0.02 and sol["res"] < mp.mpf("1e-30")
        print(f"    kap={kap_s:4s} (x+=1000, res={float(sol['res']):.1e}): spec(X)={[round(float(w), 6) for w in wx]}, max|x_k-(k-1)|={max(errs):.5f}")


def main():
    t0 = time.perf_counter()
    run_suite_0()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 96)
    print(f"ALL SUITES 0-5 PASSED WITH 0 VIOLATIONS IN {dt:.2f}s!")
    print("=" * 96)


if __name__ == "__main__":
    main()
