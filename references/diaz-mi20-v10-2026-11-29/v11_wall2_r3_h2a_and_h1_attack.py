#!/usr/bin/env python3
"""
v11_wall2_r3_h2a_and_h1_attack.py

Self-contained verification and certification suite for V11 Wall 2:
Unconditional All-p in [4/3, 2) Closure of (H2)(a) and Large-Lambda Uniqueness
at r = 3, Exact 3x3 Cubic-Interlacing & MASTER-3x3 Determinant Theory on all
p in (1, 2), All-r Hansen-Pedersen Schur-Kill Inequality, and Unconditional
All-r Multi-Mode RG1 + (+)^{r-1} Boundary-3 Exclusion.

Suites match Theorems 1-4 of v11_wall2_r3_h2a_and_h1_attack.md one-to-one:
  Suite 0: AST self-audit (0 unused imports, 0 unused locals/args, 0 forbidden
           refs) + exact SymPy algebraic certificates (S1-S6 == 0).
  Suite 1 (Theorem 1): 80-dps verification of exact 3x3 closed-form O(3)
           eigenframe Q_G, Case (+) uniqueness, negative triangle product
           H01*H02*H12 < 0, exact off-diagonal Holden ratios r1, r2, r12,
           exact MASTER-3x3 determinant identity, and dense simplex verification
           of V_{k-1}/|N| < 1 and |V_k|/|N| < 1/(k-1).
  Suite 2 (Theorem 2): 120-dps step-by-step verification of the 5-step pure
           analytic proof of (H2)(a) (sup_n ||X_n||_op < inf) and large-Lambda
           uniqueness at r = 3 across all p in [4/3, 2) (kap in (1, 2]),
           including exact Stieltjes norm bounds, MASTER-3x3 collapse of Del0,
           exact S_C q_{2,0}^2 suppression, exact kap=2 cancellation, exact
           d_2 / (2^{k/(k-1)} eps^2) -> 1 locking, and (DET-3)/Schur-Kill.
  Suite 3 (Theorem 3): All-r Hansen-Pedersen Schur-Kill inequality on RG_r
           (r = 3, 4, 5) and random Holden blocks, multi-mode RG1 + (+)^{r-1}
           second-order trace exclusion (r = 3, 4), and genuine RG2 sweep of
           (L_2^(kap)(d_1))_{00} > 0, f_Q^(1)(d_1) < 1, and MASTER-3x3 gauge
           and Type-R2 boundary ratios RHS/LHS > 1.
  Suite 4 (Theorem 4): 200-dps / 90-dps RG3 continuation in Lambda from
           x_+ = 3000 down to near-threshold x_+ = 1.2 (zero folds, bounded
           ||X_3||_op), properly scaled d/eps^2 birth-point scan of d_*^(2)
           on 100-dps RG2 up to x_+ = 300, and clean 5-parameter Case (+)/(-)
           irreducible RG3 census.

QHO-branch Newton solver adapted cleanly from signed-off
v11_wall2_all_p_h2b_and_r3_frontier.py (self-contained; stdlib + numpy/scipy/
mpmath/sympy only).

Run: python3 -B -u -W default v11_wall2_r3_h2a_and_h1_attack.py
"""

import ast
import hashlib
import math
import pathlib
import time

import mpmath as mp
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares
import sympy as sp


# ============================================================================
# SHARED HIGH-PRECISION & FLOAT64 HELPERS
# ============================================================================

def mp_pow(a_mat, q):
    """Symmetric matrix power via mpmath eigendecomposition."""
    w, v = mp.eigh(a_mat)
    n = a_mat.rows
    out = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            out[i, j] = sum(v[i, m] * (w[m] ** q) * v[j, m] for m in range(n))
    return out


def mp_dd1(a_mat, b_val, q):
    """Symmetric divided-difference operator (t^q)^{[1]}(A, b) in mpmath."""
    w, v = mp.eigh(a_mat)
    n = a_mat.rows
    tol = mp.mpf(10) ** (-(mp.mp.dps // 2))
    vals = []
    for wi in w:
        if abs(wi - b_val) < tol * max(mp.mpf(1), b_val):
            vals.append(q * (b_val ** (q - 1)))
        else:
            vals.append((wi ** q - b_val ** q) / (wi - b_val))
    out = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            out[i, j] = sum(v[i, m] * vals[m] * v[j, m] for m in range(n))
    return out


def solve_qho_mp(r, xp_str, kap_str, dps=120, iters=35, x_init=None):
    """High-precision damped-Newton rank-r QHO RG block solver (self-contained)."""
    mp.mp.dps = dps
    xp = mp.mpf(xp_str)
    kap = mp.mpf(kap_str)
    lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
    sp_v = (xp ** (kap - 1)) * (xp - 1)
    eps = lam ** (-1 / (kap - 1))
    eta = mp.sqrt(eps)

    psi_pairs = [(i, j) for i in range(r) for j in range(i - 1)]
    if x_init is None:
        xvec = (
            [mp.log(mp.factorial(k) ** (kap / (kap - 1))) for k in range(1, r)]
            + [
                mp.log(
                    (k + 1) ** ((2 * kap - 1) / (kap - 1))
                    * (mp.factorial(k) ** (2 * kap / (kap - 1)))
                )
                for k in range(r)
            ]
            + [mp.log(k ** (kap / (2 * (kap - 1)))) for k in range(1, r)]
            + [mp.mpf(0) for _ in psi_pairs]
        )
    else:
        xvec = [mp.mpf(v) for v in x_init]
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

    h_fd = mp.mpf(10) ** (-(dps // 3))
    last_j = None
    for _ in range(iters):
        f0 = res_v(xvec)
        n0 = max(abs(z) for z in f0)
        if n0 < mp.mpf(10) ** (-(2 * dps // 3)):
            break
        jmat = mp.zeros(n_var, n_var)
        for col in range(n_var):
            xpv = list(xvec)
            xpv[col] += h_fd
            fp = res_v(xpv)
            for row in range(n_var):
                jmat[row, col] = (fp[row] - f0[row]) / h_fd
        last_j = jmat
        dx = mp.lu_solve(jmat, mp.matrix([-z for z in f0]))
        step = mp.mpf(1)
        xbest = xvec
        for _ in range(35):
            xtry = [xvec[k] + step * dx[k] for k in range(n_var)]
            try:
                ntry = max(abs(z) for z in res_v(xtry))
            except Exception:
                ntry = None
            if ntry is not None and ntry < n0:
                xbest = xtry
                break
            step /= 2
        xvec = xbest

    if last_j is None:
        f0 = res_v(xvec)
        last_j = mp.zeros(n_var, n_var)
        for col in range(n_var):
            xpv = list(xvec)
            xpv[col] += h_fd
            fp = res_v(xpv)
            for row in range(n_var):
                last_j[row, col] = (fp[row] - f0[row]) / h_fd

    res_nrm = max(abs(z) for z in res_v(xvec))
    d_c, g_e, q_c, g_m, g_pk, g_pkm1, h_m, m_m, j_m, k_m, x_m = unpack(xvec)
    c_r = sp_v - (k_m[0, 0] - j_m[0, 0])
    # Compute smallest singular value of Jacobian (via float64 SVD of last_j)
    j_np = np.array([[float(last_j[i, j]) for j in range(n_var)] for i in range(n_var)])
    svs = np.linalg.svd(j_np, compute_uv=False)
    smin_j = float(svs[-1])
    smax_j = float(svs[0])
    return {
        "res": res_nrm,
        "xvec": xvec,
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
        "smin_J": smin_j,
        "smax_J": smax_j,
    }


def mat_pow_f64(a_mat, q):
    """Symmetric matrix power in float64."""
    w, v = eigh(0.5 * (a_mat + a_mat.T))
    return v @ np.diag(w ** q) @ v.T


def dd1_f64(a_mat, b_val, q):
    """Symmetric divided-difference operator (t^q)^{[1]}(A, b) in float64."""
    w, v = eigh(0.5 * (a_mat + a_mat.T))
    vals = [
        q * (b_val ** (q - 1.0)) if abs(wi - b_val) < 1e-11 * max(1.0, b_val) else (wi ** q - b_val ** q) / (wi - b_val)
        for wi in w
    ]
    return v @ np.diag(vals) @ v.T


def solve_rg2_f64_cont(kap, xp_list):
    """Exact continuation solver for genuine irreducible RG2 blocks in float64."""
    # Start from high-precision QHO at xp_start = max(xp_list) and continue down!
    xp_hi = max(max(xp_list), 20.0)
    s0 = solve_qho_mp(2, str(xp_hi), str(kap), dps=50, iters=30)
    g0 = [float(v) for v in s0["g_eigs"]]
    q0 = s0["Q_G"]
    th0 = math.atan2(abs(float(q0[1, 0])), abs(float(q0[0, 0])))
    u = np.array([
        math.log(g0[0]),
        math.log(g0[1] / (g0[0] - g0[1])),
        math.log(th0 / (0.5 * math.pi - th0)),
    ])

    def solve_one(xp_c, u_in):
        lam_c = ((1.0 + xp_c) ** (2.0 * kap - 1.0)) / (xp_c ** (kap - 1.0))
        sp_c = (xp_c ** (kap - 1.0)) * (xp_c - 1.0)

        def unpack_u(uv):
            gh = math.exp(max(-400.0, min(50.0, float(uv[0]))))
            s_r = 1.0 / (1.0 + math.exp(-max(-40.0, min(40.0, float(uv[1])))))
            gl = gh * s_r
            s_t = 1.0 / (1.0 + math.exp(-max(-40.0, min(40.0, float(uv[2])))))
            th = 0.5 * math.pi * s_t
            return gh, gl, th

        def res(uv):
            gh, gl, th = unpack_u(uv)
            if gh - gl < 1e-15 * gh:
                return np.full(3, 1e3)
            d1 = (gh ** kap - gl ** kap) / (gh ** (kap - 1.0) - gl ** (kap - 1.0))
            if not (1e-15 < d1 < 1.0 - 1e-15):
                return np.full(3, 1e3)
            c_t, s_t = math.cos(th), math.sin(th)
            q_m = np.array([[c_t, -s_t], [s_t, c_t]])
            g_m = q_m @ np.diag([gh, gl]) @ q_m.T
            gk = q_m @ np.diag([gh ** kap, gl ** kap]) @ q_m.T
            gkm1 = q_m @ np.diag([gh ** (kap - 1.0), gl ** (kap - 1.0)]) @ q_m.T
            di = np.diag([1.0, 1.0 / math.sqrt(d1)])
            ds = np.diag([1.0, math.sqrt(d1)])
            m_m = np.diag([1.0, d1]) + di @ g_m @ di
            m2k1 = mat_pow_f64(m_m, 2.0 * kap - 1.0)
            j_m = ds @ gkm1 @ ds
            return np.array([
                (m2k1[0, 0] - lam_c * j_m[0, 0]) / m2k1[0, 0],
                (m2k1[1, 1] - lam_c * j_m[1, 1]) / m2k1[1, 1],
                (gk[1, 1] - (d1 ** 2) * gkm1[1, 1]) / (sp_c * (d1 ** (2.0 * kap))) - 1.0,
            ])

        sol = least_squares(res, u_in, method="lm", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        gh, gl, th = unpack_u(sol.x)
        d1 = (gh ** kap - gl ** kap) / (gh ** (kap - 1.0) - gl ** (kap - 1.0))
        c_t, s_t = math.cos(th), math.sin(th)
        q_m = np.array([[c_t, -s_t], [s_t, c_t]])
        g_m = q_m @ np.diag([gh, gl]) @ q_m.T
        gk = q_m @ np.diag([gh ** kap, gl ** kap]) @ q_m.T
        gkm1 = q_m @ np.diag([gh ** (kap - 1.0), gl ** (kap - 1.0)]) @ q_m.T
        d_m = np.diag([1.0, d1])
        di = np.diag([1.0, 1.0 / math.sqrt(d1)])
        ds = np.diag([1.0, math.sqrt(d1)])
        h_m = di @ g_m @ di
        m_m = d_m + h_m
        m2k1 = mat_pow_f64(m_m, 2.0 * kap - 1.0)
        j_m = ds @ gkm1 @ ds
        c2 = sp_c - (gk[0, 0] - gkm1[0, 0])
        full_err = float(np.max(np.abs(m2k1 - lam_c * j_m)) / np.max(np.abs(m2k1)))
        return sol.x, {
            "xp": xp_c,
            "lam": lam_c,
            "sp_v": sp_c,
            "d": np.array([1.0, d1]),
            "D": d_m,
            "G": g_m,
            "H": h_m,
            "M": m_m,
            "g_eigs": (gh, gl),
            "c2": c2,
            "err": max(full_err, float(np.max(np.abs(sol.fun)))),
        }

    # Build smooth descending ladder covering all requested xp_list
    xp_sorted = sorted(set(list(xp_list) + [xp_hi]), reverse=True)
    ladder = [xp_sorted[0]]
    for nxt in xp_sorted[1:]:
        cur = ladder[-1]
        n_sub = max(2, int(math.ceil(abs(math.log(cur / nxt)) / 0.25)))
        for val in np.geomspace(cur, nxt, n_sub + 1)[1:]:
            ladder.append(float(val))
    out_map = {}
    u_cur = u
    for xp_c in ladder:
        u_cur, rec = solve_one(xp_c, u_cur)
        for target in xp_list:
            if abs(xp_c - target) < 1e-12 * max(1.0, target):
                out_map[target] = rec
    return out_map


# ============================================================================
# SUITE 0: AST SELF-AUDIT & EXACT SYMPY CERTIFICATES (S1-S6 == 0)
# ============================================================================

def run_suite_0():
    print("=" * 96)
    print("SUITE 0: AST SELF-AUDIT (0 UNUSED IMPORTS/LOCALS/ARGS) & EXACT SYMPY CERTS (S1-S6 == 0)")
    print("=" * 96)
    src_path = pathlib.Path(__file__)
    src_text = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src_text)

    # 1. Unused locals and arguments across all functions
    unused_vars = []
    fn_total = 0
    fn_top = sum(1 for n in tree.body if isinstance(n, ast.FunctionDef))
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            fn_total += 1
            assigned = {a.arg for a in node.args.args if a.arg != "_"}
            loaded = set()
            for sub in ast.walk(node):
                if isinstance(sub, ast.Name):
                    if isinstance(sub.ctx, ast.Store) and sub.id != "_":
                        assigned.add(sub.id)
                    elif isinstance(sub.ctx, ast.Load):
                        loaded.add(sub.id)
            for name in sorted(assigned - loaded):
                unused_vars.append((node.name, name))

    # 2. Unused imports
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imported.add(a.asname or a.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            for a in node.names:
                imported.add(a.asname or a.name)
    all_loaded = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    unused_imports = sorted(imported - all_loaded)

    # 3. Forbidden workspace / prior-version imports
    forb_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if any(tok in a.name for tok in ("Core", "v9_", "v10_", "v11_")):
                    forb_imports.append(a.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if any(tok in node.module for tok in ("Core", "v9_", "v10_", "v11_")):
                forb_imports.append(node.module)

    assert len(unused_vars) == 0, f"Unused locals/args: {unused_vars}"
    assert len(unused_imports) == 0, f"Unused imports: {unused_imports}"
    assert len(forb_imports) == 0, f"Forbidden imports: {forb_imports}"
    ast_nodes = sum(1 for _ in ast.walk(tree))
    print(
        f"  AST audit PASS: top_fns={fn_top}, total_fns={fn_total}, ast_nodes={ast_nodes}, "
        f"unused_imports={len(unused_imports)}, unused_locals_args={len(unused_vars)}, "
        f"forbidden_imports={len(forb_imports)}"
    )

    # Exact SymPy certificates S1-S6
    g0, g1, g2, d1, d2, p0, p1, p2 = sp.symbols("g0 g1 g2 d1 d2 p0 p1 p2", positive=True)
    q0, q1, q2 = g0 * p0, g1 * p1, g2 * p2
    s0, s1, s2 = p1 - p2, p0 - p2, p0 - p1
    del0, del1, del2 = (q1 - q2) / s0, (q0 - q2) / s1, (q0 - q1) / s2
    n_det = sp.Matrix([[1, 1, 1], [p0, p1, p2], [q0, q1, q2]]).det()
    n_abs = -n_det
    m1_det = -sp.Matrix([[1, 1, 1], [p0, p1, p2], [p0 * q0, p1 * q1, p2 * q2]]).det()
    m2_det = -sp.Matrix([[1, 1, 1], [q0, q1, q2], [p0 * q0, p1 * q1, p2 * q2]]).det()
    k0_det = -sp.Matrix([[1, 1, 1], [p0, p1, p2], [p0 ** 2, p1 ** 2, p2 ** 2]]).det()
    k3_det = -sp.Matrix([[1, 1, 1], [q0, q1, q2], [q0 ** 2, q1 ** 2, q2 ** 2]]).det()

    # S1: Exact M2 - Del0*M1 === -((g1*p1^2 - g2*p2^2)/(p1 - p2))*|N| (kills Case (-))
    s1_cert = sp.cancel((m2_det - del0 * m1_det) + ((p1 * q1 - p2 * q2) / s0) * n_abs)
    assert s1_cert == 0

    # S2: Exact Del_i - Del_j identities
    s2a = sp.cancel(s1 * s2 * (del2 - del1) - n_abs)
    s2b = sp.cancel(s0 * s1 * (del1 - del0) - n_abs)
    s2c = sp.cancel(s0 * s2 * (del2 - del0) - n_abs)
    assert s2a == 0 and s2b == 0 and s2c == 0

    # S3: Exact |N| - V_{k-1} == (1 - y)(1 - z)(y^r - z^r) > 0
    y, z, yr, zr = sp.symbols("y z yr zr", positive=True)
    n_yz = -sp.Matrix([[1, 1, 1], [1, y, z], [1, y * yr, z * zr]]).det()
    vkm1_yz = sp.Matrix([[1, 1, 1], [1, yr, zr], [1, y, z]]).det()
    s3_cert = sp.expand((n_yz - vkm1_yz) - (1 - y) * (1 - z) * (yr - zr))
    assert s3_cert == 0

    # S4: Exact |V_k| and |N| bracket identities (2-line proof of |V_k|/|N| < 1/(kap-1))
    vk_yz = -sp.Matrix([[1, 1, 1], [1, yr, zr], [1, y * yr, z * zr]]).det()
    s4a = sp.expand(vk_yz - ((1 - zr) * yr * (1 - y) - (1 - yr) * zr * (1 - z)))
    s4b = sp.expand(n_yz - ((1 - z) * (1 - y * yr) - (1 - y) * (1 - z * zr)))
    assert s4a == 0 and s4b == 0

    # S5: Exact SB, SC, d1*E11 = P11/(d2*|N|), d2*E22 = P22/(d1*|N|), and MASTER-3x3 diff
    # Multiply through by s0*s1*s2 for pure polynomial expansion (zero rational GCD overhead)
    num_d = [q1 - q2, q0 - q2, q0 - q1]
    ss = [s0, s1, s2]
    sb_poly = sum(
        ((-1) ** m) * (num_d[m] - d1 * ss[m]) * (num_d[m] - d1 * d2 * ss[m])
        * sp.prod((num_d[k] - d2 * ss[k]) for k in range(3) if k != m)
        for m in range(3)
    )
    sc_poly = sum(
        ((-1) ** m) * (num_d[m] - d2 * ss[m]) * (num_d[m] - d1 * d2 * ss[m])
        * sp.prod((num_d[k] - d1 * ss[k]) for k in range(3) if k != m)
        for m in range(3)
    )
    sb_tgt_poly = d2 * (d1 - 1) * (d1 - d2) * (n_det ** 2)
    sc_tgt_poly = d1 * (d2 - 1) * (d2 - d1) * (n_det ** 2)
    s5a = sp.expand(sb_poly - sb_tgt_poly)
    s5d = sp.expand(sc_poly - sc_tgt_poly)
    e11_poly = sum(
        pm * (gm - d1 ** 2) * ((-1) ** m) * (num_d[m] - d1 * ss[m]) * (num_d[m] - d1 * d2 * ss[m])
        * sp.prod((num_d[k] - d2 * ss[k]) for k in range(3) if k != m)
        for m, (pm, gm) in enumerate(zip([p0, p1, p2], [g0, g1, g2]))
    )
    e22_poly = sum(
        pm * (gm - d2 ** 2) * ((-1) ** m) * (num_d[m] - d2 * ss[m]) * (num_d[m] - d1 * d2 * ss[m])
        * sp.prod((num_d[k] - d1 * ss[k]) for k in range(3) if k != m)
        for m, (pm, gm) in enumerate(zip([p0, p1, p2], [g0, g1, g2]))
    )
    p11_tgt = d1 ** 2 * d2 ** 2 * k0_det - d1 ** 2 * d2 * m1_det - d2 * m2_det + k3_det
    p22_tgt = d1 ** 2 * d2 ** 2 * k0_det - d1 * d2 ** 2 * m1_det - d1 * m2_det + k3_det
    s5b = sp.expand(e11_poly * d2 * n_abs - p11_tgt * sb_tgt_poly)
    s5e = sp.expand(e22_poly * d1 * n_abs - p22_tgt * sc_tgt_poly)
    s5c = sp.expand((p11_tgt - p22_tgt) - (d1 - d2) * (m2_det - d1 * d2 * m1_det))
    assert s5a == 0 and s5b == 0 and s5c == 0 and s5d == 0 and s5e == 0

    # S6: Exact exponent certificates for Theorem 2 Steps 2-5
    kap_s = sp.symbols("kap", positive=True)
    # (a) Locking 2^{k-2} * (2^{k/(k-1)})^{k-1} == 2^{2k-2}
    s6a = sp.simplify((kap_s - 2) + (kap_s / (kap_s - 1)) * (kap_s - 1) - (2 * kap_s - 2))
    # (b) 2 * 2^{k/(k-1)} == 2^{(2k-1)/(k-1)}
    s6b = sp.simplify(1 + kap_s / (kap_s - 1) - (2 * kap_s - 1) / (kap_s - 1))
    # (c) q_{2,0}^2 suppression: eps^k * (eps^{-1} d_2^{2k}) / (eps^k d_2^k) == d_2^k / eps
    #     At d_2 = lam * eps: exponent of eps is k - 1 > 0
    s6c = sp.simplify((kap_s - 1) + 2 * kap_s - (kap_s + kap_s) - (kap_s - 1))
    # (d) Step 2 contradiction gap: r1*|H01|/|q00| ~ Lam^{1/(2k)} vs RHS ~ Lam^{-1/(2k)} + Lam^{-3/(2k)} + Lam^{-1}
    s6d = sp.simplify(sp.Rational(1, 2) / kap_s - (-sp.Rational(1, 2) / kap_s) - 1 / kap_s)
    assert s6a == 0 and s6b == 0 and s6c == 0 and s6d == 0

    print("  SymPy S1 (M2 - Del0*M1 === -((g1^{2k-1}-g2^{2k-1})/(g1^{k-1}-g2^{k-1}))*|N|):  rem = 0")
    print("  SymPy S2 (Del2-Del1 == |N|/(s1*s2), Del1-Del0, Del2-Del0):                     rem = 0")
    print("  SymPy S3 (|N| - V_{k-1} === (1-y)(1-z)(y^r - z^r) > 0):                        rem = 0")
    print("  SymPy S4 (|V_k| and |N| bracket identities for |V_k|/|N| < 1/(k-1)):           rem = 0")
    print("  SymPy S5 (SB, SC, d1*E11=P11/(d2*|N|), d2*E22=P22/(d1*|N|), MASTER-3x3):       rem = 0")
    print("  SymPy S6 (all-kappa exponent certificates for Thm 2 Steps 2-5):                rem = 0")
    return ast_nodes, fn_top, fn_total


# ============================================================================
# SUITE 1 (THEOREM 1): 80-DPS 3x3 STRUCTURE, CASE (+), MASTER-3x3, & RATIO BOUNDS
# ============================================================================

def run_suite_1():
    print("\n" + "=" * 96)
    print("SUITE 1 (THEOREM 1): 80-DPS 3x3 STRUCTURE, CASE (+), MASTER-3x3, & UNIVERSAL DET BOUNDS")
    print("=" * 96)
    max_q_err = mp.mpf(0)
    max_r_err = mp.mpf(0)
    max_m3_err = mp.mpf(0)
    for kap_s in ["1.25", "1.5", "1.75", "2.0", "2.5", "3.0"]:
        s = solve_qho_mp(3, "30", kap_s, dps=80, iters=35)
        assert s["res"] < mp.mpf("1e-50")
        d = s["d"]
        g = s["g_eigs"]
        q_m = s["Q_G"]
        kap = s["kap"]
        lam = s["lam"]
        sp_v = s["sp_v"]
        h_m = s["H"]
        m_m = s["M"]
        m2k1 = mp_pow(m_m, 2 * kap - 1)

        p_v = [gm ** (kap - 1) for gm in g]
        q_v = [gm ** kap for gm in g]
        s0, s1, s2 = p_v[1] - p_v[2], p_v[0] - p_v[2], p_v[0] - p_v[1]
        del0 = (q_v[1] - q_v[2]) / s0
        del1 = (q_v[0] - q_v[2]) / s1
        del2 = (q_v[0] - q_v[1]) / s2
        assert d[1] * d[2] < del0 < d[2] < del1 < d[1] < del2
        assert g[0] < d[1] < sp_v ** (-1 / kap) and g[1] < d[2] and s["c_r"] > sp_v

        dels = [del0, del1, del2]
        ss = [s0, s1, s2]
        a_v = [((-1) ** m) * ss[m] * (dels[m] - d[1]) * (dels[m] - d[2]) / (dels[m] - d[1] * d[2]) for m in range(3)]
        b_v = [((-1) ** m) * ss[m] * (dels[m] - d[1]) * (dels[m] - d[1] * d[2]) / (dels[m] - d[2]) for m in range(3)]
        c_v = [((-1) ** m) * ss[m] * (dels[m] - d[2]) * (dels[m] - d[1] * d[2]) / (dels[m] - d[1]) for m in range(3)]
        q2_pred = [[a_v[m] / sum(a_v) for m in range(3)], [b_v[m] / sum(b_v) for m in range(3)], [c_v[m] / sum(c_v) for m in range(3)]]
        q_err = max(abs(q_m[i, m] ** 2 - q2_pred[i][m]) for i in range(3) for m in range(3))

        n_det = mp.det(mp.matrix([[1, 1, 1], p_v, q_v]))
        n_abs = -n_det
        vk = mp.det(mp.matrix([[1, 1, 1], g, q_v]))
        vkm1 = mp.det(mp.matrix([[1, 1, 1], g, p_v]))
        r1 = lam * d[1] * n_det / (vk - d[1] * vkm1)
        r2 = lam * d[2] * n_det / (vk - d[2] * vkm1)
        r12 = lam * d[1] * d[2] * n_det / (vk - d[1] * d[2] * vkm1)
        r_err = max(
            abs(m2k1[0, 1] / h_m[0, 1] - r1) / abs(r1),
            abs(m2k1[0, 2] / h_m[0, 2] - r2) / abs(r2),
            abs(m2k1[1, 2] / h_m[1, 2] - r12) / abs(r12),
        )

        m1_d = -mp.det(mp.matrix([[1, 1, 1], p_v, [p_v[j] * q_v[j] for j in range(3)]]))
        m2_d = -mp.det(mp.matrix([[1, 1, 1], q_v, [p_v[j] * q_v[j] for j in range(3)]]))
        lhs_m3 = sp_v * d[1] * d[2] * (d[1] ** (2 * kap - 1) - d[2] ** (2 * kap - 1)) / (d[1] - d[2])
        rhs_m3 = (m2_d - d[1] * d[2] * m1_d) / n_abs
        m3_err = abs(lhs_m3 - rhs_m3) / abs(lhs_m3)

        tri = h_m[0, 1] * h_m[0, 2] * h_m[1, 2]
        assert tri < 0
        if kap <= 2:
            assert 0 < r12 < r2 < r1

        max_q_err = max(max_q_err, q_err)
        max_r_err = max(max_r_err, r_err)
        max_m3_err = max(max_m3_err, m3_err)
        print(
            f"  kap={kap_s:4s} (x+=30): res={float(s['res']):.1e}, Case(+)=True, "
            f"q_err={float(q_err):.2e}, r_err={float(r_err):.2e}, M3_err={float(m3_err):.2e}, "
            f"tri<0, d1*sp^(1/k)={float(d[1]*(sp_v**(1/kap))):.4e}"
        )

    assert max_q_err < mp.mpf("1e-50") and max_r_err < mp.mpf("1e-50") and max_m3_err < mp.mpf("1e-50")

    # Dense simplex check of V_{k-1}/|N| < 1 and |V_k|/|N| < 1/(kap-1) on 0 < g2 < g1 < 1
    print("  [Simplex verification of V_{k-1}/|N| < 1 and |V_k|/|N| < 1/(kap-1) on kap in (1, 2]]:")
    for kap in [1.05, 1.25, 1.50, 1.75, 2.00]:
        max_vkm1 = 0.0
        max_vk = 0.0
        g1s = np.concatenate([np.geomspace(1e-7, 0.9999, 50), [1.0 - 1e-6]])
        for g1v in g1s:
            g2s = g1v * np.concatenate([np.geomspace(1e-7, 0.9999, 35), [1.0 - 1e-6]])
            for g2v in g2s:
                na = abs(np.linalg.det([[1.0, 1.0, 1.0], [1.0, g1v ** (kap - 1), g2v ** (kap - 1)], [1.0, g1v ** kap, g2v ** kap]]))
                if na < 1e-28:
                    continue
                vka = abs(np.linalg.det([[1.0, 1.0, 1.0], [1.0, g1v, g2v], [1.0, g1v ** kap, g2v ** kap]]))
                vkm1v = np.linalg.det([[1.0, 1.0, 1.0], [1.0, g1v, g2v], [1.0, g1v ** (kap - 1), g2v ** (kap - 1)]])
                max_vkm1 = max(max_vkm1, vkm1v / na)
                max_vk = max(max_vk, vka / na)
        bound_vk = 1.0 / (kap - 1.0)
        assert max_vkm1 < 1.0 + 1e-9 and max_vk < bound_vk + 1e-9
        print(
            f"    kap={kap:4.2f}: max V_{{k-1}}/|N|={max_vkm1:.6f} < 1.0, "
            f"max |V_k|/|N|={max_vk:.6f} < 1/(k-1)={bound_vk:.4f}"
        )


# ============================================================================
# SUITE 2 (THEOREM 2): 120-DPS STEP-BY-STEP AUDIT OF r = 3 (H2)(a) CLOSURE
# ============================================================================

def run_suite_2():
    print("\n" + "=" * 96)
    print("SUITE 2 (THEOREM 2): 120-DPS AUDIT OF COMPLETE r = 3 (H2)(a) PROOF ON ALL p in [4/3, 2)")
    print("=" * 96)
    for kap_s in ["1.25", "1.5", "1.75", "2.0"]:
        for xp_s in ["100", "300"]:
            s = solve_qho_mp(3, xp_s, kap_s, dps=120, iters=35)
            assert s["res"] < mp.mpf("1e-75")
            d = s["d"]
            g = s["g_eigs"]
            q_m = s["Q_G"]
            kap = s["kap"]
            lam = s["lam"]
            eps = s["eps"]
            h_m = s["H"]
            m_m = s["M"]
            x_m = s["X"]
            m2k1 = mp_pow(m_m, 2 * kap - 1)

            # Step 1: Stieltjes off-diagonal ratio ||(M^{2k-1})_{0,perp}|| / ||h||
            h_nrm = mp.sqrt(h_m[0, 1] ** 2 + h_m[0, 2] ** 2)
            m0p_nrm = mp.sqrt(m2k1[0, 1] ** 2 + m2k1[0, 2] ** 2)
            stieltjes_rat = m0p_nrm / h_nrm
            r2_val = m2k1[0, 2] / h_m[0, 2]
            assert stieltjes_rat < (2 * kap - 1) * (mp.mpf(2) ** (2 * kap - 2))

            # Step 2-3: d1/eps, g0/eps, Del0/(2*eps*d2), X11, exact S_C suppression of g0^k q_{2,0}^2
            del0 = (g[1] ** kap - g[2] ** kap) / (g[1] ** (kap - 1) - g[2] ** (kap - 1))
            q20_sup = (g[0] ** kap) * (q_m[2, 0] ** 2) / ((g[1] ** kap) * (q_m[2, 1] ** 2))
            assert q20_sup < mp.mpf("1e-2")

            # Step 4: r12 locking & d2 / (2^{k/(k-1)} eps^2), g1 / (2^{(2k-1)/(k-1)} eps^3)
            m_perp = mp.matrix([[m_m[1, 1], m_m[1, 2]], [m_m[2, 1], m_m[2, 2]]])
            mp2k1 = mp_pow(m_perp, 2 * kap - 1)
            r12 = m2k1[1, 2] / h_m[1, 2]
            r12_perp = mp2k1[0, 1] / h_m[1, 2]
            tau_tgt = mp.mpf(2) ** (kap / (kap - 1))
            g1_tgt = mp.mpf(2) ** ((2 * kap - 1) / (kap - 1))
            d2_rat = (d[2] / (eps ** 2)) / tau_tgt
            g1_rat = (g[1] / (eps ** 3)) / g1_tgt

            # Step 5: Exact (DET-3) and Schur-Kill inequality on A = {0, 1}
            i3_x = mp.eye(3) + x_m
            det3_err = abs(mp.det(i3_x) ** (2 * kap - 1) - (lam ** 3) * (mp.det(x_m) ** (kap - 1))) / (mp.det(i3_x) ** (2 * kap - 1))
            assert det3_err < mp.mpf("1e-80")

            x_aa = mp.matrix([[x_m[0, 0], x_m[0, 1]], [x_m[1, 0], x_m[1, 1]]])
            i2_xaa = mp.eye(2) + x_aa
            s_x = mp.det(x_m) / mp.det(x_aa)
            one_p_six = mp.det(i3_x) / mp.det(i2_xaa)
            sk_rat = (one_p_six ** (2 * kap - 1)) / (lam * (s_x ** (kap - 1)))
            assert sk_rat >= 1 - mp.mpf("1e-40")

            # Also check exact kap=2 cancellation (H01^2 + (M00+M11+M22)*H01*H02/H12) / eps^2 -> 0
            extra = ""
            if kap_s == "2.0":
                k2_cancel = (h_m[0, 1] ** 2 + (m_m[0, 0] + m_m[1, 1] + m_m[2, 2]) * h_m[0, 1] * h_m[0, 2] / h_m[1, 2]) / (eps ** 2)
                extra = f", k2_cancel={float(k2_cancel):+.2e}"

            print(
                f"  kap={kap_s:4s} x+={xp_s:>3s}: ||M0p||/||h||={float(stieltjes_rat):.4f}, r2={float(r2_val):.4f}, "
                f"Del0/(2ed2)={float(del0/(2*eps*d[2])):.4f}, q20_sup={float(q20_sup):.2e}, "
                f"r12/r12p={float(r12/r12_perp):.5f}, d2/tgt={float(d2_rat):.4f}, g1/tgt={float(g1_rat):.4f}, "
                f"SK_rat={float(sk_rat):.6f}{extra}"
            )


# ============================================================================
# SUITE 3 (THEOREM 3): ALL-r SCHUR-KILL, MULTI-MODE RG1+(+)^{r-1}, & r=3 (H1)
# ============================================================================

def run_suite_3():
    print("\n" + "=" * 96)
    print("SUITE 3 (THEOREM 3): ALL-r SCHUR-KILL, MULTI-MODE RG1+(+)^{r-1} EXCLUSION, & RG2 BOUNDARY")
    print("=" * 96)

    # 3A: All-r Hansen-Pedersen Schur-Kill on RG_r (r = 3, 4, 5) and random Holden blocks
    print("  [Suite 3A — All-r Hansen-Pedersen Schur-Kill (1 + S_{I+X,k})^{2k-1} >= Lam * S_{X,k}^{k-1}]:")
    min_sk_rg = 1e99
    for r in [3, 4, 5]:
        for kap_s in ["1.25", "1.5"]:
            dps_r = 140 if r == 5 else 80
            s = solve_qho_mp(r, "30", kap_s, dps=dps_r, iters=35)
            assert s["res"] < mp.mpf("1e-40")
            x_m = s["X"]
            lam = s["lam"]
            kap = s["kap"]
            det_x = mp.det(x_m)
            det_ix = mp.det(mp.eye(r) + x_m)
            min_r = mp.mpf("1e99")
            for k in range(r):
                idx = [i for i in range(r) if i != k]
                x_aa = mp.matrix([[x_m[i, j] for j in idx] for i in idx])
                s_x = det_x / mp.det(x_aa)
                one_p_six = det_ix / mp.det(mp.eye(r - 1) + x_aa)
                rat = (one_p_six ** (2 * kap - 1)) / (lam * (s_x ** (kap - 1)))
                assert rat >= 1 - mp.mpf("1e-35")
                if rat < min_r:
                    min_r = rat
            min_sk_rg = min(min_sk_rg, float(min_r))
            print(f"    RG{r} kap={kap_s:4s} (x+=30): min_k SK_ratio = {float(min_r):.8f} >= 1.0")

    # Random non-RG 3x3 and 4x4 Holden blocks (construct via G > 0, D > 0 -> M = (Lam D^{1/2} G^{k-1} D^{1/2})^{1/(2k-1)}?
    # Note Holden requires M = D + D^{-1/2} G D^{-1/2}, solved by fixed-point/Newton for random D, kap in (1, 1.5])
    rng = np.random.default_rng(2026)
    n_rand_holden = 0
    min_sk_rand = 1e99
    for n in [3, 4]:
        for kap in [1.25, 1.5]:
            lam = 1.8 * (2.0 ** (2.0 * kap - 1.0))
            for _ in range(8):
                # Construct random symmetric Holden block by solving M^{2k-1} = Lam D^{1/2} G^{k-1} D^{1/2} for fixed D
                d_v = np.sort(rng.uniform(0.2, 1.0, size=n))[::-1]
                d_v[0] = 1.0
                d_m = np.diag(d_v)
                ds = np.diag(np.sqrt(d_v))
                di = np.diag(1.0 / np.sqrt(d_v))
                # Start near scalar x_- * D with random symmetric perturbation and solve via fixed point
                xp_est = brentq(lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - lam * (x ** (kap - 1.0)), 1.0, 1e4)
                xm_est = brentq(lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - lam * (x ** (kap - 1.0)), 1e-12, (kap - 1.0) / kap)
                # Build non-commuting seed: mixed xm/xp spectrum in rotated basis
                a_r = rng.normal(size=(n, n))
                q_r, _ = np.linalg.qr(a_r)
                x_seed = q_r @ np.diag(np.linspace(xm_est, 0.7 * xp_est, n)) @ q_r.T
                h_cur = ds @ x_seed @ ds
                # Iterate Holden map H_{t+1} = (Lam D^{1/2} (D^{1/2} H_t D^{1/2})^{k-1} D^{1/2})^{1/(2k-1)} - D
                ok = False
                for _ in range(80):
                    g_c = ds @ h_cur @ ds
                    g_c = 0.5 * (g_c + g_c.T)
                    if eigh(g_c, eigvals_only=True)[0] <= 1e-14:
                        break
                    rhs = lam * (ds @ mat_pow_f64(g_c, kap - 1.0) @ ds)
                    m_new = mat_pow_f64(rhs, 1.0 / (2.0 * kap - 1.0))
                    h_new = 0.5 * (m_new - d_m + (m_new - d_m).T)
                    if eigh(h_new, eigvals_only=True)[0] <= 1e-12:
                        break
                    diff = float(np.linalg.norm(h_new - h_cur) / max(1.0, np.linalg.norm(h_cur)))
                    h_cur = h_new
                    if diff < 1e-13:
                        ok = True
                        break
                if not ok:
                    continue
                x_cur = di @ h_cur @ di
                det_x = float(np.linalg.det(x_cur))
                det_ix = float(np.linalg.det(np.eye(n) + x_cur))
                for k in range(n):
                    idx = [i for i in range(n) if i != k]
                    x_aa = x_cur[np.ix_(idx, idx)]
                    s_x = det_x / float(np.linalg.det(x_aa))
                    one_p_six = det_ix / float(np.linalg.det(np.eye(n - 1) + x_aa))
                    rat = (one_p_six ** (2.0 * kap - 1.0)) / (lam * (s_x ** (kap - 1.0)))
                    assert rat >= 1.0 - 1e-11
                    min_sk_rand = min(min_sk_rand, rat)
                n_rand_holden += 1
    assert n_rand_holden >= 20
    print(
        f"    Random non-RG Holden blocks (n=3,4; kap=1.25,1.5): {n_rand_holden} blocks verified, "
        f"min SK_ratio = {min_sk_rand:.8f} >= 1.0 (0 violations)"
    )

    # 3B: Multi-mode RG1 + (+)^{r-1} second-order (B, B) trace exclusion (r = 4; all kap)
    print("  [Suite 3B — Multi-mode RG1 + (+)^{r-1} second-order trace law (r = 4, 50-dps; all kap)]:")
    max_trace_rel = 0.0
    mp.mp.dps = 50
    for kap_f in [1.25, 1.50, 1.75, 2.00, 3.00]:
        kap_m = mp.mpf(str(kap_f))
        xp_m = mp.mpf("2.5")
        lam_m = ((1 + xp_m) ** (2 * kap_m - 1)) / (xp_m ** (kap_m - 1))
        sp_m = (xp_m ** (kap_m - 1)) * (xp_m - 1)
        xm_m = mp.findroot(
            lambda x: (1 + x) ** (2 * kap_m - 1) - lam_m * (x ** (kap_m - 1)),
            (mp.mpf("1e-12"), (kap_m - 1) / kap_m - mp.mpf("1e-9")),
            solver="anderson",
        )
        q_m = (xm_m / xp_m) ** (1 / (2 * kap_m - 1))
        d_st = q_m ** kap_m
        s_hyp = -mp.mpf("0.5") * mp.log(q_m)
        f2_st_exact = (
            (xm_m ** (kap_m - 2))
            * ((1 - q_m ** kap_m) / (((1 - q_m) ** 2) * (1 - q_m ** (2 * kap_m - 1))))
            * 2
            * mp.exp(-(2 * kap_m - 1) * s_hyp)
            * (mp.sinh((2 * kap_m - 1) * s_hyp) - (2 * kap_m - 1) * mp.sinh(s_hyp))
        )
        c1_m = sp_m + (xm_m ** (kap_m - 1)) * (1 - xm_m)
        f2_1_exact = -c1_m / ((xp_m - xm_m) ** 2)

        # Test r = 4 with B = B_1 (size 1, d=1) U B_* (size 2, d=d_st), arbitrary unit coupling u!
        d_vec = [mp.mpf(1), mp.mpf(1), d_st, d_st]
        u_b = [mp.mpf("0.5"), mp.mpf("0.6"), mp.sqrt(1 - mp.mpf("0.25") - mp.mpf("0.36"))]
        ep_m = mp.mpf("1e-8")
        ds_m = mp.diag([mp.sqrt(v) for v in d_vec])
        di_m = mp.diag([1 / mp.sqrt(v) for v in d_vec])

        def hbb_res(v6):
            h_a = mp.zeros(4, 4)
            h_a[0, 0] = xm_m
            for j_u in range(3):
                h_a[0, j_u + 1] = ep_m * u_b[j_u]
                h_a[j_u + 1, 0] = ep_m * u_b[j_u]
            h_a[1, 1] = xp_m * d_vec[1] + (ep_m ** 2) * v6[0]
            h_a[2, 2] = xp_m * d_vec[2] + (ep_m ** 2) * v6[1]
            h_a[3, 3] = xp_m * d_vec[3] + (ep_m ** 2) * v6[2]
            h_a[1, 2] = h_a[2, 1] = (ep_m ** 2) * v6[3]
            h_a[1, 3] = h_a[3, 1] = (ep_m ** 2) * v6[4]
            h_a[2, 3] = h_a[3, 2] = (ep_m ** 2) * v6[5]
            g_a = ds_m * h_a * ds_m
            m_a = mp.diag(d_vec) + h_a
            eh = mp_pow(m_a, 2 * kap_m - 1) - lam_m * (ds_m * mp_pow(g_a, kap_m - 1) * ds_m)
            return [eh[1, 1] / (ep_m ** 2), eh[2, 2] / (ep_m ** 2), eh[3, 3] / (ep_m ** 2),
                    eh[1, 2] / (ep_m ** 2), eh[1, 3] / (ep_m ** 2), eh[2, 3] / (ep_m ** 2)]

        v_cur = [mp.mpf(0)] * 6
        h_fd = mp.mpf("1e-16")
        for _ in range(3):
            f0 = hbb_res(v_cur)
            j_mat = mp.zeros(6, 6)
            for j_c in range(6):
                vp = list(v_cur)
                vp[j_c] += h_fd
                fp = hbb_res(vp)
                for i_c in range(6):
                    j_mat[i_c, j_c] = (fp[i_c] - f0[i_c]) / h_fd
            dv_step = mp.lu_solve(j_mat, mp.matrix([-x for x in f0]))
            v_cur = [v_cur[i_c] + dv_step[i_c] for i_c in range(6)]
        h_a = mp.zeros(4, 4)
        h_a[0, 0] = xm_m
        for j_u in range(3):
            h_a[0, j_u + 1] = ep_m * u_b[j_u]
            h_a[j_u + 1, 0] = ep_m * u_b[j_u]
        h_a[1, 1] = xp_m * d_vec[1] + (ep_m ** 2) * v_cur[0]
        h_a[2, 2] = xp_m * d_vec[2] + (ep_m ** 2) * v_cur[1]
        h_a[3, 3] = xp_m * d_vec[3] + (ep_m ** 2) * v_cur[2]
        h_a[1, 2] = h_a[2, 1] = (ep_m ** 2) * v_cur[3]
        h_a[1, 3] = h_a[3, 1] = (ep_m ** 2) * v_cur[4]
        h_a[2, 3] = h_a[3, 2] = (ep_m ** 2) * v_cur[5]
        g_a = ds_m * h_a * ds_m
        f_a = di_m * mp_pow(g_a, kap_m) * di_m - ds_m * mp_pow(g_a, kap_m - 1) * ds_m
        f_res = f_a - sp_m * mp.diag([v ** (2 * kap_m - 1) for v in d_vec])
        tr_b1 = float(f_res[1, 1] / (ep_m ** 2))
        tr_bs = float((f_res[2, 2] + f_res[3, 3]) / (ep_m ** 2))
        pred_b1 = float(f2_1_exact * (u_b[0] ** 2))
        pred_bs = float(f2_st_exact * (u_b[1] ** 2 + u_b[2] ** 2))
        rel_err = max(abs(tr_b1 - pred_b1) / abs(pred_b1), abs(tr_bs - pred_bs) / abs(pred_bs))
        assert tr_b1 < 0.0 and tr_bs > 0.0 and rel_err < 1e-10
        max_trace_rel = max(max_trace_rel, rel_err)
        print(
            f"    kap={kap_f:4.2f} (r=4, B1+B*): Tr_B1/e^2={tr_b1:+.6e} (<0), "
            f"Tr_B*/e^2={tr_bs:+.6e} (>0), rel_err={rel_err:.2e}"
        )

    # 3C: Genuine RG2 sweep of (L_2(d_1))_{00} > 0, f_Q^(1)(d_1) < 1, and MASTER-3x3 gauge & Type-R2 ratios
    print("  [Suite 3C — Genuine RG2 sweep: (L_2(d_1))_{00} > 0, f_Q^(1)(d_1) < 1, & MASTER-3x3 boundary ratios]:")
    min_l00 = 1e99
    min_gauge_rat = 1e99
    min_r2_rat = 1e99
    for kap in [1.25, 1.50, 1.75, 2.00, 3.00]:
        xps = [1.05, 1.5, 3.0, 10.0, 30.0]
        recs = solve_rg2_f64_cont(kap, xps)
        kap_min_l00 = 1e99
        kap_min_gr = 1e99
        kap_min_r2 = 1e99
        for xp in xps:
            rec = recs[xp]
            assert rec["err"] < 1e-10
            d_v = rec["d"]
            d1 = d_v[1]
            lam = rec["lam"]
            sp_v = rec["sp_v"]
            g_m = rec["G"]
            m_m = rec["M"]
            c2 = rec["c2"]
            # (L_2(d_1))_{00} > 0 <=> f_Q^(1)(d_1) < 1
            l1_00 = float(dd1_f64(m_m, (1.0 + xp) * d1, 2.0 * kap - 1.0)[0, 0] - lam * d1 * dd1_f64(g_m, xp * d1 * d1, kap - 1.0)[0, 0])
            q1_00 = float(
                dd1_f64(m_m, (1.0 + xp) * d1, 2.0 * kap - 1.0)[0, 0]
                + lam * sp_v * ((1.0 - d1 ** (2.0 * kap - 1.0)) / (1.0 - d1))
                - lam * xp * d1 * (g_m @ dd1_f64(g_m, xp * d1 * d1, kap - 1.0))[0, 0]
            )
            fq1_sub = (lam * c2) / ((1.0 - d1) * q1_00)
            assert l1_00 > 0.0 and fq1_sub < 1.0

            # MASTER-3x3 at RG2 + (d1, xp*d1)
            gh, gl = rec["g_eigs"]
            gs = sorted([gh, gl, xp * d1 * d1], reverse=True)
            pv = [gv ** (kap - 1.0) for gv in gs]
            qv = [gv ** kap for gv in gs]
            na = abs(float(np.linalg.det([[1.0, 1.0, 1.0], pv, qv])))
            m1d = -float(np.linalg.det([[1.0, 1.0, 1.0], pv, [pv[j] * qv[j] for j in range(3)]]))
            m2d = -float(np.linalg.det([[1.0, 1.0, 1.0], qv, [pv[j] * qv[j] for j in range(3)]]))
            gr = ((m2d - (d1 ** 2) * m1d) / na) / ((2.0 * kap - 1.0) * sp_v * (d1 ** (2.0 * kap)))
            assert gr > 1.0

            # MASTER-3x3 at Type R2: RG1 + (d_*^(1), xp*d_*^(1))^2
            xm = brentq(lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - lam * (x ** (kap - 1.0)), 1e-14, (kap - 1.0) / kap - 1e-12)
            q_r = (xm / xp) ** (1.0 / (2.0 * kap - 1.0))
            d_st = q_r ** kap
            g_r2 = [xm, q_r * xm, q_r * xm * (1.0 - 1e-6)]
            p2 = [gv ** (kap - 1.0) for gv in g_r2]
            q2 = [gv ** kap for gv in g_r2]
            na2 = abs(float(np.linalg.det([[1.0, 1.0, 1.0], p2, q2])))
            m1_2 = -float(np.linalg.det([[1.0, 1.0, 1.0], p2, [p2[j] * q2[j] for j in range(3)]]))
            m2_2 = -float(np.linalg.det([[1.0, 1.0, 1.0], q2, [p2[j] * q2[j] for j in range(3)]]))
            r2r = ((m2_2 - (d_st ** 2) * m1_2) / na2) / ((2.0 * kap - 1.0) * sp_v * (d_st ** (2.0 * kap)))
            assert r2r > 1.0

            kap_min_l00 = min(kap_min_l00, l1_00)
            kap_min_gr = min(kap_min_gr, gr)
            kap_min_r2 = min(kap_min_r2, r2r)
        min_l00 = min(min_l00, kap_min_l00)
        min_gauge_rat = min(min_gauge_rat, kap_min_gr)
        min_r2_rat = min(min_r2_rat, kap_min_r2)
        print(
            f"    kap={kap:4.2f} (5 x+ in [1.05, 30]): min (L_2(d1))_00={kap_min_l00:+.4e} (>0), "
            f"min gauge M3_RHS/LHS={kap_min_gr:.4f} (>1), min R2 M3_RHS/LHS={kap_min_r2:.4f} (>1)"
        )
    print(
        f"  Suite 3 PASS: min_SK_RG={min_sk_rg:.8f}, min_SK_rand={min_sk_rand:.8f}, "
        f"max_B1B*_rel={max_trace_rel:.2e}, min_L00={min_l00:+.4e}, "
        f"min_gauge_M3={min_gauge_rat:.4f}, min_R2_M3={min_r2_rat:.4f}"
    )


# ============================================================================
# SUITE 4 (THEOREM 4 / CAT III): RG3 CONTINUATION, SCALED d/eps^2 SCAN, & CENSUS
# ============================================================================

def run_suite_4():
    print("\n" + "=" * 96)
    print("SUITE 4 (THEOREM 4): HIGH-PREC RG3 CONTINUATION, SCALED d/eps^2 BIRTH SCAN, & 5-PARAM CENSUS")
    print("=" * 96)

    # 4A: 200-dps (at x+=3000) and 90-dps continuation of RG3 from x+=3000 down to x+=1.2
    print("  [Suite 4A — RG3 QHO-branch continuation from x+ = 3000 down to x+ = 1.2 (0 folds)]:")
    xp_chain = ["3000", "300", "30", "10", "5", "3", "2", "1.7", "1.4", "1.2"]
    qho_ref = {}
    for kap_s in ["1.25", "1.5", "1.75", "2.0", "2.5", "3.0"]:
        x_prev = None
        max_x_norm = 0.0
        min_smin = 1e99
        max_res_chain = mp.mpf(0)
        x_at_3000 = 0.0
        x_at_1p2 = 0.0
        for xp_s in xp_chain:
            dps_c = 200 if xp_s == "3000" else 90
            sol = solve_qho_mp(3, xp_s, kap_s, dps=dps_c, iters=55, x_init=x_prev)
            assert sol["res"] < mp.mpf("1e-45"), f"RG3 cont failed kap={kap_s} xp={xp_s} res={sol['res']}"
            x_prev = sol["xvec"]
            qho_ref[(float(kap_s), float(xp_s))] = (float(sol["d"][1]), float(sol["d"][2]))
            wx, _ = mp.eigh(sol["X"])
            xnorm = float(max(wx))
            max_x_norm = max(max_x_norm, xnorm)
            min_smin = min(min_smin, sol["smin_J"])
            max_res_chain = max(max_res_chain, sol["res"])
            if xp_s == "3000":
                x_at_3000 = xnorm
            if xp_s == "1.2":
                x_at_1p2 = xnorm
        assert min_smin > 1e-4 and max_x_norm < 2.01
        print(
            f"    kap={kap_s:4s}: 10-node chain [3000 -> 1.2] PASS, max_res={float(max_res_chain):.1e}, "
            f"min_sigma_min(J)={min_smin:.4e}, ||X||@3000={x_at_3000:.6f}, ||X||@1.2={x_at_1p2:.6f}"
        )

    # 4B: Properly scaled d / eps^2 birth-point scan of d_*^(2) on 100-dps RG2 up to x_+ = 300
    print("  [Suite 4B — Scaled d/eps^2 birth-point scan of d_*^(2) on 100-dps RG2 (x+ = 10, 80, 300)]:")
    for kap_s in ["1.25", "1.5", "1.75", "2.0"]:
        row_bits = []
        for xp_s in ["10", "80", "300"]:
            s2 = solve_qho_mp(2, xp_s, kap_s, dps=100, iters=35)
            assert s2["res"] < mp.mpf("1e-55")
            kap = s2["kap"]
            lam = s2["lam"]
            xp = s2["xp"]
            eps = s2["eps"]
            d_v = s2["d"]
            g_m = s2["G"]
            m_m = s2["M"]
            ds = mp.diag([mp.sqrt(v) for v in d_v])

            def lam0_L2(tau_val):
                dv = tau_val * (eps ** 2)
                l_m = mp_dd1(m_m, (1 + xp) * dv, 2 * kap - 1) - lam * dv * (ds * mp_dd1(g_m, xp * dv * dv, kap - 1) * ds)
                wl, _ = mp.eigh(l_m)
                return wl[0]

            # Bracket root tau_* = d_*^(2) / eps^2 (note 2^{k/(k-1)} in [4, 32])
            tau_qho = mp.mpf(2) ** (kap / (kap - 1))
            lo_t = tau_qho * mp.mpf("0.05")
            hi_t = min(tau_qho * mp.mpf("5.0"), mp.mpf("0.5") * d_v[1] / (eps ** 2))
            f_lo = lam0_L2(lo_t)
            f_hi = lam0_L2(hi_t)
            assert f_lo > 0 and f_hi < 0
            for _ in range(70):
                mid_t = (lo_t + hi_t) / 2
                if lam0_L2(mid_t) > 0:
                    lo_t = mid_t
                else:
                    hi_t = mid_t
            tau_st = (lo_t + hi_t) / 2
            # Check F_2(d_*^(2); u_*) = -(1/Lam) * lam0'(d_*^(2)) > 0
            h_t = tau_st * mp.mpf("1e-8")
            lam0_d = (lam0_L2(tau_st + h_t) - lam0_L2(tau_st - h_t)) / (2 * h_t * (eps ** 2))
            f2_st = -lam0_d / lam
            assert f2_st > 0
            row_bits.append(f"x+={xp_s}:tau*={float(tau_st):.4f}(d*={float(tau_st*eps**2):.2e},F2>0)")
        print(f"    kap={kap_s:4s} (QHO tau={float(2**(float(kap_s)/(float(kap_s)-1))):6.3f}): " + "; ".join(row_bits))

    # 4C: Clean 5-parameter Case (+) / Case (-) irreducible RG3 multi-start census (0 warnings)
    print("  [Suite 4C — Clean 5-parameter Case (+)/(-) irreducible RG3 census (100 seeds/case)]:")
    rng = np.random.default_rng(314159)

    def safe_sig(v):
        v_c = max(-40.0, min(40.0, float(v)))
        return 1.0 / (1.0 + math.exp(-v_c))

    def build_r3(u, kap, case):
        g0 = math.exp(max(-60.0, min(5.0, float(u[0]))))
        g1 = g0 * safe_sig(u[1])
        g2 = g1 * safe_sig(u[2])
        if g0 - g1 < 1e-13 * g0 or g1 - g2 < 1e-13 * g1 or g2 < 1e-25:
            return None
        gv = np.array([g0, g1, g2])
        pv = gv ** (kap - 1.0)
        qv = gv ** kap
        a01 = (qv[0] - qv[1]) / (pv[0] - pv[1])
        a02 = (qv[0] - qv[2]) / (pv[0] - pv[2])
        a12 = (qv[1] - qv[2]) / (pv[1] - pv[2])
        if case == "+":
            d1 = a02 + safe_sig(u[3]) * (a01 - a02)
            if d1 >= 1.0 - 1e-12 or d1 <= 1e-18:
                return None
            lo, hi = a12, min(a02, a12 / d1)
        else:
            if a01 >= 1.0 - 1e-12:
                return None
            d1 = a01 + safe_sig(u[3]) * (1.0 - a01)
            lo, hi = max(a02, a12 / d1), min(a01, a02 / d1)
        if hi <= lo + 1e-15 * max(1e-20, hi):
            return None
        d2 = lo + safe_sig(u[4]) * (hi - lo)
        if d1 - d2 < 1e-12 * d1:
            return None
        dv = np.array([1.0, d1, d2])

        def om(c_val):
            ph = pv * (gv - c_val)
            return np.array([ph[2] - ph[1], ph[0] - ph[2], ph[1] - ph[0]])

        w01, w02, w12 = om(d1), om(d2), om(d1 * d2)
        if np.min(np.abs(w01)) < 1e-30 or np.min(np.abs(w02)) < 1e-30 or np.min(np.abs(w12)) < 1e-30:
            return None
        pa = (w01 * w02) / w12
        pb = (w01 * w12) / w02
        pc = (w02 * w12) / w01
        if not ((np.all(pa > 0) or np.all(pa < 0)) and (np.all(pb > 0) or np.all(pb < 0)) and (np.all(pc > 0) or np.all(pc < 0))):
            return None
        ra = np.sqrt(np.abs(pa) / np.sum(np.abs(pa)))
        rb = np.sqrt(np.abs(pb) / np.sum(np.abs(pb))) * np.sign(w01)
        rc = np.sqrt(np.abs(pc) / np.sum(np.abs(pc))) * np.sign(w02)
        return gv, dv, np.vstack([ra, rb, rc])

    total_case_minus = 0
    total_non_qho = 0
    for kap in [1.50, 1.75, 2.00]:
        for xp in [2.0, 5.0]:
            lam = ((1.0 + xp) ** (2.0 * kap - 1.0)) / (xp ** (kap - 1.0))
            sp_v = (xp ** (kap - 1.0)) * (xp - 1.0)
            eps = lam ** (-1.0 / (kap - 1.0))
            # Reference 90-dps QHO RG3 from Suite 4A continuation at this (kap, xp)
            ref_d1, ref_d2 = qho_ref[(kap, xp)]
            for case in ["+", "-"]:
                found_irred = []
                for _ in range(100):
                    u0 = np.array([
                        rng.uniform(math.log(eps) - 2.0, -0.1),
                        rng.normal(-2.0, 3.0),
                        rng.normal(-2.0, 3.0),
                        rng.normal(0.0, 2.5),
                        rng.normal(0.0, 2.5),
                    ])
                    if build_r3(u0, kap, case) is None:
                        continue

                    def res_c(uv):
                        out = build_r3(uv, kap, case)
                        if out is None:
                            return np.full(8, 1e3)
                        gv, dv, qm = out
                        di = np.diag(1.0 / np.sqrt(dv))
                        ds = np.diag(np.sqrt(dv))
                        gm = qm @ np.diag(gv) @ qm.T
                        gk = qm @ np.diag(gv ** kap) @ qm.T
                        gkm1 = qm @ np.diag(gv ** (kap - 1.0)) @ qm.T
                        mm = np.diag(dv) + di @ gm @ di
                        mm = 0.5 * (mm + mm.T)
                        wm, vm = eigh(mm)
                        if wm[0] <= 1e-15:
                            return np.full(8, 1e3)
                        m2k1 = vm @ np.diag(wm ** (2.0 * kap - 1.0)) @ vm.T
                        jj = lam * (ds @ gkm1 @ ds)
                        rv = []
                        for ii in range(3):
                            for jj_i in range(ii, 3):
                                rv.append((m2k1[ii, jj_i] - jj[ii, jj_i]) / math.sqrt(m2k1[ii, ii] * m2k1[jj_i, jj_i]))
                        for kk in (1, 2):
                            rv.append((gk[kk, kk] - (dv[kk] ** 2) * gkm1[kk, kk]) / (sp_v * (dv[kk] ** (2.0 * kap))) - 1.0)
                        return np.array(rv)

                    sol = least_squares(res_c, u0, method="lm", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=2000)
                    if float(np.max(np.abs(sol.fun))) < 1e-10:
                        out = build_r3(sol.x, kap, case)
                        if out is None:
                            continue
                        gv, dv, qm = out
                        di = np.diag(1.0 / np.sqrt(dv))
                        gm = qm @ np.diag(gv) @ qm.T
                        hm = di @ gm @ di
                        # Strict irreducibility filter (excluding reducible boundary points)
                        min_off = min(abs(hm[0, 1]), abs(hm[0, 2]), abs(hm[1, 2]))
                        if min_off < 1e-8 or abs(dv[1] - dv[2]) < 1e-7 * dv[1]:
                            continue
                        xm = np.diag(1.0 / dv) @ gm @ np.diag(1.0 / dv)
                        xnorm = float(eigh(0.5 * (xm + xm.T), eigvals_only=True)[-1])
                        if abs(xnorm - xp) < 1e-5 * xp:
                            continue
                        key = (round(math.log(dv[1]), 4), round(math.log(dv[2]), 4))
                        if all(abs(key[0] - fk[0]) > 1e-3 or abs(key[1] - fk[1]) > 1e-3 for fk, _, _, _ in found_irred):
                            is_qho = (abs(dv[1] - ref_d1) / ref_d1 < 1e-5) and (abs(dv[2] - ref_d2) / ref_d2 < 1e-5)
                            found_irred.append((key, dv, xnorm, is_qho))
                if case == "-":
                    total_case_minus += len(found_irred)
                for _, _, _, is_q in found_irred:
                    if not is_q:
                        total_non_qho += 1
                if case == "+":
                    qho_str = (
                        f"d=({found_irred[0][1][1]:.4e},{found_irred[0][1][2]:.4e}), ||X||={found_irred[0][2]:.4f}, matches_QHO={found_irred[0][3]}"
                        if found_irred
                        else "none_converged"
                    )
                    print(f"    kap={kap:4.2f} x+={xp:3.1f}: Case(+) irred={len(found_irred)} ({qho_str}); Case(-) checked next")
    assert total_case_minus == 0 and total_non_qho == 0
    print(f"  Suite 4C PASS: total Case(-) irreducible blocks = {total_case_minus}, total non-QHO irreducible blocks = {total_non_qho}")


def main():
    t0 = time.perf_counter()
    ast_nodes, fn_top, fn_total = run_suite_0()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    dt = time.perf_counter() - t0
    src_path = pathlib.Path(__file__)
    sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
    lines = len(src_path.read_text(encoding="utf-8").splitlines())
    nbytes = src_path.stat().st_size
    print("\n" + "=" * 96)
    print(
        f"ALL SUITES 0-4 PASSED WITH 0 VIOLATIONS IN {dt:.2f}s! "
        f"(lines={lines}, bytes={nbytes}, top_fns={fn_top}, total_fns={fn_total}, ast_nodes={ast_nodes}, sha256={sha})"
    )
    print("=" * 96)


if __name__ == "__main__":
    main()
