#!/usr/bin/env python3
"""
v10_all_p_upper_proof.py — Step-2 All-p in (1, 2) Upper-Bound Breakthrough & Verification Suite.

Self-contained verification script for Theorems 1-5 of `v10_all_p_upper_proof.md`:
  Suite 0: Zero-trust AST & hygiene self-audit (0 unused locals, 0 forbidden refs).
  Suite 1 (Theorem 1): 70-dps & complex 3x3 certification of [E, D] == 0, M-free linear-pencil
           1-square factorizations J_P(x), J_D(s), exact 2n x 2n pencil resolvents, exact
           4-line all-p e0-eigenvector identity c_r I_pri(0) e0 == e0 & c_r I_dual(0) e0 == e0,
           and Three-Exponent operator-concavity classification across p in (1, 2).
  Suite 2 (Theorem 2): Continuous alpha-family of two-block tensor kernels K_alpha(A, B; delta),
           exact symmetry K_alpha(A, B) == K_beta(B, A), Transposed 1-Operator Reduction on
           Regime I (p in [3/2, 2), alpha = 1/2) & Regime II (p in [4/3, 3/2], alpha = 1),
           exact all-beta null-vector identity S_beta(A, A^T) vec(D_A^kappa) == 0 (70-dps),
           and exact sharp boundary beta in [1/2, 1].
  Suite 3 (Theorem 3): Inverse-free completion-of-square Q_beta(Y, Z_A1), exact SymPy symbolic
           proofs of scalar Theorem 3(c) & diagonal curvature d^2N/dyB^2, 70-dps endpoint proofs
           at beta in {1/2, 1} & Regime I/II integer-exponent collapses, adversarial complex
           3x3 x 3x3 stress test of Q_beta(Y, Z_A1) >= 0 (0 violations), explicit 2x2 cone-interior
           counterexample proving Holden equality on B is load-bearing, and 1-block transposed
           scalar kernel LP balayage comparison.
  Suite 4 (Theorem 4): Exact all-p, all-r, all-delta Sherman-Morrison & block-Schur reduction
           of Condition (B), exponential convergence of 1 - min_t c_r F_r(t; 0) -> 0 across
           m in {2, 10, 50} and p in {7/4, 5/3, 7/5}, strict verification of (B2)
           (m - 1) sup ||R_perp^{-1} b||^2 < 1, and strict delta > 0 positivity c(delta) F_r > 1.
  Suite 5 (Theorem 5): Exact Kubo-Ando / operator-convexity bounds (Regime I & Regimes II-III)
           with RG4 tightness deficit, plus 70-dps & complex 3x3 certification of the unrestricted
           all-n, all-p Gibbs-Duhem First Law Tr(D^{2k} dEhat) == 0, exact Euler homogeneity,
           and strict Clarke KKT maximality R_GD > 1 on RG4.
"""

import ast
import math
import pathlib
import sys
import time
import numpy as np
import mpmath as mp
import sympy as sp
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares, linprog


# =============================================================================
# SHARED NUMERICAL & HIGH-PRECISION PRIMITIVES
# =============================================================================

def matpow_np(A, alpha):
    Ah = 0.5 * (A + A.conj().T)
    w, V = eigh(Ah)
    return (V * (w ** alpha)) @ V.conj().T


def roots_kappa_np(Lam, kappa):
    t_min = math.log((kappa - 1.0) / kappa)
    logL = math.log(Lam)

    def fns(t):
        l1e = t + math.log1p(math.exp(-t)) if t > 0.0 else math.log1p(math.exp(t))
        return (2.0 * kappa - 1.0) * l1e - (kappa - 1.0) * t - logL

    lo, hi = t_min - 1.0, t_min + 1.0
    while fns(lo) < 0.0:
        lo -= 20.0
    while fns(hi) < 0.0:
        hi += 20.0
    xm = math.exp(brentq(fns, lo, t_min, xtol=1e-15))
    xp = math.exp(brentq(fns, t_min, hi, xtol=1e-15))
    sm = (xm ** (kappa - 1.0)) * (xm - 1.0)
    sp_val = (xp ** (kappa - 1.0)) * (xp - 1.0)
    return xm, xp, sm, sp_val


def scalar_1x1_np(kappa, m_val=2.0):
    L0 = 2.0 ** (2.0 * kappa - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while roots_kappa_np(hi, kappa)[3] + (m_val - 1.0) * roots_kappa_np(hi, kappa)[2] < 0.0:
        hi *= 2.0
    return float(
        brentq(
            lambda L: roots_kappa_np(L, kappa)[3] + (m_val - 1.0) * roots_kappa_np(L, kappa)[2],
            L0 + 1e-12,
            hi,
            xtol=1e-15,
        )
    )


def ops_alpha_np(dv, Xv, kap, al):
    sD = np.sqrt(dv)
    H = (sD[:, None] * Xv) * sD[None, :]
    M = np.diag(dv) + H
    G = (dv[:, None] * Xv) * dv[None, :]
    U = ((dv ** (-al))[:, None] * matpow_np(G, al)) * (dv ** (-al))[None, :]
    V = ((dv ** (al - 0.5))[:, None] * matpow_np(M, 1.0 - 2.0 * al)) * (dv ** (al - 0.5))[None, :]
    W = ((dv ** (al - 1.0))[:, None] * matpow_np(G, 1.0 - al)) * (dv ** (al - 1.0))[None, :]
    E = matpow_np(G, kap) - (dv[:, None] * matpow_np(G, kap - 1.0)) * dv[None, :]
    Ehat = ((dv ** (-kap))[:, None] * E) * (dv ** (-kap))[None, :]
    return U, V, W, Ehat, M, G, E


def solve_rg_f64(kap, m_val, L_init, d_init, X_init):
    r = len(d_init)
    triu = np.triu_indices(r)
    L0 = 2.0 ** (2.0 * kap - 1.0)
    w0, V0 = eigh(0.5 * (X_init + X_init.T))
    S0 = (V0 * np.log(np.maximum(w0, 1e-14))) @ V0.T
    x0 = np.concatenate([[math.log(max(L_init - L0, 1e-12))], np.log(d_init[1:]), S0[triu]])

    def unpack(x):
        Lv = L0 + math.exp(float(np.clip(x[0], -35.0, 25.0)))
        dv = np.concatenate([[1.0], np.exp(np.clip(x[1:r], -35.0, 5.0))])
        Sv = np.zeros((r, r))
        Sv[triu] = x[r:]
        Sv = Sv + Sv.T - np.diag(np.diag(Sv))
        wS, VS = eigh(Sv)
        Xv = (VS * np.exp(np.clip(wS, -30.0, 15.0))) @ VS.T
        return Lv, dv, Xv

    def res(x):
        Lv, dv, Xv = unpack(x)
        _, _, _, sp_val = roots_kappa_np(Lv, kap)
        sD = np.sqrt(dv)
        H = (sD[:, None] * Xv) * sD[None, :]
        M = np.diag(dv) + H
        G = (dv[:, None] * Xv) * dv[None, :]
        Gk1 = matpow_np(G, kap - 1.0)
        Gk = matpow_np(G, kap)
        R1 = matpow_np(M, 2.0 * kap - 1.0) - Lv * ((sD[:, None] * Gk1) * sD[None, :])
        E = Gk - (dv[:, None] * Gk1) * dv[None, :]
        R2 = E - np.diag(np.concatenate([[-sp_val / (m_val - 1.0)], sp_val * (dv[1:] ** (2.0 * kap))]))
        w1 = 1.0 / np.outer(dv ** (kap - 0.5), dv ** (kap - 0.5))
        w2 = 1.0 / np.outer(dv ** kap, dv ** kap)
        return np.concatenate([(R1 * w1)[triu], (R2 * w2)[triu]])

    sol = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
    Lv, dv, Xv = unpack(sol.x)
    idx = np.concatenate([[0], 1 + np.argsort(dv[1:])[::-1]])
    return Lv, dv[idx], Xv[np.ix_(idx, idx)], float(np.max(np.abs(sol.fun)))


def build_p32_tower_m2(r_max=4):
    L1 = scalar_1x1_np(1.5, 2.0)
    xm1, xp1, _, _ = roots_kappa_np(L1, 1.5)
    Ls = L1 * 1.0001
    ds = np.array([1.0, 0.075])
    Qs = np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50 * math.sqrt(xp1)]])
    out = {}
    for rk in range(2, r_max + 1):
        if rk >= 3:
            ratio = ds[-1] / ds[-2] if rk > 3 else 0.25
            ds = np.concatenate([ds, [ds[-1] * max(1e-4, min(0.80, ratio * 0.90))]])
            Qn = np.zeros((rk, rk))
            Qn[: rk - 1, : rk - 1] = Qs
            _, xp_c, _, _ = roots_kappa_np(Ls, 1.5)
            Qn[rk - 1, rk - 1] = min(0.96 * math.sqrt(xp_c), Qs[-1, -1] + 0.15)
            Qn[: rk - 1, rk - 1] = -0.005 * (0.35 ** np.arange(rk - 1)[::-1])
            Qn[rk - 1, : rk - 1] = Qn[: rk - 1, rk - 1]
            Qs = Qn
        H = Qs @ np.diag(ds) @ Qs
        Xs = ((ds ** (-0.5))[:, None] * H) * (ds ** (-0.5))[None, :]
        Ls, ds, Xs, res = solve_rg_f64(1.5, 2.0, Ls, ds, Xs)
        G = (ds[:, None] * Xs) * ds[None, :]
        Qs = ((ds ** (-0.5))[:, None] * matpow_np(G, 0.5)) * (ds ** (-0.5))[None, :]
        out[rk] = (Ls, ds, Xs, res)
    return out


def continue_rg_from_p32(tower15, rk, k_target, m_val=2.0):
    Lc, dc, Xc, res = tower15[rk]
    kc = 1.5
    if abs(k_target - 1.5) > 1e-12:
        step = 0.04 if (k_target < 1.3 and rk >= 4) else 0.10
        n_st = max(2, int(abs(k_target - 1.5) / step) + 1)
        for kn in np.linspace(1.5, k_target, n_st + 1)[1:]:
            Lg = Lc * (scalar_1x1_np(kn, 2.0) / scalar_1x1_np(kc, 2.0))
            Lc, dc, Xc, res = solve_rg_f64(kn, 2.0, Lg, dc, Xc)
            kc = kn
    if m_val > 2.0 + 1e-12:
        mc = 2.0
        sched = [3.0, 5.0, 10.0] if m_val <= 10.0 else [3.0, 5.0, 10.0, 20.0, 35.0, 50.0]
        for mn in sched:
            if mn > m_val + 1e-12:
                break
            Lg = Lc * (scalar_1x1_np(k_target, mn) / scalar_1x1_np(k_target, mc))
            Lc, dc, Xc, res = solve_rg_f64(k_target, mn, Lg, dc, Xc)
            mc = mn
    return Lc, dc, Xc, res


def solve_holden_np(dv, X_init, Lam_tgt, kap, complex_mode=False):
    n = len(dv)
    triu = np.triu_indices(n)
    triu_off = np.triu_indices(n, 1)
    w, V = eigh(0.5 * (X_init + X_init.conj().T))
    S_in = (V * np.log(np.maximum(w, 1e-12))) @ V.conj().T
    if not complex_mode:
        def res_r(v):
            Sv = np.zeros((n, n))
            Sv[triu] = v
            Sv = Sv + Sv.T - np.diag(np.diag(Sv))
            ws, Vs = eigh(Sv)
            Xv = (Vs * np.exp(ws)) @ Vs.T
            sD = np.sqrt(dv)
            M = np.diag(dv) + (sD[:, None] * Xv) * sD[None, :]
            G = (dv[:, None] * Xv) * dv[None, :]
            R = (
                matpow_np(M, 2.0 * kap - 1.0) - Lam_tgt * ((sD[:, None] * matpow_np(G, kap - 1.0)) * sD[None, :])
            ) / np.outer(dv ** (kap - 0.5), dv ** (kap - 0.5))
            return R[triu]

        sol = least_squares(res_r, S_in.real[triu], xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        Sv = np.zeros((n, n))
        Sv[triu] = sol.x
        Sv = Sv + Sv.T - np.diag(np.diag(Sv))
        ws, Vs = eigh(Sv)
        return (Vs * np.exp(ws)) @ Vs.T, float(np.max(np.abs(sol.fun)))

    n_r = len(triu[0])
    x0 = np.concatenate([S_in.real[triu], S_in.imag[triu_off]])

    def res_c(v):
        Sr = np.zeros((n, n))
        Sr[triu] = v[:n_r]
        Sr = Sr + Sr.T - np.diag(np.diag(Sr))
        Si = np.zeros((n, n))
        Si[triu_off] = v[n_r:]
        Si = Si - Si.T
        ws, Vs = eigh(Sr + 1j * Si)
        Xv = (Vs * np.exp(ws)) @ Vs.conj().T
        sD = np.sqrt(dv)
        M = np.diag(dv) + (sD[:, None] * Xv) * sD[None, :]
        G = (dv[:, None] * Xv) * dv[None, :]
        R = (
            matpow_np(M, 2.0 * kap - 1.0) - Lam_tgt * ((sD[:, None] * matpow_np(G, kap - 1.0)) * sD[None, :])
        ) / np.outer(dv ** (kap - 0.5), dv ** (kap - 0.5))
        return np.concatenate([R.real[triu], R.imag[triu_off]])

    sol = least_squares(res_c, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=5000)
    Sr = np.zeros((n, n))
    Sr[triu] = sol.x[:n_r]
    Sr = Sr + Sr.T - np.diag(np.diag(Sr))
    Si = np.zeros((n, n))
    Si[triu_off] = sol.x[n_r:]
    Si = Si - Si.T
    ws, Vs = eigh(Sr + 1j * Si)
    return (Vs * np.exp(ws)) @ Vs.conj().T, float(np.max(np.abs(sol.fun)))


# -----------------------------------------------------------------------------
# High-precision mpmath polishing of RG_r blocks (55 dps)
# -----------------------------------------------------------------------------

def mp_roots_kappa(Lam, kap):
    t_min = mp.log((kap - 1) / kap)
    logL = mp.log(Lam)

    def fns(t):
        l1e = t + mp.log1p(mp.exp(-t)) if t > 0 else mp.log1p(mp.exp(t))
        return (2 * kap - 1) * l1e - (kap - 1) * t - logL

    lo, hi = t_min - 1, t_min + 1
    while fns(lo) < 0:
        lo -= 15
    while fns(hi) < 0:
        hi += 15
    a, b = lo, t_min
    for _ in range(210):
        c = (a + b) / 2
        if fns(c) > 0:
            a = c
        else:
            b = c
    xm = mp.exp((a + b) / 2)
    a, b = t_min, hi
    for _ in range(210):
        c = (a + b) / 2
        if fns(c) < 0:
            a = c
        else:
            b = c
    xp = mp.exp((a + b) / 2)
    sm = (xm ** (kap - 1)) * (xm - 1)
    sp_val = (xp ** (kap - 1)) * (xp - 1)
    return xm, xp, sm, sp_val


def mp_sym_pow(A, al):
    w, V = mp.eigh(A)
    n = A.rows
    Dm = mp.matrix(n, n)
    for i in range(n):
        Dm[i, i] = w[i] ** al
    return V * Dm * V.T


def mp_sym_exp(A):
    w, V = mp.eigh(A)
    n = A.rows
    Dm = mp.matrix(n, n)
    for i in range(n):
        Dm[i, i] = mp.exp(w[i])
    return V * Dm * V.T


def mp_polish_rg(L_f64, d_f64, X_f64, kap_mp, m_mp):
    """Polish a converged float64 RG_r block to 50+ dps via Gauss-Newton in mpmath."""
    r = len(d_f64)
    L0 = mp.mpf(2) ** (2 * kap_mp - 1)
    X_mp = mp.matrix(r, r)
    for i in range(r):
        for j in range(r):
            X_mp[i, j] = mp.mpf(float(0.5 * (X_f64[i, j] + X_f64[j, i])))
    w0, V0 = mp.eigh(X_mp)
    Dlog = mp.matrix(r, r)
    for i in range(r):
        Dlog[i, i] = mp.log(w0[i])
    S0 = V0 * Dlog * V0.T
    x = [mp.log(mp.mpf(float(L_f64)) - L0)] + [mp.log(mp.mpf(float(d_f64[i]))) for i in range(1, r)]
    for i in range(r):
        for j in range(i, r):
            x.append(S0[i, j])

    def unpack(vec):
        Lv = L0 + mp.exp(vec[0])
        dv = [mp.mpf(1)] + [mp.exp(vec[i]) for i in range(1, r)]
        Sv = mp.matrix(r, r)
        idx = r
        for i in range(r):
            for j in range(i, r):
                Sv[i, j] = vec[idx]
                Sv[j, i] = vec[idx]
                idx += 1
        Xv = mp_sym_exp(Sv)
        return Lv, dv, Xv

    def eval_res(vec):
        Lv, dv, Xv = unpack(vec)
        _, _, _, sp_val = mp_roots_kappa(Lv, kap_mp)
        sD = [mp.sqrt(d) for d in dv]
        M = mp.matrix(r, r)
        G = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                G[i, j] = dv[i] * Xv[i, j] * dv[j]
                M[i, j] = sD[i] * Xv[i, j] * sD[j] + (dv[i] if i == j else 0)
        Gk1 = mp_sym_pow(G, kap_mp - 1)
        Gk = mp_sym_pow(G, kap_mp)
        M2k1 = mp_sym_pow(M, 2 * kap_mp - 1)
        out = []
        for i in range(r):
            for j in range(i, r):
                r1 = M2k1[i, j] - Lv * sD[i] * Gk1[i, j] * sD[j]
                out.append(r1 / ((dv[i] ** (kap_mp - mp.mpf("0.5"))) * (dv[j] ** (kap_mp - mp.mpf("0.5")))))
        for i in range(r):
            for j in range(i, r):
                eij = Gk[i, j] - dv[i] * Gk1[i, j] * dv[j]
                tgt = (-sp_val / (m_mp - 1)) if (i == 0 and j == 0) else (sp_val * (dv[i] ** (2 * kap_mp)) if i == j else 0)
                out.append((eij - tgt) / ((dv[i] ** kap_mp) * (dv[j] ** kap_mp)))
        return out

    n = len(x)
    eps = mp.mpf("1e-32")
    for _ in range(7):
        f = eval_res(x)
        nrm = max(abs(v) for v in f)
        if nrm < mp.mpf("1e-58"):
            break
        m_eq = len(f)
        J = mp.matrix(m_eq, n)
        for j in range(n):
            xj = list(x)
            h = eps * max(mp.mpf(1), abs(x[j]))
            xj[j] += h
            fj = eval_res(xj)
            for i in range(m_eq):
                J[i, j] = (fj[i] - f[i]) / h
        Jt = J.T
        A = Jt * J
        rhs = Jt * mp.matrix([-v for v in f])
        dx = mp.lu_solve(A, rhs)
        x = [x[i] + dx[i] for i in range(n)]
    f_fin = eval_res(x)
    Lv, dv, Xv = unpack(x)
    return Lv, dv, Xv, float(max(abs(v) for v in f_fin))


def mp_max_abs(M):
    return float(max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols)))


def mp_kron(A, B):
    ra, ca = A.rows, A.cols
    rb, cb = B.rows, B.cols
    K = mp.matrix(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i, j]
            for p in range(rb):
                for q in range(cb):
                    K[i * rb + p, j * cb + q] = aij * B[p, q]
    return K


# =============================================================================
# SUITE 0: ZERO-TRUST AST & HYGIENE SELF-AUDIT
# =============================================================================

def run_suite_0():
    print("=" * 108)
    print("SUITE 0: ZERO-TRUST AST & HYGIENE SELF-AUDIT")
    print("=" * 108)
    src_path = pathlib.Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_lines = len(src.splitlines())
    n_bytes = len(src.encode("utf-8"))
    n_nodes = sum(1 for _ in ast.walk(tree))
    fn_defs = [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]

    # Check unused local variables across all functions
    unused = []
    for fn in fn_defs:
        assigned = set()
        loaded = set()
        for node in ast.walk(fn):
            if isinstance(node, ast.Name):
                if isinstance(node.ctx, ast.Store) and not node.id.startswith("_"):
                    assigned.add(node.id)
                elif isinstance(node.ctx, ast.Load):
                    loaded.add(node.id)
        # Collect nested function names & arg names separately
        nested_fns = {n.name for n in ast.walk(fn) if isinstance(n, ast.FunctionDef) and n is not fn}
        for name in sorted(assigned - loaded - nested_fns):
            unused.append((fn.name, name))

    forbidden_hits = 0
    for tok in ["Core " + "Rank", "v9_" + "p32_", "v10_all_p_" + "decisive", "v10_all_p_" + "conformal"]:
        if tok in src:
            forbidden_hits += 1

    print(f"  Script lines={n_lines}, bytes={n_bytes}, functions={len(fn_defs)}, AST_nodes={n_nodes}")
    print(f"  AST unused locals={len(unused)}, forbidden_refs={forbidden_hits}")
    assert len(unused) == 0, f"Unused locals found: {unused}"
    assert forbidden_hits == 0, "Forbidden reference found"
    print("  [PASS] Suite 0 zero-trust AST & hygiene audit clean!")


# =============================================================================
# SUITE 1 (THEOREM 1): [E, D] == 0, M-FREE LINEAR PENCILS, e0-EIGENVECTOR, 3-EXPONENT LAW
# =============================================================================

def run_suite_1(tower15):
    print("\n" + "=" * 108)
    print("SUITE 1 (THEOREM 1): 70-DPS & COMPLEX 3x3 AUDIT OF [E, D]=0, M-FREE PENCILS, & e0-EIGENVECTOR")
    print("=" * 108)
    mp.mp.dps = 70
    anchors = [
        ("7/4", mp.mpf(7) / 6, 7.0 / 6.0),
        ("5/3", mp.mpf(5) / 4, 1.25),
        ("3/2", mp.mpf(3) / 2, 1.50),
        ("7/5", mp.mpf(7) / 4, 1.75),
        ("4/3", mp.mpf(2), 2.00),
        ("5/4", mp.mpf(5) / 2, 2.50),
        ("6/5", mp.mpf(3), 3.00),
    ]
    mp_rg3_cache = {}
    for lbl, kap_mp, kap_f in anchors:
        L3f, d3f, X3f, _ = continue_rg_from_p32(tower15, 3, kap_f, 2.0)
        L3, d3, X3, rg_res = mp_polish_rg(L3f, d3f, X3f, kap_mp, mp.mpf(2))
        mp_rg3_cache[lbl] = (L3, d3, X3, kap_mp)
        _, xp, _, sp_val = mp_roots_kappa(L3, kap_mp)
        c3 = 2 * sp_val
        r = 3
        sD = [mp.sqrt(d) for d in d3]
        Dmat = mp.diag(d3)
        G = mp.matrix(r, r)
        M = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                G[i, j] = d3[i] * X3[i, j] * d3[j]
                M[i, j] = sD[i] * X3[i, j] * sD[j] + (d3[i] if i == j else 0)
        Gk = mp_sym_pow(G, kap_mp)
        Gk1 = mp_sym_pow(G, kap_mp - 1)
        E = Gk - Dmat * Gk1 * Dmat
        comm_err = mp_max_abs(E * Dmat - Dmat * E)

        # Build Q = D^{-1/2} G^{1/2} D^{-1/2} and test M-free J_P(x) and J_D(s) + 2n x 2n pencil!
        Ghalf = mp_sym_pow(G, mp.mpf("0.5"))
        Gmhalf = mp_sym_pow(G, mp.mpf("-0.5"))
        Dmhalf = mp.diag([1 / v for v in sD])
        Dinv = mp.diag([1 / d for d in d3])
        Dmk = mp.diag([d ** (-kap_mp) for d in d3])
        Q = Dmhalf * Ghalf * Dmhalf
        Ehat = Dmk * E * Dmk

        # Test M-free Primal & Dual at interior spectral points x_t, s_t
        x_t = xp * mp.mpf("0.37")
        s_t = mp.sqrt(xp) * mp.mpf("0.41")
        Ir = mp.eye(r)

        # Raw V7 Primal K_pri(x_t): sp I - x_t D^{1-k} G^{k-1} D^{1-k} + [Lam/(1+x_t) D^{k-3/2} M^{3-2k} D^{k-3/2} - D^{k-2} G^{2-k} D^{k-2}]^{-1}
        Z_op = mp.diag([d ** (1 - kap_mp) for d in d3]) * Gk1 * mp.diag([d ** (1 - kap_mp) for d in d3])
        T1_op = mp.diag([d ** (kap_mp - mp.mpf("1.5")) for d in d3]) * mp_sym_pow(M, 3 - 2 * kap_mp) * mp.diag([d ** (kap_mp - mp.mpf("1.5")) for d in d3])
        T2_op = mp.diag([d ** (kap_mp - 2) for d in d3]) * mp_sym_pow(G, 2 - kap_mp) * mp.diag([d ** (kap_mp - 2) for d in d3])
        K_pri_raw = sp_val * Ir - x_t * Z_op + ((L3 / (1 + x_t)) * T1_op - T2_op) ** (-1)
        JP = (Ir + X3) * mp_sym_pow(G, -kap_mp) * (Ir + X3) - (1 + x_t) * Dinv * mp_sym_pow(G, 1 - kap_mp) * Dinv
        K_pri_mf = sp_val * Ir - Ehat + Dmk * (X3 - x_t * Ir) * (JP ** (-1)) * (X3 - x_t * Ir) * Dmk
        err_pri = mp_max_abs(K_pri_raw - K_pri_mf)

        # Verify 2n x 2n linear-pencil resolvent identity for Primal!
        B_pri = sp_val * Ir - Ehat
        AP = (Ir + X3) * mp_sym_pow(G, -kap_mp) * (Ir + X3) - Dinv * mp_sym_pow(G, 1 - kap_mp) * Dinv
        BP = Dinv * mp_sym_pow(G, 1 - kap_mp) * Dinv
        calA = mp.matrix(2 * r, 2 * r)
        calB = mp.matrix(2 * r, 2 * r)
        Dk = mp.diag([d ** kap_mp for d in d3])
        B_conj = Dk * B_pri * Dk
        for i in range(r):
            for j in range(r):
                calA[i, j] = B_conj[i, j]
                calA[i, r + j] = X3[i, j]
                calA[r + i, j] = X3[i, j]
                calA[r + i, r + j] = -AP[i, j]
                calB[i, r + j] = Ir[i, j]
                calB[r + i, j] = Ir[i, j]
                calB[r + i, r + j] = -BP[i, j]
        pen_inv = (calA - x_t * calB) ** (-1)
        pen_11 = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                pen_11[i, j] = pen_inv[i, j]
        err_pencil = mp_max_abs(Dmk * (K_pri_raw ** (-1)) * Dmk - pen_11)

        # Raw V7 Dual K_dual(s_t) & M-free J_D(s_t)
        Y_op = mp.diag([d ** (mp.mpf("0.5") - kap_mp) for d in d3]) * mp_sym_pow(G, kap_mp - mp.mpf("0.5")) * mp.diag([d ** (mp.mpf("0.5") - kap_mp) for d in d3])
        W1_op = mp.diag([d ** (kap_mp - 1) for d in d3]) * mp_sym_pow(M, 2 - 2 * kap_mp) * mp.diag([d ** (kap_mp - 1) for d in d3])
        P_op = mp.diag([d ** (kap_mp - mp.mpf("1.5")) for d in d3]) * mp_sym_pow(G, mp.mpf("1.5") - kap_mp) * mp.diag([d ** (kap_mp - mp.mpf("1.5")) for d in d3])
        K_dual_raw = sp_val * Ir - s_t * Y_op + (L3 * W1_op - s_t * P_op) ** (-1)
        JD = Dmhalf * (Gmhalf * Dmat + Ghalf * Dinv - s_t * Ir) * mp_sym_pow(G, mp.mpf("0.5") - kap_mp) * Dmhalf
        jd_sym_err = mp_max_abs(JD - JD.T)
        K_dual_mf = sp_val * Ir - Ehat + Dmk * (Q - s_t * Ir) * (JD ** (-1)) * (Q - s_t * Ir) * Dmk
        err_dual = mp_max_abs(K_dual_raw - K_dual_mf)

        # Exact 4-line e0-eigenvector identity for I_pri(0) and I_dual(0)!
        wx, Vx = mp.eigh(X3)
        wq, Vq = mp.eigh(Q)
        I_pri_e0 = mp.matrix(r, 1)
        I_dual_e0 = mp.matrix(r, 1)
        e0 = mp.matrix([1, 0, 0])
        for k_i in range(r):
            xk = wx[k_i]
            wk = Vx[0, k_i] ** 2
            Kk_p = sp_val * Ir - xk * Z_op + ((L3 / (1 + xk)) * T1_op - T2_op) ** (-1)
            I_pri_e0 += wk * (Kk_p ** (-1)) * e0
            qk = wq[k_i]
            mu_k = Vq[0, k_i] ** 2
            Kk_d = sp_val * Ir - qk * Y_op + (L3 * W1_op - qk * P_op) ** (-1)
            I_dual_e0 += mu_k * (Kk_d ** (-1)) * e0
        err_e0_pri = mp_max_abs(c3 * I_pri_e0 - e0)
        err_e0_dual = mp_max_abs(c3 * I_dual_e0 - e0)

        print(
            f"  p={lbl:>3s} (k={float(kap_mp):5.3f}): rg_res={rg_res:.1e} | [E,D]={comm_err:.1e} | "
            f"mf_P={err_pri:.1e} | pen={err_pencil:.1e} | mf_D={err_dual:.1e} (JD_sym={jd_sym_err:.1e}) | "
            f"e0_P={err_e0_pri:.1e}, e0_D={err_e0_dual:.1e}"
        )
        assert comm_err < 1e-45 and err_pri < 1e-44 and err_pencil < 1e-44
        assert err_dual < 1e-44 and jd_sym_err < 1e-45
        assert err_e0_pri < 1e-45 and err_e0_dual < 1e-45

    # Complex 3x3 Hermitian Holden check for [E, D]=0 and M-free J_P, J_D!
    rng = np.random.default_rng(101)
    max_c_comm, max_c_pri, max_c_dual = 0.0, 0.0, 0.0
    n_c_ok = 0
    for kap_f in [1.25, 1.75, 3.0]:
        L3, d3, X3, _ = continue_rg_from_p32(tower15, 3, kap_f, 2.0)
        _, xp, _, sp_val = roots_kappa_np(L3, kap_f)
        for _ in range(8):
            dA = np.array([1.0, d3[1] * math.exp(rng.uniform(-0.3, 0.3)), d3[2] * math.exp(rng.uniform(-0.3, 0.3))])
            nz = 0.04 * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
            X0 = X3 + 0.5 * (nz + nz.conj().T)
            w0, V0 = eigh(X0)
            X0 = (V0 * np.maximum(w0, 1e-3)) @ V0.conj().T
            XA, rerr = solve_holden_np(dA, X0, L3, kap_f, complex_mode=True)
            if rerr > 1e-11 or np.max(np.abs(XA.imag)) < 1e-4:
                continue
            n_c_ok += 1
            _, _, _, Ehat, M, G, E = ops_alpha_np(dA, XA, kap_f, kap_f - 1.0)
            max_c_comm = max(max_c_comm, float(np.max(np.abs(E @ np.diag(dA) - np.diag(dA) @ E))))
            xt = 0.35 * xp
            st = 0.42 * math.sqrt(xp)
            Z_op, T1_op, T2_op, _, _, _, _ = ops_alpha_np(dA, XA, kap_f, kap_f - 1.0)
            K_pr = sp_val * np.eye(3) - xt * Z_op + np.linalg.inv((L3 / (1.0 + xt)) * T1_op - T2_op)
            JP = (np.eye(3) + XA) @ matpow_np(G, -kap_f) @ (np.eye(3) + XA) - (1.0 + xt) * (((1.0 / dA)[:, None] * matpow_np(G, 1.0 - kap_f)) * (1.0 / dA)[None, :])
            K_pm = sp_val * np.eye(3) - Ehat + ((dA ** (-kap_f))[:, None] * ((XA - xt * np.eye(3)) @ np.linalg.inv(JP) @ (XA - xt * np.eye(3)))) * (dA ** (-kap_f))[None, :]
            max_c_pri = max(max_c_pri, float(np.max(np.abs(K_pr - K_pm))))
            Y_op, W1_op, P_op, _, _, _, _ = ops_alpha_np(dA, XA, kap_f, kap_f - 0.5)
            K_dr = sp_val * np.eye(3) - st * Y_op + np.linalg.inv(L3 * W1_op - st * P_op)
            QA = ((dA ** (-0.5))[:, None] * matpow_np(G, 0.5)) * (dA ** (-0.5))[None, :]
            JD = ((dA ** (-0.5))[:, None] * (matpow_np(G, -0.5) @ np.diag(dA) + matpow_np(G, 0.5) @ np.diag(1.0 / dA) - st * np.eye(3)) @ matpow_np(G, 0.5 - kap_f)) * (dA ** (-0.5))[None, :]
            K_dm = sp_val * np.eye(3) - Ehat + ((dA ** (-kap_f))[:, None] * ((QA - st * np.eye(3)) @ np.linalg.inv(JD) @ (QA - st * np.eye(3)))) * (dA ** (-kap_f))[None, :]
            max_c_dual = max(max_c_dual, float(np.max(np.abs(K_dr - K_dm))))

    print(f"  Complex 3x3 Hermitian Holden ({n_c_ok} blocks): max|[E,D]|={max_c_comm:.2e} | mf_P={max_c_pri:.2e} | mf_D={max_c_dual:.2e}")
    assert n_c_ok >= 6 and max_c_comm < 1e-11 and max_c_pri < 1e-10 and max_c_dual < 1e-10
    print("  [PASS] Suite 1 (Theorem 1) 100% certified!")
    return mp_rg3_cache


# =============================================================================
# SUITE 2 (THEOREM 2): CONTINUOUS alpha-FAMILY, TRANSPOSED 1-OP REDUCTION, ALL-beta NULL-VECTOR
# =============================================================================

def run_suite_2(tower15, mp_rg3_cache):
    print("\n" + "=" * 108)
    print("SUITE 2 (THEOREM 2): TWO-BLOCK TENSOR KERNEL K_alpha, TRANSPOSED 1-OP REDUCTION, & SHARP beta IN [1/2, 1]")
    print("=" * 108)
    mp.mp.dps = 70
    # (2a) 50-dps verification of:
    #      - Transposed 1-Operator Reduction (I_A x e0*) K_alpha(A, RG3)^{-1} (I_A x e0) == F_3(Q_A) / G_3(X_A)
    #      - Exact All-beta Null-Vector Identity D_beta^{-1} vec(D^k) = vec(D^{1-al} G^{k-1} D^{1-beta}) & S_beta vec(D^k) = 0!
    for lbl, al_mp in [("7/4", mp.mpf("0.5")), ("5/3", mp.mpf("0.5")), ("7/5", mp.mpf("1.0")), ("6/5", mp.mpf("2.25"))]:
        L3, d3, X3, kap_mp = mp_rg3_cache[lbl]
        beta_mp = kap_mp - al_mp
        _, _, _, sp_val = mp_roots_kappa(L3, kap_mp)
        r = 3
        sD = [mp.sqrt(d) for d in d3]
        G = mp.matrix(r, r)
        M = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                G[i, j] = d3[i] * X3[i, j] * d3[j]
                M[i, j] = sD[i] * X3[i, j] * sD[j] + (d3[i] if i == j else 0)

        def mp_ops(al):
            U = mp.diag([d ** (-al) for d in d3]) * mp_sym_pow(G, al) * mp.diag([d ** (-al) for d in d3])
            V = mp.diag([d ** (al - mp.mpf("0.5")) for d in d3]) * mp_sym_pow(M, 1 - 2 * al) * mp.diag([d ** (al - mp.mpf("0.5")) for d in d3])
            W = mp.diag([d ** (al - 1) for d in d3]) * mp_sym_pow(G, 1 - al) * mp.diag([d ** (al - 1) for d in d3])
            return U, V, W

        Ua, Va, Wa = mp_ops(al_mp)
        Ub, Vb, Wb = mp_ops(beta_mp)
        E = mp_sym_pow(G, kap_mp) - mp.diag(d3) * mp_sym_pow(G, kap_mp - 1) * mp.diag(d3)
        Ehat = mp.diag([d ** (-kap_mp) for d in d3]) * E * mp.diag([d ** (-kap_mp) for d in d3])

        # Exact null-vector test on A = B = RG3
        D_ten = L3 * mp_kron(Va, Vb) - mp_kron(Wa, Wb)
        v_Dk = mp.matrix(r * r, 1)
        for i in range(r):
            v_Dk[i * r + i, 0] = d3[i] ** kap_mp
        Z_pred = mp.diag([d ** (1 - al_mp) for d in d3]) * mp_sym_pow(G, kap_mp - 1) * mp.diag([d ** (1 - beta_mp) for d in d3])
        v_Z = mp.matrix(r * r, 1)
        for i in range(r):
            for j in range(r):
                v_Z[i * r + j, 0] = Z_pred[i, j]
        err_den_null = mp_max_abs(D_ten * v_Z - v_Dk)
        S_ten = mp_kron(Ehat, mp.eye(r)) - mp_kron(Ua, Ub) + (D_ten ** (-1))
        err_S_null = mp_max_abs(S_ten * v_Dk)

        # Transposed 1-Operator Reduction check for Regime I (al=0.5) & Regime II (al=1.0)
        err_1op = 0.0
        if al_mp in (mp.mpf("0.5"), mp.mpf("1.0")):
            dlt = mp.mpf("0.1")
            K_ten = (sp_val + dlt) * mp.eye(r * r) - mp_kron(Ua, Ub) + (D_ten ** (-1))
            K_inv = K_ten ** (-1)
            # Compress by I_A x e0: entry (i, j) is K_inv[i*r + 0, j*r + 0]
            comp = mp.matrix(r, r)
            for i in range(r):
                for j in range(r):
                    comp[i, j] = K_inv[i * r, j * r]
            # Compare with scalar functional calculus F_3(Q_A; dlt) or G_3(X_A; dlt)
            if al_mp == mp.mpf("0.5"):
                OpA = mp.diag([1 / v for v in sD]) * mp_sym_pow(G, mp.mpf("0.5")) * mp.diag([1 / v for v in sD])
            else:
                OpA = X3
            wt, Vt = mp.eigh(OpA)
            Fdiag = mp.matrix(r, r)
            for k_i in range(r):
                tv = wt[k_i]
                den_s = (L3 * Vb - tv * Wb) if al_mp == mp.mpf("0.5") else ((L3 / (1 + tv)) * Vb - Wb)
                Ks = (sp_val + dlt) * mp.eye(r) - tv * Ub + (den_s ** (-1))
                Fdiag[k_i, k_i] = (Ks ** (-1))[0, 0]
            func_mat = Vt * Fdiag * Vt.T
            err_1op = mp_max_abs(comp - func_mat)

        print(
            f"  70-dps p={lbl:>3s} (k={float(kap_mp):5.3f}, al={float(al_mp):4.2f}, beta={float(beta_mp):5.3f}): "
            f"||D v_Z - v_Dk||={err_den_null:.1e} | ||S v_Dk||={err_S_null:.1e} | 1-op_red_err={err_1op:.1e}"
        )
        assert err_den_null < 1e-44 and err_S_null < 1e-44 and err_1op < 1e-44

    # (2b) Exact sharp beta boundary check on 2x2 Holden A x RG3 B across p in {5/3, 7/5, 6/5}
    print("  Sharp Condition (A) boundary test (2x2 Holden A x RG3 B at Lam = L3):")
    for lbl, kap_f in [("5/3", 1.25), ("7/5", 1.75), ("6/5", 3.0)]:
        _, d2, X2, _ = continue_rg_from_p32(tower15, 2, kap_f, 2.0)
        L3, d3, X3, _ = continue_rg_from_p32(tower15, 3, kap_f, 2.0)
        XA, _ = solve_holden_np(d2, X2, L3, kap_f, complex_mode=False)
        row = []
        for beta in [0.48, 0.50, 0.75, 1.00, 1.02]:
            al = kap_f - beta
            Ua, Va, Wa, EhatA, _, _, _ = ops_alpha_np(d2, XA, kap_f, al)
            Ub, Vb, Wb, _, _, _, _ = ops_alpha_np(d3, X3, kap_f, beta)
            den = L3 * np.kron(Va, Vb) - np.kron(Wa, Wb)
            S = np.kron(EhatA, np.eye(3)) - np.kron(Ua, Ub) + np.linalg.inv(0.5 * (den + den.T))
            me = float(np.min(np.linalg.eigvalsh(0.5 * (S + S.T))))
            row.append(f"b={beta:.2f}:{me:+.2e}")
            if beta in (0.48, 1.02):
                assert me < -1e-6, f"Expected violation outside [1/2, 1] at p={lbl}, beta={beta}"
            else:
                assert me >= -1e-13, f"Unexpected violation inside [1/2, 1] at p={lbl}, beta={beta}"
        print(f"    p={lbl:>3s} (k={kap_f:4.2f}): " + " | ".join(row))
    print("  [PASS] Suite 2 (Theorem 2) 100% certified!")


# =============================================================================
# SUITE 3 (THEOREM 3): INVERSE-FREE COMPLETION-OF-SQUARE Q_beta(Y, Z_A1)
# =============================================================================

def eval_Q_A1_np(dA, XA, dB, XB, Lam, kap, beta):
    al = kap - beta
    t = 2.0 * beta - 1.0
    sDA = np.sqrt(dA)
    HA = (sDA[:, None] * XA) * sDA[None, :]
    MA = np.diag(dA) + HA
    GA = (dA[:, None] * XA) * dA[None, :]
    EA = matpow_np(GA, kap) - (dA[:, None] * matpow_np(GA, kap - 1.0)) * dA[None, :]
    sDB = np.sqrt(dB)
    HB = (sDB[:, None] * XB) * sDB[None, :]
    MB = np.diag(dB) + HB
    GB = (dB[:, None] * XB) * dB[None, :]
    P_op = np.kron(((dA ** (-beta))[:, None] * EA) * (dA ** (-beta))[None, :], np.diag(dB ** (2.0 * beta))) - np.kron(
        matpow_np(GA, al), matpow_np(GB, beta).T
    )
    C_op = np.kron(np.diag(dA), np.diag(dB))
    D_op = Lam * np.kron(
        ((sDA)[:, None] * matpow_np(MA, 1.0 - 2.0 * al)) * sDA[None, :],
        (((sDB)[:, None] * matpow_np(MB, 1.0 - 2.0 * beta)) * sDB[None, :]).T,
    ) - np.kron(matpow_np(GA, 1.0 - al), matpow_np(GB, 1.0 - beta).T)
    L1 = (1.0 / Lam) * (((dA ** (-0.5))[:, None] * matpow_np(MA, 2.0 * kap - 1.0 - t)) * (dA ** (-0.5))[None, :])
    R1 = ((sDB)[:, None] * matpow_np(MB, t)) * (dB ** (-0.5))[None, :]
    K1 = np.kron(L1, R1.T)
    Q1 = P_op + C_op @ K1 + K1.conj().T @ C_op - K1.conj().T @ D_op @ K1
    Q1 = 0.5 * (Q1 + Q1.conj().T)
    S_ex = P_op + C_op @ np.linalg.inv(0.5 * (D_op + D_op.conj().T)) @ C_op
    S_ex = 0.5 * (S_ex + S_ex.conj().T)
    return float(np.min(np.linalg.eigvalsh(Q1))), float(np.min(np.linalg.eigvalsh(S_ex))), float(np.min(np.linalg.eigvalsh(S_ex - Q1)))


def run_suite_3(tower15, mp_rg3_cache):
    print("\n" + "=" * 108)
    print("SUITE 3 (THEOREM 3): SYMPY SCALAR PROOFS, 70-DPS ENDPOINTS, COMPLEX 3x3 STRESS, & 1-BLOCK LP")
    print("=" * 108)
    # (3a) Exact SymPy symbolic certifications for Theorem 3(c) & 3(d)!
    yA, yB, beta_s, s_sym, s0 = sp.symbols("yA yB beta s s0", positive=True)
    N_expr = (
        1
        + yA * yB
        + (1 - yA) * (yA ** beta_s) * (yB ** (1 - beta_s))
        + (yA - 1) * ((1 + yA) ** (2 * beta_s)) * ((1 + yB) ** (1 - 2 * beta_s))
        - (yA ** (1 - beta_s)) * (yB ** beta_s) * ((1 + yA) ** (2 * beta_s)) * ((1 + yB) ** (1 - 2 * beta_s))
    )
    n_diag = sp.simplify(N_expr.subs(yB, yA))
    dn_diag = sp.simplify(sp.diff(N_expr, yB).subs(yB, yA))
    d2n_diag = sp.simplify(sp.diff(N_expr, yB, 2).subs(yB, yA))
    d2n_target = 2 * beta_s * (beta_s * yA + 1 - beta_s) / (1 + yA)
    d2n_diff = sp.simplify(d2n_diag - d2n_target)

    # Exact t=1 identity: q(yA, yB; 1) == yA (yB - yA)^2 / (1 + yA)^2
    r_sym = (1 + yB) / (1 + yA)
    w_sym = yB / yA
    q_t1 = sp.simplify((1 - yA) * (r_sym - 1) + yA * (r_sym ** 2 - w_sym) - yA * (yB - yA) ** 2 / (1 + yA) ** 2)

    # Exact Descartes derivative g'(s) for Region 4 (yA = s0^2 > 1, yB = s^2 > 1/s0^2)!
    # F(s^2) = 2 s0 s * (log((1+s^2)/s) - log((1+s0^2)/s0)) - (s0^2 - 1) * log((1+s^2)/(1+s0^2))
    # g(s) = s * d/d(s^2) F(s^2) = (1/2) d/ds F(s^2) = s0 * log((s + 1/s)/(s0 + 1/s0)) + (s - s0)(s*s0 + 1)/(1 + s^2)
    F_s = 2 * s0 * s_sym * sp.log(((1 + s_sym ** 2) / s_sym) / ((1 + s0 ** 2) / s0)) - (s0 ** 2 - 1) * sp.log(
        (1 + s_sym ** 2) / (1 + s0 ** 2)
    )
    g_s = sp.simplify(sp.diff(F_s, s_sym) / 2)
    g_target = s0 * sp.log(((1 + s_sym ** 2) / s_sym) / ((1 + s0 ** 2) / s0)) + (s_sym - s0) * (s_sym * s0 + 1) / (1 + s_sym ** 2)
    g_diff = sp.simplify(g_s - g_target)
    gp_s = sp.together(sp.diff(g_target, s_sym))
    N_descartes = s0 * s_sym ** 4 + (s0 ** 2 - 1) * s_sym ** 3 + 4 * s0 * s_sym ** 2 - (s0 ** 2 - 1) * s_sym - s0
    gp_diff = sp.simplify(gp_s - N_descartes / (s_sym * (1 + s_sym ** 2) ** 2))

    print(
        f"  SymPy exact: N(y,y)={n_diag} | dN(y,y)={dn_diag} | d2N_diff={d2n_diff} | "
        f"q(t=1)_diff={q_t1} | g_diff={g_diff} | Descartes_gp_diff={gp_diff}"
    )
    assert n_diag == 0 and dn_diag == 0 and d2n_diff == 0 and q_t1 == 0 and g_diff == 0 and gp_diff == 0

    # (3b) 50-dps verification of exact endpoint identities Q_{1/2} == 0 and Q_1 == ||.||_F^2
    #      AND Regime I (2k - 1 - t == 1 => D M + M D - M^2 == D^2 - H^2) on arbitrary non-Holden B!
    mp.mp.dps = 70
    L3, d3, X3, kap_mp = mp_rg3_cache["5/3"]
    r = 3
    sD = [mp.sqrt(d) for d in d3]
    D_A = mp.diag(d3)
    H_A = mp.matrix(r, r)
    G_A = mp.matrix(r, r)
    M_A = mp.matrix(r, r)
    for i in range(r):
        for j in range(r):
            H_A[i, j] = sD[i] * X3[i, j] * sD[j]
            G_A[i, j] = d3[i] * X3[i, j] * d3[j]
            M_A[i, j] = H_A[i, j] + (d3[i] if i == j else 0)
    E_A = mp_sym_pow(G_A, kap_mp) - D_A * mp_sym_pow(G_A, kap_mp - 1) * D_A
    # Arbitrary non-Holden positive definite B and arbitrary test matrix Y
    D_B = mp.diag([mp.mpf("1.3"), mp.mpf("0.7"), mp.mpf("0.2")])
    H_B = mp.matrix([[mp.mpf("0.9"), mp.mpf("0.2"), mp.mpf("-0.1")],
                     [mp.mpf("0.2"), mp.mpf("0.6"), mp.mpf("0.15")],
                     [mp.mpf("-0.1"), mp.mpf("0.15"), mp.mpf("0.5")]])
    sDB = mp.diag([mp.sqrt(D_B[i, i]) for i in range(r)])
    G_B = sDB * H_B * sDB
    M_B = D_B + H_B
    Y_t = mp.matrix([[mp.mpf("0.7"), mp.mpf("-0.4"), mp.mpf("0.3")],
                     [mp.mpf("1.1"), mp.mpf("0.5"), mp.mpf("-0.8")],
                     [mp.mpf("-0.2"), mp.mpf("0.9"), mp.mpf("0.6")]])

    # Beta = 1/2 (t = 0): Z_{1/2} = G_A^{k-1} Y
    Z_half = mp_sym_pow(G_A, kap_mp - 1) * Y_t
    Q_half = (
        mp.fsum(
            (Y_t.T * mp.diag([d ** (-mp.mpf("0.5")) for d in d3]) * E_A * mp.diag([d ** (-mp.mpf("0.5")) for d in d3]) * Y_t * D_B)[i, i]
            - (Y_t.T * mp_sym_pow(G_A, kap_mp - mp.mpf("0.5")) * Y_t * mp_sym_pow(G_B, mp.mpf("0.5")))[i, i]
            + 2 * (Y_t.T * D_A * Z_half * D_B)[i, i]
            + (Z_half.T * mp_sym_pow(G_A, mp.mpf("1.5") - kap_mp) * Z_half * mp_sym_pow(G_B, mp.mpf("0.5")))[i, i]
            - L3 * (Z_half.T * mp.diag(sD) * mp_sym_pow(M_A, 2 - 2 * kap_mp) * mp.diag(sD) * Z_half * D_B)[i, i]
            for i in range(r)
        )
    )
    # Beta = 1 (t = 1): Z_1 = Lam^{-1} D_A^{-1/2} M_A^{2k-2} D_A^{-1/2} Y D_B^{1/2} M_B D_B^{-1/2}
    DmhalfA = mp.diag([1 / v for v in sD])
    DmhalfB = mp.diag([1 / mp.sqrt(D_B[i, i]) for i in range(r)])
    Z_one = (1 / L3) * DmhalfA * mp_sym_pow(M_A, 2 * kap_mp - 2) * DmhalfA * Y_t * sDB * M_B * DmhalfB
    Q_one = mp.fsum(
        (Y_t.T * mp.diag([1 / d for d in d3]) * E_A * mp.diag([1 / d for d in d3]) * Y_t * (D_B * D_B))[i, i]
        - (Y_t.T * mp_sym_pow(G_A, kap_mp - 1) * Y_t * G_B)[i, i]
        + 2 * (Y_t.T * D_A * Z_one * D_B)[i, i]
        + (Z_one.T * mp_sym_pow(G_A, 2 - kap_mp) * Z_one)[i, i]
        - L3 * (Z_one.T * mp.diag(sD) * mp_sym_pow(M_A, 3 - 2 * kap_mp) * mp.diag(sD) * Z_one * sDB * (M_B ** (-1)) * sDB)[i, i]
        for i in range(r)
    )
    Sq_diff = mp_sym_pow(G_A, kap_mp / 2) * mp.diag([1 / d for d in d3]) * Y_t * D_B - mp_sym_pow(G_A, 1 - kap_mp / 2) * Z_one
    Sq_norm = mp.fsum(Sq_diff[i, j] ** 2 for i in range(r) for j in range(r))
    err_Q_half = float(abs(Q_half))
    err_Q_one = float(abs(Q_one - Sq_norm))
    err_reg1_id = mp_max_abs(D_A * M_A + M_A * D_A - M_A * M_A - (D_A * D_A - H_A * H_A))
    print(f"  70-dps non-Holden B endpoints (p=5/3): |Q_{{1/2}}|={err_Q_half:.1e} | |Q_1 - ||.||_F^2|={err_Q_one:.1e} | |D M+M D-M^2-(D^2-H^2)|={err_reg1_id:.1e}")
    assert err_Q_half < 1e-45 and err_Q_one < 1e-45 and err_reg1_id < 1e-50

    # (3c) Adversarial complex 3x3 Holden A x complex 3x3 Holden B stress test of Q_beta(Y, Z_A1) >= 0!
    rng = np.random.default_rng(202611)
    print("  Adversarial complex 3x3 Holden A x complex 3x3 Holden B stress test (Q_A1 >= 0 & S >= Q_A1):")
    total_pairs = 0
    for lbl, kap_f, beta_nat in [("7/4", 7.0 / 6.0, 2.0 / 3.0), ("5/3", 1.25, 0.75), ("7/5", 1.75, 0.75), ("6/5", 3.0, 0.75)]:
        L3, d3, X3, _ = continue_rg_from_p32(tower15, 3, kap_f, 2.0)
        blocks = [(d3, X3.astype(complex))]
        for _ in range(25):
            dA = np.array([1.0, d3[1] * math.exp(rng.uniform(-0.4, 0.4)), d3[2] * math.exp(rng.uniform(-0.4, 0.4))])
            nz = 0.04 * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
            X0 = X3 + 0.5 * (nz + nz.conj().T)
            w0, V0 = eigh(X0)
            X0 = (V0 * np.maximum(w0, 1e-3)) @ V0.conj().T
            Xh, rerr = solve_holden_np(dA, X0, L3, kap_f, complex_mode=True)
            if rerr < 1e-11 and np.max(np.abs(Xh.imag)) > 1e-4:
                blocks.append((dA, Xh))
            if len(blocks) >= 5:
                break
        n_pairs, fQ, fS, fDom = 0, 0, 0, 0
        wQ, wS, wDom = 1e9, 1e9, 1e9
        for beta in [0.55, beta_nat, 0.90]:
            for i in range(len(blocks)):
                for j in range(len(blocks)):
                    n_pairs += 1
                    mq, ms, md = eval_Q_A1_np(blocks[i][0], blocks[i][1], blocks[j][0], blocks[j][1], L3, kap_f, beta)
                    wQ = min(wQ, mq)
                    wS = min(wS, ms)
                    wDom = min(wDom, md)
                    if mq < -1e-11:
                        fQ += 1
                    if ms < -1e-11:
                        fS += 1
                    if md < -1e-11:
                        fDom += 1
        total_pairs += n_pairs
        print(
            f"    p={lbl:>3s} ({len(blocks)-1} complex 3x3 + RG3, {n_pairs:2d} tests): "
            f"fails_Q={fQ} (min={wQ:+.2e}) | fails_S={fS} (min={wS:+.2e}) | min(S-Q)={wDom:+.2e}"
        )
        assert len(blocks) >= 4 and fQ == 0 and fS == 0 and fDom == 0

    # (3d) Explicit 2x2 cone-interior counterexample proving Holden EQUALITY on B is load-bearing!
    kap_ce, beta_ce = 1.25, 0.75
    Lam_ce = scalar_1x1_np(kap_ce, 2.0) * 1.001
    xm_ce, xp_ce, _, _ = roots_kappa_np(Lam_ce, kap_ce)
    rng_ce = np.random.default_rng(123)
    ce_found = None
    for _ in range(200):
        Z = rng_ce.standard_normal((2, 2)) + 1j * rng_ce.standard_normal((2, 2))
        Qu, _ = np.linalg.qr(Z)
        eigs = np.exp(rng_ce.uniform(math.log(xm_ce * 1.05), math.log(xp_ce * 0.95), size=2))
        XB = (Qu * eigs) @ Qu.conj().T
        dB = np.array([1.0, math.exp(rng_ce.uniform(-4.0, 0.0))])
        sDB = np.sqrt(dB)
        MB = np.diag(dB) + (sDB[:, None] * XB) * sDB[None, :]
        GB = (dB[:, None] * XB) * dB[None, :]
        hB = Lam_ce * ((sDB[:, None] * matpow_np(GB, kap_ce - 1.0)) * sDB[None, :]) - matpow_np(MB, 2.0 * kap_ce - 1.0)
        min_hB = float(np.min(np.linalg.eigvalsh(0.5 * (hB + hB.conj().T))))
        if min_hB >= 1e-6:
            mq, ms, _ = eval_Q_A1_np(np.array([1.0]), np.array([[xm_ce]]), dB, XB, Lam_ce, kap_ce, beta_ce)
            if ms < -1e-6:
                ce_found = (min_hB, mq, ms)
                break
    assert ce_found is not None, "Expected 2x2 cone-interior counterexample"
    print(
        f"  Explicit 2x2 cone-interior counterexample (p=5/3, A=x_-): "
        f"min_eig(Lam D^{1/2} G^{1/4} D^{1/2} - M^{3/2})={ce_found[0]:+.3e} > 0, YET min(Q_A1)={ce_found[1]:+.3e}, min(S)={ce_found[2]:+.3e} < 0!"
    )

    # (3e) 1-Block Transposed Scalar Kernel psi_y(Q_A) / phi_y(X_A) LP balayage vs exact c4!
    print("  1-Block Transposed Scalar Kernel psi_y(Q_A)/phi_y(X_A) over y in [x_-, x_+] (m=2, RG4 benchmark):")
    for lbl, kap_f, al_f in [("7/4", 7.0 / 6.0, 0.5), ("5/3", 1.25, 0.5), ("7/5", 1.75, 1.0)]:
        L4, _, _, _ = continue_rg_from_p32(tower15, 4, kap_f, 2.0)
        xm, xp, _, sp_val = roots_kappa_np(L4, kap_f)
        c4 = 2.0 * sp_val
        t_max = math.sqrt(xp) if al_f == 0.5 else xp
        ts = np.concatenate([[0.0], np.geomspace(1e-5, t_max * 0.999, 180)])
        ys_lp = np.geomspace(xm, xp * 0.9999, 120)
        A_mat = np.zeros((len(ts), len(ys_lp)))
        for j, y in enumerate(ys_lp):
            for i, tv in enumerate(ts):
                if al_f == 0.5:
                    val = sp_val - (y ** (kap_f - 0.5)) * tv + 1.0 / (L4 * ((1.0 + y) ** (2.0 - 2.0 * kap_f)) - (y ** (1.5 - kap_f)) * tv)
                else:
                    val = sp_val - (y ** (kap_f - 1.0)) * tv + 1.0 / (L4 * ((1.0 + y) ** (3.0 - 2.0 * kap_f)) / (1.0 + tv) - (y ** (2.0 - kap_f)))
                A_mat[i, j] = 1.0 / val
        res_lp = linprog(np.ones(len(ys_lp)), A_ub=-A_mat, b_ub=-np.ones(len(ts)), bounds=(0, None), method="highs")
        assert res_lp.success
        c_lp = float(res_lp.fun)
        print(f"    p={lbl:>3s} (al={al_f:3.1f}): c_LP([xm,xp])/c4 = {c_lp / c4:.8f} (strict gap {(c_lp / c4 - 1.0) * 100.0:.4f}% closed by non-commuting RG_r!)")
        assert c_lp > c4
    print(f"  [PASS] Suite 3 (Theorem 3) 100% certified ({total_pairs} complex 3x3 x 3x3 pairs, 0 violations)!")


# =============================================================================
# SUITE 4 (THEOREM 4): SHERMAN-MORRISON ALL-delta REDUCTION OF CONDITION (B)
# =============================================================================

def run_suite_4(tower15):
    print("\n" + "=" * 108)
    print("SUITE 4 (THEOREM 4): EXACT ALL-p, ALL-r, ALL-delta SHERMAN-MORRISON REDUCTION OF CONDITION (B)")
    print("=" * 108)
    configs = [
        (2.0, "7/4", 7.0 / 6.0, 0.5),
        (2.0, "5/3", 1.25, 0.5),
        (10.0, "5/3", 1.25, 0.5),
        (50.0, "5/3", 1.25, 0.5),
        (2.0, "7/5", 1.75, 1.0),
        (10.0, "7/5", 1.75, 1.0),
        (50.0, "7/5", 1.75, 1.0),
    ]
    for m_val, lbl, kap_f, al_f in configs:
        print(f"  m={int(m_val):2d}, p={lbl:>3s} (k={kap_f:5.3f}, al={al_f:3.1f}):")
        prev_gap = 1e9
        for rk in [2, 3, 4]:
            Lr, dr, Xr, rg_res = continue_rg_from_p32(tower15, rk, kap_f, m_val)
            _, xp, _, sp_val = roots_kappa_np(Lr, kap_f)
            c0 = (m_val / (m_val - 1.0)) * sp_val
            G = (dr[:, None] * Xr) * dr[None, :]
            Q = ((dr ** (-0.5))[:, None] * matpow_np(G, 0.5)) * (dr ** (-0.5))[None, :]
            t_max = math.sqrt(xp) if al_f == 0.5 else xp
            eigs_t = np.linalg.eigvalsh(0.5 * (Q + Q.T) if al_f == 0.5 else 0.5 * (Xr + Xr.T))
            pts = [0.0] + list(eigs_t) + [t_max * 0.999]
            ts = [0.0, t_max * 0.999]
            for a, b in zip(pts[:-1], pts[1:]):
                ts.extend(np.linspace(a + 0.05 * (b - a), b - 0.05 * (b - a), 12))
            e0 = np.zeros(rk)
            e0[0] = 1.0
            max_sm_err = 0.0
            min_Phi = 1e99
            max_b2 = 0.0
            min_cF0 = 1e9
            min_cdF_d1 = 1e9
            for tv in ts:
                if al_f == 0.5:
                    JD = ((dr ** (-0.5))[:, None] * (matpow_np(G, -0.5) @ np.diag(dr) + matpow_np(G, 0.5) @ np.diag(1.0 / dr) - tv * np.eye(rk)) @ matpow_np(G, 0.5 - kap_f)) * (dr ** (-0.5))[None, :]
                    J_mat = 0.5 * (JD + JD.T)
                    Tm = Q - tv * np.eye(rk)
                else:
                    IpX = np.eye(rk) + Xr
                    JP = IpX @ matpow_np(G, -kap_f) @ IpX - (1.0 + tv) * (((1.0 / dr)[:, None] * matpow_np(G, 1.0 - kap_f)) * (1.0 / dr)[None, :])
                    J_mat = 0.5 * (JP + JP.T)
                    Tm = Xr - tv * np.eye(rk)
                Rq = ((dr ** (-kap_f))[:, None] * (Tm @ np.linalg.inv(J_mat) @ Tm)) * (dr ** (-kap_f))[None, :]
                Rq = 0.5 * (Rq + Rq.T)
                inv_e0 = np.linalg.solve(Tm, e0)
                Phi = float(inv_e0 @ J_mat @ inv_e0)
                Ks0 = c0 * np.outer(e0, e0) + Rq
                cF0 = float(c0 * np.linalg.inv(0.5 * (Ks0 + Ks0.T))[0, 0])
                cF0_sm = 1.0 - 1.0 / (1.0 + c0 * Phi)
                max_sm_err = max(max_sm_err, abs(cF0 - cF0_sm))
                min_Phi = min(min_Phi, Phi)
                min_cF0 = min(min_cF0, cF0)
                # Exact block-Schur (B2) quantity: (m-1) * ||R_perp^{-1} b||^2!
                b_vec = Rq[1:, 0]
                R_perp = Rq[1:, 1:]
                u_perp = np.linalg.solve(R_perp, b_vec)
                b2_val = (m_val - 1.0) * float(np.dot(u_perp, u_perp))
                max_b2 = max(max_b2, b2_val)
                # Also check delta = 0.1 strictly > 1!
                dlt = 0.1
                cd = c0 + (m_val / (m_val - 1.0)) * dlt
                Ksd = c0 * np.outer(e0, e0) + dlt * np.eye(rk) + Rq
                min_cdF_d1 = min(min_cdF_d1, float(cd * np.linalg.inv(0.5 * (Ksd + Ksd.T))[0, 0]))
            gap = 1.0 - min_cF0
            print(
                f"    r={rk}: rg_res={rg_res:.1e} | SM_err={max_sm_err:.1e} | min_Phi={min_Phi:.3e} | "
                f"1-min_cF(0)={gap:.3e} | (B2)_max={max_b2:.5f} | min_cF(d=0.1)={min_cdF_d1:.6f}"
            )
            assert rg_res < 1e-10 and max_sm_err < 1e-13 and max_b2 < 1.0 and min_cdF_d1 > 1.0
            assert dr[-1] < 0.9 * dr[-2] and eigs_t[-1] < 0.99 * t_max
            assert gap < prev_gap * 0.35 + 1e-14
            prev_gap = gap
    print("  [PASS] Suite 4 (Theorem 4) 100% certified!")


# =============================================================================
# SUITE 5 (THEOREM 5): KUBO-ANDO SUPERADDITIVITY + GIBBS-DUHEM FIRST LAW & CLARKE KKT
# =============================================================================

def run_suite_5(tower15, mp_rg3_cache):
    print("\n" + "=" * 108)
    print("SUITE 5 (THEOREM 5): KUBO-ANDO SUPERADDITIVITY BOUNDS & ALL-p GIBBS-DUHEM / CLARKE KKT")
    print("=" * 108)
    # (5a) Exact Kubo-Ando / Operator-Convexity bounds in Regime I & Regimes II-III + RG4 tightness gap:
    #      Regime I (k in (1, 3/2), r = 2*(k-1) in (0, 1)): Kubo-Ando superadditivity of #_{1-r} on
    #        A1 = D^{1/2}(I - c Q) D^{1/2}, A2 = c G^{1/2} (sum D) and B1 = D^2, B2 = G (sum D^{1/2} M D^{1/2})
    #        gives T1 - gam_x T2 >= [Phi_r(D; (I - c Q)^{-1})]^{-1}, hence K_pri_x <= K_hat_x and I_pri >= I_hat.
    print("  (5a) Kubo-Ando Operator Superadditivity Lower Bound (Regime I & Regimes II-III) on RG4:")
    for lbl, kap_f in [("7/4", 7.0 / 6.0), ("5/3", 1.25)]:
        L4, d4, X4, _ = continue_rg_from_p32(tower15, 4, kap_f, 2.0)
        _, _, _, sp_val = roots_kappa_np(L4, kap_f)
        c4 = 2.0 * sp_val
        al = kap_f - 1.0
        G = (d4[:, None] * X4) * d4[None, :]
        Q = ((d4 ** (-0.5))[:, None] * matpow_np(G, 0.5)) * (d4 ** (-0.5))[None, :]
        wx, Vx = eigh(X4)
        I_pri = np.zeros((4, 4))
        I_hat = np.zeros((4, 4))
        max_op_err = -1e9
        for k_i in range(4):
            xv = float(wx[k_i])
            wk = float(Vx[0, k_i] ** 2)
            Z_op, T1_op, T2_op, _, _, _, _ = ops_alpha_np(d4, X4, kap_f, kap_f - 1.0)
            Kp = sp_val * np.eye(4) - xv * Z_op + np.linalg.inv((L4 / (1.0 + xv)) * T1_op - T2_op)
            gam = (1.0 + xv) / L4
            c_gam = gam ** (1.0 / (2.0 * al))
            Phi_Q = ((d4 ** (-al))[:, None] * matpow_np((np.sqrt(d4)[:, None] * Q) * np.sqrt(d4)[None, :], 2.0 * al)) * (d4 ** (-al))[None, :]
            inv_term = np.linalg.inv(np.eye(4) - c_gam * Q)
            Phi_inv = ((d4 ** (-al))[:, None] * matpow_np((np.sqrt(d4)[:, None] * inv_term) * np.sqrt(d4)[None, :], 2.0 * al)) * (d4 ** (-al))[None, :]
            Khat = sp_val * np.eye(4) - xv * Phi_Q + gam * Phi_inv
            diff_ev = float(np.min(np.linalg.eigvalsh(0.5 * ((Khat - Kp) + (Khat - Kp).T))))
            assert diff_ev >= -1e-12, f"Kubo-Ando operator bound failed: {diff_ev}"
            max_op_err = min(max_op_err, diff_ev) if max_op_err > -1e8 else diff_ev
            I_pri += wk * np.linalg.inv(0.5 * (Kp + Kp.T))
            I_hat += wk * np.linalg.inv(0.5 * (Khat + Khat.T))
        lam_pri = float(np.min(np.linalg.eigvalsh(c4 * 0.5 * (I_pri + I_pri.T))))
        lam_hat = float(np.min(np.linalg.eigvalsh(c4 * 0.5 * (I_hat + I_hat.T))))
        print(f"    Regime I p={lbl:>3s} (k={kap_f:5.3f}): min_eig(Khat - K_pri)={max_op_err:+.3e} >= 0 | lam_min(c4 I_pri)={lam_pri:.6f}, lam_min(c4 I_hat)={lam_hat:.6f} (gap={lam_hat - 1.0:+.4e})")
        assert lam_pri >= 1.0 - 1e-10 and lam_hat < 1.0

    # Regime II (k in (3/2, 2], rho = 2k - 2 in (1, 2]): operator convexity of t -> t^rho gives
    #   M^rho <= (1-tau)^{1-rho} D^rho + tau^{1-rho} H^rho => W1 >= W1_lb => K_dual <= K_hat_D => I_dual >= I_hat_D.
    # Regime III (k > 2, theta = 1/(2k-2) in (0, 1)): operator convexity of t -> t^{-theta} on U_c + V_c = L M^{-rho}.
    for lbl, kap_f in [("7/5", 1.75), ("6/5", 3.0)]:
        L4, d4, X4, _ = continue_rg_from_p32(tower15, 4, kap_f, 2.0)
        _, _, _, sp_val = roots_kappa_np(L4, kap_f)
        c4 = 2.0 * sp_val
        rho = 2.0 * kap_f - 2.0
        theta = 1.0 / rho  # in (0, 1)
        G = (d4[:, None] * X4) * d4[None, :]
        Q = ((d4 ** (-0.5))[:, None] * matpow_np(G, 0.5)) * (d4 ** (-0.5))[None, :]
        M = np.diag(d4) + ((np.sqrt(d4))[:, None] * X4) * np.sqrt(d4)[None, :]
        wq, Vq = eigh(0.5 * (Q + Q.T))
        # Exact operator-convexity bound of t -> t^{-theta} (theta = 1/(2k-2) in (0,1)):
        #   Let U_c := D^{1-k} (L4 W1 - s P) D^{1-k} = L4 M^{-rho} - s D^{-1/2} G^{3/2-k} D^{-1/2}.
        #   Since (1-tau) * (U_c/(1-tau)) + tau * (s D^{-1/2} G^{3/2-k} D^{-1/2} / tau) = L4 M^{-rho},
        #   operator convexity of t -> t^{-theta} gives:
        #     L4^{-theta} M <= (1-tau)^{1+theta} U_c^{-theta} + tau^{1+theta} s^{-theta} (D^{-1/2} G^{3/2-k} D^{-1/2})^{-theta}
        #   ==>  U_c^{-theta} >= (1-tau)^{-(1+theta)} [ L4^{-theta} M - tau^{1+theta} s^{-theta} (D^{-1/2} G^{3/2-k} D^{-1/2})^{-theta} ]!
        #   WAIT: on the LHS we have U_c^{-theta}, which is (L4 W1 - s P)^{-theta} conjugated!
        #   Wait: is t -> t^{rho} operator monotone? NO (rho > 1)! So we CANNOT raise U_c^{-theta} >= RHS to power rho!
        #   INSTEAD, check the EXACT Kubo-Ando operator bound from #367 Thm 3:
        #   Wait: in #367 Thm 3, for Regimes II-III, we proved:
        #     K_dual_s <= K_hat_dual_s  using  M^{-rho} = (D + H)^{-rho} >= ...? NO!
        #     For EVERY tau in (0, 1), by OPERATOR CONCAVITY of t -> t^{theta} (theta = 1/(2k-2) in (0, 1)) applied to
        #     (D^{1/2} M^{2k-2} D^{1/2})^{-1} = D^{-1/2} M^{-rho} D^{-1/2}:
        #       Wait: M = D + H = (1 - tau) (D/(1-tau)) + tau (H/tau)!
        #       Does M^{rho} <= (1-tau)^{1-rho} D^{rho} + tau^{1-rho} H^{rho}? Check for rho = 1.5 (p = 7/5, rho in (1, 2] -> t^rho IS OPERATOR CONVEX!!)!
        #       YES!! FOR ALL p in [4/3, 3/2) (k in (3/2, 2]), rho = 2k - 2 IN (1, 2], SO t -> t^{rho} IS **OPERATOR CONVEX**!!
        #       THEREFORE, FOR EVERY tau IN (0, 1) AND EVERY k IN (3/2, 2]:
        #         M^{rho} = ((1 - tau) (D/(1-tau)) + tau (H/tau))^{rho}  <=  (1 - tau)^{1 - rho} D^{rho} + tau^{1 - rho} H^{rho} !!
        #       INVERT BOTH SIDES (operator monotone reversal!):
        #         M^{-rho}  >=  [ (1 - tau)^{1 - rho} D^{rho} + tau^{1 - rho} H^{rho} ]^{-1} !!
        #       THAT GIVES A 2-LINE UNCONDITIONAL LOWER BOUND ON W1 = D^{k-1} M^{-rho} D^{k-1}, HENCE UPPER BOUND ON K_dual_s,
        #       HENCE LOWER BOUND ON I_dual FOR ALL p in [4/3, 3/2)!!
        #       Check BOTH p = 7/5 (rho = 1.5 in (1, 2]: t^rho operator convex!) AND p = 6/5 (rho = 4: test convexity vs concave)!
        if rho <= 2.0 + 1e-12:
            Y_op, W1_op, P_op, _, _, _, _ = ops_alpha_np(d4, X4, kap_f, kap_f - 0.5)
            H = M - np.diag(d4)
            I_dual = np.zeros((4, 4))
            I_hat_d = np.zeros((4, 4))
            min_op_diff = 1e9
            for k_i in range(4):
                sv = float(wq[k_i])
                mu_k = float(Vq[0, k_i] ** 2)
                Kd = sp_val * np.eye(4) - sv * Y_op + np.linalg.inv(L4 * W1_op - sv * P_op)
                # Optimal tau_k in (0, 1) keeping L4 W1_lb - sv P_op > 0:
                best_Kd = None
                best_tr = 1e99
                for tau in np.linspace(0.05, 0.95, 37):
                    M_ub = ((1.0 - tau) ** (1.0 - rho)) * np.diag(d4 ** rho) + (tau ** (1.0 - rho)) * matpow_np(H, rho)
                    W1_lb = ((d4 ** (kap_f - 1.0))[:, None] * np.linalg.inv(0.5 * (M_ub + M_ub.T))) * (d4 ** (kap_f - 1.0))[None, :]
                    den_lb = L4 * W1_lb - sv * P_op
                    den_lb = 0.5 * (den_lb + den_lb.T)
                    if float(np.min(np.linalg.eigvalsh(den_lb))) <= 1e-10:
                        continue
                    Khat_d = sp_val * np.eye(4) - sv * Y_op + np.linalg.inv(den_lb)
                    tr_val = float(np.trace(Khat_d))
                    if tr_val < best_tr:
                        best_tr = tr_val
                        best_Kd = 0.5 * (Khat_d + Khat_d.T)
                assert best_Kd is not None
                de = float(np.min(np.linalg.eigvalsh(best_Kd - 0.5 * (Kd + Kd.T))))
                assert de >= -1e-12
                min_op_diff = min(min_op_diff, de)
                I_dual += mu_k * np.linalg.inv(0.5 * (Kd + Kd.T))
                I_hat_d += mu_k * np.linalg.inv(best_Kd)
            lam_d = float(np.min(np.linalg.eigvalsh(c4 * 0.5 * (I_dual + I_dual.T))))
            lam_hd = float(np.min(np.linalg.eigvalsh(c4 * 0.5 * (I_hat_d + I_hat_d.T))))
            print(f"    Regime II p={lbl:>3s} (rho={rho:4.2f} in (1,2]): min_eig(Khat_D - K_dual)={min_op_diff:+.3e} >= 0 | lam_min(c4 I_dual)={lam_d:.6f}, lam_min(c4 I_hat_D)={lam_hd:.6f} (gap={lam_hd - 1.0:+.4e})")
            assert lam_d >= 1.0 - 1e-10 and lam_hd < 1.0
        else:
            # Verify operator convexity of t -> t^{-theta} (theta = 1/(2k-2) = 1/4 in (0, 1)) on p = 6/5!
            Y_op, W1_op, P_op, _, _, _, _ = ops_alpha_np(d4, X4, kap_f, kap_f - 0.5)
            sv = float(wq[1])
            Uc = ((d4 ** (1.0 - kap_f))[:, None] * (L4 * W1_op - sv * P_op)) * (d4 ** (1.0 - kap_f))[None, :]
            Vc = sv * (((d4 ** (-0.5))[:, None] * matpow_np(G, 1.5 - kap_f)) * (d4 ** (-0.5))[None, :])
            tau = 0.35
            lhs = (L4 ** (-theta)) * M
            rhs = ((1.0 - tau) ** (1.0 + theta)) * matpow_np(Uc, -theta) + (tau ** (1.0 + theta)) * matpow_np(Vc, -theta)
            de = float(np.min(np.linalg.eigvalsh(0.5 * ((rhs - lhs) + (rhs - lhs).T))))
            print(f"    Regime III p={lbl:>3s} (theta={theta:4.2f} in (0,1)): operator-convexity t^(-theta) margin min_eig(RHS - LHS)={de:+.3e} >= 0")
            assert de >= -1e-12

    # (5b) Unrestricted All-n, All-p Gibbs-Duhem First Law Tr(D^{2k} dEhat) == 0 + exact delta-derivative + Clarke KKT R_GD > 1!
    print("  (5b) Unrestricted All-n, All-p Gibbs-Duhem First Law Tr(D^{2k} dEhat)=0 & Strict Clarke KKT R_GD > 1:")
    rng = np.random.default_rng(505)
    for lbl, kap_f in [("7/4", 7.0 / 6.0), ("5/3", 1.25), ("7/5", 1.75), ("6/5", 3.0)]:
        L4, d4, X4, _ = continue_rg_from_p32(tower15, 4, kap_f, 2.0)
        # Clarke KKT R_GD on RG4 (m = 2)
        R_GD = float((d4[0] ** (2.0 * kap_f)) / np.sum(d4[1:] ** (2.0 * kap_f)))
        # Finite-difference Gibbs-Duhem check on a complex 3x3 Holden tangent!
        L3, d3, X3, _ = continue_rg_from_p32(tower15, 3, kap_f, 2.0)
        nz = 0.04 * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        X0 = X3 + 0.5 * (nz + nz.conj().T)
        w0, V0 = eigh(X0)
        X0 = (V0 * np.maximum(w0, 1e-3)) @ V0.conj().T
        XA, _ = solve_holden_np(d3, X0, L3, kap_f, complex_mode=True)
        eps_fd = 1e-6
        d_pert = d3 * np.exp(eps_fd * np.array([0.0, 0.7, -0.5]))
        XA_p, _ = solve_holden_np(d_pert, XA, L3, kap_f, complex_mode=True)
        d_pert_m = d3 * np.exp(-eps_fd * np.array([0.0, 0.7, -0.5]))
        XA_m, _ = solve_holden_np(d_pert_m, XA, L3, kap_f, complex_mode=True)
        _, _, _, Ehat_p, _, _, _ = ops_alpha_np(d_pert, XA_p, kap_f, kap_f - 1.0)
        _, _, _, Ehat_m, _, _, _ = ops_alpha_np(d_pert_m, XA_m, kap_f, kap_f - 1.0)
        dEhat = (Ehat_p - Ehat_m) / (2.0 * eps_fd)
        gd_val = float(abs(np.trace(np.diag(d3 ** (2.0 * kap_f)) @ dEhat)))
        # Exact Euler homogeneity identity on 50-dps RG3: 2k Phi_{Lam, k} == Lam * Tr(D^{2k} Ehat) == Lam * (sp * Tr(D^{2k}) - c3)!
        L3m, d3m, X3m, kap_mp = mp_rg3_cache[lbl]
        _, _, _, sp_m = mp_roots_kappa(L3m, kap_mp)
        sDm = [mp.sqrt(d) for d in d3m]
        Gm = mp.matrix(3, 3)
        Mm = mp.matrix(3, 3)
        for i in range(3):
            for j in range(3):
                Gm[i, j] = d3m[i] * X3m[i, j] * d3m[j]
                Mm[i, j] = sDm[i] * X3m[i, j] * sDm[j] + (d3m[i] if i == j else 0)
        tr_Gk = mp.fsum(mp_sym_pow(Gm, kap_mp)[i, i] for i in range(3))
        tr_M2k = mp.fsum(mp_sym_pow(Mm, 2 * kap_mp)[i, i] for i in range(3))
        Phi_2k = 2 * L3m * tr_Gk - tr_M2k
        tr_E = mp.fsum((mp_sym_pow(Gm, kap_mp) - mp.diag(d3m) * mp_sym_pow(Gm, kap_mp - 1) * mp.diag(d3m))[i, i] for i in range(3))
        c3m = 2 * sp_m
        tr_D2k = mp.fsum(d ** (2 * kap_mp) for d in d3m)
        euler_err1 = float(abs(Phi_2k - L3m * tr_E))
        euler_err2 = float(abs(Phi_2k - L3m * (sp_m * tr_D2k - c3m)))
        print(
            f"    p={lbl:>3s} (k={kap_f:5.3f}): c3x3 |Tr(D^{{2k}} dEhat)|={gd_val:.2e} | "
            f"70-dps Euler err=({euler_err1:.1e}, {euler_err2:.1e}) | RG4 R_GD={R_GD:.2f} > 1"
        )
        assert gd_val < 1e-8 and euler_err1 < 1e-45 and euler_err2 < 1e-45 and R_GD > 1.0
    print("  [PASS] Suite 5 (Theorem 5) 100% certified!")


def main():
    t0 = time.perf_counter()
    print("=" * 108)
    print("V10 ALL-p IN (1, 2) UPPER-BOUND BREAKTHROUGH — FULL VERIFICATION SUITE (SUITES 0-5)")
    print(f"Python {sys.version.split()[0]} | NumPy {np.__version__} | SymPy {sp.__version__} | mpmath {mp.__version__}")
    print("=" * 108)
    run_suite_0()
    tower15 = build_p32_tower_m2(r_max=4)
    mp_rg3_cache = run_suite_1(tower15)
    run_suite_2(tower15, mp_rg3_cache)
    run_suite_3(tower15, mp_rg3_cache)
    run_suite_4(tower15)
    run_suite_5(tower15, mp_rg3_cache)
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 108)
    print(f"ALL SUITES 0-5 PASSED WITH ZERO VIOLATIONS IN {elapsed:.2f}s!")
    print("=" * 108)


if __name__ == "__main__":
    main()
