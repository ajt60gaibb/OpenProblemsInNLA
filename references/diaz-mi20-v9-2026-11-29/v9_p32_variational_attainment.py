#!/usr/bin/env python3
"""
Perspective 1 (/boost p=3/2): Direct Symmetric Variational Attainment,
Q-Lanczos Palais Slice Excised Brouwer Degree Invariance, 1-Square Schur
Complement at Reducible Boundaries, & O(r) Minimax Characterization.

Self-contained verification suite (stdlib + numpy/scipy/mpmath/sympy only).
Zero external file I/O; zero touches to frozen V1-V8 or peer V9 files.
"""

import itertools
import math
import time
import numpy as np
from scipy.optimize import brentq, root, least_squares, minimize
import mpmath as mp
import sympy as sp


# ==============================================================================
# SHARED UTILITIES: EXACT p=3/2 PARAMETERIZATION & HIGH-PRECISION RG SOLVER
# ==============================================================================

def lam_sig_from_a(a_val):
    """Exact Lam(a) = (1 + a^2)^2 / a and sig_+(a) = a * (a^2 - 1)."""
    return ((1.0 + a_val ** 2) ** 2) / a_val, a_val * (a_val ** 2 - 1.0)


def q_edge_from_a(a_val):
    """Exact V7 spectral lower edge q_e(a) = 1 / (a * (sqrt(a^2 + 1) + a)^2)."""
    return 1.0 / (a_val * (math.sqrt(a_val ** 2 + 1.0) + a_val) ** 2)


def get_qpm(lam_val):
    """Exact lower/upper roots q_- < 1/sqrt(3) < 1 < a = q_+ of (1 + q^2)^2 = Lam * q."""
    qm = brentq(lambda q: (1.0 + q ** 2) ** 2 - lam_val * q, 1e-14, 1.0 / math.sqrt(3.0), xtol=1e-15)
    qp = brentq(lambda q: (1.0 + q ** 2) ** 2 - lam_val * q, 1.0, max(2.0, lam_val ** (1.0 / 3.0) + 1.0), xtol=1e-15)
    return float(qm), float(qp)


def solve_rg_diag_cont(r, a_target, n_steps=25):
    """
    Solve the irreducible symmetric rank-r RG block (D = diag(1, d_1..d_{r-1}), Q)
    at top root a_target > 1 via exact rank ladder at Lam = 4.5 and smooth continuation.
    """
    if r == 1:
        lam_v, _ = lam_sig_from_a(a_target)
        qm, _ = get_qpm(lam_v)
        return np.array([1.0]), np.array([[qm]])

    _, a_base = get_qpm(4.5)
    _, d, q_mat = solve_rg_ladder(4.5, r)[-1]
    if abs(a_target - a_base) < 1e-12:
        return d, q_mat

    ac_list = list(np.geomspace(a_base, a_target, max(6, n_steps)))[1:]
    iu = np.triu_indices(r)
    for ac in ac_list:
        lc, sc = lam_sig_from_a(ac)
        sd = d[1:].copy()
        sq = np.maximum(np.abs(q_mat[iu]), 1e-16)
        x0 = np.concatenate([np.ones(r - 1), q_mat[iu] / sq])

        def res_fn(v_vec):
            dd = np.concatenate([[1.0], v_vec[:r - 1] * sd])
            qq = np.zeros((r, r), dtype=float)
            qq[iu] = v_vec[r - 1:] * sq
            qq = qq + np.triu(qq, 1).T
            d_mat = np.diag(dd)
            h_mat = qq @ d_mat @ qq
            m_mat = d_mat + h_mat
            r1 = m_mat @ m_mat - lc * d_mat @ qq @ d_mat
            f_mat = qq @ d_mat @ h_mat - d_mat @ qq @ d_mat
            out = [(f_mat[k, k] / (dd[k] ** 2) - sc) / sc for k in range(1, r)]
            for i in range(r):
                for j in range(i, r):
                    scale = lc * dd[i] * dd[j] * max(abs(q_mat[i, j]), 1e-14)
                    out.append(r1[i, j] / scale)
            return np.array(out, dtype=float)

        sol = root(res_fn, x0, method="hybr", tol=1e-14)
        assert float(np.max(np.abs(sol.fun))) < 1e-9, f"Continuation failed at r={r}, a={ac}"
        d = np.concatenate([[1.0], sol.x[:r - 1] * sd])
        q_mat = np.zeros((r, r), dtype=float)
        q_mat[iu] = sol.x[r - 1:] * sq
        q_mat = q_mat + np.triu(q_mat, 1).T

    assert float(np.linalg.eigvalsh(q_mat)[-1]) < a_target - 1e-5, f"Hit reducible boundary at r={r}, a={a_target}"
    return d, q_mat


def solve_rg_ladder(lam_val, r_max):
    """Build exact irreducible symmetric rank-r RG blocks for r = 1..r_max at fixed Lam."""
    qm, a_val = get_qpm(lam_val)
    sp_val = a_val * (a_val ** 2 - 1.0)
    out = [(1, np.array([1.0]), np.array([[qm]]))]

    def solve_k(rk, d_in, q_in):
        iu = np.triu_indices(rk)
        x0 = np.concatenate([np.log(d_in[1:]), q_in[iu]])

        def unpack(xv):
            dd = np.concatenate([[1.0], np.exp(xv[:rk - 1])])
            qq = np.zeros((rk, rk), dtype=float)
            qq[iu] = xv[rk - 1:]
            qq = qq + np.triu(qq, 1).T
            return dd, qq

        def res(xv):
            dd, qq = unpack(xv)
            d_mat = np.diag(dd)
            h_mat = qq @ d_mat @ qq
            r1 = (d_mat + h_mat) @ (d_mat + h_mat) - lam_val * d_mat @ qq @ d_mat
            f_mat = qq @ d_mat @ h_mat - d_mat @ qq @ d_mat
            w_mat = 1.0 / np.outer(dd, dd)
            r_diag = (np.diag(f_mat)[1:] - sp_val * (dd[1:] ** 2)) / (dd[1:] ** 2)
            return np.concatenate([(r1 * w_mat)[iu], r_diag])

        sol = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=8000)
        dd_s, qq_s = unpack(sol.x)
        assert float(np.max(np.abs(sol.fun))) < 1e-10, f"Ladder solve failed at r={rk}, Lam={lam_val}"
        return dd_s, qq_s

    dd, qq = solve_k(2, np.array([1.0, 0.7 * (qm / a_val) ** 1.5]), np.array([[qm, -0.1], [-0.1, 0.6 * a_val]]))
    out.append((2, dd, qq))
    for rk in range(3, r_max + 1):
        ratio = dd[-1] / dd[-2]
        d_new = dd[-1] * max(0.05, min(0.7, ratio * 0.9))
        ds_n = np.concatenate([dd, [d_new]])
        q_n = np.zeros((rk, rk), dtype=float)
        q_n[:rk - 1, :rk - 1] = qq
        q_n[rk - 1, rk - 1] = min(0.98 * a_val, qq[-1, -1] + 0.15 * (a_val - qq[-1, -1]) + 0.03)
        q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
        q_n[rk - 1, :rk - 1] = q_n[:rk - 1, rk - 1]
        dd, qq = solve_k(rk, ds_n, q_n)
        out.append((rk, dd, qq))
    return out


def to_q_lanczos(d_mat, q_mat):
    """
    Construct the UNIQUE orthogonal matrix U = 1 (+) U_perp in O(r-1) that transforms
    (D, Q) to the Q-Lanczos Palais slice Sigma_r (Q tridiagonal with strictly positive
    subdiagonals b_0, ..., b_{r-2} > 0).
    """
    r = q_mat.shape[0]
    basis = np.zeros((r, r), dtype=float)
    basis[0, 0] = 1.0
    for k in range(r - 1):
        w = q_mat @ basis[:, k]
        for j in range(k + 1):
            w = w - float(np.dot(w, basis[:, j])) * basis[:, j]
        nrm = float(np.linalg.norm(w))
        assert nrm > 1e-14, "e_0 not cyclic for Q"
        basis[:, k + 1] = w / nrm
    ql = basis.T @ q_mat @ basis
    dl = basis.T @ d_mat @ basis
    # Clean numerical sub-1e-15 noise off tridiagonal for exact slice membership
    for i in range(r):
        for j in range(i + 2, r):
            assert abs(ql[i, j]) < 1e-12
            ql[i, j] = 0.0
            ql[j, i] = 0.0
    for k in range(r - 1):
        assert ql[k, k + 1] > 0.0
    return dl, ql, basis


def grad_phi_dq(d_mat, q_mat, lam_val, sig_val):
    """
    Exact analytical matrix gradients (G_D, G_Q) of the pure degree-9 polynomial potential
    Phi_Lam(D_perp, Q) = (2*Lam/3) Tr((D Q)^3) - (1/3) Tr((D + Q D Q)^3) - (Lam*sig/3) Tr(D_perp^3).
    """
    h_mat = q_mat @ d_mat @ q_mat
    m_mat = d_mat + h_mat
    m2 = m_mat @ m_mat
    g_d = 2.0 * lam_val * (q_mat @ d_mat @ q_mat @ d_mat @ q_mat) - (m2 + q_mat @ m2 @ q_mat)
    g_d[1:, 1:] = g_d[1:, 1:] - lam_val * sig_val * (d_mat[1:, 1:] @ d_mat[1:, 1:])
    g_q = 2.0 * lam_val * (d_mat @ q_mat @ d_mat @ q_mat @ d_mat) - (m2 @ q_mat @ d_mat + d_mat @ q_mat @ m2)
    return g_d, g_q


def dgrad_phi_dq(d_mat, q_mat, dd_mat, dq_mat, lam_val, sig_val):
    """
    Exact analytical directional derivative (dG_D, dG_Q) of grad_phi_dq(D, Q)
    along tangent perturbation (dd_mat, dq_mat) — zero finite-difference error!
    """
    h_mat = q_mat @ d_mat @ q_mat
    dh_mat = dq_mat @ d_mat @ q_mat + q_mat @ dd_mat @ q_mat + q_mat @ d_mat @ dq_mat
    m_mat = d_mat + h_mat
    dm_mat = dd_mat + dh_mat
    m2 = m_mat @ m_mat
    dm2 = dm_mat @ m_mat + m_mat @ dm_mat
    d_qdqdq = dq_mat @ d_mat @ h_mat + q_mat @ dd_mat @ h_mat + q_mat @ d_mat @ dh_mat
    dg_d = 2.0 * lam_val * d_qdqdq - (dm2 + dq_mat @ m2 @ q_mat + q_mat @ dm2 @ q_mat + q_mat @ m2 @ dq_mat)
    dg_d[1:, 1:] = dg_d[1:, 1:] - lam_val * sig_val * (dd_mat[1:, 1:] @ d_mat[1:, 1:] + d_mat[1:, 1:] @ dd_mat[1:, 1:])
    b_mat = d_mat @ q_mat @ d_mat
    db_mat = dd_mat @ q_mat @ d_mat + d_mat @ dq_mat @ d_mat + d_mat @ q_mat @ dd_mat
    d_dqdqd = db_mat @ q_mat @ d_mat + b_mat @ dq_mat @ d_mat + b_mat @ q_mat @ dd_mat
    dg_q = 2.0 * lam_val * d_dqdqd - (
        dm2 @ q_mat @ d_mat + m2 @ dq_mat @ d_mat + m2 @ q_mat @ dd_mat
        + dd_mat @ q_mat @ m2 + d_mat @ dq_mat @ m2 + d_mat @ q_mat @ dm2
    )
    return dg_d, dg_q


# ==============================================================================
# SUITE 1: Q-LANCZOS PALAIS SLICE, EXCISED BROUWER DEGREE, & ALL-m CLOSURE
# ==============================================================================

def run_suite_1():
    print("=" * 88)
    print("SUITE 1: PURE-POLYNOMIAL Q-LANCZOS PALAIS SLICE, SYLVESTER INERTIA, & LARGE-LAM CLOSURE")
    print("=" * 88)

    # --- Suite 1A: Exact SymPy Q Certifications ---
    print("\n[Suite 1A] Exact SymPy Symbolic Certifications over Q:")

    # 1. Exact Sylvester factorization grad_Q Phi_Lam == -D^{1/2}(A Delta_tilde + Delta_tilde A)D^{1/2}
    # Equivalently, in matrix polynomial form: grad_Q Phi_Lam == -(R1 Q D + D Q R1) where R1 = M^2 - Lam D Q D!
    lam_s = sp.Symbol("Lam")
    for r_sym in (2, 3):
        d_syms = [sp.Integer(1)] + [sp.Symbol(f"d{k}") for k in range(1, r_sym)]
        # Use FULL symmetric D_perp (non-diagonal!) at r=3 to prove multiplicity-free validity!
        d_m = sp.zeros(r_sym, r_sym)
        d_m[0, 0] = sp.Integer(1)
        for i in range(1, r_sym):
            d_m[i, i] = d_syms[i]
            for j in range(i + 1, r_sym):
                s_ij = sp.Symbol(f"dp_{i}_{j}")
                d_m[i, j] = s_ij
                d_m[j, i] = s_ij
        q_m = sp.zeros(r_sym, r_sym)
        for i in range(r_sym):
            for j in range(i, r_sym):
                q_ij = sp.Symbol(f"q_{i}_{j}")
                q_m[i, j] = q_ij
                q_m[j, i] = q_ij
        m_m = d_m + q_m * d_m * q_m
        r1_m = m_m * m_m - lam_s * d_m * q_m * d_m
        g_q_direct = 2 * lam_s * (d_m * q_m * d_m * q_m * d_m) - (m_m * m_m * q_m * d_m + d_m * q_m * m_m * m_m)
        g_q_sylv = -(r1_m * q_m * d_m + d_m * q_m * r1_m)
        diff_q = sp.simplify(g_q_direct - g_q_sylv)
        assert diff_q == sp.zeros(r_sym, r_sym)
        # Also verify exact grad_D = Lam*(Q D Q D Q - D Q D) - (R1 + Q R1 Q) - Lam*sig*Dp^2!
        g_d_direct = 2 * lam_s * (q_m * d_m * q_m * d_m * q_m) - (m_m * m_m + q_m * m_m * m_m * q_m)
        g_d_fact = lam_s * (q_m * d_m * q_m * d_m * q_m - d_m * q_m * d_m) - (r1_m + q_m * r1_m * q_m)
        diff_d = sp.simplify(g_d_direct - g_d_fact)
        assert diff_d == sp.zeros(r_sym, r_sym)
    print("  1. Non-commuting Sylvester identities grad_Q Phi = -(R1 Q D + D Q R1) and")
    print("     grad_D Phi = Lam*F - (R1 + Q R1 Q) - Lam*sig*Dp^2 (r=2,3 full D_perp):  [EXACT Q == 0]")

    # 2. Exact symbolic transversality of Q-Lanczos slice Sigma_r for r = 2..5
    trans_ranks = []
    for r_sym in (2, 3, 4, 5):
        a_syms = [sp.Symbol(f"a_{i}") for i in range(r_sym)]
        b_syms = [sp.Symbol(f"b_{i}", positive=True) for i in range(r_sym - 1)]
        q_tri = sp.zeros(r_sym, r_sym)
        for i in range(r_sym):
            q_tri[i, i] = a_syms[i]
        for i in range(r_sym - 1):
            q_tri[i, i + 1] = b_syms[i]
            q_tri[i + 1, i] = b_syms[i]
        k_vars = []
        k_mat = sp.zeros(r_sym, r_sym)
        for i in range(1, r_sym):
            for j in range(i + 1, r_sym):
                kv = sp.Symbol(f"k_{i}_{j}")
                k_vars.append(kv)
                k_mat[i, j] = kv
                k_mat[j, i] = -kv
        comm = k_mat * q_tri - q_tri * k_mat
        eqs = [comm[i, j] for i in range(r_sym) for j in range(i + 2, r_sym)]
        dim_so = (r_sym - 1) * (r_sym - 2) // 2
        assert len(eqs) == dim_so
        if dim_so > 0:
            jac_k = sp.Matrix([[sp.diff(eq, kv) for kv in k_vars] for eq in eqs])
            det_k = sp.factor(jac_k.det())
            # Determinant must be +/- prod b_i^{r-2-i} (strictly nonzero for all b_i > 0!)
            expected_prod = sp.Integer(1)
            for idx_b in range(r_sym - 2):
                expected_prod *= b_syms[idx_b] ** (r_sym - 2 - idx_b)
            assert sp.simplify(det_k ** 2 - expected_prod ** 2) == 0
            trans_ranks.append((r_sym, dim_so, str(det_k)))
        else:
            trans_ranks.append((r_sym, 0, "1"))
    print("  2. Exact Q-Lanczos transversality det(K_perp -> [0 (+) K_perp, Q]_{j>=i+2}):")
    for r_sym, d_so, det_s in trans_ranks:
        print(f"     r={r_sym}: dim so(r-1)={d_so:2d}, exact det = {det_s} (nonzero for all b_i > 0!)")

    # 3. Exact SymPy certification of all 4 curve-geometry factorizations of #316 Step 2
    a_s, q_s = sp.symbols("a q", positive=True)
    lam_e = ((1 + a_s ** 2) ** 2) / a_s
    sig_e = a_s * (a_s ** 2 - 1)
    u_e = ((lam_e + sig_e) * q_s - q_s ** 2 - 1) / (2 * q_s ** 2)
    disc_e = ((lam_e + sig_e) * q_s - q_s ** 2 - 1) ** 2 - 4 * (q_s ** 2) * (lam_e * sig_e - sig_e * q_s + 1)
    l_poly = a_s * (2 * a_s ** 2 + 1) * q_s - 1
    q2_poly = 2 * (2 * a_s ** 2 + 1) * q_s / a_s - q_s ** 2 - 1 / (a_s ** 2)
    assert sp.simplify((u_e - a_s ** 2) - (a_s - q_s) * l_poly / (2 * a_s * q_s ** 2)) == 0
    assert sp.simplify((-disc_e) - ((a_s - q_s) ** 2) * q2_poly) == 0
    du_e = sp.diff(u_e, q_s)
    assert sp.simplify(-2 * a_s * (q_s ** 3) * du_e - ((2 * a_s ** 4 + a_s ** 2 + 1) * q_s - 2 * a_s)) == 0
    v_e = (a_s - q_s) * sp.sqrt(q2_poly) / (2 * q_s ** 2)
    dv_lhs = sp.simplify(-4 * (q_s ** 3) * sp.sqrt(q2_poly) * sp.diff(v_e, q_s))
    dv_rhs = 2 * (6 * a_s ** 4 + 3 * a_s ** 2 + 1) * q_s / (a_s ** 2) - 2 * (3 * a_s ** 2 + 1) * (q_s ** 2) / a_s - 4 / a_s
    assert sp.simplify(dv_lhs - dv_rhs) == 0
    print("  3. All 4 curve-geometry rational factorizations of #316 Step 2 (u-a^2, Q2, u', v'): [EXACT Q == 0]")

    # 4. Exact SymPy certification of bidiagonal V8 Thm 4(1) far-off-diagonal IFT convergence
    for r_sym in (2, 3, 4, 5):
        iz = sp.zeros(r_sym, r_sym)
        s_shift = sp.zeros(r_sym, r_sym)
        for k in range(r_sym):
            iz[k, k] = sp.Integer(k + 1)
            if k >= 1:
                iz[k, k - 1] = sp.Integer(k)
                s_shift[k, k - 1] = sp.Integer(1)
        w_inf = s_shift * iz.inv()
        for j in range(1, r_sym):
            for i in range(j):
                lhs_q = sp.Rational(math.factorial(j) ** 3, math.factorial(i) ** 3) * w_inf[j, i]
                # Exact match up to sign (-1)^{j-i-1} to V8 Eq. (4.3)
                rhs_q = ((-1) ** (j - i - 1)) * sp.Rational((j ** 2) * (math.factorial(j - 1) ** 3), math.factorial(i) ** 3)
                assert sp.simplify(lhs_q - rhs_q) == 0
    print("  4. Exact bidiagonal Stein-Lyapunov -> V8 Eq. (4.3) far-off-diagonal match (r=2..5): [EXACT Q == 0]")

    # --- Suite 1B: Q-Lanczos Palais Slice Numerical & Exact Sylvester Inertia Verification ---
    print("\n[Suite 1B] Q-Lanczos Palais Slice Sigma_r Verification & Exact Sylvester Inertia:")
    print(f"  {'Case':>12s} | {'r':>1s} | {'||grad_psi||':>12s} | {'||F_0,perp||':>12s} | {'min(b_k)':>9s} | {'Hess sym':>9s} | {'Inertia D-Q':>11s} | {'Inertia Sig':>11s} | {'min|eig|':>9s} | {'idx':>3s}")
    cases = [
        ("m=2 cont", 1.1027583306433794),
        ("Lam=4.5", get_qpm(4.5)[1]),
        ("a=2.0", 2.0),
    ]
    for label, a_v in cases:
        lam_v, sig_v = lam_sig_from_a(a_v)
        qe_v = q_edge_from_a(a_v)
        for rk in (2, 3, 4):
            dd, qq = solve_rg_diag_cont(rk, a_v)
            d_diag = np.diag(dd)
            dl, ql, _ = to_q_lanczos(d_diag, qq)
            g_d, g_q = grad_phi_dq(dl, ql, lam_v, sig_v)
            # Extract Sigma_r gradient vector
            iu_p = np.triu_indices(rk - 1)
            grad_sig = []
            for ii, jj in zip(*iu_p):
                grad_sig.append(g_d[ii + 1, jj + 1] if ii == jj else 2.0 * g_d[ii + 1, jj + 1])
            for ii in range(rk):
                grad_sig.append(g_q[ii, ii])
            for ii in range(rk - 1):
                grad_sig.append(2.0 * g_q[ii, ii + 1])
            grad_sig = np.array(grad_sig, dtype=float)
            nrm_g = float(np.linalg.norm(grad_sig))

            # Verify zero-fake-root F_{0, perp} = 0 and spectral enclosure in Omega_r(Lam)
            f_mat = ql @ dl @ ql @ dl @ ql - dl @ ql @ dl
            nrm_f0p = float(np.linalg.norm(f_mat[0, 1:]))
            e_q = np.linalg.eigvalsh(ql)
            e_dp = np.linalg.eigvalsh(dl[1:, 1:])
            min_b = float(np.min([ql[k, k + 1] for k in range(rk - 1)]))
            assert e_q[0] > qe_v and e_q[-1] < a_v
            assert e_dp[0] > 0.0 and e_dp[-1] < 1.0
            assert min_b > 0.0 and nrm_g < 1e-9 and nrm_f0p < 1e-10

            # Exact analytical Hessian on Slice 1 (D-diag, Q) via dgrad_phi_dq
            iu_r = np.triu_indices(rk)
            iu_r_pairs = list(zip(*iu_r))
            n_dq = (rk - 1) + len(iu_r_pairs)
            j_dq = np.zeros((n_dq, n_dq), dtype=float)
            for col in range(n_dq):
                dd_p = np.zeros((rk, rk), dtype=float)
                dq_p = np.zeros((rk, rk), dtype=float)
                if col < rk - 1:
                    dd_p[col + 1, col + 1] = 1.0
                else:
                    ii, jj = iu_r_pairs[col - (rk - 1)]
                    dq_p[ii, jj] = 1.0
                    dq_p[jj, ii] = 1.0
                dg_d, dg_q = dgrad_phi_dq(d_diag, qq, dd_p, dq_p, lam_v, sig_v)
                out_v = [dg_d[k, k] for k in range(1, rk)]
                for ii, jj in iu_r_pairs:
                    out_v.append(dg_q[ii, jj] if ii == jj else 2.0 * dg_q[ii, jj])
                j_dq[:, col] = out_v
            e_dq = np.linalg.eigvalsh(0.5 * (j_dq + j_dq.T))
            in_dq = (int(np.sum(e_dq > 0.0)), int(np.sum(e_dq < 0.0)))

            # Exact analytical Hessian on Slice 2 (Q-Lanczos Sigma_r) via dgrad_phi_dq
            iu_p_pairs = list(zip(*iu_p))
            n_dp = len(iu_p_pairs)
            n_sig = n_dp + rk + (rk - 1)
            j_sig = np.zeros((n_sig, n_sig), dtype=float)
            for col in range(n_sig):
                dd_p = np.zeros((rk, rk), dtype=float)
                dq_p = np.zeros((rk, rk), dtype=float)
                if col < n_dp:
                    ii, jj = iu_p_pairs[col]
                    dd_p[ii + 1, jj + 1] = 1.0
                    dd_p[jj + 1, ii + 1] = 1.0
                elif col < n_dp + rk:
                    ii = col - n_dp
                    dq_p[ii, ii] = 1.0
                else:
                    ii = col - n_dp - rk
                    dq_p[ii, ii + 1] = 1.0
                    dq_p[ii + 1, ii] = 1.0
                dg_d, dg_q = dgrad_phi_dq(dl, ql, dd_p, dq_p, lam_v, sig_v)
                out_v = []
                for ii, jj in iu_p_pairs:
                    out_v.append(dg_d[ii + 1, jj + 1] if ii == jj else 2.0 * dg_d[ii + 1, jj + 1])
                for ii in range(rk):
                    out_v.append(dg_q[ii, ii])
                for ii in range(rk - 1):
                    out_v.append(2.0 * dg_q[ii, ii + 1])
                j_sig[:, col] = out_v
            sym_err = float(np.max(np.abs(j_sig - j_sig.T)))
            e_sig = np.linalg.eigvalsh(0.5 * (j_sig + j_sig.T))
            in_sig = (int(np.sum(e_sig > 0.0)), int(np.sum(e_sig < 0.0)))
            min_ev = float(np.min(np.abs(e_sig)))
            exp_in = (2 * rk - 1, rk * (rk - 1) // 2)
            assert sym_err < 1e-11 and in_dq == exp_in and in_sig == exp_in, (
                f"Inertia/sym mismatch: sym={sym_err}, {in_dq}, {in_sig} vs {exp_in}"
            )
            idx_sign = -1 if (in_sig[1] % 2 == 1) else 1
            print(f"  {label:>12s} | {rk:>1d} | {nrm_g:12.3e} | {nrm_f0p:12.3e} | {min_b:9.5f} | {sym_err:9.2e} | {str(in_dq):>11s} | {str(in_sig):>11s} | {min_ev:9.2e} | {idx_sign:+3d}")

    # --- Suite 1C: #316 Effective Curve-Geometry Grid Audit & Exact r=2 Desert Proof ---
    print("\n[Suite 1C] #316 Step 2 Worst-Case Grid Audit (a in [2, 1000]) & Exact r=2 Desert Verification:")
    min_l = 1e9
    min_q2 = 1e9
    max_q2 = 0.0
    min_du = 1e9
    min_dv = 1e9
    max_dv = 0.0
    max_r1 = 0.0
    max_r2 = 0.0
    for av in np.geomspace(2.0, 1000.0, 60):
        lv, _ = lam_sig_from_a(av)
        for qv in np.geomspace(10.0 / lv, av * (1.0 - 1e-8), 160):
            l_v = av * (2.0 * av ** 2 + 1.0) * qv - 1.0
            q2_v = 2.0 * (2.0 * av ** 2 + 1.0) * qv / av - qv ** 2 - 1.0 / (av ** 2)
            du_v = (2.0 * av ** 4 + av ** 2 + 1.0) * qv - 2.0 * av
            dv_v = (
                2.0 * (6.0 * av ** 4 + 3.0 * av ** 2 + 1.0) * qv / (av ** 2)
                - 2.0 * (3.0 * av ** 2 + 1.0) * (qv ** 2) / av
                - 4.0 / av
            )
            min_l = min(min_l, l_v / ((av ** 3) * qv))
            min_q2 = min(min_q2, q2_v / (av * qv))
            max_q2 = max(max_q2, q2_v / (av * qv))
            min_du = min(min_du, du_v / ((av ** 4) * qv))
            min_dv = min(min_dv, dv_v / ((av ** 2) * qv))
            max_dv = max(max_dv, dv_v / ((av ** 2) * qv))
            r1_v = (av * math.sqrt(q2_v) / l_v) * math.sqrt(lv * qv)
            r2_v = ((dv_v / (4.0 * (qv ** 3) * math.sqrt(q2_v))) / (du_v / (2.0 * av * (qv ** 3)))) * math.sqrt(lv * qv)
            max_r1 = max(max_r1, r1_v)
            max_r2 = max(max_r2, r2_v)
    assert min_l > 1.5 and min_q2 > 2.0 and max_q2 < 4.5
    assert min_du > 1.5 and min_dv > 0.0 and max_dv < 14.0
    assert max_r1 < 2.0 and max_r2 < 5.0
    print(f"  min L/(a^3 q)            = {min_l:.4f} (> 1.5; analytic >= 59/32 = 1.8438)")
    print(f"  Q2/(a q) range           = [{min_q2:.4f}, {max_q2:.4f}] (in (2, 4.5); analytic (91/32, 4.5))")
    print(f"  min (-2aq^3 u')/(a^4 q)  = {min_du:.4f} (> 1.5; analytic >= 27/16 = 1.6875)")
    print(f"  (-4q^3 sqrt(Q2) v')/a^2q = [{min_dv:.4f}, {max_dv:.4f}] (in (0, 14); analytic (43/8, 13.625))")
    print(f"  max sqrt(Lam*q)*v/(u-a^2)= {max_r1:.4f} (< 2.0; analytic < 5*sqrt(2)/4 = 1.7678)")
    print(f"  max sqrt(Lam*q)*(v'/u')  = {max_r2:.4f} (< 5.0; analytic < 35/(6*sqrt(2)) = 4.1248)")

    # Exact r=2 desert exclusion at a = 20 (Lam = 8040.05): LHS - RHS of Holden (1,1)/d^2
    a20 = 20.0
    lam20, sig20 = lam_sig_from_a(a20)
    a1_desert = np.geomspace(5.2 / lam20, a20 - 1e-4, 40)
    max_desert_diff = -1e99
    min_desert_diff = 1e99
    for a1_v in a1_desert:
        a0_g = 1.0 / lam20
        d_g = 1.0 / (lam20 ** 2)
        x_g = max(1e-12, (sig20 - a1_v ** 3 + a1_v) / (lam20 + 2.0 * a1_v))
        b0_g = math.sqrt(x_g * d_g)

        def f3_r2(lv_vec):
            a0_c, b0_c, d_c = np.exp(lv_vec)
            e1 = ((1.0 + a0_c ** 2 + d_c * b0_c ** 2 + d_c + b0_c ** 2 + d_c * a1_v ** 2) * (a0_c + d_c * a1_v) - lam20 * d_c) / (lam20 * d_c)
            e2 = (a0_c * b0_c ** 2 + 2.0 * b0_c ** 2 * d_c * a1_v + (d_c ** 2) * (a1_v ** 3 - a1_v - sig20)) / (sig20 * d_c ** 2)
            e3 = (a0_c ** 2 + d_c * (b0_c ** 2 + a0_c * a1_v + d_c * a1_v ** 2) - d_c) / d_c
            return [e1, e2, e3]

        sol_r2 = root(f3_r2, np.log([a0_g, b0_g, d_g]), tol=1e-13)
        assert float(np.max(np.abs(sol_r2.fun))) < 1e-10
        a0_c, b0_c, d_c = np.exp(sol_r2.x)
        lhs_r2 = ((b0_c ** 2) / (d_c ** 2)) * ((a0_c + d_c * a1_v) ** 2) + ((1.0 + (b0_c ** 2) / d_c + a1_v ** 2) ** 2)
        diff_r2 = lhs_r2 - lam20 * a1_v
        max_desert_diff = max(max_desert_diff, diff_r2)
        min_desert_diff = min(min_desert_diff, diff_r2)
    assert max_desert_diff < 0.0
    print(f"  r=2 desert scan (a=20, 40 log-spaced a1 in [5.2/Lam, a-1e-4]): LHS-RHS in [{min_desert_diff:.3e}, {max_desert_diff:.3e}] < 0!")


# ==============================================================================
# SUITE 2: DIRECT SYMMETRIC VARIATIONAL ATTAINMENT & EXACT ENVELOPE LAW
# ==============================================================================

def kubo_ando_ratio_p32(d_vec, s_mat, a_sig, m_val):
    """
    Evaluate the exact infinite m-ary tree Kubo-Ando lower-bound functional
      J_m(D, S; sig) = [a_sig^3 + ((m-1)/(1-rho)) Tr(S^3)]
                     / [a_sig^{3/2} + ((m-1)/(1-rho)) Tr((D^{1/2} S D^{1/2})^{3/2})]
    and its p = 3/2 root J_m^{2/3} <= C_{3/2}^R(m).
    """
    d12 = np.diag(d_vec ** 0.5)
    g_mat = d12 @ s_mat @ d12
    g_mat = 0.5 * (g_mat + g_mat.T)
    eg = np.linalg.eigvalsh(g_mat)
    assert eg[0] > -1e-13
    es = np.linalg.eigvalsh(0.5 * (s_mat + s_mat.T))
    assert es[0] > -1e-13
    rho_v = float((m_val - 1) * np.sum(d_vec[1:] ** 3))
    assert 0.0 <= rho_v < 1.0
    wt = float(m_val - 1) / (1.0 - rho_v)
    num = (a_sig ** 3) + wt * float(np.sum(np.maximum(es, 0.0) ** 3))
    den = (a_sig ** 1.5) + wt * float(np.sum(np.maximum(eg, 0.0) ** 1.5))
    j_val = num / den
    return j_val, j_val ** (2.0 / 3.0)


def run_suite_2():
    print("\n" + "=" * 88)
    print("SUITE 2: INEQUALITY-ONLY TREE LOWER BOUND, LOWNER-HEINZ ENCLOSURE, & EXACT ENVELOPE LAW")
    print("=" * 88)

    # --- Suite 2A: Inequality-Only Tree Lower Bound & 3-Line Lowner-Heinz S <= a_sig D ---
    print("\n[Suite 2A] 4-Line Inequality-Only Tree Lower Bound & 3-Line Lowner-Heinz S <= a_sig D:")
    print(f"  {'m':>2s} | {'r':>1s} | {'a_r':>9s} | {'rho_r':>10s} | {'sig / Jensen':>12s} | {'max_eig(S/D)':>12s} | {'a_sig':>9s} | {'J(D,S)^(2/3)':>12s} | {'C_RG(r)':>12s}")
    m_anchors = [
        (2, 1.1027583306433794),
        (3, 1.1718334000000000),
        (5, 1.2689451000000000),
        (10, 1.4198041000000000),
    ]
    for m_val, a_est in m_anchors:
        # Find exact a_r(m) for r=3 where T_3(a) = (m/(m-1)) * sig_+(a)
        for rk in (2, 3, 4):
            def t_excess(a_v):
                _, sv = lam_sig_from_a(a_v)
                dd, qq = solve_rg_diag_cont(rk, a_v, n_steps=20)
                dm = np.diag(dd)
                fm = qq @ dm @ qq @ dm @ qq - dm @ qq @ dm
                tr = sv - fm[0, 0]
                return tr - (float(m_val) / float(m_val - 1)) * sv

            a_r = brentq(t_excess, max(1.02, a_est - 0.05), a_est + 0.05, xtol=1e-12)
            lam_r, sig_r = lam_sig_from_a(a_r)
            dd, qq = solve_rg_diag_cont(rk, a_r, n_steps=20)
            dm = np.diag(dd)
            d12 = np.diag(dd ** 0.5)
            s_mat = d12 @ qq @ d12  # P = D^{1/2} Q D^{1/2}
            rho_r = float((m_val - 1) * np.sum(dd[1:] ** 3))
            jensen_lim = 2.0 * float(m_val - 1) / (3.0 * math.sqrt(3.0))
            assert rho_r < 1.0 and sig_r < jensen_lim
            # Check exact PSD inequality S^3 - D S D <= sig * diag(-1/(m-1), d_1^3, ...)
            rhs_mat = sig_r * np.diag(np.concatenate([[-1.0 / (m_val - 1)], dd[1:] ** 3]))
            slack = rhs_mat - (s_mat @ s_mat @ s_mat - dm @ s_mat @ dm)
            assert float(np.linalg.eigvalsh(0.5 * (slack + slack.T))[0]) > -1e-11
            # Check Lowner-Heinz S <= a_sig D (i.e. max eig of D^{-1/2} S D^{-1/2} = Q <= a_r!)
            max_sd = float(np.linalg.eigvalsh(qq)[-1])
            assert max_sd < a_r
            j_val, c_lb = kubo_ando_ratio_p32(dd, s_mat, a_r, m_val)
            c_rg = (lam_r / 4.0) ** (1.0 / 3.0)
            assert abs(c_lb - c_rg) < 1e-11 and j_val <= a_r ** 1.5 + 1e-12
            if rk == 3 or (m_val == 2):
                print(f"  {m_val:2d} | {rk:1d} | {a_r:9.6f} | {rho_r:10.3e} | {sig_r / jensen_lim:12.6f} | {max_sd:12.8f} | {a_r:9.6f} | {c_lb:12.9f} | {c_rg:12.9f}")

    # Strict-inequality non-RG test at m=2, r=3 (S^3 - D S D strictly < RHS, NO Holden equality!)
    a_m2 = 1.1027583306433794
    _, sig_m2 = lam_sig_from_a(a_m2)
    d3, q3 = solve_rg_diag_cont(3, a_m2, n_steps=20)
    d3m = np.diag(d3)
    s3_rg = np.diag(d3 ** 0.5) @ q3 @ np.diag(d3 ** 0.5)
    # Perturb S_pert = (1 - 2e-3) * S_rg + 1e-4 * diag(0, d1, d2) -> strict PSD slack!
    s3_pert = 0.998 * s3_rg + 1e-4 * np.diag([0.0, d3[1], d3[2]])
    # Find largest feasible sig_pert for S_pert^3 - D S_pert D <= sig_pert * diag(-1, d1^3, d2^3)
    diff_pert = s3_pert @ s3_pert @ s3_pert - d3m @ s3_pert @ d3m
    # Choose sig_pert slightly smaller than sig_m2 so slack is strictly positive definite!
    sig_pert = 0.990 * sig_m2
    rhs_pert = sig_pert * np.diag([-1.0, d3[1] ** 3, d3[2] ** 3])
    min_slack = float(np.linalg.eigvalsh(0.5 * ((rhs_pert - diff_pert) + (rhs_pert - diff_pert).T))[0])
    assert min_slack > 0.0
    a_sig_p = brentq(lambda t: t ** 3 - t - sig_pert, 1.0, 2.0, xtol=1e-15)
    d3_inv12 = np.diag(d3 ** (-0.5))
    max_sd_p = float(np.linalg.eigvalsh(d3_inv12 @ s3_pert @ d3_inv12)[-1])
    j_p, c_p = kubo_ando_ratio_p32(d3, s3_pert, a_sig_p, 2)
    assert max_sd_p < a_sig_p and j_p < a_sig_p ** 1.5 and c_p > 1.035
    print(f"  Strict-inequality non-RG block (m=2, r=3): min_eig(slack) = {min_slack:+.3e} > 0,")
    print(f"    lam_max(D^-1/2 S D^-1/2) = {max_sd_p:.6f} < a_sig = {a_sig_p:.6f}, C_LB = {c_p:.9f} > 1.035!")

    # --- Suite 2B: Exact All-r Envelope Law dT = sum d_k^3 dphi_k on R1 = 0 & 1-Square UB ---
    print("\n[Suite 2B] Exact All-r Envelope Law dT = sum_{k=1}^{r-1} d_k^3 dphi_k on R1 = 0 & 1-Square PSD:")
    a_env = 1.25
    lam_env, sig_env = lam_sig_from_a(a_env)
    print(f"  {'r':>1s} | {'max|phi_k|':>10s} | {'dT (FD)':>14s} | {'sum(d^3 dphi)':>14s} | {'rel_err':>9s} | {'min_eig(K-Te0e0^T)':>18s}")
    for rk in (2, 3, 4):
        d_rg, q_rg = solve_rg_diag_cont(rk, a_env, n_steps=20)
        iu_r = np.triu_indices(rk)

        def solve_q_on_r1(dd_vec, q_init):
            sq = np.maximum(np.abs(q_init[iu_r]), 1e-12)

            def r1_fn(qv):
                qq_c = np.zeros((rk, rk), dtype=float)
                qq_c[iu_r] = qv * sq
                qq_c = qq_c + np.triu(qq_c, 1).T
                dm = np.diag(dd_vec)
                hm = qq_c @ dm @ qq_c
                r1 = (dm + hm) @ (dm + hm) - lam_env * dm @ qq_c @ dm
                return np.array([r1[i, j] / (lam_env * dd_vec[i] * dd_vec[j]) for i, j in zip(*iu_r)], dtype=float)

            sol_q = root(r1_fn, q_init[iu_r] / sq, method="hybr", tol=1e-14)
            assert float(np.max(np.abs(sol_q.fun))) < 1e-11
            qq_c = np.zeros((rk, rk), dtype=float)
            qq_c[iu_r] = sol_q.x * sq
            qq_c = qq_c + np.triu(qq_c, 1).T
            dm = np.diag(dd_vec)
            fm = qq_c @ dm @ qq_c @ dm @ qq_c - dm @ qq_c @ dm
            t_c = sig_env - fm[0, 0]
            phi_c = np.array([fm[k, k] / (dd_vec[k] ** 2) - sig_env for k in range(1, rk)], dtype=float)
            return qq_c, t_c, phi_c

        # Solve for a strictly feasible non-RG point in H_r(Lam) with phi_k = -0.02 * k / rk < 0
        target_phi = np.array([-0.02 * float(k) / float(rk) for k in range(1, rk)], dtype=float)
        sd_e = d_rg[1:].copy()
        sq_e = np.maximum(np.abs(q_rg[iu_r]), 1e-12)

        def feas_fn(vv):
            dd_c = np.concatenate([[1.0], vv[:rk - 1] * sd_e])
            qq_c = np.zeros((rk, rk), dtype=float)
            qq_c[iu_r] = vv[rk - 1:] * sq_e
            qq_c = qq_c + np.triu(qq_c, 1).T
            dm = np.diag(dd_c)
            hm = qq_c @ dm @ qq_c
            r1 = (dm + hm) @ (dm + hm) - lam_env * dm @ qq_c @ dm
            fm = qq_c @ dm @ hm - dm @ qq_c @ dm
            out_e = [fm[k, k] / (dd_c[k] ** 2) - sig_env - target_phi[k - 1] for k in range(1, rk)]
            for i, j in zip(*iu_r):
                out_e.append(r1[i, j] / (lam_env * dd_c[i] * dd_c[j]))
            return np.array(out_e, dtype=float)

        sol_f = root(feas_fn, np.concatenate([np.ones(rk - 1), q_rg[iu_r] / sq_e]), method="hybr", tol=1e-14)
        assert float(np.max(np.abs(sol_f.fun))) < 1e-11
        d_feas = np.concatenate([[1.0], sol_f.x[:rk - 1] * sd_e])
        q_f = np.zeros((rk, rk), dtype=float)
        q_f[iu_r] = sol_f.x[rk - 1:] * sq_e
        q_f = q_f + np.triu(q_f, 1).T
        q_f, t_f, phi_f = solve_q_on_r1(d_feas, q_f)
        assert np.all(phi_f < -1e-4)
        # Verify exact all-r envelope law dT = sum_{k=1}^{r-1} d_k^3 dphi_k at this non-RG point!
        eps_fd = 1e-6
        dir_vec = np.concatenate([[0.0], (0.4 * ((-1.0) ** np.arange(1, rk))) * d_feas[1:]])
        _, t_p, phi_p = solve_q_on_r1(d_feas + eps_fd * dir_vec, q_f)
        _, t_m, phi_m = solve_q_on_r1(d_feas - eps_fd * dir_vec, q_f)
        dt_fd = (t_p - t_m) / (2.0 * eps_fd)
        dphi_fd = (phi_p - phi_m) / (2.0 * eps_fd)
        rhs_env = float(np.sum((d_feas[1:] ** 3) * dphi_fd))
        rel_e = abs(dt_fd - rhs_env) / max(abs(dt_fd), 1e-15)
        assert rel_e < 1e-6

        # Verify 1-square PSD K_{Lam, x}(Q_f) - T_f e0 e0^T >= 0 on this strict H_r(Lam) point!
        min_k_eig = 1e9
        e0e0 = np.zeros((rk, rk), dtype=float)
        e0e0[0, 0] = 1.0
        for x_test in (0.0, 0.3 * a_env ** 2, 0.8 * a_env ** 2, 0.99 * a_env ** 2):
            k_mat = (
                sig_env * np.eye(rk)
                - x_test * q_f
                + (1.0 + x_test) * np.linalg.inv(lam_env * np.eye(rk) - (1.0 + x_test) * q_f)
                - t_f * e0e0
            )
            min_k_eig = min(min_k_eig, float(np.linalg.eigvalsh(0.5 * (k_mat + k_mat.T))[0]))
        assert min_k_eig > -1e-12
        print(f"  {rk:1d} | {float(np.max(np.abs(phi_f))):10.4e} | {dt_fd:+14.6e} | {rhs_env:+14.6e} | {rel_e:9.2e} | {min_k_eig:+18.4e}")


# ==============================================================================
# SUITE 3: 6-LINE 1-SQUARE SCHUR COMPLEMENT AT d_* & O(r) MINIMAX OF Phi_Lam
# ==============================================================================

def run_suite_3():
    print("\n" + "=" * 88)
    print("SUITE 3: 6-LINE 1-SQUARE SCHUR COMPLEMENT AT d_*^(r) & O(r) MINIMAX CHARACTERIZATION")
    print("=" * 88)

    # --- Suite 3A: 6-Line 1-Square Schur Complement Across r=1..6 and Exact Crossing ---
    print("\n[Suite 3A] Exact 6-Line Non-Perturbative 1-Square Schur Complement at d_*^(r) (Lam = 4.5):")
    lam_v = 4.5
    _, a_v = get_qpm(lam_v)
    sp_v = a_v * (a_v ** 2 - 1.0)
    rgs = solve_rg_ladder(lam_v, r_max=6)
    print(f"  {'r':>1s} | {'d_*^(r)':>12s} | {'min_sv(L)':>10s} | {'phi_1 (Schur)':>14s} | {'c_r u0^2/(1-gX)':>15s} | {'c_r y0^2/(1-gQ)':>15s} | {'max_rel_err':>11s}")
    for rk, dd, qq in rgs:
        dm = np.diag(dd)
        hm = qq @ dm @ qq
        mm = dm + hm
        fm = qq @ dm @ hm - dm @ qq @ dm
        c_r = sp_v - fm[0, 0]
        qs, uq = np.linalg.eigh(qq)
        mu = uq[0, :] ** 2
        x_mat = np.diag(dd ** (-0.5)) @ hm @ np.diag(dd ** (-0.5))
        xs, ux = np.linalg.eigh(0.5 * (x_mat + x_mat.T))
        nu = ux[0, :] ** 2
        g_x_a2 = float(c_r * np.sum(mu / (sp_v - qs * (a_v ** 2) + (1.0 + a_v ** 2) / (lam_v - (1.0 + a_v ** 2) * qs))))
        g_q_a = float(c_r * np.sum(nu / (sp_v - a_v * xs + (1.0 + xs) / (lam_v - (1.0 + xs) * a_v))))
        d_star = float(((1.0 - g_x_a2) * (1.0 - g_q_a)) ** (1.0 / 3.0))
        # Exact product invariant d_* = prod (q_i / a)^{3/2}
        d_star_prod = float(np.prod((qs / a_v) ** 1.5))
        assert abs(d_star - d_star_prod) / d_star < 1e-10
        l_mat = (mm + (1.0 + a_v ** 2) * d_star * np.eye(rk)) @ (qq @ dm + a_v * d_star * np.eye(rk)) - lam_v * d_star * dm
        _, sv, vt = np.linalg.svd(l_mat)
        v_null = vt[-1, :]
        w_vec = (qq @ dm + a_v * d_star * np.eye(rk)) @ v_null
        phi_1 = float(v_null @ dm @ qq @ dm @ v_null - (a_v / (1.0 + a_v ** 2)) * float(w_vec @ w_vec)) / (d_star ** 2)
        u_vec = np.linalg.solve(qq - a_v * np.eye(rk), v_null)
        y_vec = np.linalg.solve(x_mat - (a_v ** 2) * np.eye(rk), (dd ** (-0.5)) * w_vec / math.sqrt(d_star))
        rhs_x = float(c_r * (u_vec[0] ** 2) / (1.0 - g_x_a2))
        rhs_q = float(c_r * (y_vec[0] ** 2) / (1.0 - g_q_a))
        rel_err = max(abs(phi_1 - rhs_x), abs(phi_1 - rhs_q)) / abs(phi_1)
        assert rel_err < 1e-9 and phi_1 > 0.0
        print(f"  {rk:1d} | {d_star:12.6e} | {sv[-1]:10.2e} | {phi_1:14.6e} | {rhs_x:15.6e} | {rhs_q:15.6e} | {rel_err:11.2e}")

    # Direct O(eps^2) null-residual verification of R(eps) z(eps) at r=3, Lam=4.5
    rk3, dd3, qq3 = rgs[2]
    dm3 = np.diag(dd3)
    mm3 = dm3 + qq3 @ dm3 @ qq3
    qs3 = np.linalg.eigvalsh(qq3)
    d_st3 = float(np.prod((qs3 / a_v) ** 1.5))
    l3 = (mm3 + (1.0 + a_v ** 2) * d_st3 * np.eye(rk3)) @ (qq3 @ dm3 + a_v * d_st3 * np.eye(rk3)) - lam_v * d_st3 * dm3
    _, _, vt3 = np.linalg.svd(l3)
    v3 = vt3[-1, :]
    gam_a2 = a_v / (1.0 + a_v ** 2)
    r_z_ratios = []
    for eps_t in (1e-3, 1e-4, 1e-5):
        q_eps = np.block([[qq3, eps_t * v3[:, None]], [eps_t * v3[None, :], np.array([[a_v]])]])
        d_eps = np.diag(np.concatenate([dd3, [d_st3]]))
        w_t_eps = d_eps @ q_eps @ np.linalg.inv(d_eps)
        r_eps = w_t_eps - gam_a2 * np.linalg.inv(np.eye(rk3 + 1) - gam_a2 * q_eps)
        z_top = np.linalg.solve(r_eps[:rk3, :rk3], -r_eps[:rk3, rk3])
        z_full = np.concatenate([z_top, [1.0]])
        r_z_nrm = float(np.linalg.norm(r_eps @ z_full))
        r_z_ratios.append(r_z_nrm / (eps_t ** 2))
    print(f"  Direct O(eps^2) check ||R(eps) z(eps)|| / eps^2 (r=3, eps=1e-3,1e-4,1e-5): {[round(x, 4) for x in r_z_ratios]}")

    # Locate exact scale crossing d_*^(5)(Lam) == d_4^(5)(Lam) and check Schur identity straddling it!
    def cross_diff(lv_c):
        _, av_c = get_qpm(lv_c)
        _, dd5, qq5 = solve_rg_ladder(lv_c, r_max=5)[-1]
        qs5 = np.linalg.eigvalsh(qq5)
        return float(np.prod((qs5 / av_c) ** 1.5)) - float(dd5[4])

    lam_cross = brentq(cross_diff, 4.52, 4.60, xtol=1e-12)
    _, a_c = get_qpm(lam_cross)
    sp_c = a_c * (a_c ** 2 - 1.0)
    _, dd5c, qq5c = solve_rg_ladder(lam_cross, r_max=5)[-1]
    qs5c = np.linalg.eigvalsh(qq5c)
    d_st5c = float(np.prod((qs5c / a_c) ** 1.5))
    print(f"  Exact crossing Lam_cross = {lam_cross:.12f}: d_4^(5) = {dd5c[4]:.10e}, d_*^(5) = {d_st5c:.10e}, diff = {d_st5c - dd5c[4]:+.2e}")
    for dl_c in (-0.01, 0.01):
        lv_s = lam_cross + dl_c
        _, av_s = get_qpm(lv_s)
        sp_s = av_s * (av_s ** 2 - 1.0)
        _, dd5s, qq5s = solve_rg_ladder(lv_s, r_max=5)[-1]
        dm5 = np.diag(dd5s)
        hm5 = qq5s @ dm5 @ qq5s
        mm5 = dm5 + hm5
        fm5 = qq5s @ dm5 @ hm5 - dm5 @ qq5s @ dm5
        c5 = sp_s - fm5[0, 0]
        qs5s, uq5s = np.linalg.eigh(qq5s)
        x5s = np.diag(dd5s ** (-0.5)) @ hm5 @ np.diag(dd5s ** (-0.5))
        xs5s, ux5s = np.linalg.eigh(0.5 * (x5s + x5s.T))
        gx5 = float(c5 * np.sum((uq5s[0, :] ** 2) / (sp_s - qs5s * (av_s ** 2) + (1.0 + av_s ** 2) / (lv_s - (1.0 + av_s ** 2) * qs5s))))
        gq5 = float(c5 * np.sum((ux5s[0, :] ** 2) / (sp_s - av_s * xs5s + (1.0 + xs5s) / (lv_s - (1.0 + xs5s) * av_s))))
        d_st5s = float(np.prod((qs5s / av_s) ** 1.5))
        l5s = (mm5 + (1.0 + av_s ** 2) * d_st5s * np.eye(5)) @ (qq5s @ dm5 + av_s * d_st5s * np.eye(5)) - lv_s * d_st5s * dm5
        _, _, vt5s = np.linalg.svd(l5s)
        v5s = vt5s[-1, :]
        w5s = (qq5s @ dm5 + av_s * d_st5s * np.eye(5)) @ v5s
        phi5_s = float(v5s @ dm5 @ qq5s @ dm5 @ v5s - (av_s / (1.0 + av_s ** 2)) * float(w5s @ w5s)) / (d_st5s ** 2)
        u5s = np.linalg.solve(qq5s - av_s * np.eye(5), v5s)
        y5s = np.linalg.solve(x5s - (av_s ** 2) * np.eye(5), (dd5s ** (-0.5)) * w5s / math.sqrt(d_st5s))
        rx5 = float(c5 * (u5s[0] ** 2) / (1.0 - gx5))
        rq5 = float(c5 * (y5s[0] ** 2) / (1.0 - gq5))
        err5 = max(abs(phi5_s - rx5), abs(phi5_s - rq5)) / abs(phi5_s)
        assert err5 < 1e-8 and phi5_s > 0.0
        print(f"    Straddle Lam_cross{dl_c:+.2f}: d_*-d_4={d_st5s-dd5s[4]:+.3e}, phi_1={phi5_s:.6e} > 0, rel_err={err5:.2e}")
    assert sp_c > 0.0

    # --- Suite 3B: Exact O(r) Minimax Characterization of Phi_Lam(D, U Gamma U^T) ---
    print("\n[Suite 3B] Exact O(r) Minimax Characterization of Phi_Lam(D, D^{-1/2} U Gamma U^T D^{-1/2}) at m=2:")
    a_m2 = 1.1027583306433794
    rng = np.random.default_rng(2026)
    print(f"  {'r':>1s} | {'f(U_RG)':>14s} | {'min_perm f(P)':>14s} | {'gap vs perm':>12s} | {'25/25 max|df|':>13s} | {'||[D^-1/2M^2D^-1/2,G]||':>23s}")
    for rk in (2, 3, 4):
        dd, qq = solve_rg_diag_cont(rk, a_m2, n_steps=25)
        dm = np.diag(dd)
        d12 = np.diag(dd ** 0.5)
        dm12 = np.diag(dd ** (-0.5))
        hm = qq @ dm @ qq
        g_rg = d12 @ hm @ d12
        g_rg = 0.5 * (g_rg + g_rg.T)
        gam_eigs, u_rg = np.linalg.eigh(g_rg)
        gam_mat = np.diag(gam_eigs)

        # Verify tangential stationarity [D^{-1/2} M^2 D^{-1/2}, G] = 0
        mm = dm + hm
        s_tang = dm12 @ (mm @ mm) @ dm12
        comm_err = float(np.linalg.norm(s_tang @ g_rg - g_rg @ s_tang, ord="fro"))
        assert comm_err < 1e-13

        def f_u(u_orth):
            h_u = dm12 @ (u_orth @ gam_mat @ u_orth.T) @ dm12
            m_u = dm + h_u
            return float(np.trace(m_u @ m_u @ m_u))

        f_rg = f_u(u_rg)

        # Check all r! diagonal permutations
        min_perm = 1e99
        for perm in itertools.permutations(range(rk)):
            p_mat = np.eye(rk)[list(perm), :]
            min_perm = min(min_perm, f_u(p_mat))
        assert f_rg < min_perm - 1e-6

        # Optimize over O(r) via Cayley map U(A) = U_cur (I - A)^{-1} (I + A) with exact analytic gradient
        iu_sk = np.triu_indices(rk, 1)
        n_sk = rk * (rk - 1) // 2
        eye_r = np.eye(rk, dtype=float)
        hits = 0
        max_df = 0.0
        for _ in range(25):
            # Random Haar-like orthogonal matrix via QR
            q_rand, r_rand = np.linalg.qr(rng.standard_normal((rk, rk)))
            u0 = q_rand @ np.diag(np.sign(np.diag(r_rand)))
            if rng.random() < 0.5:
                u0[:, 0] *= -1.0

            # 3-stage Riemannian Cayley restart with exact analytic gradient (zero FD noise!)
            u_cur = u0.copy()
            for _stage in range(3):
                def obj_grad_stage(a_vec):
                    sk = np.zeros((rk, rk), dtype=float)
                    sk[iu_sk] = a_vec
                    sk = sk - sk.T
                    inv_im_a = np.linalg.inv(eye_r - sk)
                    c_mat = inv_im_a @ (eye_r + sk)
                    u_c = u_cur @ c_mat
                    h_c = dm12 @ (u_c @ gam_mat @ u_c.T) @ dm12
                    m_c = dm + h_c
                    m2_c = m_c @ m_c
                    f_val = float(np.trace(m2_c @ m_c))
                    s_c = dm12 @ m2_c @ dm12
                    w_mat = 12.0 * inv_im_a @ gam_mat @ u_c.T @ s_c @ u_cur @ inv_im_a
                    grad_sk = w_mat.T - w_mat
                    return f_val, grad_sk[iu_sk]

                res_opt = minimize(
                    obj_grad_stage,
                    np.zeros(n_sk),
                    method="L-BFGS-B",
                    jac=True,
                    options={"ftol": 0.0, "gtol": 1e-14, "maxiter": 1000},
                )
                sk_fin = np.zeros((rk, rk), dtype=float)
                sk_fin[iu_sk] = res_opt.x
                sk_fin = sk_fin - sk_fin.T
                u_cur = u_cur @ np.linalg.solve(eye_r - sk_fin, eye_r + sk_fin)

            df_opt = abs(f_u(u_cur) - f_rg)
            max_df = max(max_df, df_opt)
            if df_opt < 1e-8:
                hits += 1
        assert hits == 25, f"Only {hits}/25 hit U_RG at r={rk}"
        print(f"  {rk:1d} | {f_rg:14.9f} | {min_perm:14.9f} | {min_perm - f_rg:12.4e} | {max_df:13.3e} | {comm_err:23.3e}")

    # 65-dps exact complex-residue phase verification of #316 Step 1 at r=2, 3, 4 (a=5.0)
    print("\n[Suite 3C] 65-dps Exact Complex-Residue Identity Check (#316 Step 1, r=2, 3, 4 at a=5.0):")
    mp.mp.dps = 65
    for rk in (2, 3, 4):
        d_f, q_f = solve_rg_diag_cont(rk, 2.0, n_steps=20)
        iu_r = np.triu_indices(rk)
        iu_pairs = list(zip(*iu_r))
        v_mp = [mp.mpf(float(x)) for x in np.concatenate([d_f[1:], q_f[iu_r]])]
        n_v = len(v_mp)

        def eval_res_mp(vv, lam_c, sig_c):
            dd_m = [mp.mpf(1)] + list(vv[:rk - 1])
            qq_m = mp.matrix(rk, rk)
            for idx_c, (i, j) in enumerate(iu_pairs):
                qq_m[i, j] = vv[rk - 1 + idx_c]
                qq_m[j, i] = vv[rk - 1 + idx_c]
            dm_m = mp.diag(dd_m)
            hm_m = qq_m * dm_m * qq_m
            mm_m = dm_m + hm_m
            r1_m = mm_m * mm_m - lam_c * dm_m * qq_m * dm_m
            f_m = qq_m * dm_m * hm_m - dm_m * qq_m * dm_m
            out_m = [f_m[k, k] / (dd_m[k] ** 2) - sig_c for k in range(1, rk)]
            for i, j in iu_pairs:
                out_m.append(r1_m[i, j] / (dd_m[i] * dd_m[j]))
            return out_m, dd_m, qq_m, hm_m, f_m

        # Continue in 65-dps mpmath from a = 2 -> 3 -> 5 using V8 Laguerre-Hardy asymptotic scaling predictor
        a_prev = mp.mpf("2")
        lam_prev = ((1 + a_prev ** 2) ** 2) / a_prev
        for a_step in (mp.mpf("2"), mp.mpf("2.8"), mp.mpf("3.8"), mp.mpf("5")):
            lam_c = ((1 + a_step ** 2) ** 2) / a_step
            sig_c = a_step * (a_step ** 2 - 1)
            if a_step > a_prev:
                rat = lam_prev / lam_c
                for k in range(1, rk):
                    v_mp[k - 1] *= rat ** (2 * k)
                for idx_c, (i, j) in enumerate(iu_pairs):
                    exp_ij = 1 if i == j else (2 * (j - i) - 1)
                    v_mp[rk - 1 + idx_c] *= rat ** exp_ij
                a_prev = a_step
                lam_prev = lam_c
            for _it in range(12):
                rv, _, _, _, _ = eval_res_mp(v_mp, lam_c, sig_c)
                if max(abs(x) for x in rv) < mp.mpf("1e-52"):
                    break
                jac_m = mp.matrix(n_v, n_v)
                for j in range(n_v):
                    h_st = max(mp.mpf("1e-45"), abs(v_mp[j]) * mp.mpf("1e-30"))
                    vp = list(v_mp)
                    vp[j] += h_st
                    rp, _, _, _, _ = eval_res_mp(vp, lam_c, sig_c)
                    for i in range(n_v):
                        jac_m[i, j] = (rp[i] - rv[i]) / h_st
                dv = mp.lu_solve(jac_m, mp.matrix([-x for x in rv]))
                v_mp = [v_mp[i] + dv[i] for i in range(n_v)]

        a5 = mp.mpf(5)
        lam5 = ((1 + a5 ** 2) ** 2) / a5
        sig5 = a5 * (a5 ** 2 - 1)
        rv_fin, dd_m, qq_m, hm_m, f_m = eval_res_mp(v_mp, lam5, sig5)
        assert max(abs(x) for x in rv_fin) < mp.mpf("1e-46")
        c_m = sig5 - f_m[0, 0]
        qs_m, uq_m = mp.eigh(qq_m)
        x_m = mp.diag([x ** (-mp.mpf("0.5")) for x in dd_m]) * hm_m * mp.diag([x ** (-mp.mpf("0.5")) for x in dd_m])
        xs_m, _ = mp.eigh(x_m)
        max_res_err = mp.mpf(0)
        thetas = []
        for k in range(rk):
            qk = qs_m[k]
            muk = uq_m[0, k] ** 2
            uk = ((lam5 + sig5) * qk - qk ** 2 - 1) / (2 * qk ** 2)
            dk = ((lam5 + sig5) * qk - qk ** 2 - 1) ** 2 - 4 * (qk ** 2) * (lam5 * sig5 - sig5 * qk + 1)
            vk = mp.sqrt(-dk) / (2 * qk ** 2)
            xik = mp.mpc(uk, vk)
            lhs_r = c_m * (muk / (qk ** 2)) * (lam5 - (1 + xik) * qk)
            num_r = mp.mpf(1)
            for xj in xs_m:
                num_r *= (xik - xj) ** 2
            den_r = mp.mpf(1)
            for i in range(rk):
                if i != k:
                    qi = qs_m[i]
                    p_hat = xik ** 2 - (((lam5 + sig5) * qi - qi ** 2 - 1) / (qi ** 2)) * xik + (lam5 * sig5 - sig5 * qi + 1) / (qi ** 2)
                    den_r *= p_hat
            rhs_r = -num_r / den_r
            max_res_err = max(max_res_err, abs(lhs_r - rhs_r) / abs(lhs_r))
            th_k = float(mp.arg(lam5 - (1 + xik) * qk))
            assert -math.pi / 2.0 < th_k < 0.0
            thetas.append(round(th_k, 6))
        assert max_res_err < mp.mpf("1e-44")
        print(f"  r={rk} (a=5.0, 65-dps): max_rel_err(residue_id) = {float(max_res_err):.2e}, theta_k = {thetas} in (-pi/2, 0)")


def main():
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 88)
    print(f"ALL SUITES 1-3 PASSED WITH ZERO ASSERTION FAILURES IN {dt:.2f}s!")
    print("=" * 88)


if __name__ == "__main__":
    main()
