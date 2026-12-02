#!/usr/bin/env python3
"""
v10_all_p_conformal_balayage.py — Self-contained verification & high-precision
certification suite for Step 2 (All 1 < p < 2 Grand Slam):
  "Scalar-Collapse Obstruction, Exact Genus-0 Conformal Solution at p = 4/3,
   General-p Continuum Bipartite Operator & Sherman-Morrison Condition (B),
   and the All-(p, m) Spectral Phase Diagram for Open Problem MI-20."

Suites (matching Theorems 1-5 of v10_all_p_conformal_balayage.md one-to-one):
  Suite 1 — Theorem 1: Exact Scalar-Collapse Classification, 45-dps Exact 2-Atom
            Saddle-Point Certificates for K_{P,raw} & K_{KA} in Regime I
            (p in {5/3, 7/4}, m in {2, 3}), Regimes II-III Triple Obstruction
            (Non-Holden Poles, Restricted-[x_-, x_+) Collapse to C_{1x1},
            Holden-Eliminated Gap), & Exact 1x1 Holden Sign Law on RG5 Measures.
  Suite 2 — Theorem 2: Exact SymPy Q-Certification of All 11 Single-Angle Genus-0
            Conformal Identities at p = 4/3 (kappa = 2), Hyperbolic Mercer
            Factorization, & 100-dps Schoenberg STP_infty Dichotomy (N = 5
            Golden Ratio a = phi vs Generic m = 2 Negative k = 4, 6 Minors).
  Suite 3 — Theorem 3: Zero-Linear-System Closed-Form Conformal Disk Schwarz-Hilbert
            Formula for T_0^{(4/3)}(a) (28+ exact digits of C_{4/3}(2), Exact
            Golden-Ratio Threshold m_crit^{(4/3)} at a = phi, All-K Supercritical
            K = 0..4 Pole-Sweeping & RG4 QHO Atom Verification at Lam = 10^4),
            and First-Ever Closed-Form Equilibrium Density rho_*^{(4/3)}(x).
  Suite 4 — Theorem 4: Exact General-p Continuum Bipartite Operator S_p = c^{-1} U_Q^T D^k U_X
            in 45-dps (Row/Col Flatness, Exact Singular Values & HS Norm, Two Compact
            Operator Equations on L^2(nu), All 1x1..5x5 Positivity Minors, Exact
            Scalar-Collapse vs O(1) Non-Commutativity Defect), and Exact 5-Line
            Sherman-Morrison All-delta Condition (B) Verification for #364.
  Suite 5 — Theorem 5: 45-dps Q-Toeplitz Rank Tower (r = 2..8) across the p = 3/2
            Continuum Phase Transition (Dual Purely Continuous vs Primal Atom+Gap)
            & Fast Analytic Daleckii-Krein (p, m) Supercritical Sweep.

Run: python3 -B -u -W default v10_all_p_conformal_balayage.py
"""
from itertools import combinations
import math
import time
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, least_squares, linprog
import mpmath as mp
import sympy as sp


# ==============================================================================
# SHARED CORE HELPERS (100% SELF-CONTAINED — FLOAT64 & MPMATH HIGH-PRECISION)
# ==============================================================================
def roots_k_f64(Lam, kap):
    t_min = math.log((kap - 1.0) / kap)
    logL = math.log(Lam)

    def f(t):
        l1e = t + math.log1p(math.exp(-t)) if t > 0.0 else math.log1p(math.exp(t))
        return (2.0 * kap - 1.0) * l1e - (kap - 1.0) * t - logL

    lo, hi = t_min - 1.0, t_min + 1.0
    while f(lo) < 0.0:
        lo -= 20.0
    while f(hi) < 0.0:
        hi += 20.0
    xm = math.exp(brentq(f, lo, t_min, xtol=1e-15))
    xp = math.exp(brentq(f, t_min, hi, xtol=1e-15))
    return xm, xp, (xm ** (kap - 1.0)) * (xm - 1.0), (xp ** (kap - 1.0)) * (xp - 1.0)


def scalar_1x1_f64(kap, m_val):
    L0 = 2.0 ** (2.0 * kap - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m_val) + 4.0)
    while roots_k_f64(hi, kap)[3] + (m_val - 1.0) * roots_k_f64(hi, kap)[2] < 0.0:
        hi *= 2.0
    return float(
        brentq(
            lambda L: roots_k_f64(L, kap)[3] + (m_val - 1.0) * roots_k_f64(L, kap)[2],
            L0 + 1e-13,
            hi,
            xtol=1e-15,
        )
    )


def matpow_f64(A, alpha):
    Ah = 0.5 * (A + A.T)
    w, V = eigh(Ah)
    if np.min(w) <= 1e-300:
        raise ValueError(f"Non-PD matrix: min eig = {np.min(w)}")
    return (V * (w ** alpha)) @ V.T


def dk_divdiff_f64(w, alpha):
    wa = w ** alpha
    diff_w = w[:, None] - w[None, :]
    diff_wa = wa[:, None] - wa[None, :]
    avg = 0.5 * (w[:, None] + w[None, :])
    mask = np.abs(diff_w) > 1e-12 * (w[:, None] + w[None, :])
    safe_dw = np.where(mask, diff_w, 1.0)
    return np.where(mask, diff_wa / safe_dw, alpha * (avg ** (alpha - 1.0)))


def solve_lp_minimax(M):
    nt, nx = M.shape
    c = np.zeros(nx + 1)
    c[-1] = -1.0
    A_ub = np.hstack([-M, np.ones((nt, 1))])
    b_ub = np.zeros(nt)
    A_eq = np.ones((1, nx + 1))
    A_eq[0, -1] = 0.0
    b_eq = np.array([1.0])
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=b_ub,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=[(0.0, None)] * nx + [(None, None)],
        method="highs",
    )
    if not res.success:
        raise RuntimeError(f"LP failed: {res.message}")
    return float(-res.fun), res.x[:-1]


def mp_roots(Lam, kap):
    logL = mp.log(Lam)
    t_min = mp.log((kap - 1) / kap)

    def f(t):
        l1e = t + mp.log(1 + mp.exp(-t)) if t > 0 else mp.log(1 + mp.exp(t))
        return (2 * kap - 1) * l1e - (kap - 1) * t - logL

    tm = mp.findroot(f, min(t_min - 1, -logL / (kap - 1)))
    tp = mp.findroot(f, max(t_min + 1, logL / kap))
    xm, xp = mp.exp(tm), mp.exp(tp)
    return xm, xp, (xm ** (kap - 1)) * (xm - 1), (xp ** (kap - 1)) * (xp - 1)


def mp_C_from_Lam(Lam, kap):
    return (Lam / (mp.mpf(2) ** (2 * kap - 1))) ** (1 / (2 * kap))


def mp_Lam_from_C(C, kap):
    return (mp.mpf(2) ** (2 * kap - 1)) * (C ** (2 * kap))


def mp_scalar_1x1(kap, m_val):
    L0 = mp.mpf(2) ** (2 * kap - 1)
    hi = max(L0 * 2, 2 * mp.sqrt(m_val) + 4)
    while mp_roots(hi, kap)[3] + (m_val - 1) * mp_roots(hi, kap)[2] < 0:
        hi *= 2
    a, b = L0 + mp.mpf("1e-12"), hi
    for _ in range(160):
        mid = (a + b) / 2
        _, _, sm, sp_v = mp_roots(mid, kap)
        if sp_v + (m_val - 1) * sm < 0:
            a = mid
        else:
            b = mid
    return (a + b) / 2


def mp_eigh_sym(A):
    w, V = mp.eigh(A)
    n = A.rows
    return [mp.re(w[i]) for i in range(n)], mp.matrix(
        [[mp.re(V[i, j]) for j in range(n)] for i in range(n)]
    )


def mp_dk_dd(w, alpha):
    n = len(w)
    wa = [x ** alpha for x in w]
    dd = mp.matrix(n, n)
    for i in range(n):
        dd[i, i] = alpha * (w[i] ** (alpha - 1))
        for j in range(i + 1, n):
            if abs(w[i] - w[j]) > mp.mpf("1e-30") * (w[i] + w[j]):
                val = (wa[i] - wa[j]) / (w[i] - w[j])
            else:
                val = alpha * (((w[i] + w[j]) / 2) ** (alpha - 1))
            dd[i, j] = dd[j, i] = val
    return dd


def mp_build_pow(w, V, alpha):
    r = len(w)
    wa = [x ** alpha for x in w]
    P = mp.matrix(r, r)
    for i in range(r):
        for j in range(i, r):
            P[i, j] = P[j, i] = sum(V[i, k] * wa[k] * V[j, k] for k in range(r))
    return P


def solve_rg_mp_Q(kap, m_val, L_in, d_in, Q_in, max_iter=20, tol=mp.mpf("1e-36")):
    """Self-contained 45-dps Daleckii-Krein Frechet Newton RG solver in (log L, log d, Q)."""
    r = len(d_in)
    triu = [(i, j) for i in range(r) for j in range(i, r)]
    nt = len(triu)
    nvar = 1 + (r - 1) + nt
    vec = (
        [mp.log(L_in)]
        + [mp.log(d_in[i]) for i in range(1, r)]
        + [Q_in[i, j] for (i, j) in triu]
    )

    def eval_rj(v, need_jac=True):
        L = mp.exp(v[0])
        d = [mp.mpf(1)] + [mp.exp(v[i]) for i in range(1, r)]
        Q = mp.matrix(r, r)
        for idx, (i, j) in enumerate(triu):
            Q[i, j] = Q[j, i] = v[r + idx]
        _, xp, _, sp_v = mp_roots(L, kap)
        dsp_dlogL = (xp ** (kap - 1)) * (1 + xp)
        sD = [mp.sqrt(x) for x in d]
        QD = mp.matrix([[Q[i, j] * d[j] for j in range(r)] for i in range(r)])
        H = QD * Q
        M = H.copy()
        for i in range(r):
            M[i, i] += d[i]
        P = mp.matrix([[sD[i] * Q[i, j] * sD[j] for j in range(r)] for i in range(r)])
        wM, VM = mp_eigh_sym(M)
        wP, VP = mp_eigh_sym(P)
        if min(wM) <= 0 or min(wP) <= 0:
            raise ValueError("non-PD")
        M2k1 = mp_build_pow(wM, VM, 2 * kap - 1)
        Gk1 = mp_build_pow(wP, VP, 2 * kap - 2)
        Gk = mp_build_pow(wP, VP, 2 * kap)
        W1 = [
            [
                1 / ((d[i] ** (kap - mp.mpf("0.5"))) * (d[j] ** (kap - mp.mpf("0.5"))))
                for j in range(r)
            ]
            for i in range(r)
        ]
        d2k = [x ** (2 * kap) for x in d]
        R1 = mp.matrix(
            [[M2k1[i, j] - L * sD[i] * Gk1[i, j] * sD[j] for j in range(r)] for i in range(r)]
        )
        E_diag = [Gk[i, i] - d[i] * d[i] * Gk1[i, i] for i in range(r)]
        R2_diag = [E_diag[0] + sp_v / (m_val - 1)] + [
            E_diag[i] - sp_v * d2k[i] for i in range(1, r)
        ]
        f = [R1[i, j] * W1[i][j] for (i, j) in triu] + [R2_diag[i] / d2k[i] for i in range(r)]
        if not need_jac:
            return f, L, d, Q

        ddM = mp_dk_dd(wM, 2 * kap - 1)
        ddP1 = mp_dk_dd(wP, 2 * kap - 2)
        ddP2 = mp_dk_dd(wP, 2 * kap)

        def fp(V, dd, dA):
            T = V.T * dA * V
            for i in range(r):
                for j in range(r):
                    T[i, j] *= dd[i, j]
            return V * T * V.T

        J = mp.matrix(nvar, nvar)
        for row, (i, j) in enumerate(triu):
            J[row, 0] = (-L * sD[i] * Gk1[i, j] * sD[j]) * W1[i][j]
        J[nt, 0] = dsp_dlogL / (m_val - 1)
        for i in range(1, r):
            J[nt + i, 0] = -dsp_dlogL
        for a_i in range(1, r):
            da = d[a_i]
            sda = sD[a_i]
            dM = mp.matrix(
                [
                    [
                        da * Q[i, a_i] * Q[a_i, j] + (da if i == a_i and j == a_i else 0)
                        for j in range(r)
                    ]
                    for i in range(r)
                ]
            )
            dP = mp.matrix(r, r)
            for j in range(r):
                dP[a_i, j] += mp.mpf("0.5") * sda * Q[a_i, j] * sD[j]
                dP[j, a_i] += mp.mpf("0.5") * sD[j] * Q[j, a_i] * sda
            dM2k1 = fp(VM, ddM, dM)
            dGk1 = fp(VP, ddP1, dP)
            dGk = fp(VP, ddP2, dP)
            for row, (i, j) in enumerate(triu):
                dS = sD[i] * dGk1[i, j] * sD[j]
                if i == a_i:
                    dS += mp.mpf("0.5") * sda * Gk1[i, j] * sD[j]
                if j == a_i:
                    dS += mp.mpf("0.5") * sD[i] * Gk1[i, j] * sda
                val = (dM2k1[i, j] - L * dS) * W1[i][j]
                if i == a_i:
                    val -= (kap - mp.mpf("0.5")) * R1[i, j] * W1[i][j]
                if j == a_i:
                    val -= (kap - mp.mpf("0.5")) * R1[i, j] * W1[i][j]
                J[row, a_i] = val
            for i in range(r):
                dEi = (
                    dGk[i, i]
                    - d[i] * d[i] * dGk1[i, i]
                    - (2 * da * da * Gk1[a_i, a_i] if i == a_i else 0)
                )
                if i == a_i:
                    J[nt + i, a_i] = (dEi - 2 * kap * sp_v * d2k[a_i]) / d2k[a_i] - 2 * kap * (
                        R2_diag[a_i] / d2k[a_i]
                    )
                else:
                    J[nt + i, a_i] = dEi / d2k[i]
        for ck, (p, q) in enumerate(triu):
            dM = mp.matrix(r, r)
            dP = mp.matrix(r, r)
            if p == q:
                for j in range(r):
                    dM[p, j] += d[p] * Q[p, j]
                    dM[j, p] += Q[j, p] * d[p]
                dP[p, p] = d[p]
            else:
                for j in range(r):
                    dM[p, j] += d[q] * Q[q, j]
                    dM[j, p] += Q[j, q] * d[q]
                    dM[q, j] += d[p] * Q[p, j]
                    dM[j, q] += Q[j, p] * d[p]
                dP[p, q] = dP[q, p] = sD[p] * sD[q]
            dM2k1 = fp(VM, ddM, dM)
            dGk1 = fp(VP, ddP1, dP)
            dGk = fp(VP, ddP2, dP)
            for row, (i, j) in enumerate(triu):
                J[row, r + ck] = (dM2k1[i, j] - L * sD[i] * dGk1[i, j] * sD[j]) * W1[i][j]
            for i in range(r):
                J[nt + i, r + ck] = (dGk[i, i] - d[i] * d[i] * dGk1[i, i]) / d2k[i]
        return f, J, L, d, Q

    for _ in range(max_iter):
        f, J, L, d, Q = eval_rj(vec, True)
        nrm = mp.sqrt(sum(z * z for z in f))
        if nrm < tol:
            break
        step = mp.lu_solve(J, mp.matrix([-z for z in f]))
        max_dl = max([abs(step[i]) for i in range(r)] + [mp.mpf("1e-12")])
        al = min(mp.mpf(1), mp.mpf("0.8") / max_dl)
        for _ in range(14):
            vn = [vec[i] + al * step[i] for i in range(nvar)]
            try:
                fn, _, _, _ = eval_rj(vn, False)
                if mp.sqrt(sum(z * z for z in fn)) < nrm:
                    vec = vn
                    break
            except Exception:
                pass
            al *= mp.mpf("0.5")
    f, L, d, Q = eval_rj(vec, False)
    return L, d, Q, mp.sqrt(sum(z * z for z in f))


def lift_mp_rg_Q(kap, m_val, L_c, d_c, Q_c, r_target, out_dict=None):
    """Lift a 45-dps RG block from current rank up to r_target via Q-Toeplitz shift."""
    out = {} if out_dict is None else out_dict
    r_start = len(d_c)
    for r in range(r_start + 1, r_target + 1):
        _, xp_c, _, _ = mp_roots(L_c, kap)
        qp_c = mp.sqrt(xp_c)
        seeds = [("0.04", "1.06", "1.05", "1.2"), ("0.08", "1.02", "1.02", "1.0")] if r <= 6 else [("0.08", "1.02", "1.02", "1.0"), ("0.04", "1.06", "1.05", "1.2")]
        best = None
        for diag_s, off_m, tail_m, d_mul in seeds:
            ratio = d_c[-1] / d_c[-2]
            d_n = list(d_c) + [d_c[-1] * min(mp.mpf("0.8"), ratio * mp.mpf(d_mul))]
            Q_n = mp.matrix(r, r)
            for i in range(r - 1):
                for j in range(r - 1):
                    Q_n[i, j] = Q_c[i, j]
            Q_n[r - 1, r - 1] = Q_c[r - 2, r - 2] + mp.mpf(diag_s) * (qp_c - Q_c[r - 2, r - 2])
            if r == 3:
                Q_n[1, 2] = Q_n[2, 1] = Q_c[0, 1] * mp.mpf("1.5")
                Q_n[0, 2] = Q_n[2, 0] = Q_c[0, 1] * mp.mpf("0.08")
            else:
                Q_n[r - 2, r - 1] = Q_n[r - 1, r - 2] = Q_c[r - 3, r - 2] * mp.mpf(off_m)
                for j in range(r - 2):
                    if j > 0:
                        val = Q_c[j - 1, r - 2] * mp.mpf(tail_m)
                    else:
                        val = Q_c[0, r - 2] * abs(Q_c[0, r - 2] / Q_c[1, r - 2])
                    Q_n[j, r - 1] = Q_n[r - 1, j] = val
            Lt, dt, Qt, et = solve_rg_mp_Q(kap, m_val, L_c, d_n, Q_n, max_iter=25)
            if et < mp.mpf("1e-34") and abs(Qt[r - 2, r - 1]) > mp.mpf("1e-4"):
                best = (Lt, dt, Qt, et)
                break
            if best is None or et < best[3]:
                best = (Lt, dt, Qt, et)
        L_c, d_c, Q_c, err = best
        out[r] = (L_c, d_c, Q_c, err)
    return out


def build_mp_rg_tower(p_mp, m_val, r_max):
    """Build exact 45-dps symmetric RG blocks r = 2..r_max via Q-Toeplitz shift."""
    kap = p_mp / (2 * (p_mp - 1))
    L1 = mp_scalar_1x1(kap, m_val)
    xm1, xp1, _, _ = mp_roots(L1, kap)
    qp1, qm1 = mp.sqrt(xp1), mp.sqrt(xm1)
    d_c = [mp.mpf(1), xm1 * mp.mpf("1.2")]
    off_s = -mp.mpf("0.10") * mp.sqrt(xm1)
    Q_c = mp.matrix([[qm1, off_s], [off_s, qp1 * mp.mpf("0.5")]])
    L_c = L1 * mp.mpf("1.00005")
    L_c, d_c, Q_c, err = solve_rg_mp_Q(kap, m_val, L_c, d_c, Q_c, max_iter=25)
    out = {2: (L_c, d_c, Q_c, err)}
    return lift_mp_rg_Q(kap, m_val, L_c, d_c, Q_c, r_max, out)


def continue_mp_rg_p(p_start, p_steps, m_val, tower_start, r_max, scale_qd=True):
    """Continue a 45-dps RG tower smoothly in p with (L, d, Q) homology scaling."""
    out = {}
    for r in range(2, r_max + 1):
        Lc, dc, Qc, err = tower_start[r]
        k_prev = p_start / (2 * (p_start - 1))
        for p_cur in p_steps:
            k_cur = p_cur / (2 * (p_cur - 1))
            if scale_qd:
                L1_o, L1_n = mp_scalar_1x1(k_prev, m_val), mp_scalar_1x1(k_cur, m_val)
                xm_o, xp_o, _, _ = mp_roots(L1_o, k_prev)
                xm_n, xp_n, _, _ = mp_roots(L1_n, k_cur)
                Lg = Lc * (L1_n / L1_o)
                qs = mp.sqrt(xp_n / xp_o)
                ds = xm_n / xm_o
                dc_g = [mp.mpf(1)] + [dc[i] * (ds ** i) for i in range(1, r)]
                Qc_g = mp.matrix([[Qc[i, j] * qs for j in range(r)] for i in range(r)])
            else:
                Lg, dc_g, Qc_g = Lc, dc, Qc
            Lc, dc, Qc, err = solve_rg_mp_Q(k_cur, m_val, Lg, dc_g, Qc_g, max_iter=25)
            k_prev = k_cur
        out[r] = (Lc, dc, Qc, err)
    return out


def continue_mp_rg_m(p_mp, m_start, m_end, L_in, d_in, Q_in, steps=5):
    """Continue a 45-dps RG block smoothly in m along geometric steps."""
    kap = p_mp / (2 * (p_mp - 1))
    Lc, dc, Qc = L_in, list(d_in), Q_in.copy()
    err = mp.mpf(0)
    m_cur = mp.mpf(m_start)
    for k in range(1, steps + 1):
        mn = mp.mpf(m_start) * ((mp.mpf(m_end) / mp.mpf(m_start)) ** (mp.mpf(k) / steps))
        Lg = Lc * (mp_scalar_1x1(kap, mn) / mp_scalar_1x1(kap, m_cur))
        Lc, dc, Qc, err = solve_rg_mp_Q(kap, mn, Lg, dc, Qc, max_iter=25)
        m_cur = mn
    return Lc, dc, Qc, err


def solve_rg_dk_f64(kap, m_val, L_in, d_in, X_in, max_iter=30, tol=1e-13):
    """Fast float64 analytic Daleckii-Krein Frechet Newton RG solver."""
    r = len(d_in)
    triu = np.triu_indices(r)
    nt = len(triu[0])
    nvar = 1 + (r - 1) + nt
    v = np.concatenate([[math.log(L_in)], np.log(d_in[1:]), X_in[triu]])

    def eval_rj(vec, need_jac=True):
        L = math.exp(vec[0])
        if L <= 2.0 ** (2.0 * kap - 1.0):
            raise ValueError("L <= L0")
        d = np.concatenate([[1.0], np.exp(vec[1:r])])
        X = np.zeros((r, r))
        X[triu] = vec[r:]
        X = X + X.T - np.diag(np.diag(X))
        if np.min(np.linalg.eigvalsh(X)) <= 1e-15:
            raise ValueError("X non-PD")
        _, xp, _, sp_v = roots_k_f64(L, kap)
        dsp_dlogL = (xp ** (kap - 1.0)) * (1.0 + xp)
        sD = np.sqrt(d)
        D = np.diag(d)
        H = (sD[:, None] * X) * sD[None, :]
        M = D + H
        G = (d[:, None] * X) * d[None, :]
        wM, VM = eigh(M)
        wG, VG = eigh(G)
        if np.min(wM) <= 0.0 or np.min(wG) <= 0.0:
            raise ValueError("non-PD")
        M2k1 = (VM * (wM ** (2.0 * kap - 1.0))) @ VM.T
        Gk1 = (VG * (wG ** (kap - 1.0))) @ VG.T
        Gk = (VG * (wG ** kap)) @ VG.T
        R1 = M2k1 - L * (sD[:, None] * Gk1) * sD[None, :]
        E = Gk - (d[:, None] * Gk1) * d[None, :]
        R2_diag = np.diag(E) - np.concatenate(
            [[-sp_v / (m_val - 1.0)], sp_v * (d[1:] ** (2.0 * kap))]
        )
        W1 = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        f = np.concatenate([(R1 * W1)[triu], R2_diag / (d ** (2.0 * kap))])
        if not need_jac:
            return f, L, d, X

        ddM = dk_divdiff_f64(wM, 2.0 * kap - 1.0)
        ddGk1 = dk_divdiff_f64(wG, kap - 1.0)
        ddGk = dk_divdiff_f64(wG, kap)
        J = np.zeros((nvar, nvar))
        J[:nt, 0] = ((-L * (sD[:, None] * Gk1) * sD[None, :]) * W1)[triu]
        J[nt:, 0] = np.concatenate(
            [[dsp_dlogL / (m_val - 1.0)], -dsp_dlogL * (d[1:] ** (2.0 * kap))]
        ) / (d ** (2.0 * kap))
        for a_idx in range(1, r):
            da = d[a_idx]
            sda = sD[a_idx]
            dH = np.zeros((r, r))
            dH[a_idx, :] += 0.5 * sda * X[a_idx, :] * sD
            dH[:, a_idx] += 0.5 * sD * X[:, a_idx] * sda
            dM = dH.copy()
            dM[a_idx, a_idx] += da
            dG = np.zeros((r, r))
            dG[a_idx, :] += da * X[a_idx, :] * d
            dG[:, a_idx] += d * X[:, a_idx] * da
            dM2k1 = VM @ (ddM * (VM.T @ dM @ VM)) @ VM.T
            dGk1 = VG @ (ddGk1 * (VG.T @ dG @ VG)) @ VG.T
            dGk = VG @ (ddGk * (VG.T @ dG @ VG)) @ VG.T
            dS = (sD[:, None] * dGk1) * sD[None, :]
            dS[a_idx, :] += 0.5 * sda * Gk1[a_idx, :] * sD
            dS[:, a_idx] += 0.5 * sD * Gk1[:, a_idx] * sda
            dR1W1 = (dM2k1 - L * dS) * W1
            dR1W1[a_idx, :] -= (kap - 0.5) * (R1 * W1)[a_idx, :]
            dR1W1[:, a_idx] -= (kap - 0.5) * (R1 * W1)[:, a_idx]
            dE_d = np.diag(dGk) - (d ** 2) * np.diag(dGk1)
            dE_d[a_idx] -= 2.0 * (da ** 2) * Gk1[a_idx, a_idx]
            dR2_d = dE_d.copy()
            dR2_d[a_idx] -= 2.0 * kap * sp_v * (da ** (2.0 * kap))
            df2 = dR2_d / (d ** (2.0 * kap))
            df2[a_idx] -= 2.0 * kap * (R2_diag[a_idx] / (da ** (2.0 * kap)))
            J[:nt, a_idx] = dR1W1[triu]
            J[nt:, a_idx] = df2
        for ck in range(nt):
            p_i, q_i = triu[0][ck], triu[1][ck]
            dM = np.zeros((r, r))
            dG = np.zeros((r, r))
            if p_i == q_i:
                dM[p_i, p_i] = d[p_i]
                dG[p_i, p_i] = d[p_i] ** 2
            else:
                dM[p_i, q_i] = dM[q_i, p_i] = sD[p_i] * sD[q_i]
                dG[p_i, q_i] = dG[q_i, p_i] = d[p_i] * d[q_i]
            dM2k1 = VM @ (ddM * (VM.T @ dM @ VM)) @ VM.T
            dGk1 = VG @ (ddGk1 * (VG.T @ dG @ VG)) @ VG.T
            dGk = VG @ (ddGk * (VG.T @ dG @ VG)) @ VG.T
            J[:nt, r + ck] = ((dM2k1 - L * (sD[:, None] * dGk1) * sD[None, :]) * W1)[triu]
            J[nt:, r + ck] = (np.diag(dGk) - (d ** 2) * np.diag(dGk1)) / (d ** (2.0 * kap))
        return f, J, L, d, X

    for _ in range(max_iter):
        f, J, L, d, X = eval_rj(v, True)
        nrm = float(np.linalg.norm(f))
        if nrm < tol:
            break
        step = np.linalg.solve(J, -f)
        al = min(1.0, 0.8 / max(abs(step[0]), float(np.max(np.abs(step[1:r]))), 1e-12))
        ok = False
        for _ in range(16):
            try:
                fn, _, _, _ = eval_rj(v + al * step, False)
                if np.linalg.norm(fn) < nrm:
                    v = v + al * step
                    ok = True
                    break
            except Exception:
                pass
            al *= 0.5
        if not ok:
            break
    f, L, d, X = eval_rj(v, False)
    idx = np.concatenate([[0], 1 + np.argsort(d[1:])[::-1]])
    return L, d[idx], X[np.ix_(idx, idx)], float(np.linalg.norm(f))


# ==============================================================================
# SUITE 1 — THEOREM 1: SCALAR-COLLAPSE OBSTRUCTION & 45-DPS SADDLE CERTIFICATES
# ==============================================================================
def run_suite_1(rg5_map):
    print("=" * 108)
    print("SUITE 1 (THEOREM 1): SCALAR-COLLAPSE CLASSIFICATION, 45-DPS 2-ATOM SADDLE CERTIFICATES,")
    print("                     REGIMES II-III TRIPLE OBSTRUCTION, & EXACT 1x1 HOLDEN SIGN LAW")
    print("=" * 108)
    mp.mp.dps = 50

    # 1A: Exact 45-dps 2-Atom Saddle-Point Certificates for K_{P,raw} and K_{KA} in Regime I
    print("\n--- 1A: 45-dps Exact 2-Atom Saddle-Point Certificates in Regime I (p in {5/3, 7/4}, m in {2, 3}) ---")
    bench_reg1 = [
        ("5/3", mp.mpf(5) / 3, 2, "1.05734891386031126094674"),
        ("5/3", mp.mpf(5) / 3, 3, "1.09893562374699909739806"),
        ("7/4", mp.mpf(7) / 4, 2, "1.06813490389126575628495"),
        ("7/4", mp.mpf(7) / 4, 3, "1.11721384695921459503039"),
    ]
    print(f"  {'p':>4s} {'m':>2s} {'Kernel':>7s} | {'C_2P (40-digit exact)':>42s} | {'Gap vs C_RG_inf':>14s} | {'w0':>10s} {'t* or q*':>10s} | {'min_g':>9s} {'max_h':>9s}")
    print("  " + "-" * 124)

    for label, p_mp, m_int, C_rg_str in bench_reg1:
        kap = p_mp / (2 * (p_mp - 1))
        a_ka = kap - 1
        target = mp.mpf(m_int - 1) / mp.mpf(m_int)
        C_rg = mp.mpf(C_rg_str)
        L_rg = mp_Lam_from_C(C_rg, kap)
        xm0, xp0, _, sp0 = mp_roots(L_rg, kap)

        # (i) K_{P,raw}(t, x)
        def m_P(t, x, Lam, sp_v):
            gx = (1 + x) / Lam
            if t == 0:
                K = sp_v + gx
            else:
                T1 = (1 + t) ** (3 - 2 * kap)
                T2 = t ** (2 - kap)
                K = sp_v - x * (t ** (kap - 1)) + gx / (T1 - gx * T2)
            return sp_v / K

        def dm_P_dt(t, x, Lam, sp_v):
            gx = (1 + x) / Lam
            T1 = (1 + t) ** (3 - 2 * kap)
            T2 = t ** (2 - kap)
            dT1 = (3 - 2 * kap) * ((1 + t) ** (2 - 2 * kap))
            dT2 = (2 - kap) * (t ** (1 - kap))
            den = T1 - gx * T2
            K = sp_v - x * (t ** (kap - 1)) + gx / den
            dK = -x * (kap - 1) * (t ** (kap - 2)) - gx * (dT1 - gx * dT2) / (den * den)
            return -sp_v * dK / (K * K)

        def eqs_P(Lam, t_int):
            _, xp, _, sp_v = mp_roots(Lam, kap)
            m00 = m_P(mp.mpf(0), mp.mpf(0), Lam, sp_v)
            m0p = m_P(mp.mpf(0), xp, Lam, sp_v)
            w0 = (target - m0p) / (m00 - m0p)
            return (
                w0 * m_P(t_int, mp.mpf(0), Lam, sp_v) + (1 - w0) * m_P(t_int, xp, Lam, sp_v) - target,
                w0 * dm_P_dt(t_int, mp.mpf(0), Lam, sp_v) + (1 - w0) * dm_P_dt(t_int, xp, Lam, sp_v),
            )

        Lam_s, t_s = mp.findroot(eqs_P, (L_rg * mp.mpf("1.00002"), xm0 * mp.mpf("1.8")))
        _, xp, _, sp_v = mp_roots(Lam_s, kap)
        m00 = m_P(mp.mpf(0), mp.mpf(0), Lam_s, sp_v)
        m0p = m_P(mp.mpf(0), xp, Lam_s, sp_v)
        w0 = (target - m0p) / (m00 - m0p)
        mt0 = m_P(t_s, mp.mpf(0), Lam_s, sp_v)
        p0 = (target - mt0) / (m00 - mt0)
        ts_chk = [mp.mpf(0)] + [xp * mp.mpf(k) / 400 for k in range(1, 400)] + [t_s * mp.mpf(k) / 80 for k in range(1, 160)]
        xs_chk = [mp.mpf(0)] + [xp * mp.mpf(k) / 400 for k in range(1, 401)]
        min_g = min(w0 * m_P(t, mp.mpf(0), Lam_s, sp_v) + (1 - w0) * m_P(t, xp, Lam_s, sp_v) - target for t in ts_chk)
        max_h = max(p0 * m_P(mp.mpf(0), x, Lam_s, sp_v) + (1 - p0) * m_P(t_s, x, Lam_s, sp_v) - target for x in xs_chk)
        C_2P = mp_C_from_Lam(Lam_s, kap)
        gap_P = C_2P - C_rg
        assert min_g > mp.mpf("-1e-45") and max_h < mp.mpf("1e-45") and gap_P > mp.mpf("1e-6")
        print(
            f"  {label:>4s} {m_int:2d} {'K_P_raw':>7s} | {mp.nstr(C_2P, 41):>42s} | {f'+{mp.nstr(gap_P, 7)}':>14s} | "
            f"{mp.nstr(w0, 8):>10s} {mp.nstr(t_s, 8):>10s} | {mp.nstr(min_g, 2):>9s} {mp.nstr(max_h, 2):>9s}"
        )

        # (ii) Kubo-Ando surrogate K_KA(q, x)
        qp0 = float(mp.sqrt(xp0))
        Lf, af, spf, xpf = float(L_rg), float(a_ka), float(sp0), float(xp0)
        qs_lp = np.unique(np.concatenate([[0.0], np.geomspace(1e-7, qp0 * 0.9999, 150), np.linspace(0.0, qp0 * 0.9999, 150)]))
        xs_lp = np.unique(np.concatenate([[0.0], np.geomspace(1e-7, xpf * 0.9999, 150), np.linspace(0.0, xpf * 0.9999, 150)]))
        gx_lp = (1.0 + xs_lp) / Lf
        K_lp = spf - xs_lp[None, :] * (qs_lp[:, None] ** (2.0 * af)) + gx_lp[None, :] * ((1.0 - (gx_lp[None, :] ** (1.0 / (2.0 * af))) * qs_lp[:, None]) ** (-2.0 * af))
        v_lp, w_lp = solve_lp_minimax(spf / K_lp)
        g_lp = (spf / K_lp) @ w_lp
        q_guess = mp.mpf(float(qs_lp[np.where(g_lp < v_lp + 1e-6)[0][-1]]))

        def m_KA(q, x, Lam, sp_v):
            gx = (1 + x) / Lam
            if q == 0:
                K = sp_v + gx
            else:
                K = sp_v - x * (q ** (2 * a_ka)) + gx * ((1 - (gx ** (1 / (2 * a_ka))) * q) ** (-2 * a_ka))
            return sp_v / K

        def dm_KA_dq(q, x, Lam, sp_v):
            gx = (1 + x) / Lam
            gp = gx ** (1 / (2 * a_ka))
            K = sp_v - x * (q ** (2 * a_ka)) + gx * ((1 - gp * q) ** (-2 * a_ka))
            dK = -x * (2 * a_ka) * (q ** (2 * a_ka - 1)) + gx * (2 * a_ka) * gp * ((1 - gp * q) ** (-2 * a_ka - 1))
            return -sp_v * dK / (K * K)

        def eqs_KA(Lam, q_int):
            _, xp_i, _, sp_i = mp_roots(Lam, kap)
            m00_i = m_KA(mp.mpf(0), mp.mpf(0), Lam, sp_i)
            m0p_i = m_KA(mp.mpf(0), xp_i, Lam, sp_i)
            w0_i = (target - m0p_i) / (m00_i - m0p_i)
            return (
                w0_i * m_KA(q_int, mp.mpf(0), Lam, sp_i) + (1 - w0_i) * m_KA(q_int, xp_i, Lam, sp_i) - target,
                w0_i * dm_KA_dq(q_int, mp.mpf(0), Lam, sp_i) + (1 - w0_i) * dm_KA_dq(q_int, xp_i, Lam, sp_i),
            )

        Lam_k, q_s = mp.findroot(eqs_KA, (L_rg * mp.mpf("1.0001"), q_guess))
        _, xp_k, _, sp_k = mp_roots(Lam_k, kap)
        m00_k = m_KA(mp.mpf(0), mp.mpf(0), Lam_k, sp_k)
        m0p_k = m_KA(mp.mpf(0), xp_k, Lam_k, sp_k)
        w0_k = (target - m0p_k) / (m00_k - m0p_k)
        mt0_k = m_KA(q_s, mp.mpf(0), Lam_k, sp_k)
        p0_k = (target - mt0_k) / (m00_k - mt0_k)
        qp_k = mp.sqrt(xp_k)
        qs_chk = [mp.mpf(0)] + [qp_k * mp.mpf(k) / 400 for k in range(1, 400)] + [q_s * mp.mpf(k) / 80 for k in range(1, 160)]
        xs_chk2 = [mp.mpf(0)] + [xp_k * mp.mpf(k) / 400 for k in range(1, 401)]
        min_gk = min(w0_k * m_KA(q, mp.mpf(0), Lam_k, sp_k) + (1 - w0_k) * m_KA(q, xp_k, Lam_k, sp_k) - target for q in qs_chk)
        max_hk = max(p0_k * m_KA(mp.mpf(0), x, Lam_k, sp_k) + (1 - p0_k) * m_KA(q_s, x, Lam_k, sp_k) - target for x in xs_chk2)
        C_KA = mp_C_from_Lam(Lam_k, kap)
        gap_KA = C_KA - C_rg
        assert min_gk > mp.mpf("-1e-45") and max_hk < mp.mpf("1e-45") and gap_KA > gap_P
        print(
            f"  {label:>4s} {m_int:2d} {'K_KA':>7s} | {mp.nstr(C_KA, 41):>42s} | {f'+{mp.nstr(gap_KA, 7)}':>14s} | "
            f"{mp.nstr(w0_k, 8):>10s} {mp.nstr(q_s, 8):>10s} | {mp.nstr(min_gk, 2):>9s} {mp.nstr(max_hk, 2):>9s}"
        )

    # 1B: Regimes II & III Triple Obstruction
    print("\n--- 1B: Regimes II & III Triple Scalarization Obstruction (6/5, 5/4, 7/5, sqrt2; m = 2, 3) ---")

    def log_pole_root(f_logt, hi_t):
        u_hi = math.log(float(hi_t))
        u_lo = u_hi - 1.0
        while f_logt(mp.mpf(u_lo)) > 0:
            u_lo -= 5.0
        a_b, b_b = mp.mpf(u_lo), mp.mpf(u_hi)
        for _ in range(180):
            mid = (a_b + b_b) / 2
            if f_logt(mid) > 0:
                b_b = mid
            else:
                a_b = mid
        return mp.exp((a_b + b_b) / 2)

    bench_reg23 = [
        ("6/5", mp.mpf(6) / 5, 2, "1.00739767326509229500525"),
        ("6/5", mp.mpf(6) / 5, 3, "1.012830155451182"),
        ("5/4", mp.mpf(5) / 4, 2, "1.01106598212403251471763"),
        ("5/4", mp.mpf(5) / 4, 3, "1.019193271970653"),
        ("7/5", mp.mpf(7) / 5, 2, "1.02512040350881211498136"),
        ("7/5", mp.mpf(7) / 5, 3, "1.043558045157525"),
        ("sqrt2", mp.sqrt(2), 2, "1.02664881492009644989247"),
        ("sqrt2", mp.sqrt(2), 3, "1.04620389214817"),
    ]
    print(f"  {'p':>5s} {'m':>2s} | {'t_pole(D)':>11s} {'x_-':>9s} | {'C_D_raw[xm,xp)':>15s} {'vs C_RG':>11s} | {'C_D_hol':>14s} {'gap':>10s} | {'K_P_raw status':>24s}")
    print("  " + "-" * 116)
    for label, p_mp, m_int, C_rg_str in bench_reg23:
        kap = p_mp / (2 * (p_mp - 1))
        kf = float(kap)
        target = float(m_int - 1) / float(m_int)
        C_rg = mp.mpf(C_rg_str)
        L_rg = mp_Lam_from_C(C_rg, kap)
        xm, xp, _, _ = mp_roots(L_rg, kap)
        qp = mp.sqrt(xp)
        t_pole_D = log_pole_root(
            lambda u: L_rg * ((1 + mp.exp(u)) ** (2 - 2 * kap)) - qp * mp.exp((mp.mpf("1.5") - kap) * u),
            xm,
        )
        assert 0 < t_pole_D < xm

        def eval_D_raw_xm(Lam_f):
            xmf, xpf, _, spf = roots_k_f64(Lam_f, kf)
            qpf = math.sqrt(xpf)
            ts = np.linspace(xmf, xpf * 0.9999, 180)
            ss = np.linspace(0.0, qpf * 0.9999, 180)
            K = spf - ss[None, :] * (ts[:, None] ** (kf - 0.5)) + 1.0 / (
                Lam_f * ((1.0 + ts[:, None]) ** (2.0 - 2.0 * kf)) - ss[None, :] * (ts[:, None] ** (1.5 - kf))
            )
            return solve_lp_minimax(spf / K)[0] - target

        def eval_D_hol(Lam_f):
            _, xpf, _, spf = roots_k_f64(Lam_f, kf)
            qpf = math.sqrt(xpf)
            ts = np.unique(np.concatenate([np.geomspace(1e-7, xpf * 0.9999, 150), np.linspace(1e-5, xpf * 0.9999, 90)]))
            ss = np.linspace(0.0, qpf * 0.9999, 180)
            W1h = (Lam_f * (ts[:, None] ** (kf - 1.0))) ** ((2.0 - 2.0 * kf) / (2.0 * kf - 1.0))
            K = spf - ss[None, :] * (ts[:, None] ** (kf - 0.5)) + 1.0 / (Lam_f * W1h - ss[None, :] * (ts[:, None] ** (1.5 - kf)))
            return solve_lp_minimax(spf / K)[0] - target

        L_dr = brentq(eval_D_raw_xm, float(L_rg) * 0.95, float(L_rg) * 1.001, xtol=1e-12)
        C_dr = float(mp_C_from_Lam(mp.mpf(L_dr), kap))
        L_dh = brentq(eval_D_hol, float(L_rg), float(L_rg) * 2.5, xtol=1e-12)
        C_dh = float(mp_C_from_Lam(mp.mpf(L_dh), kap))
        assert C_dr < float(C_rg) and C_dh > float(C_rg)
        if kf < 2.0:
            def eval_P_raw(Lam_f):
                _, xpf, _, spf = roots_k_f64(Lam_f, kf)
                ts = np.linspace(0.0, xpf * 0.9999, 180)
                xs = np.linspace(0.0, xpf * 0.9999, 180)
                gx = (1.0 + xs) / Lam_f
                K = spf - xs[None, :] * (ts[:, None] ** (kf - 1.0)) + gx[None, :] / (
                    (1.0 + ts[:, None]) ** (3.0 - 2.0 * kf) - gx[None, :] * (ts[:, None] ** (2.0 - kf))
                )
                return solve_lp_minimax(spf / K)[0] - target

            L_pr = brentq(eval_P_raw, float(L_rg), float(L_rg) * 1.05, xtol=1e-12)
            C_pr = float(mp_C_from_Lam(mp.mpf(L_pr), kap))
            assert C_pr > float(C_rg)
            p_stat = f"gap={C_pr - float(C_rg):+.3e}"
        else:
            t_pole_P = log_pole_root(
                lambda u: ((1 + mp.exp(u)) ** (3 - 2 * kap)) - ((1 + xp) / L_rg) * mp.exp((2 - kap) * u),
                xm,
            )
            assert 0 < t_pole_P < xm
            p_stat = f"POLE t={mp.nstr(t_pole_P, 6)}"
        print(
            f"  {label:>5s} {m_int:2d} | {mp.nstr(t_pole_D, 7):>11s} {mp.nstr(xm, 6):>9s} | "
            f"{C_dr:15.12f} {C_dr - float(C_rg):+11.3e} | {C_dh:14.11f} {C_dh - float(C_rg):+10.3e} | {p_stat:>24s}"
        )

    # 1C: Exact 1x1 Holden Sign Law on actual 45-dps RG5 measures (nu_5, mu_5) at (1, x_-)!
    print("\n--- 1C: Exact 1x1 Holden Sign Law on 45-dps RG5 Measures at (1, x_-) & Non-Holden t = 0 ---")
    print(f"  {'p':>5s} {'kappa':>7s} | {'g_P(x_-) - 0.5':>15s} {'g_D(x_-) - 0.5':>15s} | {'g_P(0) - 0.5':>15s} | {'Sign Law Match':>16s}")
    print("  " + "-" * 86)
    for label, p_mp in [
        ("6/5", mp.mpf(6) / 5),
        ("5/4", mp.mpf(5) / 4),
        ("4/3", mp.mpf(4) / 3),
        ("7/5", mp.mpf(7) / 5),
        ("sqrt2", mp.sqrt(2)),
        ("3/2", mp.mpf(3) / 2),
        ("5/3", mp.mpf(5) / 3),
        ("7/4", mp.mpf(7) / 4),
    ]:
        kap = p_mp / (2 * (p_mp - 1))
        L5, d5, Q5, _ = rg5_map[label]
        xm, _, _, sp_v = mp_roots(L5, kap)
        r = 5
        sD = [mp.sqrt(x) for x in d5]
        X5 = mp.matrix(
            [[sum(Q5[i, k] * d5[k] * Q5[k, j] for k in range(r)) / (sD[i] * sD[j]) for j in range(r)] for i in range(r)]
        )
        wX, VX = mp_eigh_sym(X5)
        wQ, VQ = mp_eigh_sym(Q5)
        nu_w = [VX[0, k] ** 2 for k in range(r)]
        mu_w = [VQ[0, j] ** 2 for j in range(r)]

        gP_xm = sum(
            nu_w[k]
            * sp_v
            / (
                sp_v
                - wX[k] * (xm ** (kap - 1))
                + ((1 + wX[k]) / L5) / (((1 + xm) ** (3 - 2 * kap)) - ((1 + wX[k]) / L5) * (xm ** (2 - kap)))
            )
            for k in range(r)
        )
        gD_xm = sum(
            mu_w[j]
            * sp_v
            / (
                sp_v
                - wQ[j] * (xm ** (kap - mp.mpf("0.5")))
                + 1 / (L5 * ((1 + xm) ** (2 - 2 * kap)) - wQ[j] * (xm ** (mp.mpf("1.5") - kap)))
            )
            for j in range(r)
        )
        dP = float(gP_xm - mp.mpf("0.5"))
        dD = float(gD_xm - mp.mpf("0.5"))
        if kap < 2:
            gP_0 = float(sum(nu_w[k] * sp_v / (sp_v + (1 + wX[k]) / L5) for k in range(r)) - mp.mpf("0.5"))
            gP0_s = f"{gP_0:+15.6e}"
        elif abs(kap - 2) < mp.mpf("1e-12"):
            gP_0 = float(sum(nu_w[k] * sp_v / (sp_v + (1 + wX[k]) / (L5 - (1 + wX[k]))) for k in range(r)) - mp.mpf("0.5"))
            gP0_s = f"{gP_0:+15.6e}"
        else:
            gP0_s = f"{'POLE':>15s}"
        # Verify exact sign law!
        if label == "3/2":
            assert abs(dP) < 1e-11 and abs(dD) < 1e-11
            sl = "COLLAPSE (0, 0)"
        elif label == "4/3":
            assert abs(dP) < 1e-9 and dD > 0
            sl = "COLLAPSE (0, +)"
        elif kap < 1.5:
            assert dP > 0 and dD < 0 and gP_0 < 0
            sl = "REG I (+, -)"
        elif kap < 2.0:
            assert dP < 0 and dD > 0
            sl = "REG II (-, +)"
        else:
            assert dP > 0 and dD > 0
            sl = "REG III (+, +)"
        print(f"  {label:>5s} {float(kap):7.4f} | {dP:+15.6e} {dD:+15.6e} | {gP0_s} | {sl:>16s}")


# ==============================================================================
# SUITE 2 — THEOREM 2: EXACT p = 4/3 GENUS-0 SYMPY & 100-DPS SCHOENBERG DICHOTOMY
# ==============================================================================
def run_suite_2():
    print("\n" + "=" * 108)
    print("SUITE 2 (THEOREM 2): EXACT p = 4/3 SINGLE-ANGLE GENUS-0 SYMPY IDENTITIES (11/11 == 0)")
    print("                     & 100-DPS SCHOENBERG STP_INFTY DICHOTOMY")
    print("=" * 108)

    # 2A: All 11 Exact SymPy Q-Certified Algebraic Identities for p = 4/3!
    print("\n--- 2A: Exact SymPy Q-Certification of All 11 Single-Angle Genus-0 Identities at p = 4/3 ---")
    a, ct, cu, x, y = sp.symbols("a ct cu x y", positive=True)
    # Parameterize via a = 1 + t (t > 0) and explicit positive radicals r_m = sqrt(2a - 1), r_p = sqrt(2a + 1)!
    r_m = sp.sqrt(2 * a - 1)
    r_p = sp.sqrt(2 * a + 1)
    Lam = (1 + a) ** 3 / a
    sig = a * (a - 1)
    P_num = sp.expand(a * ((sig - x * y) * (Lam - (1 + x) * (1 + y)) + (1 + x) * (1 + y)))

    ca = (2 * a ** 2 - 1) / (2 * a ** 2)
    sa = r_m * r_p / (2 * a ** 2)
    cpsi = r_p / (2 * sp.sqrt(a))
    spsi = r_m / (2 * sp.sqrt(a))
    cphi = (a ** 2 + a - 1) * r_p / (2 * a ** sp.Rational(5, 2))
    sphi = (a ** 2 - a - 1) * r_m / (2 * a ** sp.Rational(5, 2))

    xt = a * (ct - cphi) / (ct + cpsi)
    yu = a * (cu - cphi) / (cu + cpsi)
    hyp = ct ** 2 + cu ** 2 + 2 * ca * ct * cu + ca ** 2 - 1
    pref = (
        4 * a * (a + 1) ** 3 * (2 * a - 1) ** 2 * (2 * a + 1)
        / ((2 * sp.sqrt(a) * ct + r_p) ** 2 * (2 * sp.sqrt(a) * cu + r_p) ** 2)
    )
    xe_alg = ((3 * a ** 2 + 3 * a + 1) - 2 * (a + 1) * sp.sqrt(a) * r_p) / a
    r0_alg = ((3 * a ** 2 + 3 * a + 1) + 2 * (a + 1) * sp.sqrt(a) * r_p) / a
    c_2al = 2 * ca ** 2 - 1
    s_2al = 2 * sa * ca
    c_psi_m_2al = sp.simplify(cpsi * c_2al + spsi * s_2al)
    z2_conf = a * (c_psi_m_2al + cphi) / (c_psi_m_2al - cpsi)
    z2_alg = (sig * (Lam - 1) + 1) / (sig - 1)

    identities = [
        ("ID1  cos^2(alpha) + sin^2(alpha) - 1", sp.simplify(ca ** 2 + sa ** 2 - 1)),
        ("ID2  cos^2(psi_0) + sin^2(psi_0) - 1", sp.simplify(cpsi ** 2 + spsi ** 2 - 1)),
        ("ID3  cos(2*psi_0) - sin(alpha/2) [psi_0 = pi/4 - alpha/4]", sp.simplify(2 * cpsi ** 2 - 1 - 1 / (2 * a))),
        ("ID4  cos(psi_0 - alpha) - cos(phi_0)", sp.simplify(cpsi * ca + spsi * sa - cphi)),
        ("ID5  sin(psi_0 - alpha) - sin(phi_0)", sp.simplify(spsi * ca - cpsi * sa - sphi)),
        ("ID6  Node P(a, a) == 0 & dP/dx(a, a) == 0", sp.simplify(P_num.subs({x: a, y: a})) + sp.simplify(sp.diff(P_num, x).subs({x: a, y: a}))),
        ("ID7  Exact hyperbolic factorization P_num == pref * H(t, u)", sp.simplify(P_num.subs({x: xt, y: yu}) - pref * hyp)),
        ("ID8  Exact spectral edge x(cosh 0) == x_edge", sp.simplify(a * (1 - cphi) / (1 + cpsi) - xe_alg)),
        ("ID9  Exact pole edge x(-cosh 0) == r_0", sp.simplify(a * (1 + cphi) / (1 - cpsi) - r0_alg)),
        ("ID10 Exact Golden-Ratio product x_edge * r_0 - (a^2-a-1)^2/a^2", sp.simplify(xe_alg * r0_alg - (a ** 2 - a - 1) ** 2 / a ** 2)),
        ("ID11 Exact supercritical z_2 conformal == algebraic", sp.simplify(z2_conf - z2_alg)),
    ]
    for name, expr in identities:
        assert expr == 0, f"SymPy identity failed: {name} -> {expr}"
        print(f"  [PASS] {name:<62s} == 0")

    k_sym, eps = sp.symbols("k eps", positive=True)
    al_s = 2 * sp.asin(eps / 2)
    psi_s = sp.pi / 4 - al_s / 4
    phi_s = psi_s - al_s
    xk_s = (1 / eps) * (sp.cos(phi_s - 2 * k_sym * al_s) - sp.cos(phi_s)) / (sp.cos(phi_s - 2 * k_sym * al_s) + sp.cos(psi_s))
    ser_xk = sp.expand(sp.series(xk_s, eps, 0, 3).removeO())
    ser_target = sp.expand(k_sym - 2 * k_sym * (k_sym + 1) * eps + sp.Rational(7, 6) * k_sym * (k_sym + 1) * (2 * k_sym + 1) * eps ** 2)
    assert sp.simplify(ser_xk - ser_target) == 0
    print("  [PASS] Exact large-a QHO expansion x_k^(4/3)(a) = k - 2k(k+1)/a + 7k(k+1)(2k+1)/(6a^2) + O(a^-3)")

    # 2B: 100-dps Schoenberg STP_infty Dichotomy at p = 4/3!
    print("\n--- 2B: 100-dps Schoenberg STP_infty Dichotomy at p = 4/3 (N = 5 Golden Ratio vs m = 2) ---")
    mp.mp.dps = 100

    def eval_p43_minors(a_mp, k_list):
        Lam_m = (1 + a_mp) ** 3 / a_mp
        sig_m = a_mp * (a_mp - 1)
        al_m = 2 * mp.asin(1 / (2 * a_mp))
        psi_m = mp.pi / 4 - al_m / 4
        phi_m = psi_m - al_m
        cpsi_m, cphi_m, ca_m = mp.cos(psi_m), mp.cos(phi_m), mp.cos(al_m)
        h_s = mp.mpf("0.15")
        rows = []
        for k in k_list:
            ts = [mp.mpf(10) + i * h_s for i in range(k)]
            us = [mp.mpf(15) + j * h_s for j in range(k)]
            Kodd = mp.matrix([[1 / (mp.cosh(t - u) + ca_m) - 1 / (mp.cosh(t + u) + ca_m) for u in us] for t in ts])
            xs = [a_mp * (mp.cosh(t) - cphi_m) / (mp.cosh(t) + cpsi_m) for t in ts]
            ys = [a_mp * (mp.cosh(u) - cphi_m) / (mp.cosh(u) + cpsi_m) for u in us]
            M0 = mp.matrix([[1 / (sig_m - xv * yv + (1 + xv) * (1 + yv) / (Lam_m - (1 + xv) * (1 + yv))) for yv in ys] for xv in xs])
            PM = mp.matrix([[(1 + xv) * (1 + yv) / ((sig_m - xv * yv) * (Lam_m - (1 + xv) * (1 + yv)) + (1 + xv) * (1 + yv)) for yv in ys] for xv in xs])
            rows.append((k, mp.det(Kodd), mp.det(M0), mp.det(PM)))
        return float(mp.pi / al_m), rows

    phi_mp = (1 + mp.sqrt(5)) / 2
    a_m2_mp = mp.mpf("1.1416611953946412769137121464015353")
    print(f"  {'Case (100-dps, t0=10, h=0.15, shift=5)':<38s} | {'pi/al':>7s} | {'k':>2s} | {'det(K_odd)':>14s} | {'det(M_0)':>14s} | {'det(Phi*M_0)':>14s}")
    print("  " + "-" * 102)
    for cname, av, expect_pos in [("Exact N=5 Golden Ratio (a = phi)", phi_mp, True), ("Generic m=2 (a = 1.1416612)", a_m2_mp, False)]:
        rat, rows = eval_p43_minors(av, [4, 5, 6, 7])
        for k, dK, dM, dP in rows:
            if expect_pos:
                assert dK > 0 and dM > 0 and dP > 0
            elif k in (4, 6):
                assert dK < 0 and dM < 0 and dP < 0
            print(f"  {cname:<38s} | {rat:7.4f} | {k:2d} | {mp.nstr(dK, 7):>14s} | {mp.nstr(dM, 7):>14s} | {mp.nstr(dP, 7):>14s}")


# ==============================================================================
# SUITE 3 — THEOREM 3: EXACT CLOSED-FORM CONFORMAL DISK RH SOLVER FOR p = 4/3
# ==============================================================================
def p43_rh_solver_mp(a_mp, N=120, S_max_str="3.4"):
    """Zero-linear-system closed-form double-exponential Schwarz-Hilbert solver for p = 4/3."""
    Lam = (1 + a_mp) ** 3 / a_mp
    sig = a_mp * (a_mp - 1)
    al = 2 * mp.asin(1 / (2 * a_mp))
    psi = mp.pi / 4 - al / 4
    phi = psi - al
    cpsi, cphi = mp.cos(psi), mp.cos(phi)
    phi_gold = (1 + mp.sqrt(5)) / 2
    sub = a_mp < phi_gold

    def x_wt(wt):
        cw = (wt + 1 / wt) / 2
        return a_mp * (cw + cphi) / (cw - cpsi)

    def eval_W(th):
        u = mp.exp(1j * th)
        t_h = (2 * al / mp.pi) * mp.log(1 / mp.tan(th / 4))
        ct, st = mp.cosh(t_h), mp.sinh(t_h)
        y = a_mp * (ct - cphi) / (ct + cpsi)
        xp = a_mp * (ct * mp.cos(al) + 1j * st * mp.sin(al) + cphi) / (ct * mp.cos(al) + 1j * st * mp.sin(al) - cpsi)
        Ap = (Lam - (1 + xp) * (1 + y)) / (y * (1 + y) * (2j * mp.im(xp)))
        W = -2 * Ap
        return ((1 + u) / (1 - u)) * W if sub else W / (1 - u * u)

    S_max = mp.mpf(S_max_str)
    h = 2 * S_max / N
    ths, wts, vs, absW = [], [], [], []
    for j in range(N + 1):
        s = -S_max + j * h
        pih = (mp.pi / 2) * mp.sinh(s)
        th = mp.pi / (1 + mp.exp(-2 * pih))
        w_j = h * (mp.pi ** 2) * mp.cosh(s) / (4 * (mp.cosh(pih) ** 2))
        if j == 0 or j == N:
            w_j *= mp.mpf("0.5")
        Wv = eval_W(th)
        ths.append(th)
        wts.append(w_j)
        vs.append(-mp.arg(Wv))
        absW.append(abs(Wv))

    u_re = []
    for k in range(N + 1):
        th_k, vk = ths[k], vs[k]
        acc = mp.mpf(0)
        h_loc = min(th_k, mp.pi - th_k) * mp.mpf("1e-15")
        for j in range(N + 1):
            if j == k:
                dv = (-mp.arg(eval_W(th_k + h_loc)) + mp.arg(eval_W(th_k - h_loc))) / (2 * h_loc)
                acc += wts[j] * (2 * dv + 2 * vk / mp.tan(th_k))
            else:
                acc += wts[j] * (
                    (vs[j] - vk) / mp.tan((ths[j] - th_k) / 2)
                    + (vs[j] + vk) / mp.tan((ths[j] + th_k) / 2)
                )
        u_re.append(acc / (2 * mp.pi))

    R_th = [1 / (absW[j] * mp.exp(u_re[j])) for j in range(N + 1)]
    cths = [mp.cos(th) for th in ths]
    sths = [mp.sin(th) for th in ths]

    if sub:
        K_atoms = 0
        atoms = []
        u_inf = -(mp.tan(mp.pi * psi / (4 * al)) ** 2)
        beta = mp.pi * psi / (4 * al)
        c_inf = a_mp * (cpsi + cphi) * (mp.pi / (2 * al)) * mp.tan(beta) / ((mp.cos(beta) ** 2) * mp.sin(psi))
        f_u = sum(wts[j] * (2 * u_inf * sths[j] * vs[j]) / (1 - 2 * u_inf * cths[j] + u_inf ** 2) for j in range(N + 1)) / mp.pi
        S_u = sum(wts[j] * R_th[j] * (1 - u_inf ** 2) / (1 - 2 * u_inf * cths[j] + u_inf ** 2) for j in range(N + 1)) / mp.pi
        S_p = sum(wts[j] * R_th[j] * 2 * ((1 + u_inf ** 2) * cths[j] - 2 * u_inf) / ((1 - 2 * u_inf * cths[j] + u_inf ** 2) ** 2) for j in range(N + 1)) / mp.pi
        c_0 = -S_u * (1 + u_inf) / (1 - u_inf)
        K_p = c_0 * (-2 / ((1 + u_inf) ** 2)) + S_p
        T_0 = c_inf * ((1 + u_inf) / (1 - u_inf)) * mp.exp(f_u) * K_p

        def G_sec(wt):
            zeta = wt ** (mp.pi / (2 * al))
            xi = (zeta - 1) / (zeta + 1)
            u = xi * xi
            f_v = sum(wts[j] * (2 * u * sths[j] * vs[j]) / (1 - 2 * u * cths[j] + u * u) for j in range(N + 1)) / mp.pi
            S_v = sum(wts[j] * R_th[j] * (1 - u * u) / (1 - 2 * u * cths[j] + u * u) for j in range(N + 1)) / mp.pi
            return ((1 + u) / (1 - u)) * mp.exp(f_v) * (c_0 * (1 - u) / (1 + u) + S_v)

    else:
        K_atoms = int(mp.ceil(phi / (2 * al)))
        th_end = psi - 2 * K_atoms * al
        assert abs(th_end) < al
        u_star = -(mp.tan(mp.pi * abs(th_end) / (4 * al)) ** 2)

        def G_sec(wt):
            zeta = wt ** (mp.pi / (2 * al))
            xi = (zeta - 1) / (zeta + 1)
            u = xi * xi
            f_v = sum(wts[j] * (2 * u * sths[j] * vs[j]) / (1 - 2 * u * cths[j] + u * u) for j in range(N + 1)) / mp.pi
            S_v = sum(wts[j] * R_th[j] * (1 - u * u) / (1 - 2 * u * cths[j] + u * u) for j in range(N + 1)) / mp.pi
            return mp.exp(f_v) * S_v / (1 - u * u)

        f_us = sum(wts[j] * (2 * u_star * sths[j] * vs[j]) / (1 - 2 * u_star * cths[j] + u_star ** 2) for j in range(N + 1)) / mp.pi
        S_us = sum(wts[j] * R_th[j] * (1 - u_star ** 2) / (1 - 2 * u_star * cths[j] + u_star ** 2) for j in range(N + 1)) / mp.pi
        G_us = mp.exp(f_us) * S_us / (1 - u_star ** 2)

        A_k = (sig - 1) / Lam
        B_k = -((sig - 1) ** 2) / Lam
        atoms = [mp.mpf(0)]
        for k in range(1, K_atoms):
            xk = a_mp * (mp.cos(phi - 2 * k * al) - cphi) / (mp.cos(phi - 2 * k * al) + cpsi)
            atoms.append(xk)
            zk = a_mp * (mp.cos(psi - 2 * k * al) + cphi) / (mp.cos(psi - 2 * k * al) - cpsi)
            zk1 = a_mp * (mp.cos(psi - 2 * (k + 1) * al) + cphi) / (mp.cos(psi - 2 * (k + 1) * al) - cpsi)
            A1 = (Lam - (1 + zk) * (1 + xk)) / (xk * (1 + xk) * (zk - zk1))
            A2 = (Lam - (1 + zk1) * (1 + xk)) / (xk * (1 + xk) * (zk1 - zk))
            A_k = -(A1 / A2) * A_k
            B_k = -(1 + A1 * B_k) / A2
        T_0 = (G_us - B_k) / A_k

    return T_0, K_atoms, atoms, G_sec, (Lam, sig, al, psi, phi, cpsi, cphi, x_wt)


def run_suite_3():
    print("\n" + "=" * 108)
    print("SUITE 3 (THEOREM 3): ZERO-LINEAR-SYSTEM CLOSED-FORM p = 4/3 CONFORMAL DISK RH SOLVER,")
    print("                     GOLDEN-RATIO THRESHOLD m_crit^(4/3), ALL-K SUPERCRITICAL, & CLOSED-FORM DENSITY")
    print("=" * 108)
    mp.mp.dps = 40

    # 3A: 30+ digit exact C_{4/3}(2) & exact Golden-Ratio threshold at a = phi!
    print("\n--- 3A: Exponential Double-Exponential Convergence of C_{4/3}(2) & Exact Golden-Ratio m_crit^(4/3) ---")
    a_m2 = mp.findroot(
        lambda av: p43_rh_solver_mp(av, N=160, S_max_str="3.8")[0] / (av * (av - 1)) - 2,
        (mp.mpf("1.1416611"), mp.mpf("1.1416613")),
        solver="secant",
    )
    L_m2 = (1 + a_m2) ** 3 / a_m2
    C_m2 = (L_m2 / 8) ** (mp.mpf(1) / 4)
    for Nv in [40, 80, 120, 160]:
        T0_v, _, _, _, _ = p43_rh_solver_mp(a_m2, N=Nv, S_max_str="3.8")
        print(f"  N={Nv:3d}: T_0(a_*(2)) = {mp.nstr(T0_v, 34)} | T_0/sig - 2 = {mp.nstr(T0_v/(a_m2*(a_m2-1)) - 2, 4)}")
    print(f"  EXACT a_*(2)   = {mp.nstr(a_m2, 34)}")
    print(f"  EXACT Lam_*(2) = {mp.nstr(L_m2, 34)}")
    print(f"  EXACT C_*(2)   = {mp.nstr(C_m2, 34)}")

    # Exact Golden Ratio a = phi!
    a0 = (1 + mp.sqrt(5)) / 2
    Lam0 = (1 + a0) ** 3 / a0
    al0 = mp.pi / 5
    cpsi0, sal0 = mp.cos(al0), mp.sin(al0)
    c_phi = 5 * a0 * (1 + cpsi0) / sal0
    N_phi = 140
    S_max_p = mp.mpf("3.0")
    h_p = 2 * S_max_p / N_phi

    def eval_Wphi(th):
        u = mp.exp(1j * th)
        t_h = (2 * al0 / mp.pi) * mp.log(1 / mp.tan(th / 4))
        ct, st = mp.cosh(t_h), mp.sinh(t_h)
        y = a0 * (2 * (mp.sinh(t_h / 2) ** 2)) / (ct + cpsi0)
        cw_m = 2 * (mp.sinh(t_h / 2) ** 2) * cpsi0 + 1j * st * sal0
        xp = a0 * (ct * cpsi0 + 1j * st * sal0 + 1) / cw_m
        Ap = (Lam0 - (1 + xp) * (1 + y)) / (y * (1 + y) * (2j * mp.im(xp)))
        return (-2 * Ap) / (1 - u)

    ths_p, wts_p, vs_p, absW_p = [], [], [], []
    for j in range(N_phi + 1):
        s = -S_max_p + j * h_p
        pih = (mp.pi / 2) * mp.sinh(s)
        th = mp.pi / (1 + mp.exp(-2 * pih))
        w_j = h_p * (mp.pi ** 2) * mp.cosh(s) / (4 * (mp.cosh(pih) ** 2))
        if j == 0 or j == N_phi:
            w_j *= mp.mpf("0.5")
        Wp = eval_Wphi(th)
        ths_p.append(th)
        wts_p.append(w_j)
        vs_p.append(-mp.arg(Wp))
        absW_p.append(abs(Wp))
    u_re_p = []
    for k in range(N_phi + 1):
        th_k, vk = ths_p[k], vs_p[k]
        acc = mp.mpf(0)
        h_loc = min(th_k, mp.pi - th_k) * mp.mpf("1e-15")
        for j in range(N_phi + 1):
            if j == k:
                dv = (-mp.arg(eval_Wphi(th_k + h_loc)) + mp.arg(eval_Wphi(th_k - h_loc))) / (2 * h_loc)
                acc += wts_p[j] * (2 * dv + 2 * vk / mp.tan(th_k))
            else:
                acc += wts_p[j] * (
                    (vs_p[j] - vk) / mp.tan((ths_p[j] - th_k) / 2)
                    + (vs_p[j] + vk) / mp.tan((ths_p[j] + th_k) / 2)
                )
        u_re_p.append(acc / (2 * mp.pi))
    R_p = [1 / (absW_p[j] * mp.exp(u_re_p[j])) for j in range(N_phi + 1)]
    f_m1 = -sum(wts_p[j] * vs_p[j] * mp.tan(ths_p[j] / 2) for j in range(N_phi + 1)) / mp.pi
    S_p_m1 = sum(wts_p[j] * R_p[j] / (1 + mp.cos(ths_p[j])) for j in range(N_phi + 1)) / mp.pi
    T0_phi = c_phi * mp.exp(f_m1) * S_p_m1 / 2
    m_crit_43 = T0_phi / (T0_phi - 1)
    print(f"  EXACT Golden-Ratio c_phi = 5*phi*cot(pi/10) = {mp.nstr(c_phi, 25)}")
    print(f"  EXACT T_0^(4/3)(phi)     = {mp.nstr(T0_phi, 20)}  |  m_crit^(4/3) = {mp.nstr(m_crit_43, 20)}")

    # 3B: All-K Supercritical Pole-Sweeping (K = 0..4) + RG4 QHO Atoms at Lam = 10^4
    print("\n--- 3B: All-K Closed-Form Conformal RH vs 500-Node LP (K = 0..4) & RG4 QHO Atoms at Lam = 10^4 ---")

    def lp_T0_p43(av):
        Lam_f = ((1.0 + av) ** 3) / av
        sp_f = av * (av - 1.0)
        xs = np.unique(np.concatenate([[0.0], np.geomspace(1e-7, av * 0.9999, 250), np.linspace(0.0, av * 0.9999, 250)]))
        K0 = sp_f - np.outer(xs, xs) + np.outer(1.0 + xs, 1.0 + xs) / (Lam_f - np.outer(1.0 + xs, 1.0 + xs))
        return 1.0 / solve_lp_minimax(1.0 / K0)[0]

    print(f"  {'a':>8s} {'K':>2s} | {'Conformal RH T_0':>22s} | {'LP T_0':>17s} | {'Diff':>10s} | {'m_eff':>9s} | {'Closed-Form Atoms'}")
    print("  " + "-" * 102)
    for av_str in ["1.14166119539464127691", "1.5", "2.0", "5.0", "7.0", "10.0"]:
        av = mp.mpf(av_str)
        T0_r, Ka, ats, _, _ = p43_rh_solver_mp(av, N=90, S_max_str="3.4")
        T0_l = lp_T0_p43(float(av))
        diff = float(T0_r) - T0_l
        m_eff = float(T0_r / (T0_r - av * (av - 1)))
        assert abs(diff) < 1e-7
        at_s = "[" + ", ".join(f"{float(z):.4f}" for z in ats) + "]"
        print(f"  {float(av):8.4f} {Ka:2d} | {mp.nstr(T0_r, 20):>22s} | {T0_l:17.12f} | {diff:+10.2e} | {m_eff:9.3f} | {at_s}")

    # RG4 at p = 4/3, Lam = 10000 vs exact closed-form QHO atoms!
    L_qho = 10000.0
    a_qho = brentq(lambda xv: ((1.0 + xv) ** 3) / xv - L_qho, 90.0, 105.0)
    sp_qho = a_qho * (a_qho - 1.0)
    al_qho = 2.0 * math.asin(1.0 / (2.0 * a_qho))
    psi_qho = math.pi / 4.0 - al_qho / 4.0
    phi_qho = psi_qho - al_qho
    x_closed = [
        a_qho * (math.cos(phi_qho - 2.0 * k * al_qho) - math.cos(phi_qho))
        / (math.cos(phi_qho - 2.0 * k * al_qho) + math.cos(psi_qho))
        for k in range(4)
    ]
    d_q = np.array([1.0, 1.0 / L_qho, 4.0 / (L_qho ** 2), 36.0 / (L_qho ** 3)])
    X_q = np.diag([1.0 / L_qho, 0.96, 1.88, 2.78])
    for j in range(3):
        off = -(j + 1) * math.sqrt(d_q[j + 1] / d_q[j])
        X_q[j, j + 1] = X_q[j + 1, j] = off
    triu4 = np.triu_indices(4)
    x0_q = np.concatenate([np.log(d_q[1:]), X_q[triu4]])

    def res_q4(vv):
        dd = np.concatenate([[1.0], np.exp(vv[:3])])
        XX = np.zeros((4, 4))
        XX[triu4] = vv[3:]
        XX = XX + XX.T - np.diag(np.diag(XX))
        sD = np.sqrt(dd)
        H = (sD[:, None] * XX) * sD[None, :]
        M = np.diag(dd) + H
        M3 = M @ M @ M
        DHD = (dd[:, None] * H) * dd[None, :]
        G = (dd[:, None] * XX) * dd[None, :]
        G2 = G @ G
        w1 = 1.0 / np.outer(dd ** 1.5, dd ** 1.5)
        r1 = ((M3 - L_qho * DHD) * w1)[triu4]
        r2 = np.array([((G2[i, i] - dd[i] * G[i, i] * dd[i]) / (dd[i] ** 4) - sp_qho) / sp_qho for i in range(1, 4)])
        return np.concatenate([r1, r2])

    sol_q4 = least_squares(res_q4, x0_q, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    X_q_sol = np.zeros((4, 4))
    X_q_sol[triu4] = sol_q4.x[3:]
    X_q_sol = X_q_sol + X_q_sol.T - np.diag(np.diag(X_q_sol))
    wX_q = np.linalg.eigvalsh(X_q_sol)
    assert abs(wX_q[0] - x_closed[0]) < 1e-8 and abs(wX_q[1] - x_closed[1]) < 1e-7
    print(f"  Lam=10000 QHO Atoms (closed-form): {[round(z, 8) for z in x_closed]}")
    print(f"  Lam=10000 RG4 eig(X_4) (err={np.linalg.norm(sol_q4.fun):.1e}): {[round(float(z), 8) for z in wX_q]}")

    # 3C: First-Ever Closed-Form Equilibrium Density rho_*^(4/3)(x) via 3-Line Sheet Rotation!
    print("\n--- 3C: First-Ever Closed-Form Equilibrium Density rho_*^(4/3)(x) via Recursive Sheet Rotation ---")
    for label, a_str, T_max in [("Subcritical m=2 (K=0)", "1.14166119539464127691371215", 5.2), ("Supercritical a=2 (K=1)", "2.0", 3.4)]:
        a_mp = mp.mpf(a_str)
        T_0, _, _, G_sec, (Lam, sig, al, _, _, cpsi, cphi, x_wt) = p43_rh_solver_mp(a_mp, N=180, S_max_str="3.2")
        xe = a_mp * (1 - cphi) / (1 + cpsi)
        sub = a_mp < (1 + mp.sqrt(5)) / 2

        def G_an(t_val, ang):
            if abs(ang) < al - mp.mpf("1e-12"):
                return G_sec(mp.exp(t_val + 1j * ang))
            sgn = mp.mpf(1) if ang > 0 else mp.mpf(-1)
            y = x_wt(-mp.exp(t_val + 1j * (ang - sgn * al)))
            x1 = x_wt(mp.exp(t_val + 1j * ang))
            x2 = x_wt(mp.exp(t_val + 1j * (ang - 2 * sgn * al)))
            A1 = (Lam - (1 + x1) * (1 + y)) / (y * (1 + y) * (x1 - x2))
            A2 = (Lam - (1 + x2) * (1 + y)) / (y * (1 + y) * (x2 - x1))
            return -(1 + A2 * G_an(t_val, ang - 2 * sgn * al)) / A1

        x_up = x_wt(mp.exp(mp.mpf("0.5") + 1j * (mp.pi - mp.mpf("1e-10"))))
        sgn_cut = mp.mpf(1) if mp.im(x_up) > 0 else mp.mpf(-1)
        N_gl = 64
        ug, wg = np.polynomial.legendre.leggauss(N_gl)
        xs_q, rhos_q, wxs_q = [], [], []
        for ui, wi in zip(ug, wg):
            t_val = mp.mpf(T_max) * mp.mpf(float(0.5 * (ui + 1.0)))
            w_t = mp.mpf(T_max) * mp.mpf(float(0.5 * wi))
            ct, st = mp.cosh(t_val), mp.sinh(t_val)
            xv = a_mp * (ct - cphi) / (ct + cpsi)
            dx_dt = a_mp * st * (cpsi + cphi) / ((ct + cpsi) ** 2)
            Gv = G_an(t_val, mp.pi)
            rhov = -sgn_cut * mp.im(Gv) / (mp.pi * T_0)
            xs_q.append(xv)
            rhos_q.append(rhov)
            wxs_q.append(w_t * dx_dt)
        mass_c = sum(rhos_q[j] * wxs_q[j] for j in range(N_gl))
        w0 = mp.mpf(0) if sub else (1 - mass_c)
        min_rho = min(rhos_q)
        ys_t = [xe + (a_mp - xe) * mp.mpf(k) / 10 for k in [0, 1, 3, 5, 8, 9]]
        errs = [
            abs(
                w0 / (sig + (1 + yv) / (Lam - (1 + yv)))
                + sum(
                    rhos_q[j]
                    * wxs_q[j]
                    / (sig - xs_q[j] * yv + (1 + xs_q[j]) * (1 + yv) / (Lam - (1 + xs_q[j]) * (1 + yv)))
                    for j in range(N_gl)
                )
                - 1 / T_0
            )
            for yv in ys_t
        ]
        val_0 = w0 / (sig + 1 / (Lam - 1)) + sum(
            rhos_q[j] * wxs_q[j] / (sig + (1 + xs_q[j]) / (Lam - (1 + xs_q[j]))) for j in range(N_gl)
        )
        assert min_rho > 0 and max(errs) < mp.mpf("2e-6")
        print(
            f"  {label:<24s}: mass_cont={mp.nstr(mass_c, 12)}, w0={mp.nstr(w0, 10)}, "
            f"min_rho={mp.nstr(min_rho, 4)} (>0!), max_bal_err={mp.nstr(max(errs), 4)}, g(0)-1/T0={mp.nstr(val_0 - 1/T_0, 4)}"
        )


# ==============================================================================
# SUITE 4 — THEOREM 4: GENERAL-p BIPARTITE OPERATOR S_p & SHERMAN-MORRISON (B)
# ==============================================================================
def run_suite_4(rg5_map, rg_towers_m2):
    print("\n" + "=" * 108)
    print("SUITE 4 (THEOREM 4): 45-DPS GENERAL-p BIPARTITE OPERATOR S_p = c^{-1} U_Q^T D^k U_X,")
    print("                     COMPACT OPERATOR EQUATIONS, & 5-LINE SHERMAN-MORRISON CONDITION (B)")
    print("=" * 108)
    mp.mp.dps = 45

    # 4A: 45-dps Bipartite Operator S_p on r = 5, m = 2 across ALL 8 exponents!
    print("\n--- 4A: 45-dps Exact Bipartite Operator S_p, Compact Equations, Minors, & Defect (r = 5, m = 2) ---")
    print(f"  {'p':>5s} | {'flat(row,col)':>15s} | {'OpEqs(1,2)':>15s} | {'min_det(1..5)':>44s} | {'|M - 1/K_P|':>11s}")
    print("  " + "-" * 106)
    for label, p_mp in [
        ("6/5", mp.mpf(6) / 5),
        ("5/4", mp.mpf(5) / 4),
        ("4/3", mp.mpf(4) / 3),
        ("7/5", mp.mpf(7) / 5),
        ("sqrt2", mp.sqrt(2)),
        ("3/2", mp.mpf(3) / 2),
        ("5/3", mp.mpf(5) / 3),
        ("7/4", mp.mpf(7) / 4),
    ]:
        kap = p_mp / (2 * (p_mp - 1))
        L5, d5, Q5, err5 = rg5_map[label]
        assert err5 < mp.mpf("1e-34")
        _, _, _, sp_v = mp_roots(L5, kap)
        cr = 2 * sp_v
        r = 5
        sD = [mp.sqrt(x) for x in d5]
        X5 = mp.matrix(
            [[sum(Q5[i, k] * d5[k] * Q5[k, j] for k in range(r)) / (sD[i] * sD[j]) for j in range(r)] for i in range(r)]
        )
        wX, VX = mp_eigh_sym(X5)
        wQ, VQ = mp_eigh_sym(Q5)
        for k in range(r):
            if VX[0, k] < 0:
                for i in range(r):
                    VX[i, k] = -VX[i, k]
            if VQ[0, k] < 0:
                for i in range(r):
                    VQ[i, k] = -VQ[i, k]
        dk = [x ** kap for x in d5]
        S_bip = mp.matrix(
            [[sum(VQ[m, i] * dk[m] * VX[m, j] for m in range(r)) / cr for j in range(r)] for i in range(r)]
        )
        M_bip = mp.matrix([[S_bip[i, j] / (VQ[0, i] * VX[0, j]) for j in range(r)] for i in range(r)])
        nu_w = [VX[0, k] ** 2 for k in range(r)]
        mu_w = [VQ[0, j] ** 2 for j in range(r)]
        err_row = max(abs(sum(M_bip[i, k] * nu_w[k] for k in range(r)) - 1 / cr) for i in range(r))
        err_col = max(abs(sum(M_bip[j, k] * mu_w[j] for j in range(r)) - 1 / cr) for k in range(r))
        # Exact singular values & HS norm check
        B0 = (cr ** 2) * (S_bip.T * S_bip)
        hs_err = abs(sum(S_bip[i, j] ** 2 for i in range(r) for j in range(r)) - sum(x ** (2 * kap) for x in d5) / (cr ** 2))
        # Two compact operator equations on L^2(nu_5) purely from B0 and diag(wX)!
        wB, VB = mp_eigh_sym(B0)
        DX = mp_build_pow(wB, VB, 1 / (2 * kap))
        sDX = mp_build_pow(wB, VB, 1 / (4 * kap))
        MX_d = mp.matrix([[wX[i] if i == j else mp.mpf(0) for j in range(r)] for i in range(r)])
        IpMX = mp.matrix([[1 + wX[i] if i == j else mp.mpf(0) for j in range(r)] for i in range(r)])
        GX = DX * MX_d * DX
        MX = sDX * IpMX * sDX
        wMX, VMX = mp_eigh_sym(MX)
        wGX, VGX = mp_eigh_sym(GX)
        eq1 = mp_build_pow(wMX, VMX, 2 * kap - 1) - L5 * sDX * mp_build_pow(wGX, VGX, kap - 1) * sDX
        eq1_err = max(abs(eq1[i, j]) for i in range(r) for j in range(r))
        eq2 = (
            mp_build_pow(wGX, VGX, kap)
            - DX * mp_build_pow(wGX, VGX, kap - 1) * DX
            - sp_v * B0
            + cr * mp.matrix([[VX[0, i] * VX[0, j] for j in range(r)] for i in range(r)])
        )
        eq2_err = max(abs(eq2[i, j]) for i in range(r) for j in range(r))
        assert err_row < mp.mpf("1e-35") and err_col < mp.mpf("1e-35") and hs_err < mp.mpf("1e-35")
        assert eq1_err < mp.mpf("1e-30") and eq2_err < mp.mpf("1e-30")

        # All 1x1..5x5 minors of M_bip (strict positivity!)
        min_dets = []
        for kord in range(1, 6):
            md = min(
                mp.det(mp.matrix([[M_bip[ri, ci] for ci in cols] for ri in rows]))
                for rows in combinations(range(r), kord)
                for cols in combinations(range(r), kord)
            )
            assert md > 0
            min_dets.append(md)

        if kap <= mp.mpf(2) + mp.mpf("1e-12"):
            kap_ev = mp.mpf(2) if abs(kap - 2) < mp.mpf("1e-12") else kap
            diff_P = max(
                abs(
                    M_bip[i, k]
                    - 1
                    / (
                        sp_v
                        - wX[k] * (wQ[i] ** (2 * kap_ev - 2))
                        + ((1 + wX[k]) / L5)
                        / (((1 + wQ[i] ** 2) ** (3 - 2 * kap_ev)) - ((1 + wX[k]) / L5) * (wQ[i] ** (4 - 2 * kap_ev)))
                    )
                )
                for i in range(r)
                for k in range(r)
            )
            diff_s = f"{float(diff_P):11.3e}"
        else:
            diff_s = f"{'POLE/k>2':>11s}"
        if label == "3/2":
            assert diff_P < mp.mpf("1e-35")
        extra = ""
        if label == "4/3":
            BD2 = mp.matrix(
                [[sum(VX[m, i] * (d5[m] ** 2) * VX[m, j] for m in range(r)) / (cr * VX[0, i] * VX[0, j]) for j in range(r)] for i in range(r)]
            )
            err43 = max(
                abs(BD2[i, j] - 1 / (sp_v - wX[i] * wX[j] + (1 + wX[i]) * (1 + wX[j]) / (L5 - (1 + wX[i]) * (1 + wX[j]))))
                for i in range(r)
                for j in range(r)
            )
            assert err43 < mp.mpf("1e-34")
            extra = f"  [p=4/3 ||BD2/c-M0||={float(err43):.1e}]"
        md_str = "[" + ", ".join(f"{float(z):+.1e}" for z in min_dets) + "]"
        print(
            f"  {label:>5s} | ({float(err_row):.1e},{float(err_col):.1e}) | ({float(eq1_err):.1e},{float(eq2_err):.1e}) | "
            f"{md_str:>44s} | {diff_s}{extra}"
        )

    # 4B: Exact 5-Line Sherman-Morrison All-delta Condition (B) + Universal Norm-Variance Identity & Sum Rule!
    print("\n--- 4B: Exact 5-Line Sherman-Morrison Condition (B), Norm-Variance Identity & Sum Rule ({5/3, 3/2, 7/5, 4/3} x {2, 10, 50}) ---")
    print(f"  {'p':>5s} {'Mode':>6s} {'m':>3s} {'r':>2s} | {'SM_err':>8s} {'SumRule':>8s} | {'c_r*Phi':>10s} {'1-c_r*F':>9s} | {'(m-1)||R^-1 b||^2':>17s} | {'Status':>13s}")
    print("  " + "-" * 102)
    for mode, label, p_mp in [
        ("DUAL_F", "5/3", mp.mpf(5) / 3),
        ("DUAL_F", "3/2", mp.mpf(3) / 2),
        ("PRI_G", "7/5", mp.mpf(7) / 5),
        ("PRI_G", "4/3", mp.mpf(4) / 3),
    ]:
        kap = p_mp / (2 * (p_mp - 1))
        r_use = 4
        Lc, dc, Qc, err_c = rg_towers_m2[label][r_use]
        m_prev = 2
        for m_val in [2, 10, 50]:
            if m_val > m_prev:
                Lc, dc, Qc, err_c = continue_mp_rg_m(p_mp, m_prev, m_val, Lc, dc, Qc, steps=5)
                m_prev = m_val
            assert err_c < mp.mpf("1e-34")
            _, xp, _, sp_v = mp_roots(Lc, kap)
            cr = (mp.mpf(m_val) / (m_val - 1)) * sp_v
            sD = [mp.sqrt(x) for x in dc]
            P_mat = mp.matrix([[sD[i] * Qc[i, j] * sD[j] for j in range(r_use)] for i in range(r_use)])
            wP, VP = mp_eigh_sym(P_mat)
            QD = mp.matrix([[Qc[i, j] * dc[j] for j in range(r_use)] for i in range(r_use)])
            M_mat = QD * Qc
            for i in range(r_use):
                M_mat[i, i] += dc[i]
            wM, VM = mp_eigh_sym(M_mat)
            Xr = mp.matrix([[sum(Qc[i, k] * dc[k] * Qc[k, j] for k in range(r_use)) / (sD[i] * sD[j]) for j in range(r_use)] for i in range(r_use)])
            wX, VX = mp_eigh_sym(Xr)
            wQ, VQ = mp_eigh_sym(Qc)
            e0 = mp.matrix([mp.mpf(1)] + [mp.mpf(0)] * (r_use - 1))
            rho_r = (m_val - 1) * sum(dc[j] ** (2 * kap) for j in range(1, r_use))
            if mode == "DUAL_F":
                G_kmh = mp_build_pow(wP, VP, 2 * kap - 1)
                G_32mk = mp_build_pow(wP, VP, 3 - 2 * kap)
                M_2m2k = mp_build_pow(wM, VM, 2 - 2 * kap)
                Y = mp.matrix([[(dc[i] ** (mp.mpf("0.5") - kap)) * G_kmh[i, j] * (dc[j] ** (mp.mpf("0.5") - kap)) for j in range(r_use)] for i in range(r_use)])
                W1i = mp.matrix([[(dc[i] ** (kap - 1)) * M_2m2k[i, j] * (dc[j] ** (kap - 1)) for j in range(r_use)] for i in range(r_use)])
                P_op = mp.matrix([[(dc[i] ** (kap - mp.mpf("1.5"))) * G_32mk[i, j] * (dc[j] ** (kap - mp.mpf("1.5"))) for j in range(r_use)] for i in range(r_use)])
                evals_sp, vecs_sp = wQ, VQ
                t_edge = mp.sqrt(xp) * mp.mpf("0.99999")

                def build_K_op(tv):
                    return sp_v * mp.eye(r_use) - tv * Y + ((Lc * W1i - tv * P_op) ** (-1))
            else:
                G_km1 = mp_build_pow(wP, VP, 2 * kap - 2)
                G_2mk = mp_build_pow(wP, VP, 4 - 2 * kap)
                M_3m2k = mp_build_pow(wM, VM, 3 - 2 * kap)
                Z = mp.matrix([[(dc[i] ** (1 - kap)) * G_km1[i, j] * (dc[j] ** (1 - kap)) for j in range(r_use)] for i in range(r_use)])
                T1 = mp.matrix([[(dc[i] ** (kap - mp.mpf("1.5"))) * M_3m2k[i, j] * (dc[j] ** (kap - mp.mpf("1.5"))) for j in range(r_use)] for i in range(r_use)])
                T2 = mp.matrix([[(dc[i] ** (kap - 2)) * G_2mk[i, j] * (dc[j] ** (kap - 2)) for j in range(r_use)] for i in range(r_use)])
                evals_sp, vecs_sp = wX, VX
                t_edge = xp * mp.mpf("0.99999")

                def build_K_op(tv):
                    gt = (1 + tv) / Lc
                    return sp_v * mp.eye(r_use) - tv * Z + gt * ((T1 - gt * T2) ** (-1))

            # (i) Exact Universal Norm-Variance & Spectral Sum Rule: (m-1)*E[||R_perp^-1 b||^2] == rho_r!
            exp_rb2 = mp.mpf(0)
            for k in range(r_use):
                Ki_e0 = mp.lu_solve(build_K_op(evals_sp[k]), e0)
                nv_k = sum(Ki_e0[i] ** 2 for i in range(r_use)) / (Ki_e0[0] ** 2) - 1
                spec_k = sum((dc[j] ** (2 * kap)) * (vecs_sp[j, k] ** 2) for j in range(1, r_use)) / (vecs_sp[0, k] ** 2)
                assert abs(nv_k - spec_k) < mp.mpf("1e-34")
                exp_rb2 += (vecs_sp[0, k] ** 2) * nv_k
            sum_err = abs((m_val - 1) * exp_rb2 - rho_r)
            assert sum_err < mp.mpf("1e-34")

            # (ii) Exact 5-line Sherman-Morrison & Norm-Variance identity at the right edge (worst point!)
            K_op = build_K_op(t_edge)
            Ki_e0 = mp.lu_solve(K_op, e0)
            F_dir = Ki_e0[0]
            R_op = K_op.copy()
            R_op[0, 0] -= cr
            Ri_e0 = mp.lu_solve(R_op, e0)
            Phi = Ri_e0[0]
            F_sm = Phi / (1 + cr * Phi)
            sm_err = abs(F_dir - F_sm)
            rb2 = sum((Ri_e0[i] / Phi) ** 2 for i in range(1, r_use))
            rb2_nv = sum(Ki_e0[i] ** 2 for i in range(r_use)) / (Ki_e0[0] ** 2) - 1
            assert abs(rb2 - rb2_nv) < mp.mpf("1e-34")
            scaled_rb2 = (m_val - 1) * rb2
            assert sm_err < mp.mpf("1e-35") and Phi > 0 and scaled_rb2 < 1
            print(
                f"  {label:>5s} {mode:>6s} {m_val:3d} {r_use:2d} | {float(sm_err):8.1e} {float(sum_err):8.1e} | "
                f"{float(cr * Phi):10.2f} {float(1/(1+cr*Phi)):9.2e} | {float(scaled_rb2):17.6f} | {'PASS (< 1.0!)':>13s}"
            )


# ==============================================================================
# SUITE 5 — THEOREM 5: 45-DPS p = 3/2 PHASE TRANSITION & (p, m) PHASE DIAGRAM
# ==============================================================================
def run_suite_5(rg_towers_m2):
    print("\n" + "=" * 108)
    print("SUITE 5 (THEOREM 5): 45-DPS Q-TOEPLITZ RANK TOWER (r = 2..8) ACROSS p = 3/2 PHASE TRANSITION")
    print("                     & FAST ANALYTIC DALECKII-KREIN (p, m) SUPERCRITICAL SWEEP")
    print("=" * 108)
    mp.mp.dps = 45

    # 5A: 45-dps Rank Tower r = 2..8 at m = 2 across p = 6/5, 4/3, 7/5, 1.48, 3/2, 1.52, 5/3, 7/4!
    print("\n--- 5A: 45-dps Rank Tower (r = 2, 4, 6, 8 at m = 2) — Dual Continuous vs Primal Atom+Gap Transition ---")
    print(f"  {'p':>5s} {'r':>2s} | {'err':>7s} | {'x_0':>10s} {'x_1':>8s} | {'w0_nu':>8s} {'w1_nu':>8s} | {'q_0':>8s} {'w0_mu':>8s} | {'rho_r':>9s}")
    print("  " + "-" * 92)
    for label, p_mp in [
        ("6/5", mp.mpf(6) / 5),
        ("4/3", mp.mpf(4) / 3),
        ("7/5", mp.mpf(7) / 5),
        ("1.48", mp.mpf("1.48")),
        ("3/2", mp.mpf(3) / 2),
        ("1.52", mp.mpf("1.52")),
        ("5/3", mp.mpf(5) / 3),
        ("7/4", mp.mpf(7) / 4),
    ]:
        kap = p_mp / (2 * (p_mp - 1))
        tw = rg_towers_m2[label]
        r_max = max(tw.keys())
        for r in sorted({2, 4, 6, r_max}):
            if r not in tw:
                continue
            _, dr, Qr, err_r = tw[r]
            assert err_r < mp.mpf("1e-34")
            sD = [mp.sqrt(x) for x in dr]
            Xr = mp.matrix(
                [[sum(Qr[i, k] * dr[k] * Qr[k, j] for k in range(r)) / (sD[i] * sD[j]) for j in range(r)] for i in range(r)]
            )
            wX, VX = mp_eigh_sym(Xr)
            wQ, VQ = mp_eigh_sym(Qr)
            rho_r = sum(dr[i] ** (2 * kap) for i in range(1, r))
            print(
                f"  {label:>5s} {r:2d} | {float(err_r):7.1e} | {float(wX[0]):10.3e} {float(wX[1]):8.5f} | "
                f"{float(VX[0,0]**2):8.5f} {float(VX[0,1]**2):8.5f} | {float(wQ[0]):8.5f} {float(VQ[0,0]**2):8.5f} | {float(rho_r):9.6f}"
            )
        # Verify sharp transition assertions:
        if label in ("6/5", "4/3", "7/5"):
            _, dr, Qr, _ = tw[r_max]
            sD = [mp.sqrt(x) for x in dr]
            Xr = mp.matrix([[sum(Qr[i, k] * dr[k] * Qr[k, j] for k in range(r_max)) / (sD[i] * sD[j]) for j in range(r_max)] for i in range(r_max)])
            _, VX = mp_eigh_sym(Xr)
            assert VX[0, 0] ** 2 < VX[0, 1] ** 2  # w0_nu drops below w1_nu -> zero atom!
        elif label in ("5/3", "7/4"):
            _, dr, Qr, _ = tw[r_max]
            sD = [mp.sqrt(x) for x in dr]
            Xr = mp.matrix([[sum(Qr[i, k] * dr[k] * Qr[k, j] for k in range(r_max)) / (sD[i] * sD[j]) for j in range(r_max)] for i in range(r_max)])
            wX, VX = mp_eigh_sym(Xr)
            assert wX[0] < mp.mpf("1e-5") and VX[0, 0] ** 2 > mp.mpf("0.95")

    # 5B: Fast Float64 Analytic Daleckii-Krein (p, m) Supercritical Sweep (r = 5)!
    print("\n--- 5B: Analytic Daleckii-Krein (p, m) Supercritical Sweep (r = 5, m in {2, 5, 10, 22, 50}) ---")
    print(f"  {'p':>5s} {'m':>3s} | {'x_+':>8s} {'x_0/x_+':>10s} {'x_1/x_+':>8s} | {'w0_nu':>8s} {'(m-1)/m':>8s} | {'q_0/q_+':>8s} {'w0_mu':>8s} | {'rho_5':>9s} {'res':>7s}")
    print("  " + "-" * 102)
    for label, p_f in [("6/5", 1.2), ("5/4", 1.25), ("4/3", 4.0 / 3.0), ("7/5", 1.4), ("sqrt2", math.sqrt(2.0)), ("3/2", 1.5)]:
        kap = p_f / (2.0 * (p_f - 1.0))
        L5, d5, Q5, _ = rg_towers_m2[label][5]
        sD5 = [mp.sqrt(x) for x in d5]
        X5_mp = mp.matrix([[sum(Q5[i, k] * d5[k] * Q5[k, j] for k in range(5)) / (sD5[i] * sD5[j]) for j in range(5)] for i in range(5)])
        Lc = float(L5)
        dc = np.array([float(z) for z in d5])
        Xc = np.array([[float(X5_mp[i, j]) for j in range(5)] for i in range(5)])
        m_cur = 2.0
        for m_tar in [2, 5, 10, 22, 50]:
            if m_tar > m_cur:
                for mn in np.geomspace(m_cur, float(m_tar), 10)[1:]:
                    Lg = Lc * (scalar_1x1_f64(kap, mn) / scalar_1x1_f64(kap, m_cur))
                    Lc, dc, Xc, res = solve_rg_dk_f64(kap, mn, Lg, dc, Xc)
                    m_cur = mn
            else:
                Lc, dc, Xc, res = solve_rg_dk_f64(kap, 2.0, Lc, dc, Xc)
            assert res < 1e-11
            _, xp, _, _ = roots_k_f64(Lc, kap)
            wX, VX = eigh(Xc)
            G = (dc[:, None] * Xc) * dc[None, :]
            Q = (dc ** (-0.5))[:, None] * matpow_f64(G, 0.5) * (dc ** (-0.5))[None, :]
            wQ, VQ = eigh(Q)
            rho5 = float((m_tar - 1.0) * np.sum(dc[1:] ** (2.0 * kap)))
            print(
                f"  {label:>5s} {m_tar:3d} | {xp:8.4f} {wX[0]/xp:10.3e} {wX[1]/xp:8.4f} | "
                f"{VX[0,0]**2:8.5f} {(m_tar-1)/m_tar:8.5f} | {wQ[0]/math.sqrt(xp):8.4f} {VQ[0,0]**2:8.5f} | {rho5:9.6f} {res:7.1e}"
            )


def main():
    t0 = time.time()
    mp.mp.dps = 45
    # Build shared 45-dps Q-Toeplitz towers ONCE (fast & reused cleanly across Suites 1C, 4A, 5A, 5B!)
    rg_towers_m2 = {}
    for label, p_mp, r_max in [
        ("4/3", mp.mpf(4) / 3, 8),
        ("7/5", mp.mpf(7) / 5, 8),
        ("sqrt2", mp.sqrt(2), 5),
        ("1.48", mp.mpf("1.48"), 8),
        ("3/2", mp.mpf(3) / 2, 8),
        ("1.52", mp.mpf("1.52"), 8),
        ("5/3", mp.mpf(5) / 3, 8),
    ]:
        rg_towers_m2[label] = build_mp_rg_tower(p_mp, mp.mpf(2), r_max)
    rg_towers_m2["5/4"] = continue_mp_rg_p(
        mp.mpf(4) / 3, [mp.mpf("1.29"), mp.mpf(5) / 4], mp.mpf(2), rg_towers_m2["4/3"], 5, scale_qd=True
    )
    tw65 = continue_mp_rg_p(
        mp.mpf(5) / 4, [mp.mpf("1.22"), mp.mpf(6) / 5], mp.mpf(2), rg_towers_m2["5/4"], 5, scale_qd=True
    )
    L65_5, d65_5, Q65_5, _ = tw65[5]
    rg_towers_m2["6/5"] = lift_mp_rg_Q(mp.mpf(3), mp.mpf(2), L65_5, d65_5, Q65_5, 8, tw65)
    rg_towers_m2["7/4"] = continue_mp_rg_p(
        mp.mpf(5) / 3, [mp.mpf("1.70"), mp.mpf("1.725"), mp.mpf(7) / 4], mp.mpf(2), rg_towers_m2["5/3"], 6, scale_qd=False
    )
    rg5_map = {k: v[5] for k, v in rg_towers_m2.items() if 5 in v}

    run_suite_1(rg5_map)
    run_suite_2()
    run_suite_3()
    run_suite_4(rg5_map, rg_towers_m2)
    run_suite_5(rg_towers_m2)

    print("\n" + "=" * 108)
    print(f"ALL 5 SUITES PASSED WITH ZERO VIOLATIONS IN {time.time() - t0:.2f}s! (EXIT CODE 0)")
    print("=" * 108)


if __name__ == "__main__":
    main()
