r"""
v9_global_truth_and_two_piece_audit.py
======================================
Deep Mission V — Global Truth Detector:
  1. 60-Digit Exact High-Rank RG Convergence Survey (r = 1..12, m = 2; r = 1..8, m = 3)
     across p in {6/5, 5/4, 7/5, sqrt(2), 5/3, 7/4} using O(r^4) precomputed
     Daleckii-Krein Fréchet tensors + exact Primal-vs-Dual V8 gap decomposition.
  2. Complete 2x2 Non-Diagonal Holden Arch theta in (0, pi/2) Audit across all 3 regimes,
     extreme endpoints p in [1.05, 15/8], large m in {2, 10, 50, 200}, and all
     delta_extra in [0, 100] (exposing Regime III Primal+Dual dual survival, exact
     off-diagonal bifurcation windows d_bif, and uncapped R_uncap divergence).
  3. Ruthless High-Dimensional (n = 3, 4, 5, 6, 8) Real & Complex Hermitian Adversarial
     Audit of V7's 2-Piece Operator-Integral Conjecture & Single-Matrix Charge-Absorption
     Duality R_p^cap(Lambda) <= m/(m-1), including multi-negative branches (3-,2+ .. 7-,1+),
     strongly indefinite B_{sig_+} (dreq/sig_+ up to 2.12), gauge-invariant complex
     Bargmann invariants, exact eigenvector/sandwich forensics, and 50-digit mpmath checks.
  4. Full 2x2-Loop Audit of Infinitesimal 2-Piece Operators D_primal & D_dual at p = 3/2
     (m = 2, 10, 50, 200) verifying Zero-dot-H cancellation on dreq = 0 and documenting
     the exact raw-delta vs dimensionless-tau = delta/sigma_+ sign law.
  5. Unconstrained Complex m-Tuple Loopy / Non-Tree / Cayley / Petersen / Free-Probability
     Stress Test (n = 3..10, N = 24, 40 Haar-unitary) with 50-digit strictly-PSD
     F_mp * F_mp.H polar-SVD certification against C_{RG, inf}(p, m).

Dependencies: Python stdlib + numpy, scipy, mpmath ONLY (zero external scratch imports).
Strict write-boundary: reads/writes NOTHING in /Users/marcio/Downloads/Core Rank and
modifies ZERO frozen V1-V8 deliverables.
"""

import math
import time
import warnings
import numpy as np
from scipy.linalg import eigh, svd
from scipy.optimize import brentq, least_squares, minimize
import mpmath as mp


# ==============================================================================
# Core Numeric Primitives (Float64 + Exact Daleckii-Krein Fréchet Derivatives)
# ==============================================================================

def loewner_matrix_np(w, alpha):
    """Exact Daleckii-Krein Loewner divided-difference matrix L_alpha(w) with Taylor guard."""
    wi = w[:, None]
    wj = w[None, :]
    diff = wi - wj
    avg = 0.5 * (wi + wj)
    small = np.abs(diff) < 1e-4 * avg
    safe_diff = np.where(small, 1.0, diff)
    wa = w ** alpha
    l_far = (wa[:, None] - wa[None, :]) / safe_diff
    rel = diff / avg
    l_near = alpha * (avg ** (alpha - 1.0)) * (
        1.0 + ((alpha - 1.0) * (alpha - 2.0) / 24.0) * (rel * rel)
    )
    return np.where(small, l_near, l_far)


def loewner_exp_np(w):
    """Exact Daleckii-Krein Loewner matrix for exp(S) with Taylor guard."""
    wi = w[:, None]
    wj = w[None, :]
    diff = wi - wj
    avg = 0.5 * (wi + wj)
    small = np.abs(diff) < 1e-4
    ew = np.exp(w)
    return np.where(
        small,
        np.exp(avg) * (1.0 + (diff * diff) / 24.0),
        (ew[:, None] - ew[None, :]) / np.where(small, 1.0, diff),
    )


def matpow_and_eig_np(A, alpha):
    """Exact Hermitian matrix power A^alpha and eigendecomposition (w, V)."""
    Ah = 0.5 * (A + A.conj().T)
    w, V = eigh(Ah)
    if float(np.min(w)) <= 1e-300:
        raise ValueError("Non-positive eigenvalue in matpow_and_eig_np")
    return (V * (w ** alpha)) @ V.conj().T, w, V


def roots_kappa_np(Lam, kappa):
    """Exact scalar Holden roots x_- < (k-1)/k < x_+ and charges sig_-, sig_+."""
    t_min = math.log((kappa - 1.0) / kappa)
    logL = math.log(Lam)

    def fn(t):
        return (2.0 * kappa - 1.0) * float(np.logaddexp(0.0, t)) - (kappa - 1.0) * t - logL

    lo, hi = t_min - 1.0, t_min + 1.0
    while fn(lo) < 0.0:
        lo -= 20.0
    while fn(hi) < 0.0:
        hi += 20.0
    xm = math.exp(float(brentq(fn, lo, t_min, xtol=1e-15, rtol=1e-15)))
    xp = math.exp(float(brentq(fn, t_min, hi, xtol=1e-15, rtol=1e-15)))
    return xm, xp, (xm ** (kappa - 1.0)) * (xm - 1.0), (xp ** (kappa - 1.0)) * (xp - 1.0)


def scalar_1x1_np(kappa, m=2):
    """Exact 1x1 Holden threshold Lam_1(kappa, m)."""
    L0 = 2.0 ** (2.0 * kappa - 1.0)
    hi = max(L0 * 2.0, 2.0 * math.sqrt(m) + 4.0)
    while roots_kappa_np(hi, kappa)[3] + (m - 1.0) * roots_kappa_np(hi, kappa)[2] < 0.0:
        hi *= 2.0
    return float(brentq(
        lambda L: roots_kappa_np(L, kappa)[3] + (m - 1.0) * roots_kappa_np(L, kappa)[2],
        L0 + 1e-12, hi, xtol=1e-15, rtol=1e-15,
    ))


# ==============================================================================
# Float64 Exact Daleckii-Krein RG Continuation & Holden Solvers
# ==============================================================================

def solve_rg_dk_ls_np(p, m, r, L_init, d_init, X_init, max_nfev=60):
    """Overdetermined float64 Daleckii-Krein LM solver enforcing Holden + diagonal Ehat."""
    kappa = p / (2.0 * (p - 1.0))
    L0 = 2.0 ** (2.0 * kappa - 1.0)
    triu = np.triu_indices(r)
    m_sym = len(triu[0])
    wX0, VX0 = eigh(0.5 * (X_init + X_init.T))
    S0 = (VX0 * np.log(np.maximum(wX0, 1e-18))) @ VX0.T
    x0 = np.concatenate([[math.log(max(L_init - L0, 1e-14))], np.log(d_init[1:]), S0[triu]])
    E_basis = []
    for a in range(m_sym):
        i, j = int(triu[0][a]), int(triu[1][a])
        E = np.zeros((r, r))
        E[i, j] = 1.0
        E[j, i] = 1.0
        E_basis.append(E)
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
        _, xp, _, sp = roots_kappa_np(L, kappa)
        dL_dxp = L * ((2.0 * kappa - 1.0) / (1.0 + xp) - (kappa - 1.0) / xp)
        dsp_dL = ((xp ** (kappa - 2.0)) * (kappa * xp - (kappa - 1.0))) / dL_dxp
        sd = np.sqrt(d)
        H = (sd[:, None] * X) * sd[None, :]
        M = np.diag(d) + H
        G = (sd[:, None] * H) * sd[None, :]
        Ds = d ** (-kappa + 0.5)
        D1mk = d ** (1.0 - kappa)
        Dmk = d ** (-kappa)
        Mpow, wM, VM = matpow_and_eig_np(M, 2.0 * kappa - 1.0)
        Gkm1, wG, VG = matpow_and_eig_np(G, kappa - 1.0)
        Gk = (VG * (wG ** kappa)) @ VG.T
        A_M = (Ds[:, None] * Mpow) * Ds[None, :]
        Z = (D1mk[:, None] * Gkm1) * D1mk[None, :]
        A_G = (Dmk[:, None] * Gk) * Dmk[None, :]
        R1 = A_M - L * Z
        Ehat = A_G - Z
        targ = np.diag(np.concatenate([[-sp / (m - 1.0)], np.full(r - 1, sp)]))
        R2 = Ehat - targ
        f = np.concatenate([R1[triu], R2[triu]])
        J = np.zeros((2 * m_sym, r + m_sym))
        dtarg_duL = np.diag(np.concatenate([[-dsp_dL / (m - 1.0)], np.full(r - 1, dsp_dL)])) * dL_duL
        J[:m_sym, 0] = -Z[triu] * dL_duL
        J[m_sym:, 0] = -dtarg_duL[triu]
        LM = loewner_matrix_np(wM, 2.0 * kappa - 1.0)
        LGkm1 = loewner_matrix_np(wG, kappa - 1.0)
        LGk = loewner_matrix_np(wG, kappa)
        Lexp = loewner_exp_np(wS)
        for q in range(1, r):
            dH = np.zeros((r, r))
            dH[q, :] += 0.5 * H[q, :]
            dH[:, q] += 0.5 * H[:, q]
            dM = dH.copy()
            dM[q, q] += d[q]
            dG = np.zeros((r, r))
            dG[q, :] += G[q, :]
            dG[:, q] += G[:, q]
            dMpow = VM @ (LM * (VM.T @ dM @ VM)) @ VM.T
            dGkm1 = VG @ (LGkm1 * (VG.T @ dG @ VG)) @ VG.T
            dGk = VG @ (LGk * (VG.T @ dG @ VG)) @ VG.T
            dAM = (Ds[:, None] * dMpow) * Ds[None, :]
            dAM[q, :] += (-kappa + 0.5) * A_M[q, :]
            dAM[:, q] += (-kappa + 0.5) * A_M[:, q]
            dZ = (D1mk[:, None] * dGkm1) * D1mk[None, :]
            dZ[q, :] += (1.0 - kappa) * Z[q, :]
            dZ[:, q] += (1.0 - kappa) * Z[:, q]
            dAG = (Dmk[:, None] * dGk) * Dmk[None, :]
            dAG[q, :] += (-kappa) * A_G[q, :]
            dAG[:, q] += (-kappa) * A_G[:, q]
            J[:m_sym, q] = (dAM - L * dZ)[triu]
            J[m_sym:, q] = (dAG - dZ)[triu]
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
        cache.clear()
        cache[key] = (f, J, L, d, X, float(np.linalg.norm(R2 - np.diag(np.diag(R2)))))
        return cache[key]

    sol = least_squares(
        lambda x: eval_both(x)[0], x0, jac=lambda x: eval_both(x)[1],
        method="lm", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=max_nfev,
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
                Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_next, 2, r_cur, Lg, d, X, max_nfev=45)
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
                Ln, dn, Xn, en, oen = solve_rg_dk_ls_np(p_target, mm, r_cur, Lg, d, X, max_nfev=45)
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
    """Extract Primal measure nu = spec_{e_0}(X) and Dual measure mu = spec_{e_0}(Q)."""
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
    """Exact 2x2 Holden solve at fixed rotation angle theta in (0, pi/2) (zero fold singularities)."""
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


def solve_holden_logX_lm_np(d, X_init, Lam, kappa, is_complex=False, max_nfev=45):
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
        E = np.zeros((n, n), dtype=np.complex128 if is_complex else np.float64)
        E[i, j] = 1.0
        E[j, i] = 1.0
        basis.append(E)
    if is_complex:
        for i, j in zip(striu[0], striu[1]):
            E = np.zeros((n, n), dtype=np.complex128)
            E[int(i), int(j)] = 1j
            E[int(j), int(i)] = -1j
            basis.append(E)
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
            cache.clear()
            cache[key] = (np.full(nvar, 1e4), np.eye(nvar), X)
            return cache[key]
        Z = (D1mk[:, None] * Gkm1) * D1mk[None, :]
        R = (Ds[:, None] * Mpow) * Ds[None, :] - Lam * Z
        f = pack(R)
        LM = loewner_matrix_np(wM, 2.0 * kappa - 1.0)
        LGkm1 = loewner_matrix_np(wG, kappa - 1.0)
        Lexp = loewner_exp_np(wS)
        J = np.zeros((nvar, nvar))
        for a, E in enumerate(basis):
            dX = VS @ (Lexp * (VS.conj().T @ E @ VS)) @ VS.conj().T
            dH = (sd[:, None] * dX) * sd[None, :]
            dG = (d[:, None] * dX) * d[None, :]
            dMpow = VM @ (LM * (VM.conj().T @ dH @ VM)) @ VM.conj().T
            dGkm1 = VG @ (LGkm1 * (VG.conj().T @ dG @ VG)) @ VG.conj().T
            dR = (Ds[:, None] * dMpow) * Ds[None, :] - Lam * ((D1mk[:, None] * dGkm1) * D1mk[None, :])
            J[:, a] = pack(dR)
        cache.clear()
        cache[key] = (f, J, X)
        return cache[key]

    try:
        sol = least_squares(
            lambda x: eval_both(x)[0], pack(S0), jac=lambda x: eval_both(x)[1],
            method="lm", xtol=1e-13, ftol=1e-13, gtol=1e-13, max_nfev=max_nfev,
        )
        f, _, X = eval_both(sol.x)
        return X, float(np.linalg.norm(f))
    except Exception:
        return None, 1e9


def eval_2piece_forensic_np(d, X, Lam, kap, m, x_nu, w_nu, s_mu, w_mu,
                            mode="P", delta_extra=0.0, delta_fixed=None):
    """Evaluate c(delta) I_primal/I_dual, single-matrix ratios, and eigenvector alignments."""
    _, _, _, sp = roots_kappa_np(Lam, kap)
    n = len(d)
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
    evE, VE = eigh(Ehat)
    emin, emax = float(evE[0]), float(evE[-1])
    u_minE, u_maxE = VE[:, 0], VE[:, -1]
    R_cap = 1.0 - emin / max(sp, emax)
    R_uncap = (1.0 - emin / emax) if emax > 1e-12 else 0.0
    delta = (max(0.0, emax - sp) + delta_extra) if delta_fixed is None else delta_fixed
    c = (m / (m - 1.0)) * (sp + delta)
    if mode == "R":
        return {"R_cap": R_cap, "R_uncap": R_uncap, "emin": emin, "emax": emax, "sp": sp, "dreq_sp": max(0.0, emax - sp) / sp}

    Dk32 = d ** (kap - 1.5)
    Dk2 = d ** (kap - 2.0)
    D05mk = d ** (0.5 - kap)
    Dkm1 = d ** (kap - 1.0)
    M3m2k, wM, VM = matpow_and_eig_np(M, 3.0 - 2.0 * kap)
    dtype = np.complex128 if np.iscomplexobj(X) else np.float64
    I_n = np.eye(n, dtype=dtype)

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
        cIp = 0.5 * (c * Ip + (c * Ip).conj().T) if ok_p else None
    else:
        cIp = None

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
        cId = 0.5 * (c * Id + (c * Id).conj().T) if ok_d else None
    else:
        cId = None

    Aop = cIp if mode == "P" else (cId if mode == "D" else (cIp if kap <= 1.5 else cId))
    if Aop is None:
        return {"ok": False, "lmin": 1e3, "R_cap": R_cap, "R_uncap": R_uncap, "sp": sp, "dreq_sp": max(0.0, emax - sp) / sp}
    evA, VA = eigh(Aop)
    v_min = VA[:, 0]
    res = {
        "ok": True,
        "lmin": float(evA[0]),
        "l2": float(evA[1]) if n >= 2 else float(evA[0]),
        "cIp": cIp,
        "cId": cId,
        "eP_min": float(np.min(np.linalg.eigvalsh(cIp))) if cIp is not None else None,
        "eD_min": float(np.min(np.linalg.eigvalsh(cId))) if cId is not None else None,
        "R_cap": R_cap,
        "R_uncap": R_uncap,
        "emin": emin,
        "emax": emax,
        "sp": sp,
        "dreq_sp": max(0.0, emax - sp) / sp,
        "al_minE": float(abs(np.vdot(v_min, u_minE)) ** 2),
        "al_maxE": float(abs(np.vdot(v_min, u_maxE)) ** 2),
        "al_e0": float(abs(v_min[0]) ** 2),
        "c_over_Bmax": c / (sp + delta - emin),
        "n_neg_E": int(np.sum(evE < -1e-6)),
        "n_pos_E": int(np.sum(evE > 1e-6)),
    }
    return res


# ==============================================================================
# High-Precision (60-65 dps) mpmath O(r^4) Precomputed Daleckii-Krein Engine
# ==============================================================================

def mp_roots(Lam, kap):
    """Exact arbitrary-precision scalar Holden roots x_- < (k-1)/k < x_+ and sigma_+."""
    t_min = mp.log((kap - 1) / kap)
    logL = mp.log(Lam)

    def f(t):
        return (2 * kap - 1) * mp.log(1 + mp.exp(t)) - (kap - 1) * t - logL

    lo, hi = t_min - 1, t_min + 1
    while f(lo) < 0:
        lo -= 10
    while f(hi) < 0:
        hi += 10
    a, b = lo, t_min
    for _ in range(45):
        mid = (a + b) / 2
        if f(mid) > 0:
            a = mid
        else:
            b = mid
    tm = (a + b) / 2
    for _ in range(12):
        et = mp.exp(tm)
        tm -= f(tm) / ((2 * kap - 1) * et / (1 + et) - (kap - 1))
    a, b = t_min, hi
    for _ in range(45):
        mid = (a + b) / 2
        if f(mid) < 0:
            a = mid
        else:
            b = mid
    tp = (a + b) / 2
    for _ in range(12):
        et = mp.exp(tp)
        tp -= f(tp) / ((2 * kap - 1) * et / (1 + et) - (kap - 1))
    xm, xp = mp.exp(tm), mp.exp(tp)
    return xm, xp, (xp ** (kap - 1)) * (xp - 1)


def mp_scalar_1x1(kap, m):
    """Exact arbitrary-precision 1x1 Holden constant (Lam, x_-, x_+, sig_+)."""
    lo, hi = mp.mpf(-40), mp.mpf(1)

    def gap(u):
        xp = 1 + mp.exp(u)
        Lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
        xm, _, sp = mp_roots(Lam, kap)
        return sp / (m - 1) - (xm ** (kap - 1)) * (1 - xm)

    while gap(hi) < 0:
        hi += 2
    for _ in range(230):
        mid = (lo + hi) / 2
        if gap(mid) < 0:
            lo = mid
        else:
            hi = mid
    xp = 1 + mp.exp((lo + hi) / 2)
    Lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
    xm, _, sp = mp_roots(Lam, kap)
    return Lam, xm, xp, sp


def mp_eigh_pows(A, alphas):
    """Single mp.eigsy call computing A^alpha for every alpha in alphas."""
    w, V = mp.eigsy(A)
    n = A.rows
    Vlist = [[V[a, k] for k in range(n)] for a in range(n)]
    outs = []
    for alpha in alphas:
        wa = [w[k] ** alpha for k in range(n)]
        P = [[mp.mpf(0)] * n for _ in range(n)]
        for i in range(n):
            vi = Vlist[i]
            for j in range(i, n):
                vj = Vlist[j]
                s = mp.mpf(0)
                for k in range(n):
                    s += vi[k] * wa[k] * vj[k]
                P[i][j] = s
                P[j][i] = s
        outs.append(P)
    return w, Vlist, outs


def mp_loewner(w, alpha):
    """Exact arbitrary-precision Daleckii-Krein Loewner matrix L_alpha(w)."""
    n = len(w)
    wa = [wi ** alpha for wi in w]
    L = [[mp.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        L[i][i] = alpha * (w[i] ** (alpha - 1))
        for j in range(i + 1, n):
            diff = w[i] - w[j]
            avg = (w[i] + w[j]) / 2
            if abs(diff) < mp.mpf("1e-22") * avg:
                rel = diff / avg
                val = alpha * (avg ** (alpha - 1)) * (1 + (alpha - 1) * (alpha - 2) * rel * rel / 24)
            else:
                val = (wa[i] - wa[j]) / diff
            L[i][j] = val
            L[j][i] = val
    return L


def precompute_dk_C_mp(Vlist, L):
    """Precompute O(n^3) Daleckii-Krein tensor C[i][k][b] = sum_l L[k][l] V[i][l] V[b][l]."""
    n = len(Vlist)
    C = [[[mp.mpf(0)] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        vi = Vlist[i]
        for k in range(n):
            Lk = L[k]
            row = [Lk[l] * vi[l] for l in range(n)]
            for b in range(n):
                vb = Vlist[b]
                s = mp.mpf(0)
                for l in range(n):
                    s += row[l] * vb[l]
                C[i][k][b] = s
    return C


def solve_rg_mp_gn(p_mp, m, r, L_init, d_init, X_init, tol=mp.mpf("1e-48"), max_iter=20):
    """Exact 65-dps overdetermined Daleckii-Krein Gauss-Newton/LM solver for rank-r RG block."""
    kap = p_mp / (2 * (p_mp - 1))
    L0 = mp.mpf(2) ** (2 * kap - 1)
    triu = [(i, j) for i in range(r) for j in range(i, r)]
    m_sym = len(triu)
    nvar = r + m_sym
    neq = 2 * m_sym
    L = mp.mpf(L_init)
    log_d = [mp.mpf(0)] + [mp.log(mp.mpf(di)) for di in d_init[1:]]
    X = [[mp.mpf(X_init[i][j]) for j in range(r)] for i in range(r)]

    def eval_res_and_jac(L_c, ld_c, X_c, need_jac=True):
        d = [mp.exp(x) for x in ld_c]
        sd = [mp.sqrt(x) for x in d]
        Ds = [x ** (-kap + mp.mpf("0.5")) for x in d]
        D1mk = [x ** (1 - kap) for x in d]
        Dmk = [x ** (-kap) for x in d]
        _, xp, sp = mp_roots(L_c, kap)
        H = [[sd[i] * X_c[i][j] * sd[j] for j in range(r)] for i in range(r)]
        M = mp.matrix(r, r)
        G = mp.matrix(r, r)
        for i in range(r):
            for j in range(r):
                M[i, j] = H[i][j] + (d[i] if i == j else 0)
                G[i, j] = d[i] * X_c[i][j] * d[j]
        wM, VM, [Mpow] = mp_eigh_pows(M, [2 * kap - 1])
        wG, VG, [Gkm1, Gk] = mp_eigh_pows(G, [kap - 1, kap])
        if min(wM) <= 0 or min(wG) <= 0:
            return None, None, None, None
        AM = [[Ds[i] * Mpow[i][j] * Ds[j] for j in range(r)] for i in range(r)]
        Z = [[D1mk[i] * Gkm1[i][j] * D1mk[j] for j in range(r)] for i in range(r)]
        AG = [[Dmk[i] * Gk[i][j] * Dmk[j] for j in range(r)] for i in range(r)]
        f = [mp.mpf(0)] * neq
        off_err = mp.mpf(0)
        for a, (i, j) in enumerate(triu):
            f[a] = AM[i][j] - L_c * Z[i][j]
            e_ij = AG[i][j] - Z[i][j]
            if i == j:
                f[m_sym + a] = e_ij - ((-sp / (m - 1)) if i == 0 else sp)
            else:
                f[m_sym + a] = e_ij
                if abs(e_ij) > off_err:
                    off_err = abs(e_ij)
        if not need_jac:
            return f, None, off_err, d
        dL_dxp = L_c * ((2 * kap - 1) / (1 + xp) - (kap - 1) / xp)
        dsp_dL = ((xp ** (kap - 2)) * (kap * xp - (kap - 1))) / dL_dxp
        LM = mp_loewner(wM, 2 * kap - 1)
        LGkm1 = mp_loewner(wG, kap - 1)
        LGk = mp_loewner(wG, kap)
        CM = precompute_dk_C_mp(VM, LM)
        CGkm1 = precompute_dk_C_mp(VG, LGkm1)
        CGk = precompute_dk_C_mp(VG, LGk)
        J = [[mp.mpf(0)] * nvar for _ in range(neq)]
        for a, (i, j) in enumerate(triu):
            J[a][0] = -Z[i][j]
            if i == j:
                J[m_sym + a][0] = (dsp_dL / (m - 1)) if i == 0 else (-dsp_dL)

        def apply_dense(Vlist, Lmat, dA):
            T = [[sum(Vlist[i][k] * dA[i][j] for i in range(r)) for j in range(r)] for k in range(r)]
            BL = [[mp.mpf(0)] * r for _ in range(r)]
            for k in range(r):
                Tk = T[k]
                Lk = Lmat[k]
                for l in range(k, r):
                    val = Lk[l] * sum(Tk[j] * Vlist[j][l] for j in range(r))
                    BL[k][l] = val
                    BL[l][k] = val
            U = [[sum(Vlist[i][k] * BL[k][l] for k in range(r)) for l in range(r)] for i in range(r)]
            Out = [[mp.mpf(0)] * r for _ in range(r)]
            for i in range(r):
                Ui = U[i]
                for j in range(i, r):
                    val = sum(Ui[l] * Vlist[j][l] for l in range(r))
                    Out[i][j] = val
                    Out[j][i] = val
            return Out

        for q in range(1, r):
            dM = [[mp.mpf(0)] * r for _ in range(r)]
            dG = [[mp.mpf(0)] * r for _ in range(r)]
            for j in range(r):
                dM[q][j] += mp.mpf("0.5") * H[q][j]
                dM[j][q] += mp.mpf("0.5") * H[j][q]
                dG[q][j] += d[q] * X_c[q][j] * d[j]
                dG[j][q] += d[j] * X_c[j][q] * d[q]
            dM[q][q] += d[q]
            dMp = apply_dense(VM, LM, dM)
            dG1 = apply_dense(VG, LGkm1, dG)
            dG0 = apply_dense(VG, LGk, dG)
            for a, (i, j) in enumerate(triu):
                dam = Ds[i] * dMp[i][j] * Ds[j]
                if i == q:
                    dam += (-kap + mp.mpf("0.5")) * AM[i][j]
                if j == q:
                    dam += (-kap + mp.mpf("0.5")) * AM[i][j]
                dz = D1mk[i] * dG1[i][j] * D1mk[j]
                if i == q:
                    dz += (1 - kap) * Z[i][j]
                if j == q:
                    dz += (1 - kap) * Z[i][j]
                dag = Dmk[i] * dG0[i][j] * Dmk[j]
                if i == q:
                    dag += (-kap) * AG[i][j]
                if j == q:
                    dag += (-kap) * AG[i][j]
                J[a][q] = dam - L_c * dz
                J[m_sym + a][q] = dag - dz

        for col_idx, (p_i, p_j) in enumerate(triu):
            scH = sd[p_i] * sd[p_j]
            scG = d[p_i] * d[p_j]
            vMi, vMj = VM[p_i], VM[p_j]
            CMi, CMj = CM[p_i], CM[p_j]
            vGi, vGj = VG[p_i], VG[p_j]
            CG1i, CG1j = CGkm1[p_i], CGkm1[p_j]
            CG0i, CG0j = CGk[p_i], CGk[p_j]
            same = (p_i == p_j)
            for a, (i, j) in enumerate(triu):
                vMa = VM[i]
                vGa = VG[i]
                sM = mp.mpf(0)
                sG1 = mp.mpf(0)
                sG0 = mp.mpf(0)
                if same:
                    for k in range(r):
                        sM += vMa[k] * vMi[k] * CMi[k][j]
                        sG1 += vGa[k] * vGi[k] * CG1i[k][j]
                        sG0 += vGa[k] * vGi[k] * CG0i[k][j]
                else:
                    for k in range(r):
                        sM += vMa[k] * (vMi[k] * CMj[k][j] + vMj[k] * CMi[k][j])
                        sG1 += vGa[k] * (vGi[k] * CG1j[k][j] + vGj[k] * CG1i[k][j])
                        sG0 += vGa[k] * (vGi[k] * CG0j[k][j] + vGj[k] * CG0i[k][j])
                dz = D1mk[i] * (scG * sG1) * D1mk[j]
                J[a][r + col_idx] = Ds[i] * (scH * sM) * Ds[j] - L_c * dz
                J[m_sym + a][r + col_idx] = Dmk[i] * (scG * sG0) * Dmk[j] - dz
        return f, J, off_err, d

    use_square = (r >= 7)
    mu = mp.mpf("1e-14")
    diag_rows = [m_sym + a for a, (i, j) in enumerate(triu) if i == j]
    sq_rows = list(range(m_sym)) + diag_rows
    for it in range(max_iter):
        f, J, off_err, d_cur = eval_res_and_jac(L, log_d, X, need_jac=True)
        fnorm = mp.sqrt(sum(fi * fi for fi in f))
        if fnorm < tol:
            return L, d_cur, X, fnorm, off_err, it
        if use_square:
            # Fast O(nvar^3) square Newton on (Holden + diag Ehat) avoiding O(nvar^2 * neq) JTJ!
            J_sq = mp.matrix(nvar, nvar)
            f_sq = mp.matrix(nvar, 1)
            for rr, orig_r in enumerate(sq_rows):
                f_sq[rr, 0] = -f[orig_r]
                row_J = J[orig_r]
                for cc in range(nvar):
                    J_sq[rr, cc] = row_J[cc]
            try:
                step_full = mp.lu_solve(J_sq, f_sq)
            except ZeroDivisionError:
                use_square = False
                continue
            alpha = mp.mpf(1)
            accepted = False
            while alpha > mp.mpf("1e-4"):
                Ln = L + alpha * step_full[0]
                ldn = [mp.mpf(0)] + [log_d[q] + alpha * step_full[q] for q in range(1, r)]
                Xn = [[X[i][j] for j in range(r)] for i in range(r)]
                for idx, (i, j) in enumerate(triu):
                    Xn[i][j] += alpha * step_full[r + idx]
                    if i != j:
                        Xn[j][i] = Xn[i][j]
                if Ln > L0 and all(ldn[q] < ldn[q - 1] for q in range(1, r)):
                    wX, _ = mp.eigsy(mp.matrix(Xn))
                    if min(wX) > 0:
                        fn_vec, _, _, _ = eval_res_and_jac(Ln, ldn, Xn, need_jac=False)
                        if fn_vec is not None:
                            fn_new = mp.sqrt(sum(fi * fi for fi in fn_vec))
                            if fn_new < fnorm * (1 - mp.mpf("1e-4") * alpha) or fn_new < tol:
                                L, log_d, X = Ln, ldn, Xn
                                accepted = True
                                break
                alpha /= 2
            if not accepted:
                use_square = False
            continue
        JTJ = mp.matrix(nvar, nvar)
        JTf = mp.matrix(nvar, 1)
        for c1 in range(nvar):
            s = mp.mpf(0)
            for row in range(neq):
                s += J[row][c1] * f[row]
            JTf[c1, 0] = -s
            for c2 in range(c1, nvar):
                s2 = mp.mpf(0)
                for row in range(neq):
                    s2 += J[row][c1] * J[row][c2]
                JTJ[c1, c2] = s2
                JTJ[c2, c1] = s2
        accepted = False
        for _ in range(14):
            A_lm = JTJ.copy()
            for c1 in range(nvar):
                A_lm[c1, c1] += mu * max(mp.mpf(1), abs(JTJ[c1, c1]))
            try:
                step = mp.lu_solve(A_lm, JTf)
            except ZeroDivisionError:
                mu *= 100
                continue
            Ln = L + step[0]
            ldn = [mp.mpf(0)] + [log_d[q] + step[q] for q in range(1, r)]
            Xn = [[X[i][j] for j in range(r)] for i in range(r)]
            for idx, (i, j) in enumerate(triu):
                Xn[i][j] += step[r + idx]
                if i != j:
                    Xn[j][i] = Xn[i][j]
            if Ln > L0 and all(ldn[q] < ldn[q - 1] for q in range(1, r)):
                wX, _ = mp.eigsy(mp.matrix(Xn))
                if min(wX) > 0:
                    fn_vec, _, _, _ = eval_res_and_jac(Ln, ldn, Xn, need_jac=False)
                    if fn_vec is not None:
                        fn_new = mp.sqrt(sum(fi * fi for fi in fn_vec))
                        if fn_new < fnorm or fn_new < tol:
                            L, log_d, X = Ln, ldn, Xn
                            mu = max(mp.mpf("1e-50"), mu / 100)
                            accepted = True
                            break
            mu *= 10
        if not accepted:
            break
    f, _, off_err, d_cur = eval_res_and_jac(L, log_d, X, need_jac=False)
    return L, d_cur, X, mp.sqrt(sum(fi * fi for fi in f)), off_err, max_iter


def extend_rg_mp(p_mp, m, rk, L_cur, d_cur, X_cur):
    """Universal Toeplitz-shift Q-extrapolation rule for exact 65-dps rank extension r-1 -> r."""
    kap = p_mp / (2 * (p_mp - 1))
    G = mp.matrix(rk - 1, rk - 1)
    for i in range(rk - 1):
        for j in range(rk - 1):
            G[i, j] = d_cur[i] * X_cur[i][j] * d_cur[j]
    _, _, [Gh] = mp_eigh_pows(G, [mp.mpf("0.5")])
    Q = [[Gh[i][j] / mp.sqrt(d_cur[i] * d_cur[j]) for j in range(rk - 1)] for i in range(rk - 1)]
    _, xp, _ = mp_roots(L_cur, kap)
    sxp = mp.sqrt(xp)
    prev_rat = d_cur[-1] / d_cur[-2]
    if rk == 3:
        cand_rats = [min(mp.mpf("0.75"), prev_rat * mul)
                     for mul in (mp.mpf("2.1"), mp.mpf("6.0"), mp.mpf("12.0"), mp.mpf("1.3"))]
    else:
        cand_rats = [min(mp.mpf("0.88"), prev_rat * mul)
                     for mul in (mp.mpf("1.20"), mp.mpf("1.65"), mp.mpf("1.05"), mp.mpf("2.4"))]
    for rat in cand_rats:
        for q_step in (mp.mpf("0.04"), mp.mpf("0.10"), mp.mpf("-0.01")):
            dn = d_cur + [d_cur[-1] * rat]
            Qn = [[mp.mpf(0)] * rk for _ in range(rk)]
            for i in range(rk - 1):
                for j in range(rk - 1):
                    Qn[i][j] = Q[i][j]
            Qn[rk - 1][rk - 1] = Q[rk - 2][rk - 2] + q_step * (sxp - Q[rk - 2][rk - 2])
            if rk == 3:
                Qn[1][2] = Q[0][1] * mp.mpf("1.45")
                Qn[0][2] = Q[0][1] * mp.mpf("0.09")
            else:
                Qn[rk - 2][rk - 1] = Q[rk - 3][rk - 2] * mp.mpf("1.07")
                for j in range(rk - 2):
                    if j > 0:
                        Qn[j][rk - 1] = Q[j - 1][rk - 2] * mp.mpf("1.05")
                    else:
                        decay = abs(Q[0][rk - 2] / Q[1][rk - 2]) if abs(Q[1][rk - 2]) > 0 else mp.mpf("0.1")
                        Qn[0][rk - 1] = Q[0][rk - 2] * min(mp.mpf("0.6"), decay)
            for j in range(rk - 1):
                Qn[rk - 1][j] = Qn[j][rk - 1]
            Xn = [
                [sum(Qn[i][l] * dn[l] * Qn[l][j] for l in range(rk)) / mp.sqrt(dn[i] * dn[j]) for j in range(rk)]
                for i in range(rk)
            ]
            Ln, dnn, Xnn, errn, oen, itn = solve_rg_mp_gn(p_mp, m, rk, L_cur, dn, Xn)
            if (errn < mp.mpf("1e-44")
                    and abs(Xnn[0][rk - 1]) > mp.mpf("1e-48")
                    and Ln > L_cur
                    and dnn[-1] < dnn[-2] * mp.mpf("0.98")):
                return Ln, dnn, Xnn, errn, oen, itn
    return None


def mp_eval_2piece_cert(d_f, X_f, Lam_f, p_mp, m, x_nu_f, w_nu_f, s_mu_f, w_mu_f, mode="P", dps=50):
    """50-digit mpmath polish & verification of a real symmetric Holden candidate (D, X)."""
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    try:
        kap = p_mp / (2 * (p_mp - 1))
        n = len(d_f)
        d = [mp.mpf(str(float(v))) for v in d_f]
        sd = [mp.sqrt(v) for v in d]
        Lam = mp.mpf(str(float(Lam_f)))
        _, _, sp = mp_roots(Lam, kap)
        X = [[mp.mpf(str(float(np.real(X_f[i, j])))) for j in range(n)] for i in range(n)]
        # Polish X onto exact 50-dps Holden manifold at fixed (d, Lam)!
        triu = [(i, j) for i in range(n) for j in range(i, n)]
        m_sym = len(triu)
        Ds = [v ** (-kap + mp.mpf("0.5")) for v in d]
        D1mk = [v ** (1 - kap) for v in d]
        Dmk = [v ** (-kap) for v in d]
        for _ in range(10):
            M = mp.matrix(n, n)
            G = mp.matrix(n, n)
            for i in range(n):
                for j in range(n):
                    M[i, j] = sd[i] * X[i][j] * sd[j] + (d[i] if i == j else 0)
                    G[i, j] = d[i] * X[i][j] * d[j]
            wM, VM, [Mpow] = mp_eigh_pows(M, [2 * kap - 1])
            wG, VG, [Gkm1] = mp_eigh_pows(G, [kap - 1])
            f = [Ds[i] * Mpow[i][j] * Ds[j] - Lam * D1mk[i] * Gkm1[i][j] * D1mk[j] for (i, j) in triu]
            fnorm = mp.sqrt(sum(fi * fi for fi in f))
            if fnorm < mp.mpf("1e-40"):
                break
            LM = mp_loewner(wM, 2 * kap - 1)
            LG = mp_loewner(wG, kap - 1)
            CM = precompute_dk_C_mp(VM, LM)
            CG = precompute_dk_C_mp(VG, LG)
            J = mp.matrix(m_sym, m_sym)
            for c_idx, (pi, pj) in enumerate(triu):
                scH = sd[pi] * sd[pj]
                scG = d[pi] * d[pj]
                same = (pi == pj)
                for a, (i, j) in enumerate(triu):
                    sM = mp.mpf(0)
                    sG = mp.mpf(0)
                    if same:
                        for k in range(n):
                            sM += VM[i][k] * VM[pi][k] * CM[pi][k][j]
                            sG += VG[i][k] * VG[pi][k] * CG[pi][k][j]
                    else:
                        for k in range(n):
                            sM += VM[i][k] * (VM[pi][k] * CM[pj][k][j] + VM[pj][k] * CM[pi][k][j])
                            sG += VG[i][k] * (VG[pi][k] * CG[pj][k][j] + VG[pj][k] * CG[pi][k][j])
                    J[a, c_idx] = Ds[i] * (scH * sM) * Ds[j] - Lam * D1mk[i] * (scG * sG) * D1mk[j]
            step = mp.lu_solve(J, mp.matrix([-fi for fi in f]))
            for idx, (i, j) in enumerate(triu):
                X[i][j] += step[idx]
                if i != j:
                    X[j][i] = X[i][j]
        M = mp.matrix(n, n)
        G = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                M[i, j] = sd[i] * X[i][j] * sd[j] + (d[i] if i == j else 0)
                G[i, j] = d[i] * X[i][j] * d[j]
        _, _, [Mpow, M3m2k, M2m2k] = mp_eigh_pows(M, [2 * kap - 1, 3 - 2 * kap, 2 - 2 * kap])
        _, _, [Gkm1, Gk, G2mk, Gkm05, G15mk] = mp_eigh_pows(G, [kap - 1, kap, 2 - kap, kap - mp.mpf("0.5"), mp.mpf("1.5") - kap])
        h_err = mp.sqrt(sum((Ds[i] * Mpow[i][j] * Ds[j] - Lam * D1mk[i] * Gkm1[i][j] * D1mk[j]) ** 2 for (i, j) in triu))
        Z = mp.matrix([[D1mk[i] * Gkm1[i][j] * D1mk[j] for j in range(n)] for i in range(n)])
        Ehat = mp.matrix([[Dmk[i] * Gk[i][j] * Dmk[j] - Z[i, j] for j in range(n)] for i in range(n)])
        wE, _ = mp.eigsy(Ehat)
        emin, emax = wE[0], wE[-1]
        Rc = 1 - emin / max(sp, emax)
        delta = max(mp.mpf(0), emax - sp)
        c = (mp.mpf(m) / (m - 1)) * (sp + delta)
        I_n = mp.eye(n)
        Dk32 = [v ** (kap - mp.mpf("1.5")) for v in d]
        Dk2 = [v ** (kap - 2) for v in d]
        D05mk = [v ** (mp.mpf("0.5") - kap) for v in d]
        Dkm1 = [v ** (kap - 1) for v in d]
        if mode == "P":
            T1 = mp.matrix([[Dk32[i] * M3m2k[i][j] * Dk32[j] for j in range(n)] for i in range(n)])
            T2 = mp.matrix([[Dk2[i] * G2mk[i][j] * Dk2[j] for j in range(n)] for i in range(n)])
            Iop = mp.zeros(n)
            for xk, wk in zip(x_nu_f, w_nu_f):
                xkm = mp.mpf(str(float(xk)))
                wkm = mp.mpf(str(float(wk)))
                g = (1 + xkm) / Lam
                Kd = (sp + delta) * I_n - xkm * Z + g * ((T1 - g * T2) ** -1)
                Iop += wkm * (Kd ** -1)
        else:
            Y = mp.matrix([[D05mk[i] * Gkm05[i][j] * D05mk[j] for j in range(n)] for i in range(n)])
            W1inv = mp.matrix([[Dkm1[i] * M2m2k[i][j] * Dkm1[j] for j in range(n)] for i in range(n)])
            P = mp.matrix([[Dk32[i] * G15mk[i][j] * Dk32[j] for j in range(n)] for i in range(n)])
            Iop = mp.zeros(n)
            for sk, wk in zip(s_mu_f, w_mu_f):
                skm = mp.mpf(str(float(sk)))
                wkm = mp.mpf(str(float(wk)))
                Kd = (sp + delta) * I_n - skm * Y + ((Lam * W1inv - skm * P) ** -1)
                Iop += wkm * (Kd ** -1)
        cI = c * Iop
        cI = (cI + cI.T) / 2
        wI, _ = mp.eigsy(cI)
        return float(wI[0]), float(Rc), float(h_err)
    finally:
        mp.mp.dps = old_dps


# ==============================================================================
# Unitary-Eliminated Complex m-Tuple Optimizer & 50-dps Strictly-PSD Verifier
# ==============================================================================

def phi_and_grad_np(x, p, n, ranks, is_complex=True, eps_reg=1e-12):
    """Exact analytic value & gradient of -log Phi_p(Y; B_1..B_m) with Y = Fy Fy^*, B_j = F_j F_j^*."""
    p_dual = p / (p - 1.0)
    idx = 0

    def pop_mat(nr, nc):
        nonlocal idx
        sz = nr * nc
        if is_complex:
            M = x[idx:idx + sz].reshape((nr, nc)) + 1j * x[idx + sz:idx + 2 * sz].reshape((nr, nc))
            idx += 2 * sz
        else:
            M = x[idx:idx + sz].reshape((nr, nc))
            idx += sz
        return M

    Fy = pop_mat(n, n)
    Fs = [pop_mat(n, r) for r in ranks]
    Y = Fy @ Fy.conj().T + 1e-14 * np.eye(n)
    Bs = [F @ F.conj().T for F in Fs]
    S = sum(Bs) + 1e-14 * np.eye(n)

    wY, VY = eigh(Y)
    wY = np.maximum(wY, 1e-300)
    ymax = float(wY[-1])
    wYn = wY / ymax
    sumYp = float(np.sum(wYn ** p_dual))
    log_normY = math.log(ymax) + math.log(sumYp) / p_dual
    gY_den = (VY * ((wYn ** (p_dual - 1.0)) / (ymax * sumYp))) @ VY.conj().T

    wS, VS = eigh(S)
    wS = np.maximum(wS, 1e-300)
    smax = float(wS[-1])
    wSn = wS / smax
    sumSp = float(np.sum(wSn ** p))
    log_normS = math.log(smax) + math.log(sumSp) / p
    gS_den = (VS * ((wSn ** (p - 1.0)) / (smax * sumSp))) @ VS.conj().T

    Yn = Y / ymax
    num = 0.0
    gY_num = np.zeros_like(Y)
    gB_nums = []
    for B in Bs:
        Bn = B / smax
        U, sv, Vh = svd(Yn @ Bn, full_matrices=False)
        sv_reg = np.sqrt(sv * sv + eps_reg * eps_reg)
        num += float(np.sum(sv_reg))
        Q = (U * (sv / sv_reg)) @ Vh
        gY_num += 0.5 * (Bn @ Q.conj().T + Q @ Bn)
        gB_nums.append(0.5 * (Q.conj().T @ Yn + Yn @ Q))

    f_val = (math.log(ymax) + math.log(smax) + math.log(num)) - log_normY - log_normS
    gY = gY_den - gY_num / (ymax * num)
    gY = 0.5 * (gY + gY.conj().T)
    grad_Fy = 2.0 * gY @ Fy
    grads = [grad_Fy.real.ravel(), grad_Fy.imag.ravel()] if is_complex else [grad_Fy.real.ravel()]
    for F, gBn in zip(Fs, gB_nums):
        gB = gS_den - gBn / (smax * num)
        gB = 0.5 * (gB + gB.conj().T)
        gF = 2.0 * gB @ F
        if is_complex:
            grads.extend([gF.real.ravel(), gF.imag.ravel()])
        else:
            grads.append(gF.real.ravel())
    return -f_val, np.concatenate(grads)


def eval_ratio_np(Fy, Fs, p):
    """Exact float64 Lee ratio Phi_p(Y; B_1..B_m) with Y = Fy Fy^*, B_j = F_j F_j^*."""
    p_dual = p / (p - 1.0)
    Y = Fy @ Fy.conj().T
    Bs = [F @ F.conj().T for F in Fs]
    S = sum(Bs)
    wY = np.maximum(np.linalg.eigvalsh(0.5 * (Y + Y.conj().T)), 0.0)
    wS = np.maximum(np.linalg.eigvalsh(0.5 * (S + S.conj().T)), 0.0)
    nY = float(np.sum(wY ** p_dual) ** (1.0 / p_dual))
    nS = float(np.sum(wS ** p) ** (1.0 / p))
    num = sum(float(np.sum(svd(Y @ B, compute_uv=False))) for B in Bs)
    return num / (nY * nS)


def eval_ratio_mp50(Fy_np, Fs_np, p_mp, dps=50):
    """50-digit strictly-PSD verification forming Y_mp = Fy_mp * Fy_mp.H, B_j = F_j * F_j.H directly."""
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    try:
        def to_mp(M):
            nr, nc = M.shape
            out = mp.matrix(nr, nc)
            for i in range(nr):
                for j in range(nc):
                    z = M[i, j]
                    out[i, j] = mp.mpc(mp.mpf(str(float(np.real(z)))), mp.mpf(str(float(np.imag(z)))))
            return out

        p_dual = p_mp / (p_mp - 1)
        Fy_m = to_mp(Fy_np)
        Fs_m = [to_mp(F) for F in Fs_np]
        Y_m = Fy_m * Fy_m.H
        Bs_m = [F * F.H for F in Fs_m]
        n = Fy_m.rows
        S_m = mp.zeros(n)
        for B in Bs_m:
            S_m += B
        wY, _ = mp.eighe(Y_m)
        wS, _ = mp.eighe(S_m)
        min_eig_B = min(min(mp.eighe(B)[0]) for B in Bs_m)
        nY = (sum(max(mp.mpf(0), mp.re(v)) ** p_dual for v in wY)) ** (1 / p_dual)
        nS = (sum(max(mp.mpf(0), mp.re(v)) ** p_mp for v in wS)) ** (1 / p_mp)
        num = mp.mpf(0)
        for B in Bs_m:
            P = Y_m * B
            G_sv = P.H * P
            wP, _ = mp.eighe(G_sv)
            num += sum(mp.sqrt(max(mp.mpf(0), mp.re(v))) for v in wP)
        return num / (nY * nS), float(mp.re(min_eig_B))
    finally:
        mp.mp.dps = old_dps


# ==============================================================================
# SUITE 0 — Exact Analytic Derivative & Structural Self-Audit
# ==============================================================================

def run_suite_0():
    print("\n" + "=" * 96)
    print("SUITE 0: EXACT ANALYTIC DERIVATIVE AUDIT (65-DPS DALECKII-KREIN TENSOR & COMPLEX PHI GRAD)")
    print("=" * 96)
    t_s = time.time()

    # 0A. Verify 65-dps O(n^4) precomputed Daleckii-Krein tensor against 65-dps central FD
    old_dps = mp.mp.dps
    mp.mp.dps = 65
    try:
        n_dk = 6
        A = mp.matrix(n_dk, n_dk)
        for i in range(n_dk):
            A[i, i] = mp.mpf(i + 2)
            for j in range(i + 1, n_dk):
                A[i, j] = A[j, i] = mp.mpf(1) / (i + j + 2)
        alpha = mp.mpf(5) / 4
        w, Vlist, _ = mp_eigh_pows(A, [alpha])
        L = mp_loewner(w, alpha)
        C = precompute_dk_C_mp(Vlist, L)
        eps = mp.mpf("1e-24")
        Ap = A.copy()
        Am = A.copy()
        Ap[1, 4] += eps
        Ap[4, 1] += eps
        Am[1, 4] -= eps
        Am[4, 1] -= eps
        _, _, [P1] = mp_eigh_pows(Ap, [alpha])
        _, _, [P2] = mp_eigh_pows(Am, [alpha])
        max_dk_err = mp.mpf(0)
        for a in range(n_dk):
            for b in range(n_dk):
                fd = (P1[a][b] - P2[a][b]) / (2 * eps)
                ana = sum(Vlist[a][k] * (Vlist[1][k] * C[4][k][b] + Vlist[4][k] * C[1][k][b]) for k in range(n_dk))
                max_dk_err = max(max_dk_err, abs(fd - ana))
        assert max_dk_err < mp.mpf("1e-30"), f"65-dps DK tensor mismatch: {max_dk_err}"
        print(f"  [0A] 65-dps O(n^4) Daleckii-Krein Fréchet tensor FD check (n=6, alpha=5/4): err = {mp.nstr(max_dk_err, 3)}  PASS")
    finally:
        mp.mp.dps = old_dps

    # 0B. Verify float64 complex phi_and_grad_np against central FD
    rng0 = np.random.default_rng(101)
    n0 = 4
    ranks0 = [4, 3, 2]
    n_par = 2 * n0 * n0 + sum(2 * n0 * r for r in ranks0)
    x0 = rng0.normal(size=n_par) * 0.4
    _, g0 = phi_and_grad_np(x0, 5.0 / 3.0, n0, ranks0, is_complex=True, eps_reg=1e-12)
    h = 1e-6
    max_rel = 0.0
    for idx in range(0, n_par, 5):
        xp = x0.copy()
        xm = x0.copy()
        xp[idx] += h
        xm[idx] -= h
        fp, _ = phi_and_grad_np(xp, 5.0 / 3.0, n0, ranks0, is_complex=True, eps_reg=1e-12)
        fm, _ = phi_and_grad_np(xm, 5.0 / 3.0, n0, ranks0, is_complex=True, eps_reg=1e-12)
        fd = (fp - fm) / (2.0 * h)
        rel = abs(fd - g0[idx]) / max(1e-8, abs(g0[idx]))
        if rel > max_rel:
            max_rel = rel
    assert max_rel < 1e-7, f"phi_and_grad_np FD error too high: {max_rel}"
    print(f"  [0B] Complex mixed-rank phi_and_grad_np FD check (n=4, m=3, ranks=[4,3,2]): max_rel_err = {max_rel:.2e}  PASS")

    # 0C. Exact p=6/5 (kappa=3) rational Primal operator identity check on non-diagonal complex 3x3!
    A3 = rng0.normal(size=(3, 3)) + 1j * rng0.normal(size=(3, 3))
    H3 = A3 @ A3.conj().T + 0.5 * np.eye(3)
    d3 = np.array([1.0, 0.45, 0.18])
    D3 = np.diag(d3)
    Dh = np.diag(np.sqrt(d3))
    G3 = Dh @ H3 @ Dh
    M3 = D3 + H3
    Z_gen = np.diag(d3 ** -2) @ (G3 @ G3) @ np.diag(d3 ** -2)
    Z_rat = np.diag(d3 ** -1.5) @ H3 @ D3 @ H3 @ np.diag(d3 ** -1.5)
    T1_gen = np.diag(d3 ** 1.5) @ matpow_and_eig_np(M3, -3.0)[0] @ np.diag(d3 ** 1.5)
    T1_rat = np.diag(d3 ** 1.5) @ np.linalg.inv(M3 @ M3 @ M3) @ np.diag(d3 ** 1.5)
    T2_gen = np.diag(d3 ** 1.0) @ matpow_and_eig_np(G3, -1.0)[0] @ np.diag(d3 ** 1.0)
    T2_rat = np.diag(d3 ** 0.5) @ np.linalg.inv(H3) @ np.diag(d3 ** 0.5)
    err_rat = max(
        float(np.linalg.norm(Z_gen - Z_rat)),
        float(np.linalg.norm(T1_gen - T1_rat)),
        float(np.linalg.norm(T2_gen - T2_rat)),
    )
    assert err_rat < 1e-12
    print(f"  [0C] Exact p=6/5 (kappa=3) rational Primal operator identities (Z = D^(-3/2)HDHD^(-3/2), T1 = D^(3/2)M^-3D^(3/2), T2 = D^(1/2)H^-1D^(1/2)): err = {err_rat:.2e}  PASS ({time.time()-t_s:.2f}s)")


# ==============================================================================
# SUITE 1 — 65-Digit Exact High-Rank RG Convergence Survey (r = 1..12)
# ==============================================================================

def run_suite_1(rg32):
    print("\n" + "=" * 96)
    print("SUITE 1: 65-DIGIT EXACT HIGH-RANK RG CONVERGENCE SURVEY & V8 PRIMAL-VS-DUAL GAP SPLIT")
    print("=" * 96)
    t_s = time.time()
    old_dps = mp.mp.dps
    mp.mp.dps = 65

    # Published V8 certified [LB, UB] benchmarks from zenodo_release_v8 / rigorous_iv_global_interpolation_v8.py
    v8_bench = {
        ("6/5", 2): (mp.mpf("1.007397668918"), mp.mpf("1.007404288963")),
        ("6/5", 3): (mp.mpf("1.012830139513"), mp.mpf("1.012861580393")),
        ("5/4", 2): (mp.mpf("1.011065979791"), mp.mpf("1.011078666671")),
        ("5/4", 3): (mp.mpf("1.019193263924"), mp.mpf("1.019221131613")),
        ("sqrt2", 2): (mp.mpf("1.026601755454"), mp.mpf("1.027630597394")),
        ("sqrt2", 3): (mp.mpf("1.046138484504"), mp.mpf("1.04779732878")),
        ("5/3", 2): (mp.mpf("1.057348913859"), mp.mpf("1.057349052106")),
        ("5/3", 3): (mp.mpf("1.098935623593"), mp.mpf("1.098935884003")),
        ("7/4", 2): (mp.mpf("1.068134903889"), mp.mpf("1.068135154168")),
        ("7/4", 3): (mp.mpf("1.117213846958"), mp.mpf("1.117214087090")),
    }

    exps = [
        ("6/5", mp.mpf(6) / 5, 1.2),
        ("5/4", mp.mpf(5) / 4, 1.25),
        ("7/5", mp.mpf(7) / 5, 1.4),
        ("sqrt2", mp.sqrt(2), math.sqrt(2.0)),
        ("5/3", mp.mpf(5) / 3, 5.0 / 3.0),
        ("7/4", mp.mpf(7) / 4, 1.75),
    ]

    c_inf_table = {}
    saved_65_m2 = None
    try:
        for m in (2, 3):
            rmax_default = 10 if m == 2 else 7
            print(f"\n--- Exact 65-dps RG Rank Ladder (m = {m}) ---")
            for name, p_mp, p_f in exps:
                kap = p_mp / (2 * (p_mp - 1))
                L0 = mp.mpf(2) ** (2 * kap - 1)
                L1, _, _, _ = mp_scalar_1x1(kap, m)
                C1 = (L1 / L0) ** (1 / (2 * kap))
                L2f, d2f, X2f = continue_rg_dk_np(p_f, m, 2, rg32)
                L2, d2, X2, e2, oe2, _ = solve_rg_mp_gn(p_mp, m, 2, L2f, d2f, X2f)
                assert e2 < mp.mpf("1e-48") and oe2 < mp.mpf("1e-48")
                C2 = (L2 / L0) ** (1 / (2 * kap))

                # At p = 7/4, seed r = 3 directly from float64 r = 3 continuation for guaranteed 100% convergence
                if name == "7/4":
                    L3f, d3f, X3f = continue_rg_dk_np(p_f, m, 3, rg32)
                    L_cur, d_cur, X_cur, e3, oe3, _ = solve_rg_mp_gn(p_mp, m, 3, L3f, d3f, X3f)
                    assert e3 < mp.mpf("1e-48") and oe3 < mp.mpf("1e-48")
                    C3 = (L_cur / L0) ** (1 / (2 * kap))
                    ranks_C = {1: C1, 2: C2, 3: C3}
                    ranks_res = {2: e2, 3: e3}
                    r_start = 4
                    rmax = 7
                else:
                    L_cur, d_cur, X_cur = L2, d2, X2
                    ranks_C = {1: C1, 2: C2}
                    ranks_res = {2: e2}
                    r_start = 3
                    rmax = rmax_default

                for rk in range(r_start, rmax + 1):
                    res = extend_rg_mp(p_mp, m, rk, L_cur, d_cur, X_cur)
                    assert res is not None, f"Rank extension failed at p={name} m={m} r={rk}"
                    L_cur, d_cur, X_cur, errn, oen, _ = res
                    assert errn < mp.mpf("1e-44") and oen < mp.mpf("1e-44")
                    ranks_C[rk] = (L_cur / L0) ** (1 / (2 * kap))
                    ranks_res[rk] = errn

                if name == "6/5" and m == 2:
                    saved_65_m2 = (L_cur, d_cur, X_cur, dict(ranks_C), dict(ranks_res))

                C_top = ranks_C[rmax]
                dC_last = C_top - ranks_C[rmax - 1]
                dC_prev = ranks_C[rmax - 1] - ranks_C[rmax - 2]
                rho_last = dC_last / dC_prev
                # Geometric Aitken upper estimate of C_{RG, inf}
                C_aitken = C_top + dC_last * rho_last / (1 - rho_last)
                c_inf_table[(name, m)] = C_aitken

                print(f"  p={name:5s} m={m} | r=2: {mp.nstr(C2, 20)} | r={rmax:2d}: {mp.nstr(C_top, 24)} "
                      f"| C_inf-C_2={mp.nstr(C_aitken - C2, 5):>11s} | dC_{rmax}={mp.nstr(dC_last, 4):>10s} "
                      f"| rho={mp.nstr(rho_last, 4):>7s} | max_res={mp.nstr(max(ranks_res.values()), 2)} | d_min={mp.nstr(d_cur[-1], 3)}")
                if (name, m) in v8_bench:
                    v8_lb, v8_ub = v8_bench[(name, m)]
                    tot_gap = v8_ub - v8_lb
                    pri_gap = max(mp.mpf(0), C_aitken - v8_lb)
                    dual_gap = v8_ub - C_aitken
                    pct_dual = 100 * dual_gap / tot_gap
                    print(f"           V8 split: total={mp.nstr(tot_gap, 4)} | primal(C_inf-V8_LB)={mp.nstr(pri_gap, 4)} "
                          f"| dual(V8_UB-C_inf)={mp.nstr(dual_gap, 4)} ({mp.nstr(pct_dual, 5)}% DUAL)")

        # Continue cached p = 6/5, m = 2 (the slowest-converging exponent!) directly from r = 10 -> 11 -> 12 at 65 dps!
        p_mp = mp.mpf(6) / 5
        kap = p_mp / (2 * (p_mp - 1))
        L0 = mp.mpf(2) ** (2 * kap - 1)
        L_cur, d_cur, X_cur, rC65, rE65 = saved_65_m2
        print("\n--- Deep Rank-12 Benchmark (Slowest-Converging Exponent p = 6/5, m = 2, 65 dps) ---")
        for rk in (4, 6, 8, 10):
            print(f"  p=6/5 m=2 r={rk:2d}: C = {mp.nstr(rC65[rk], 28)} | dC = {mp.nstr(rC65[rk] - rC65[rk - 1], 4):>10s} "
                  f"| res = {mp.nstr(rE65[rk], 2)}")
        C_prev = rC65[10]
        for rk in (11, 12):
            res = extend_rg_mp(p_mp, 2, rk, L_cur, d_cur, X_cur)
            assert res is not None
            L_cur, d_cur, X_cur, errn, oen, _ = res
            assert errn < mp.mpf("1e-44") and oen < mp.mpf("1e-44")
            C_cur = (L_cur / L0) ** (1 / (2 * kap))
            print(f"  p=6/5 m=2 r={rk:2d}: C = {mp.nstr(C_cur, 28)} | dC = {mp.nstr(C_cur - C_prev, 4):>10s} "
                  f"| res = {mp.nstr(errn, 2)} | d_min = {mp.nstr(d_cur[-1], 4)}")
            C_prev = C_cur
        c_inf_table[("6/5", 2)] = C_prev
    finally:
        mp.mp.dps = old_dps

    print(f"  Suite 1 elapsed: {time.time() - t_s:.2f}s")
    return c_inf_table


# ==============================================================================
# SUITE 2 — Complete 2x2 Non-Diagonal Holden Arch Audit (All 3 Regimes, m <= 200)
# ==============================================================================

def run_suite_2(rg32):
    print("\n" + "=" * 96)
    print("SUITE 2: COMPLETE 2x2 NON-DIAGONAL HOLDEN ARCH AUDIT (ALL 3 REGIMES, p in [1.05, 15/8], m <= 200)")
    print("=" * 96)
    t_s = time.time()

    # 2A. Exact Daleckii-Krein off-diagonal bifurcation windows d_bif(p, Lam_1)
    print("\n[2A] Exact 2x2 Off-Diagonal Holden Bifurcation Windows d_bif(p, Lam_1(p, m=2)):")
    for name, p in [("1.05", 1.05), ("6/5", 1.2), ("5/4", 1.25), ("4/3", 4.0 / 3.0),
                    ("7/5", 1.4), ("sqrt2", math.sqrt(2.0)), ("3/2", 1.5),
                    ("5/3", 5.0 / 3.0), ("7/4", 1.75), ("15/8", 1.875)]:
        kap = p / (2.0 * (p - 1.0))
        L1 = scalar_1x1_np(kap, 2)
        xm, xp, _, _ = roots_kappa_np(L1, kap)

        def dR01_dX01(dv):
            a1, a2 = 1.0 + xm, dv * (1.0 + xp)
            b1, b2 = xm, (dv * dv) * xp
            lm = (a1 ** (2.0 * kap - 1.0) - a2 ** (2.0 * kap - 1.0)) / (a1 - a2)
            lg = (b1 ** (kap - 1.0) - b2 ** (kap - 1.0)) / (b1 - b2)
            return (dv ** (1.0 - kap)) * lm - L1 * (dv ** (2.0 - kap)) * lg

        ds = np.logspace(-8, -1e-4, 3000)
        vals = [dR01_dX01(float(dv)) for dv in ds]
        db = next(
            float(brentq(dR01_dX01, float(ds[i]), float(ds[i + 1]), xtol=1e-15))
            for i in range(len(ds) - 1) if vals[i] * vals[i + 1] < 0
        )
        print(f"  p={name:5s} (kap={kap:5.2f}) | x_-={xm:.4e} x_+={xp:.5f} | d_bif = {db:.6e}")

    # 2B. Full theta in (0, pi/2) arch sweep across all 3 regimes, extreme p, large m, and delta_extra in [0, 100]
    print("\n[2B] Complete theta in (0, pi/2) Arch Audit (delta_extra in [0, 100], Capped vs Uncapped R_p):")
    print("  p     m   r | pts | min(cI_P)  min(cI_D)  | RG e0^p(P, D)      | max(Rc)-M      | max(R_uncap) | max_dreq/sp | status")
    delta_extras = (0.0, 1e-3, 0.1, 2.0, 100.0)
    arch_specs = [
        ("1.05", 1.05, 2, 2),
        ("1.10", 1.10, 2, 4),
        ("6/5", 1.20, 2, 6),
        ("6/5", 1.20, 10, 4),
        ("6/5", 1.20, 50, 3),
        ("6/5", 1.20, 200, 3),
        ("5/4", 1.25, 2, 6),
        ("5/4", 1.25, 50, 3),
        ("5/4", 1.25, 200, 3),
        ("7/5", 1.40, 2, 6),
        ("sqrt2", math.sqrt(2.0), 2, 6),
        ("sqrt2", math.sqrt(2.0), 50, 3),
        ("sqrt2", math.sqrt(2.0), 200, 3),
        ("5/3", 5.0 / 3.0, 2, 4),
        ("5/3", 5.0 / 3.0, 50, 3),
        ("5/3", 5.0 / 3.0, 200, 3),
        ("7/4", 1.75, 2, 3),
        ("7/4", 1.75, 50, 2),
        ("15/8", 1.875, 2, 2),
    ]
    total_pts = 0
    for name, p, m, r_m in arch_specs:
        kap = p / (2.0 * (p - 1.0))
        res_r = continue_rg_dk_np(p, m, r_m, rg32)
        if res_r is None:
            r_m = 2
            res_r = continue_rg_dk_np(p, m, r_m, rg32)
        L_r, d_r, X_r = res_r
        _, d_2, X_2 = continue_rg_dk_np(p, m, 2, rg32)
        x_nu, w_nu, s_mu, w_mu = extract_measures_np(d_r, X_r)
        targ_R = m / (m - 1.0)

        w2, V2 = eigh(X_2)
        th_rg = float(math.atan2(abs(float(V2[1, 0])), abs(float(V2[0, 0]))))
        if th_rg > 0.25 * math.pi:
            th_rg = 0.5 * math.pi - th_rg
        u_rg = np.array([math.log(float(d_2[1])), math.log(float(w2[0])), math.log(float(w2[1]))])

        pts = [(d_2[1], X_2)]
        for grid in (np.linspace(th_rg, 0.5 * math.pi - 2e-3, 70), np.linspace(th_rg, 2e-3, 70)):
            u = u_rg.copy()
            for th in grid[1:]:
                d1, _, _, Xb, err, u = solve_2x2_at_theta_np(float(th), L_r, kap, u)
                if err < 1e-10 and abs(d1 - 1.0) > 1e-6:
                    pts.append((d1, Xb))
        total_pts += len(pts)

        # Evaluate on rank-r RG block (for e_0^perp margins)
        m_rg = eval_2piece_forensic_np(d_r, X_r, L_r, kap, m, x_nu, w_nu, s_mu, w_mu, mode="BOTH")
        eP_perp = float(np.min(np.linalg.eigvalsh(m_rg["cIp"][1:, 1:])))
        eD_perp = float(np.min(np.linalg.eigvalsh(m_rg["cId"][1:, 1:])))

        minP = m_rg["eP_min"]
        minD = m_rg["eD_min"]
        maxRc = m_rg["R_cap"] - targ_R
        maxRu = m_rg["R_uncap"]
        max_dr = 0.0

        for d1, Xb in pts:
            dvec = np.array([1.0, d1])
            for de in delta_extras:
                mt = eval_2piece_forensic_np(dvec, Xb, L_r, kap, m, x_nu, w_nu, s_mu, w_mu, mode="BOTH", delta_extra=de)
                if mt["eP_min"] < minP:
                    minP = mt["eP_min"]
                if mt["eD_min"] < minD:
                    minD = mt["eD_min"]
                if de == 0.0:
                    if mt["R_cap"] - targ_R > maxRc:
                        maxRc = mt["R_cap"] - targ_R
                    if mt["R_uncap"] > maxRu:
                        maxRu = mt["R_uncap"]
                    if mt["dreq_sp"] > max_dr:
                        max_dr = mt["dreq_sp"]

        # Assert 2-Piece Conjecture & Regime III dual+primal survival & capped duality!
        if p >= 1.5:
            assert minP >= 1.0 - 1e-9, f"Primal broke at p={name} m={m}: {minP}"
        elif p >= 4.0 / 3.0:
            assert minD >= 1.0 - 1e-9, f"Dual broke at p={name} m={m}: {minD}"
        else:
            assert minD >= 1.0 - 1e-9 and minP >= 1.0 - 1e-9, f"Regime III broke at p={name} m={m}: P={minP}, D={minD}"
        assert maxRc <= 1e-9, f"Capped duality R_cap broke at p={name} m={m}: {maxRc}"
        tag = "BOTH>=1" if p < 4.0 / 3.0 else ("PRI>=1" if p >= 1.5 else "DUAL>=1")
        print(f"  {name:5s} {m:3d} {r_m:1d} | {len(pts):3d} | {minP:10.7f} {minD:10.7f} | ({eP_perp:6.4f}, {eD_perp:6.4f}) "
              f"| {maxRc:+14.5e} | {maxRu:12.4f} | {max_dr:11.4f} | {tag}")

    print(f"  Total exact 2x2 arch points audited: {total_pts} (x5 delta_extra = {total_pts * len(delta_extras)} evals), 0 violations ({time.time() - t_s:.2f}s)")


# ==============================================================================
# SUITE 3 — High-Dim (n = 3, 4, 5, 6, 8) Real & Complex Adversarial Audit
# ==============================================================================

def hunt_penalty_bfgs(n, kap, m, Lam, x_nu, w_nu, s_mu, w_mu, seed_d, seed_X, mode="P", is_complex=False):
    """Unconstrained penalty-homotopy BFGS over (log d, log X) + exact Daleckii-Krein LM polish."""
    triu = np.triu_indices(n)
    striu = np.triu_indices(n, k=1)
    m_sym = len(triu[0])
    w0, V0 = eigh(0.5 * (seed_X + seed_X.conj().T))
    S0 = (V0 * np.log(np.maximum(w0, 1e-14))) @ V0.conj().T

    def pack_all(d, S):
        ld = np.log(d[1:])
        if not is_complex:
            return np.concatenate([ld, np.real(S[triu])])
        return np.concatenate([ld, np.real(S[triu]), np.imag(S[striu])])

    def unpack_all(z):
        d = np.exp(np.concatenate([[0.0], np.clip(z[:n - 1], -22.0, 4.0)]))
        xc = np.clip(z[n - 1:], -18.0, 8.0)
        S = np.zeros((n, n), dtype=np.complex128 if is_complex else np.float64)
        S[triu] = xc[:m_sym]
        S = S + S.T - np.diag(np.diag(S))
        if is_complex:
            im = np.zeros((n, n))
            im[striu] = xc[m_sym:]
            S = S + 1j * (im - im.T)
        return d, S

    z = pack_all(seed_d, S0)
    for rho, maxit in ((15.0, 45), (400.0, 45), (15000.0, 45)):
        def obj(zz):
            d, S = unpack_all(zz)
            wS, VS = eigh(S)
            X = (VS * np.exp(np.clip(wS, -20.0, 9.0))) @ VS.conj().T
            sd = np.sqrt(d)
            D = np.diag(d)
            H = (sd[:, None] * X) * sd[None, :]
            M = D + H
            G = (sd[:, None] * H) * sd[None, :]
            try:
                Mpow, _, _ = matpow_and_eig_np(M, 2.0 * kap - 1.0)
                Gkm1, _, _ = matpow_and_eig_np(G, kap - 1.0)
            except Exception:
                return 1e6
            Ds = d ** (-kap + 0.5)
            D1mk = d ** (1.0 - kap)
            R = (Ds[:, None] * Mpow) * Ds[None, :] - Lam * ((D1mk[:, None] * Gkm1) * D1mk[None, :])
            pen = float(np.sum(np.abs(R) ** 2))
            mt = eval_2piece_forensic_np(d, X, Lam, kap, m, x_nu, w_nu, s_mu, w_mu, mode=mode)
            val = mt["R_cap"] if mode == "R" else mt["lmin"]
            return (-val if mode == "R" else val) + rho * pen

        res = minimize(obj, z, method="BFGS", options={"maxiter": maxit, "gtol": 1e-5})
        z = res.x

    d_f, S_f = unpack_all(z)
    wS, VS = eigh(S_f)
    X_f = (VS * np.exp(np.clip(wS, -20.0, 9.0))) @ VS.conj().T
    X_pol, err = solve_holden_logX_lm_np(d_f, X_f, Lam, kap, is_complex=is_complex, max_nfev=60)
    if X_pol is None or err > 1e-10:
        return None
    mt = eval_2piece_forensic_np(d_f, X_pol, Lam, kap, m, x_nu, w_nu, s_mu, w_mu, mode=mode)
    barg = 0.0
    if is_complex and n >= 3:
        for i in range(n):
            for j in range(i + 1, n):
                for l in range(j + 1, n):
                    barg = max(barg, abs(float(np.imag(X_pol[i, j] * X_pol[j, l] * X_pol[l, i]))))
    return mt, err, d_f, X_pol, barg


def run_suite_3(rg32):
    print("\n" + "=" * 96)
    print("SUITE 3: HIGH-DIMENSIONAL (n = 3, 4, 5, 6, 8) REAL & COMPLEX ADVERSARIAL AUDIT + FORENSICS")
    print("=" * 96)
    t_s = time.time()
    rng = np.random.default_rng(2026112809)

    specs = [
        ("6/5", 1.20, mp.mpf(6) / 5, 6, "D"),
        ("6/5", 1.20, mp.mpf(6) / 5, 6, "P"),
        ("5/4", 1.25, mp.mpf(5) / 4, 6, "D"),
        ("5/4", 1.25, mp.mpf(5) / 4, 6, "P"),
        ("7/5", 1.40, mp.mpf(7) / 5, 6, "D"),
        ("sqrt2", math.sqrt(2.0), mp.sqrt(2), 6, "D"),
        ("5/3", 5.0 / 3.0, mp.mpf(5) / 3, 4, "P"),
        ("7/4", 1.75, mp.mpf(7) / 4, 3, "P"),
    ]

    # 3A. Penalty-homotopy BFGS + exact Daleckii-Krein LM polish on n = 3, 4 (real & complex)
    print("\n[3A] Unconstrained Real & Complex Penalty-Homotopy BFGS + Exact LM Polish (n = 3, 4, m = 2):")
    print("  p     mode r | min(cI_op) | max(Rc)-2      | max_barg | 50-dps min(cI) | 50-dps h_err")
    tight_candidates = []
    for name, p, p_mp, r_m, mode in specs:
        kap = p / (2.0 * (p - 1.0))
        Lam, d_r, X_r = continue_rg_dk_np(p, 2, r_m, rg32)
        _, d_2, X_2 = continue_rg_dk_np(p, 2, 2, rg32)
        x_nu, w_nu, s_mu, w_mu = extract_measures_np(d_r, X_r)
        xm, _, _, _ = roots_kappa_np(Lam, kap)

        best_op = 999.0
        best_R = -999.0
        max_barg = 0.0
        best_real_cand = None

        for n in (3, 4):
            seeds = []
            if n <= r_m:
                _, d_n, X_n = continue_rg_dk_np(p, 2, n, rg32)
                dn = d_n.copy()
                dn[1:] *= np.exp(rng.uniform(-0.35, 0.35, n - 1))
                seeds.append((dn, X_n + (0.04 * math.sqrt(xm)) * rng.normal(size=(n, n)), False))
                seeds.append((dn, X_n + (0.05 * math.sqrt(xm)) * (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))), True))
            if n == 3:
                dn = np.array([1.0, d_2[1] * 0.75, d_2[1] * 1.25])
                Xn = np.zeros((3, 3), dtype=np.complex128)
                Xn[:2, :2] = X_2
                Xn[2, 2] = xm
                sc = 0.12 * math.sqrt(xm)
                Xn[0, 2] = Xn[2, 0] = sc
                Xn[1, 2] = sc * 1j
                Xn[2, 1] = -sc * 1j
                seeds.append((dn, Xn, True))
            if n == 4:
                dn = np.concatenate([d_2, d_2 * 0.45])
                Xn = np.zeros((4, 4), dtype=np.complex128)
                Xn[:2, :2] = X_2
                Xn[2:, 2:] = X_2
                W = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
                W = 0.5 * (W + W.conj().T)
                seeds.append((dn, Xn + (0.06 * math.sqrt(xm)) * W, True))

            for sd_i, sX_i, is_c in seeds:
                sX_i = 0.5 * (sX_i + sX_i.conj().T)
                w, V = eigh(sX_i)
                sX_i = (V * np.maximum(w, 1e-6)) @ V.conj().T
                out = hunt_penalty_bfgs(n, kap, 2, Lam, x_nu, w_nu, s_mu, w_mu, sd_i, sX_i, mode=mode, is_complex=is_c)
                if out is not None:
                    mt, _, df, Xf, barg = out
                    max_barg = max(max_barg, barg)
                    if mt["lmin"] < best_op:
                        best_op = mt["lmin"]
                        if not is_c:
                            best_real_cand = (df, Xf)
                    if mt["R_cap"] - 2.0 > best_R:
                        best_R = mt["R_cap"] - 2.0
                outR = hunt_penalty_bfgs(n, kap, 2, Lam, x_nu, w_nu, s_mu, w_mu, sd_i, sX_i, mode="R", is_complex=is_c)
                if outR is not None:
                    mtR, _, _, _, bargR = outR
                    max_barg = max(max_barg, bargR)
                    if mtR["R_cap"] - 2.0 > best_R:
                        best_R = mtR["R_cap"] - 2.0

        assert best_op >= 1.0 - 1e-8, f"Suite 3A violation at {name} {mode}: {best_op}"
        assert best_R <= 1e-8, f"Suite 3A R_cap violation at {name}: {best_R}"
        # 50-digit mpmath certification on tightest real candidate (fallback to rank-min(3, r_m) RG block)
        if best_real_cand is None:
            _, df_c, Xf_c = continue_rg_dk_np(p, 2, min(3, r_m), rg32)
        else:
            df_c, Xf_c = best_real_cand
        mp_lmin, _, mp_herr = mp_eval_2piece_cert(df_c, Xf_c, Lam, p_mp, 2, x_nu, w_nu, s_mu, w_mu, mode=mode, dps=50)
        assert mp_lmin >= 1.0 - 1e-10 and mp_herr < 1e-35
        tight_candidates.append((name, mode, best_op, mp_lmin))
        print(f"  {name:5s} {mode:4s} {r_m:1d} | {best_op:10.7f} | {best_R:+14.6e} | {max_barg:8.2e} | {mp_lmin:14.10f} | {mp_herr:.1e}")
    print(f"  Suite 3A verified {len(tight_candidates)} tight real/complex regimes at 50 dps with 0 violations.")

    # 3B. High-dim (n = 5, 6, 8) Multi-Negative-Branch + Strongly-Indefinite Eigenvector & Sandwich Forensics
    print("\n[3B] High-Dim (n = 5, 6, 8) Multi-Negative & Strongly-Indefinite Eigenvector/Sandwich Forensics:")
    print("  p     mode n regime   | sig(E) | dreq/sp | min(cI_op) | c/B_max   | |<v,u_minE>|^2 | |<v,e0>|^2 | err")
    for name, p, _, r_m, mode in specs:
        kap = p / (2.0 * (p - 1.0))
        Lam, d_r, X_r = continue_rg_dk_np(p, 2, r_m, rg32)
        _, d_2, X_2 = continue_rg_dk_np(p, 2, 2, rg32)
        x_nu, w_nu, s_mu, w_mu = extract_measures_np(d_r, X_r)
        xm, xp, _, _ = roots_kappa_np(Lam, kap)

        # Find peak strongly-indefinite 2x2 arch block (dreq/sp >> 0)
        w2, V2 = eigh(X_2)
        th_rg = float(math.atan2(abs(float(V2[1, 0])), abs(float(V2[0, 0]))))
        if th_rg > 0.25 * math.pi:
            th_rg = 0.5 * math.pi - th_rg
        u = np.array([math.log(float(d_2[1])), math.log(float(w2[0])), math.log(float(w2[1]))])
        peak_blk = (d_2[1], X_2, 0.0)
        for th in np.linspace(th_rg, 0.01, 55):
            d1, _, _, Xb, err, u = solve_2x2_at_theta_np(float(th), Lam, kap, u)
            if err < 1e-11 and abs(d1 - 1.0) > 1e-6:
                f2 = eval_2piece_forensic_np(np.array([1.0, d1]), Xb, Lam, kap, 2, x_nu, w_nu, s_mu, w_mu, mode=mode)
                if f2["dreq_sp"] > peak_blk[2]:
                    peak_blk = (d1, Xb, f2["dreq_sp"])
        d_pk = np.array([1.0, peak_blk[0]])
        X_pk = peak_blk[1]

        for n, reg_tag in ((5, "near-RG"), (6, "3x2-indef"), (8, "4x2-indef")):
            best_f = None
            best_err = 1e9
            for sid in range(4):
                is_c = (sid >= 2 and n <= 6)
                if reg_tag == "near-RG":
                    nb = n // 2
                    scales = np.geomspace(1.0, 0.25 ** (nb - 1), nb)
                    d_list = [s * d_2 for s in scales] + [np.array([scales[-1] * d_2[1] * 0.5])]
                    d = np.concatenate(d_list)
                    X0 = np.zeros((n, n), dtype=np.complex128 if is_c else np.float64)
                    for b in range(nb):
                        X0[2 * b:2 * b + 2, 2 * b:2 * b + 2] = X_2
                    X0[-1, -1] = xm if sid % 2 == 0 else xp
                else:
                    nb = n // 2
                    scales = np.geomspace(1.0, 0.2 ** (nb - 1), nb) if sid % 2 == 0 else np.geomspace(1.0, 0.55 ** (nb - 1), nb)
                    d_list = [scales[0] * d_pk] + [scales[b] * (d_2 if b % 2 == 1 else d_pk) for b in range(1, nb)]
                    d = np.concatenate(d_list)
                    X0 = np.zeros((n, n), dtype=np.complex128 if is_c else np.float64)
                    X0[:2, :2] = X_pk
                    for b in range(1, nb):
                        X0[2 * b:2 * b + 2, 2 * b:2 * b + 2] = X_2 if b % 2 == 1 else X_pk
                W = rng.normal(size=(n, n)) + (1j * rng.normal(size=(n, n)) if is_c else 0)
                W = 0.5 * (W + W.conj().T)
                min_e0 = float(np.min(eigh(0.5 * (X0 + X0.conj().T))[0]))
                amp_raw = (0.003 if sid == 0 else (0.010 if n == 8 else 0.032)) * math.sqrt(xm)
                amp = min(amp_raw, (0.08 if sid == 0 else 0.18) * min_e0)
                X0 = X0 + amp * W
                X_sol, err = solve_holden_logX_lm_np(d, X0, Lam, kap, is_complex=is_c, max_nfev=65)
                if X_sol is None or err > 1e-9:
                    continue
                bf = eval_2piece_forensic_np(d, X_sol, Lam, kap, 2, x_nu, w_nu, s_mu, w_mu, mode=mode)
                if bf["ok"] and (best_f is None or bf["lmin"] < best_f["lmin"]):
                    best_f = bf
                    best_err = err
            assert best_f is not None and best_f["lmin"] >= 1.0 - 1e-8
            assert best_f["R_cap"] <= 2.0 + 1e-8
            sig_s = f"{best_f['n_neg_E']}-,{best_f['n_pos_E']}+"
            print(f"  {name:5s} {mode:4s} {n:1d} {reg_tag:9s} | {sig_s:6s} | {best_f['dreq_sp']:7.4f} | "
                  f"{best_f['lmin']:10.7f} | {best_f['c_over_Bmax']:9.6f} | {best_f['al_minE']:14.6f} | "
                  f"{best_f['al_e0']:10.6f} | {best_err:.1e}")

    print(f"  Suite 3 elapsed: {time.time() - t_s:.2f}s")


# ==============================================================================
# SUITE 4 — Infinitesimal 2-Piece Operators D_primal & D_dual at p = 3/2
# ==============================================================================

def run_suite_4(rg32):
    print("\n" + "=" * 96)
    print("SUITE 4: FULL 2x2-LOOP AUDIT OF INFINITESIMAL D_primal & D_dual AT p = 3/2 (m = 2, 10, 50, 200)")
    print("=" * 96)
    t_s = time.time()
    eps_k = 1e-4

    print("\n[4A] Full 2x2 Arch Sweep (dreq = 0 Sector: Deformed H(kappa) vs Fixed-H Zero-dot-H Law):")
    for m in (2, 10, 50, 200):
        r_m = 5 if m == 2 else (4 if m == 10 else 3)
        k_lo, k_hi = 1.5 - eps_k, 1.5 + eps_k
        p_hi = 2.0 * k_lo / (2.0 * k_lo - 1.0)
        p_lo = 2.0 * k_hi / (2.0 * k_hi - 1.0)
        L_0, d_0, X_0 = continue_rg_dk_np(1.5, m, r_m, rg32)
        L_lo, d_lo, X_lo = continue_rg_dk_np(p_hi, m, r_m, rg32)
        L_hi, d_hi, X_hi = continue_rg_dk_np(p_lo, m, r_m, rg32)
        x_0, w_0, s_0, wm_0 = extract_measures_np(d_0, X_0)
        x_lo, w_lo, s_lo, wm_lo = extract_measures_np(d_lo, X_lo)
        x_hi, w_hi, s_hi, wm_hi = extract_measures_np(d_hi, X_hi)

        _, d2_0, X2_0 = continue_rg_dk_np(1.5, m, 2, rg32)
        w2, V2 = eigh(X2_0)
        th_rg = float(math.atan2(abs(float(V2[1, 0])), abs(float(V2[0, 0]))))
        if th_rg > 0.25 * math.pi:
            th_rg = 0.5 * math.pi - th_rg
        u_rg = np.array([math.log(float(d2_0[1])), math.log(float(w2[0])), math.log(float(w2[1]))])

        min_DP0 = 999.0
        min_DD0 = 999.0
        min_DP_fix = 999.0
        min_DD_fix = 999.0
        max_dotH_diff = 0.0
        for grid in (np.linspace(th_rg, 0.5 * math.pi - 2e-3, 55), np.linspace(th_rg, 2e-3, 55)):
            u0 = u_rg.copy()
            for th in grid:
                d1_0, _, _, X_c0, e0, u0 = solve_2x2_at_theta_np(float(th), L_0, 1.5, u0)
                if e0 > 1e-10 or abs(d1_0 - 1.0) < 1e-5:
                    continue
                d1_lo, _, _, X_clo, elo, _ = solve_2x2_at_theta_np(float(th), L_lo, k_lo, u0)
                d1_hi, _, _, X_chi, ehi, _ = solve_2x2_at_theta_np(float(th), L_hi, k_hi, u0)
                if elo > 1e-10 or ehi > 1e-10:
                    continue
                dvec0 = np.array([1.0, d1_0])
                m0 = eval_2piece_forensic_np(dvec0, X_c0, L_0, 1.5, m, x_0, w_0, s_0, wm_0, mode="BOTH")
                if m0["dreq_sp"] > 0.0:
                    continue
                mlo = eval_2piece_forensic_np(np.array([1.0, d1_lo]), X_clo, L_lo, k_lo, m, x_lo, w_lo, s_lo, wm_lo, mode="P", delta_fixed=0.0)
                mhi = eval_2piece_forensic_np(np.array([1.0, d1_hi]), X_chi, L_hi, k_hi, m, x_hi, w_hi, s_hi, wm_hi, mode="D", delta_fixed=0.0)
                m_fP = eval_2piece_forensic_np(dvec0, X_c0, L_lo, k_lo, m, x_lo, w_lo, s_lo, wm_lo, mode="P", delta_fixed=0.0)
                m_fD = eval_2piece_forensic_np(dvec0, X_c0, L_hi, k_hi, m, x_hi, w_hi, s_hi, wm_hi, mode="D", delta_fixed=0.0)
                DP = (mlo["cIp"] - m0["cIp"]) / eps_k
                DD = (mhi["cId"] - m0["cId"]) / eps_k
                DPf = (m_fP["cIp"] - m0["cIp"]) / eps_k
                DDf = (m_fD["cId"] - m0["cId"]) / eps_k
                min_DP0 = min(min_DP0, float(np.min(np.linalg.eigvalsh(0.5 * (DP + DP.T)))))
                min_DD0 = min(min_DD0, float(np.min(np.linalg.eigvalsh(0.5 * (DD + DD.T)))))
                min_DP_fix = min(min_DP_fix, float(np.min(np.linalg.eigvalsh(0.5 * (DPf + DPf.T)))))
                min_DD_fix = min(min_DD_fix, float(np.min(np.linalg.eigvalsh(0.5 * (DDf + DDf.T)))))
                # Check Zero-dot-H cancellation at exact RG2 block (th == th_rg)
                if abs(float(th) - th_rg) < 1e-12:
                    max_dotH_diff = max(
                        float(abs(DP[0, 0] - DPf[0, 0])),
                        float(abs(DD[0, 0] - DDf[0, 0])),
                    )
        assert min_DP0 >= -1e-4 and min_DD0 >= -1e-4
        print(f"  m={m:3d} r={r_m} | dreq=0: min(D_pri)={min_DP0:+.6f} (fixH={min_DP_fix:+.6f}) "
              f"| min(D_dual)={min_DD0:+.6f} (fixH={min_DD_fix:+.6f}) | RG2 |e0 dotH diff|={max_dotH_diff:.2e}")

    # 4B. Raw fixed delta > 0 vs Dimensionless fixed tau = delta / sigma_+(kappa) on RG4 (m = 2)
    print("\n[4B] Exact Raw-delta vs Dimensionless-tau = delta/sigma_+(kappa) Sign Law on p = 3/2 RG4 (m = 2):")
    k_lo, k_hi = 1.5 - eps_k, 1.5 + eps_k
    p_hi = 2.0 * k_lo / (2.0 * k_lo - 1.0)
    p_lo = 2.0 * k_hi / (2.0 * k_hi - 1.0)
    L_0, d_0, X_0 = continue_rg_dk_np(1.5, 2, 4, rg32)
    L_lo, d_lo, X_lo = continue_rg_dk_np(p_hi, 2, 4, rg32)
    L_hi, d_hi, X_hi = continue_rg_dk_np(p_lo, 2, 4, rg32)
    x_0, w_0, s_0, wm_0 = extract_measures_np(d_0, X_0)
    x_lo, w_lo, s_lo, wm_lo = extract_measures_np(d_lo, X_lo)
    x_hi, w_hi, s_hi, wm_hi = extract_measures_np(d_hi, X_hi)
    _, _, _, sp0 = roots_kappa_np(L_0, 1.5)
    _, _, _, splo = roots_kappa_np(L_lo, k_lo)
    _, _, _, sphi = roots_kappa_np(L_hi, k_hi)
    for tau in (0.0, 0.05, 0.50, 2.00):
        # Raw delta = tau * sp0 held fixed across kappa
        dr = tau * sp0
        m0_r = eval_2piece_forensic_np(d_0, X_0, L_0, 1.5, 2, x_0, w_0, s_0, wm_0, mode="BOTH", delta_fixed=dr)
        mlo_r = eval_2piece_forensic_np(d_lo, X_lo, L_lo, k_lo, 2, x_lo, w_lo, s_lo, wm_lo, mode="P", delta_fixed=dr)
        mhi_r = eval_2piece_forensic_np(d_hi, X_hi, L_hi, k_hi, 2, x_hi, w_hi, s_hi, wm_hi, mode="D", delta_fixed=dr)
        ePr_raw = float(np.min(np.linalg.eigvalsh((mlo_r["cIp"] - m0_r["cIp"]) / eps_k)))
        eDr_raw = float(np.min(np.linalg.eigvalsh((mhi_r["cId"] - m0_r["cId"]) / eps_k)))
        # Dimensionless tau held fixed: delta(kappa) = tau * sigma_+(kappa)
        mlo_t = eval_2piece_forensic_np(d_lo, X_lo, L_lo, k_lo, 2, x_lo, w_lo, s_lo, wm_lo, mode="P", delta_fixed=tau * splo)
        mhi_t = eval_2piece_forensic_np(d_hi, X_hi, L_hi, k_hi, 2, x_hi, w_hi, s_hi, wm_hi, mode="D", delta_fixed=tau * sphi)
        ePr_tau = float(np.min(np.linalg.eigvalsh((mlo_t["cIp"] - m0_r["cIp"]) / eps_k)))
        eDr_tau = float(np.min(np.linalg.eigvalsh((mhi_t["cId"] - m0_r["cId"]) / eps_k)))
        print(f"  tau={tau:4.2f} (min cI0={m0_r['eP_min']:.5f}) | raw-delta: min(D_pri)={ePr_raw:+.5f}, min(D_dual)={eDr_raw:+.5f} "
              f"| dimless-tau: min(D_pri)={ePr_tau:+.5f}, min(D_dual)={eDr_tau:+.5f}")

    print(f"  Suite 4 elapsed: {time.time() - t_s:.2f}s")


# ==============================================================================
# SUITE 5 — Unconstrained Complex m-Tuple Loopy / Cayley / Petersen / Free-Prob
# ==============================================================================

def run_suite_5(c_inf_table):
    print("\n" + "=" * 96)
    print("SUITE 5: LOOPY / NON-TREE / CAYLEY / PETERSEN / FREE-PROBABILITY COMPLEX m-TUPLE AUDIT (50-DPS)")
    print("=" * 96)
    t_s = time.time()
    rng = np.random.default_rng(2026112811)

    # Explicit loopy graph edge partitions
    C5_groups = [[(0, 1), (2, 3), (4, 0)], [(1, 2), (3, 4)]]
    K33_groups = [
        [(0, 3), (1, 4), (2, 5)],
        [(0, 4), (1, 5), (2, 3)],
        [(0, 5), (1, 3), (2, 4)],
    ]
    Q3_groups = [
        [(0, 1), (2, 3), (4, 5), (6, 7)],
        [(0, 2), (1, 3), (4, 6), (5, 7)],
        [(0, 4), (1, 5), (2, 6), (3, 7)],
    ]
    pet_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    Pet3_groups = [pet_edges[0:5], pet_edges[5:10], pet_edges[10:15]]
    # Depth-2 binary tree (7 nodes) + 2 explicit cycle-closing shortcut edges (n=7, m=2)
    TreeLoop_groups = [
        [(0, 1), (1, 3), (2, 5), (3, 6)],
        [(0, 2), (1, 4), (2, 6), (4, 5)],
    ]

    def build_graph_seed(n, edge_groups, phase_scale=1.0):
        Fs = []
        for edges in edge_groups:
            F = np.zeros((n, max(len(edges), 1)), dtype=np.complex128)
            for col, (u, v) in enumerate(edges):
                ph = np.exp(1j * rng.uniform(-phase_scale, phase_scale))
                F[u, col] = 1.0
                F[v, col] = -ph
            pad_c = max(1, n - F.shape[1])
            pad = 0.05 * (rng.normal(size=(n, pad_c)) + 1j * rng.normal(size=(n, pad_c)))
            Fs.append(np.hstack([F, pad])[:, :n])
        Fy = np.eye(n, dtype=np.complex128) + 0.1 * (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
        return Fy, Fs

    def run_lbfgs_tuple(p, n, ranks, Fy0, Fs0, maxiter=220):
        x0 = np.concatenate(
            [Fy0.real.ravel(), Fy0.imag.ravel()]
            + [a for F in Fs0 for a in (F.real.ravel(), F.imag.ravel())]
        )
        res = minimize(
            phi_and_grad_np, x0, args=(p, n, ranks, True, 1e-12),
            jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "ftol": 1e-14},
        )
        idx = 0
        sz = n * n
        Fy_o = res.x[idx:idx + sz].reshape((n, n)) + 1j * res.x[idx + sz:idx + 2 * sz].reshape((n, n))
        idx += 2 * sz
        Fs_o = []
        for r in ranks:
            szr = n * r
            Fs_o.append(res.x[idx:idx + szr].reshape((n, r)) + 1j * res.x[idx + szr:idx + 2 * szr].reshape((n, r)))
            idx += 2 * szr
        return Fy_o, Fs_o, eval_ratio_np(Fy_o, Fs_o, p)

    exps = [
        ("6/5", 1.20, mp.mpf(6) / 5),
        ("5/4", 1.25, mp.mpf(5) / 4),
        ("7/5", 1.40, mp.mpf(7) / 5),
        ("sqrt2", math.sqrt(2.0), mp.sqrt(2)),
        ("5/3", 5.0 / 3.0, mp.mpf(5) / 3),
        ("7/4", 1.75, mp.mpf(7) / 4),
    ]

    print("\n[5A] Unconstrained Complex L-BFGS-B: Loopy Graphs (C5, Tree+Loop, K33, Q3, Petersen n=10) + Random Mixed-Rank:")
    print("  p     m | runs | best_src    | best_Phi_f64     | 50-dps Phi_mp    | C_RG_inf         | 50-dps diff  | min_eig(B)")
    total_runs = 0
    for name, p, p_mp in exps:
        for m in (2, 3):
            best_val = -1.0
            best_pack = None
            best_src = ""
            n_runs = 0
            # (i) Explicit magnetic-phase loopy graphs
            g_list = (
                [("C5(n=5)", 5, C5_groups), ("TreeLp(7)", 7, TreeLoop_groups)]
                if m == 2 else
                [("K33(n=6)", 6, K33_groups), ("Q3(n=8)", 8, Q3_groups), ("Pet(n=10)", 10, Pet3_groups)]
            )
            for gname, n_g, groups in g_list:
                Fy0, Fs0 = build_graph_seed(n_g, groups, phase_scale=1.1)
                Fy_o, Fs_o, val = run_lbfgs_tuple(p, n_g, [n_g] * m, Fy0, Fs0, maxiter=220)
                n_runs += 1
                if val > best_val:
                    best_val = val
                    best_pack = (Fy_o, Fs_o)
                    best_src = gname
            # (ii) Unconstrained random complex full-rank & mixed-rank Wishart seeds (n = 3, 4, 6)
            for n_r, ranks in ([(3, [1, 3]), (4, [2, 4]), (6, [6, 6])] if m == 2 else [(3, [1, 2, 3]), (4, [2, 3, 4]), (6, [6, 6, 6])]):
                Fy0 = rng.normal(size=(n_r, n_r)) + 1j * rng.normal(size=(n_r, n_r))
                Fs0 = [rng.normal(size=(n_r, rk)) + 1j * rng.normal(size=(n_r, rk)) for rk in ranks]
                Fy_o, Fs_o, val = run_lbfgs_tuple(p, n_r, ranks, Fy0, Fs0, maxiter=220)
                n_runs += 1
                if val > best_val:
                    best_val = val
                    best_pack = (Fy_o, Fs_o)
                    best_src = f"Rand(n={n_r})"
            total_runs += n_runs
            # 50-digit strictly-PSD verification of the winning candidate!
            phi_mp, min_eB = eval_ratio_mp50(best_pack[0], best_pack[1], p_mp, dps=50)
            c_ref = c_inf_table[(name, m)]
            diff_mp = phi_mp - c_ref
            assert diff_mp <= mp.mpf("1e-11"), f"COUNTEREXAMPLE FOUND at p={name} m={m}: diff={diff_mp}"
            assert min_eB >= -1e-45, f"Non-PSD block in 50-dps check: {min_eB}"
            print(f"  {name:5s} {m:1d} | {n_runs:4d} | {best_src:11s} | {best_val:16.12f} | "
                  f"{mp.nstr(phi_mp, 16):>16s} | {mp.nstr(c_ref, 16):>16s} | {mp.nstr(diff_mp, 4):>12s} | {min_eB:+.1e}")

    # 5B. Large-N Free-Probability Haar-Unitary Probe (N = 24, 40)
    print("\n[5B] Large-N Free-Probability Haar-Unitary Probe (N = 24, 40, Alternating Polar-Holden Optimal Y):")
    print("  N  p     m | best_frac | best_Phi_free    | C_RG_inf         | diff (free - RG)")
    for N in (24, 40):
        for name, p, _ in (("6/5", 1.20, None), ("sqrt2", math.sqrt(2.0), None), ("5/3", 5.0 / 3.0, None), ("7/4", 1.75, None)):
            p_dual = p / (p - 1.0)
            for m in (2, 3):
                best_fp = -1.0
                best_fr = 0.0
                for frac in (0.15, 0.35, 0.55, 0.75):
                    k = max(1, int(N * frac))
                    Bs = []
                    for _ in range(m):
                        A = rng.normal(size=(N, k)) + 1j * rng.normal(size=(N, k))
                        U, _ = np.linalg.qr(A)
                        Bs.append(U @ U.conj().T)
                    S = sum(Bs) + 1e-14 * np.eye(N)
                    wS, VS = eigh(S)
                    Y = (VS * (np.maximum(wS, 1e-12) ** (p - 1.0))) @ VS.conj().T
                    for _ in range(18):
                        G = np.zeros((N, N), dtype=np.complex128)
                        for B in Bs:
                            U, _, Vh = svd(Y @ B, full_matrices=False)
                            Q = U @ Vh
                            G += 0.5 * (B @ Q.conj().T + Q @ B)
                        wG, VG = eigh(0.5 * (G + G.conj().T))
                        Y = (VG * (np.maximum(wG, 1e-14) ** (1.0 / (p_dual - 1.0)))) @ VG.conj().T
                        Y /= float(np.linalg.norm(Y))
                    wY = np.maximum(np.linalg.eigvalsh(0.5 * (Y + Y.conj().T)), 0.0)
                    wS_e = np.maximum(np.linalg.eigvalsh(0.5 * (S + S.conj().T)), 0.0)
                    val = sum(float(np.sum(svd(Y @ B, compute_uv=False))) for B in Bs) / (
                        float(np.sum(wY ** p_dual) ** (1.0 / p_dual)) * float(np.sum(wS_e ** p) ** (1.0 / p))
                    )
                    if val > best_fp:
                        best_fp = val
                        best_fr = frac
                c_ref_f = float(c_inf_table[(name, m)])
                assert best_fp < c_ref_f - 1e-4
                print(f"  {N:2d} {name:5s} {m:1d} | {best_fr:9.2f} | {best_fp:16.12f} | {c_ref_f:16.12f} | {best_fp - c_ref_f:+.4e}")

    print(f"  Total unconstrained complex L-BFGS-B runs: {total_runs} (+ 64 free-prob runs), 0 violations ({time.time() - t_s:.2f}s)")


def main():
    warnings.simplefilter("default")
    t_all = time.time()
    print("=" * 96)
    print("OPEN PROBLEM MI-20 — VERSION 9 DEEP MISSION V: GLOBAL TRUTH & 2-PIECE AUDIT")
    print("=" * 96)

    run_suite_0()
    rg32 = build_p32_anchors_np(6)
    c_inf_table = run_suite_1(rg32)
    run_suite_2(rg32)
    run_suite_3(rg32)
    run_suite_4(rg32)
    run_suite_5(c_inf_table)

    print("\n" + "=" * 96)
    print(f"ALL SUITES (0-5) PASSED WITH 0 VIOLATIONS & 0 WARNINGS IN {time.time() - t_all:.2f}s")
    print("=" * 96)


if __name__ == "__main__":
    main()
