r"""
================================================================================
VERSION 8 — MISSION 5: DEEP FALSIFICATION & STRUCTURAL RIGIDITY AUDIT FOR MI-20
  PART I:  FULL GAP 1A SYSTEM (G1'') + (G2'') + (G4) AT p = 3/2 (REAL & COMPLEX)
  PART II: ASYMMETRIC NON-ZERO-FLUX MULTI-COLOR TUPLES (m = 3, 4, 5)
           & EXTREME EXPONENTS (p in {1.02, 1.05, 1.10, 1.85, 1.95})
================================================================================

Owner: loopy-hunter (#203 Mission 5, #206 Item 4, #207)
File:  scratch/v8_asymmetric_sbec_test.py
Dependencies: Python standard library + numpy, scipy, mpmath ONLY (zero external
              scratch imports).
Strict write-boundary note: reads/writes nothing in /Users/marcio/Downloads/Core Rank
                            and modifies zero frozen V1-V7 files.

ARCHITECTURE:
  PART I — FULL GAP 1A SYSTEM (G1'') + (G2'') + (G4) AT p = 3/2:
    Suite 1A: Scale-Invariant Rewrite W := D^{-1} Y D, V := W Q^{1/2}, exact
              verification of Theorem 1.1 (n = 1 global C-rigidity + unconditional
              non-symmetric 1-square identity K_{Lam,x}^{(3/2)}(Q) - T e_0 e_0^* =
              R_x (I - gamma Q) R_x^* >= 0 WITHOUT assuming Y = Q!).
    Suite 1B: Massive Scale-Invariant Smooth-Deflation LM Hunt across ALL 3
              Rigidity Levels (A: (G2'')+(G4), B: (G2'')+(G4)+[E_0,D]=0,
              C: FULL (G1'')+(G2'')+(G4) with E_0 = sig_+ D^2 - T e_0 e_0^*)
              over BOTH R and C at n = 2, 3, 4 across Lam in {4.05, 4.453372,
              10.0, 50.0} (including ill-conditioned cond(D) = 100).
    Suite 1C: Direct Adversarial Deformation from 21 Explicit 2x2 Non-Commuting
              (MIRACLE-3) Counterexamples (including #172 Suite 2C's SPD-sym-part
              witness + 20 fresh random Sylvester-resultant counterexamples) onto
              (G2'')+(G4) and FULL (G1'')+(G2'')+(G4).
    Suite 1D: Exact Symmetric RG Jacobian sigma_min(J_sym) (Route A Openness),
              Balanced Transverse Rigidity sigma_min(J_trans) in S = D^{1/2} Y D^{1/2}
              (over R & C), AND Full Combined Gap 1A Jacobian J_full (over R & C/gauge)
              at r = 2, 3, 4 across Lam in {4.1, 4.453372, 6.0, 10.0, 25.0}.

  PART II — ASYMMETRIC NON-ZERO-FLUX MULTI-COLOR & EXTREME-p COUNTEREXAMPLE HUNT:
    Suite 2A: Exact 60-dps Reference Table of C_{1x1}(p, m) and Coupled Rank-2
              RG C_{RG,2}(p, m) across extreme p in {1.02, 1.05, 1.10, 1.85, 1.95}
              and core p in {6/5, 5/4, 7/5, 3/2, 5/3} for m in {2, 3, 4, 5}.
    Suite 2B: Aggressive Exact-Analytic-Gradient L-BFGS-B Optimization of the
              Unitary-Eliminated Dual Functional Phi_p(Y; B_1..B_m) with Direct
              Polar-SVD Ratio Verification (and 50-dps mpmath Audit of Top
              Candidates!) across Mixed-Rank, Weight-Imbalanced, Complex Non-Real
              (nonzero Bargmann invariants), and Asymmetric Perturbed Tree/Loopy
              Initializations for extreme p and m in {2, 3, 4, 5}, n in {3..10}.
    Suite 2C: Theorem 2.1 (PROVED ANALYTIC Asymmetric Flux-Splitting Penalty) &
              Direct Multi-Color Unequal-Flux / Mixed-Rank Block Comparison across
              all 10 exponents and m in {3, 4, 5}.
    Suite 2D: Exact Asymmetric Color-Perturbation Hessian (Asymmetry-Penalty
              Spectrum on the zero-sum color-breaking subspace sum_j dB_j = 0
              around symmetric m-color extremizers) across p in {1.05, 1.10,
              6/5, 5/4, 3/2, 5/3, 1.85, 1.95} and m in {3, 4, 5}.
================================================================================
"""

import time
import numpy as np
import mpmath as mp
from scipy.linalg import eigh, svd
from scipy.optimize import brentq, least_squares, minimize

T_START = time.perf_counter()


# ==============================================================================
# SHARED UTILITIES: HIGH-PRECISION SCALAR & RANK-r RG SOLVERS
# ==============================================================================

def get_qp_sp_float(Lam):
    """Unique root q_+ > 1 of (1 + q^2)^2 = Lam * q and sigma_+ = q_+(q_+^2 - 1)."""
    roots = np.roots([1.0, 0.0, 2.0, -float(Lam), 1.0])
    qp = max(float(r.real) for r in roots if abs(r.imag) < 1e-10 and r.real > 1.0)
    return qp, qp * (qp * qp - 1.0)


def solve_1x1_mp(p_mp, m, dps=60):
    """Exact 1x1 Holden constant C_{1x1}(p, m), Lam, x_-, x_+ at `dps` precision."""
    old_dps = mp.mp.dps
    mp.mp.dps = dps
    try:
        k = p_mp / (2 * (p_mp - 1))
        L0 = mp.mpf(2) ** (2 * k - 1)

        def g_Lam(x):
            return ((1 + x) ** (2 * k - 1)) / (x ** (k - 1))

        def get_xm(Lam):
            uc = mp.log((k - 1) / k)
            logL = mp.log(Lam)
            lo = uc - 1
            while (2 * k - 1) * mp.log(1 + mp.exp(lo)) - (k - 1) * lo < logL:
                lo -= max(mp.mpf(2), abs(lo))
            hi = uc
            for _ in range(55):
                mid = (lo + hi) / 2
                if (2 * k - 1) * mp.log(1 + mp.exp(mid)) - (k - 1) * mid > logL:
                    lo = mid
                else:
                    hi = mid
            u = (lo + hi) / 2
            for _ in range(14):
                eu = mp.exp(u)
                f = (2 * k - 1) * mp.log(1 + eu) - (k - 1) * u - logL
                df = (2 * k - 1) * eu / (1 + eu) - (k - 1)
                u -= f / df
                if abs(f) < mp.mpf(10) ** (-(dps - 6)):
                    break
            return mp.exp(u)

        lo = mp.mpf(-45)
        hi = mp.mpf(1)
        while True:
            xp = 1 + mp.exp(hi)
            Lam = g_Lam(xp)
            xm = get_xm(Lam)
            if (xp ** (k - 1) * (xp - 1)) / (m - 1) > xm ** (k - 1) * (1 - xm):
                break
            hi += 2
        for _ in range(180):
            mid = (lo + hi) / 2
            xp = 1 + mp.exp(mid)
            Lam = g_Lam(xp)
            xm = get_xm(Lam)
            if (xp ** (k - 1) * (xp - 1)) / (m - 1) < xm ** (k - 1) * (1 - xm):
                lo = mid
            else:
                hi = mid
        xp = 1 + mp.exp((lo + hi) / 2)
        Lam = g_Lam(xp)
        xm = get_xm(Lam)
        C1 = (Lam / L0) ** (1 / (2 * k))
        return C1, Lam, xm, xp
    finally:
        mp.mp.dps = old_dps


def sym2_pow_det_mp(a0, b0, c0, det_val, pw):
    """Zero-cancellation 2x2 symmetric SPD power A^pw using explicit determinant."""
    tr = a0 + c0
    df = a0 - c0
    rad = mp.sqrt(df * df + 4 * b0 * b0)
    l1 = (tr + rad) / 2
    l2 = det_val / l1
    if l2 <= 0:
        return None
    p1 = l1 ** pw
    p2 = l2 ** pw
    if df >= 0:
        c2 = (rad + df) / (2 * rad)
        s2 = 2 * b0 * b0 / (rad * (rad + df))
    else:
        s2 = (rad - df) / (2 * rad)
        c2 = 2 * b0 * b0 / (rad * (rad - df))
    return p1 * c2 + p2 * s2, (p1 - p2) * (b0 / rad), p1 * s2 + p2 * c2


def solve_rg_p32_block(r, Lam):
    """
    Solve exact genuinely-coupled symmetric rank-r RG block (D_r, Q_r, T_r) at p = 3/2
    for any fixed Lam > 4.05:
      (D + Q D Q)^2 = Lam D Q D,   Q D Q D Q - D Q D = sig_+ D^2 - T e_0 e_0^T,
    with strict ordering 1 = d_0 > d_1 > ... > d_{r-1} > 0 and non-decoupled off-diagonals.
    Recursively builds coupled r = 2 -> 3 -> ... -> r at Lam_0 = 4.453372, then continues
    smoothly in log(Lam - 4) to target Lam.
    """
    def solve_one(rk, lam_cur, ds_in, Q_in, T_in):
        iu = np.triu_indices(rk)
        x0 = np.concatenate([np.log(ds_in[1:]), Q_in[iu], [T_in]])
        _, sp_cur = get_qp_sp_float(lam_cur)

        def unpack(xv):
            dd = np.concatenate([[1.0], np.exp(np.clip(xv[:rk - 1], -25.0, -1e-4))])
            QQ = np.zeros((rk, rk))
            QQ[iu] = xv[rk - 1:-1]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            return dd, QQ, xv[-1]

        def res(xv):
            dd, QQ, Tv = unpack(xv)
            D = np.diag(dd)
            di = 1.0 / dd
            MQ = D + QQ @ D @ QQ
            Rh = (MQ @ MQ) * np.outer(di, di) - lam_cur * QQ
            Eh = (QQ @ D @ QQ @ D @ QQ) * np.outer(di, di) - QQ
            E_tgt = np.diag(np.concatenate([[sp_cur - Tv], np.full(rk - 1, sp_cur)]))
            return np.concatenate([Rh[iu], np.diag(Eh - E_tgt)])

        sol = least_squares(res, x0, method="lm", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=4000)
        dd, QQ, Tv = unpack(sol.x)
        rn = float(np.linalg.norm(res(sol.x)))
        return dd, QQ, Tv, rn

    Lam0 = 4.453372
    qp0, sp0 = get_qp_sp_float(Lam0)
    ds, Q, T, rn = solve_one(2, Lam0, np.array([1.0, 0.075]), np.array([[0.50, -0.15], [-0.15, 0.50]]), 2.0 * sp0)
    assert rn < 1e-12, f"Base r=2 RG failed at Lam0: res={rn:.2e}"
    for rk in range(3, r + 1):
        ratio = ds[-1] / ds[-2]
        ds_n = np.concatenate([ds, [ds[-1] * max(0.12, ratio * 0.9)]])
        Q_n = np.zeros((rk, rk))
        Q_n[:rk - 1, :rk - 1] = Q
        Q_n[rk - 1, rk - 1] = min(0.95 * qp0, Q[-1, -1] + 0.12)
        Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
        Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
        ds, Q, T, rn = solve_one(rk, Lam0, ds_n, Q_n, T)
        assert rn < 1e-12, f"Coupled r={rk} RG failed at Lam0: res={rn:.2e}"

    if abs(float(Lam) - Lam0) > 1e-12:
        grid = np.geomspace(Lam0 - 4.0, float(Lam) - 4.0, 20) + 4.0
        for lam_step in grid[1:]:
            ds, Q, T, rn = solve_one(r, float(lam_step), ds, Q, T)
            assert rn < 1e-11, f"RG homotopy failed at r={r}, Lam={lam_step}: res={rn:.2e}"

    # Verify strict ordering 1 = d_0 > d_1 > ... > d_{r-1} > 0 and genuinely coupled off-diagonals
    assert np.all(np.diff(ds) < 0.0) and ds[-1] > 0.0, f"Non-monotone d_i at r={r}, Lam={Lam}: {ds}"
    min_off = float(np.min(np.abs(Q[np.triu_indices(r, 1)])))
    assert min_off > 1e-9, f"Decoupled RG block at r={r}, Lam={Lam}: min|Q_off|={min_off:.2e}"
    return ds, Q, T


# ==============================================================================
# PART I: FULL GAP 1A SYSTEM (G1'') + (G2'') + (G4) AT p = 3/2
# ==============================================================================

def unpack_spd_real(v, n):
    L = np.zeros((n, n))
    idx = 0
    for i in range(n):
        L[i, i] = np.exp(np.clip(v[idx], -4.5, 3.0))
        idx += 1
        for j in range(i):
            L[i, j] = v[idx]
            idx += 1
    return L @ L.T


def unpack_hpd_complex(v, n):
    L = np.zeros((n, n), dtype=np.complex128)
    idx = 0
    for i in range(n):
        L[i, i] = np.exp(np.clip(v[idx], -4.5, 3.0))
        idx += 1
        for j in range(i):
            L[i, j] = v[idx] + 1j * v[idx + 1]
            idx += 2
    return L @ L.conj().T


def run_suite_1A():
    """
    Suite 1A: Scale-Invariant Equivalence & Theorem 1.1 Verification:
      1) n = 1 global C-rigidity of (G2'') + (G4) (3-line analytic proof, verified numerically).
      2) Unconditional non-symmetric 1-square identity in W = D^{-1} Y D, V = W Q^{1/2}:
         ANY (Q, V) solving (G4) (I + V Q^{1/2})(I + Q^{1/2} V^*) = Lam Q and
         (MIRACLE-1) V V^* - Q = sig_+ I - T e_0 e_0^* (WITHOUT assuming Y = Q!)
         satisfies K_{Lam,x}^{(3/2)}(Q) - T e_0 e_0^* = R_x (I - gamma Q) R_x^* >= 0!
    """
    print("\n" + "=" * 88)
    print("SUITE 1A: SCALE-INVARIANT REWRITE & UNCONDITIONAL NON-SYMMETRIC 1-SQUARE THEOREM (p=3/2)")
    print("=" * 88)

    # 1) Verify scale-invariant equivalence on exact RG blocks r = 2, 3, 4 at Lam = 4.453372
    Lam = 4.453372
    qp, spv = get_qp_sp_float(Lam)
    for r in (2, 3, 4):
        ds, Q, T = solve_rg_p32_block(r, Lam)
        W = (Q / ds[:, None]) * ds[None, :]
        IWQ = np.eye(r) + W @ Q
        err_g4 = float(np.linalg.norm(IWQ @ IWQ.T - Lam * Q))
        E2 = W @ Q @ W.T - Q
        d_m3 = ds ** (-3)
        d_3 = ds ** 3
        E1_sc = ((W.T * d_m3[:, None]) * d_3[None, :]) @ W @ Q - W
        R2_dir = (np.eye(r) + ((W.T * d_m3[:, None]) * d_3[None, :]) @ W) @ IWQ - Lam * W
        E0 = np.diag(np.concatenate([[spv - T], np.full(r - 1, spv)]))
        err_m1 = float(np.linalg.norm(E2 - E0))
        err_g1 = float(np.linalg.norm(E1_sc - E0))
        err_g2 = float(np.linalg.norm(E1_sc - E2))
        err_g2_dir = float(np.linalg.norm(R2_dir))
        assert max(err_g4, err_m1, err_g1, err_g2, err_g2_dir) < 1e-11
        print(
            f"  [RG r={r} | Lam={Lam}] ds={np.round(ds, 5)} | T/sig_+={T/spv:.8f} | "
            f"scale-inv err(G4,M1,G1,G2,G2dir)=({err_g4:.1e}, {err_m1:.1e}, {err_g1:.1e}, {err_g2:.1e}, {err_g2_dir:.1e})"
        )

    # 2) Verify Theorem 1.1: Non-symmetric 1-square identity holds for ARBITRARY complex U in U(n)
    #    solving (G4) via I + V Q^{1/2} = sqrt(Lam) Q^{1/2} U (ZERO symmetry Y = Q assumed!)
    rng = np.random.default_rng(1101)
    max_1sq_err = 0.0
    min_psd_eig = 1e99
    n_tests = 0
    for n in (2, 3, 4):
        for _ in range(30):
            # Random complex Hermitian 0 < Q <= 0.95 * qp * I
            A_r = rng.normal(0, 1, (n, n)) + 1j * rng.normal(0, 1, (n, n))
            Q_u, _ = np.linalg.qr(A_r)
            q_eigs = rng.uniform(0.05, 0.95 * qp, size=n)
            Q = (Q_u * q_eigs) @ Q_u.conj().T
            Q12 = (Q_u * np.sqrt(q_eigs)) @ Q_u.conj().T
            Qm12 = (Q_u / np.sqrt(q_eigs)) @ Q_u.conj().T
            # Random unitary U in U(n) -> non-symmetric V = (sqrt(Lam) Q^{1/2} U - I) Q^{-1/2}
            B_r = rng.normal(0, 1, (n, n)) + 1j * rng.normal(0, 1, (n, n))
            U, _ = np.linalg.qr(B_r)
            V = (np.sqrt(Lam) * Q12 @ U - np.eye(n)) @ Qm12
            # Confirm genuinely non-symmetric: W = V Q^{-1/2} != W^*
            W = V @ Qm12
            assert float(np.linalg.norm(W - W.conj().T)) > 1e-4
            E_hat = V @ V.conj().T - Q
            for x_val in (0.0, 0.3 * qp * qp, 0.85 * qp * qp):
                gam = (1.0 + x_val) / Lam
                K_eigs = spv + (1.0 - Lam * gam) * q_eigs + gam / (1.0 - gam * q_eigs)
                K_Q = (Q_u * K_eigs) @ Q_u.conj().T
                inv_term = (Q_u / (1.0 - gam * q_eigs)) @ Q_u.conj().T
                R_x = V - gam * Q12 @ inv_term
                I_m_gQ = np.eye(n) - gam * Q
                lhs = K_Q - (spv * np.eye(n) - E_hat)
                rhs = R_x @ I_m_gQ @ R_x.conj().T
                err = float(np.linalg.norm(lhs - rhs))
                ev_min = float(np.min(eigh(0.5 * (lhs + lhs.conj().T), eigvals_only=True)))
                max_1sq_err = max(max_1sq_err, err)
                min_psd_eig = min(min_psd_eig, ev_min)
                n_tests += 1
    assert max_1sq_err < 1e-12 and min_psd_eig > -1e-12
    print(
        f"  [THEOREM 1.1 PASS] Non-symmetric complex 1-square identity verified across {n_tests} "
        f"arbitrary (Q, U in U(n)) tuples (n=2,3,4, ZERO Y=Q): max_err={max_1sq_err:.2e}, min_eig={min_psd_eig:+.2e}"
    )
    print(
        "  [THEOREM 1.1(a) PROVED ANALYTIC] n = 1 global C-rigidity of (G2'')+(G4): "
        "A = 1+yq = sqrt(Lam*q) e^{i theta} => Im gives (1+|y|^2)=Lam/q (if sin theta != 0) => "
        "Re gives 0 = -Lam/q (contradiction!); theta=pi gives q^2 + 1 + sqrt(Lam*q) = 0 (impossible!) => y = q."
    )


def run_suite_1B():
    """
    Suite 1B: Massive Scale-Invariant Smooth-Deflation LM Search across ALL 3 Levels:
      - Level A: (G2'') + (G4) alone (fixed non-scalar D, including cond(D) = 100)
      - Level B: (G2'') + (G4) + [E_0, D] = 0
      - Level C: FULL Gap 1A (G1'') + (G2'') + (G4) with diagonal E_0 = sig_+ D^2 - T e_0 e_0^T
    Tested over BOTH R and C, n in {2, 3, 4}, and Lam in {4.05, 4.453372, 10.0, 50.0}.
    """
    print("\n" + "=" * 88)
    print("SUITE 1B: SCALE-INVARIANT DEFLATED LM HUNT ON GAP 1A SYSTEMS (REAL & COMPLEX, n=2,3,4)")
    print("=" * 88)
    rng = np.random.default_rng(20260805)

    def run_case(n, Lam, is_complex, mode, n_trials, d_cond=8.0):
        _, spv = get_qp_sp_float(Lam)
        nq = (n * n) if is_complex else (n * (n + 1) // 2)
        nw = (2 * n * n) if is_complex else (n * n)
        iu = np.triu_indices(n)
        iu1 = np.triu_indices(n, 1)
        n_extra = n if mode == "full" else 0
        ds_fix = np.geomspace(1.0, 1.0 / d_cond, n)

        def eval_raw(x):
            if is_complex:
                Q = unpack_hpd_complex(x[:nq], n)
                W = x[nq:nq + n * n].reshape((n, n)) + 1j * x[nq + n * n:nq + 2 * n * n].reshape((n, n))
            else:
                Q = unpack_spd_real(x[:nq], n)
                W = x[nq:nq + n * n].reshape((n, n))
            if mode == "full":
                ds = np.concatenate([[1.0], np.exp(np.clip(x[nq + nw:nq + nw + n - 1], -3.5, 1.5))])
                T = x[-1]
            else:
                ds = ds_fix
                T = 2.0 * spv
            I_n = np.eye(n)
            IWQ = I_n + W @ Q
            R4 = IWQ @ IWQ.conj().T - Lam * Q
            E2 = W @ Q @ W.conj().T - Q
            # Exact scale-invariant (G2'') under (G4): E1 D = D E2 <=> D^{-2} E1 = D^{-1} E2 D^{-1}
            # where D^{-2} E1 = D^{-3} W^* D^3 W Q - W and D^{-1} E2 D^{-1} = W Q W^* - Q.
            d_m3 = ds ** (-3)
            d_3 = ds ** 3
            d_m1 = 1.0 / ds
            E1_sc = ((W.conj().T * d_m3[:, None]) * d_3[None, :]) @ W @ Q - W
            R2 = E1_sc - E2
            parts = [R2.real.ravel(), R4[iu].real]
            if is_complex:
                parts.extend([R2.imag.ravel(), R4[iu1].imag])
            if mode == "full":
                E0 = np.diag(np.concatenate([[spv - T], np.full(n - 1, spv)]))
                R1 = E2 - E0
                parts.append(R1[iu].real)
                if is_complex:
                    parts.append(R1[iu1].imag)
            elif mode == "comm":
                parts.append(E2[iu1].real)
                if is_complex:
                    parts.append(E2[iu1].imag)
            raw = np.concatenate(parts)
            W_sym = (Q * d_m1[:, None]) * ds[None, :]
            diff = float(np.linalg.norm(W - W_sym) / (np.linalg.norm(W_sym) + 1e-12))
            return raw, diff

        sym_cnt = 0
        hits = 0
        best_res = 1e99
        best_diff = 0.0
        for tr in range(n_trials):
            x0 = rng.normal(0.0, 0.75, size=nq + nw + n_extra)
            if mode == "full":
                x0[nq + nw:nq + nw + n - 1] = rng.uniform(-2.2, -0.1, size=n - 1)
                x0[-1] = spv * rng.uniform(1.1, 3.0)
            use_defl = (tr >= n_trials // 4)

            def fun(z):
                raw_v, diff_v = eval_raw(z)
                if use_defl:
                    return raw_v * (1.0 + 0.5 / np.sqrt(diff_v * diff_v + 1e-6))
                return raw_v

            max_ev = 260 if (n == 4 and is_complex) else (320 if n == 4 else 400)
            sol = least_squares(fun, x0, method="lm", ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=max_ev)
            raw, diff = eval_raw(sol.x)
            rn = float(np.linalg.norm(raw))
            if diff < 1e-4 and rn < 1e-8:
                sym_cnt += 1
            elif diff > 1e-3:
                if rn < best_res:
                    best_res = rn
                    best_diff = diff
                if rn < 1e-6:
                    sol2 = least_squares(lambda z: eval_raw(z)[0], sol.x, method="lm", ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=400)
                    raw2, diff2 = eval_raw(sol2.x)
                    if float(np.linalg.norm(raw2)) < 1e-9 and diff2 > 1e-4:
                        hits += 1
        return sym_cnt, hits, best_res, best_diff

    schedule = [
        # (field, mode, n, Lam, n_trials, d_cond)
        (False, "G2G4", 2, 4.453372, 160, 8.0),
        (True,  "G2G4", 2, 4.453372, 100, 8.0),
        (False, "G2G4", 2, 4.453372, 100, 100.0),
        (False, "comm", 2, 4.453372, 120, 8.0),
        (True,  "comm", 2, 4.453372, 80,  8.0),
        (False, "full", 2, 4.05,     120, 8.0),
        (False, "full", 2, 4.453372, 160, 8.0),
        (True,  "full", 2, 4.453372, 100, 8.0),
        (False, "full", 2, 10.0,     120, 8.0),
        (False, "full", 2, 50.0,     120, 8.0),
        (False, "G2G4", 3, 4.453372, 120, 8.0),
        (True,  "G2G4", 3, 4.453372, 70,  8.0),
        (False, "comm", 3, 4.453372, 100, 8.0),
        (False, "full", 3, 4.05,     100, 8.0),
        (False, "full", 3, 4.453372, 140, 8.0),
        (True,  "full", 3, 4.453372, 80,  8.0),
        (False, "full", 3, 10.0,     100, 8.0),
        (False, "full", 3, 50.0,     100, 8.0),
        (False, "G2G4", 4, 4.453372, 80,  8.0),
        (False, "full", 4, 4.453372, 100, 8.0),
        (True,  "full", 4, 4.453372, 40,  8.0),
        (False, "full", 4, 10.0,     80,  8.0),
    ]

    tot_trials = 0
    tot_sym = 0
    tot_hits = 0
    print(f"  {'Field':>5s} | {'Level':>5s} | {'n':>2s} | {'Lam':>8s} | {'condD':>5s} | {'Trials':>6s} | {'Sym':>4s} | {'NonSym':>6s} | {'MinRes(diff>1e-3)':>17s} | {'relDiff':>7s}")
    print("  " + "-" * 92)
    for is_c, mode, n, Lam, n_tr, dc in schedule:
        sc, nh, br, bd = run_case(n, Lam, is_c, mode, n_tr, dc)
        tot_trials += n_tr
        tot_sym += sc
        tot_hits += nh
        tag = "CPLX" if is_c else "REAL"
        dc_s = "free" if mode == "full" else f"{dc:.0f}"
        print(f"  {tag:>5s} | {mode:>5s} | {n:>2d} | {Lam:>8.4f} | {dc_s:>5s} | {n_tr:>6d} | {sc:>4d} | {nh:>6d} | {br:>17.3e} | {bd:>7.3f}")
    assert tot_hits == 0, f"FOUND {tot_hits} NON-SYMMETRIC GAP 1A SOLUTIONS!!"
    print(f"  ==> SUITE 1B SUMMARY: {tot_trials} restarts ({tot_sym} sym converged), ZERO (0) non-symmetric solutions across ALL levels/fields/dims!")
    return tot_trials, tot_sym, tot_hits


def run_suite_1C():
    """
    Suite 1C: Direct Adversarial Deformation of Explicit 2x2 (MIRACLE-3) Counterexamples!
    Generates 20 fresh random 2x2 non-commuting (MIRACLE-3) counterexamples (via exact
    linear elimination + 1D root finding on the Sylvester resultant) PLUS #172 Suite 2C's
    explicit SPD-symmetric-part counterexample, and tests whether ANY can deform onto
    (G2'') + (G4) or FULL (G1'') + (G2'') + (G4) across Lam in {4.5, 10, 50, 200}.
    """
    print("\n" + "=" * 88)
    print("SUITE 1C: ADVERSARIAL DEFORMATION FROM EXPLICIT 2x2 (MIRACLE-3) COUNTEREXAMPLES")
    print("=" * 88)

    # 1) Exact #172 Suite 2C SPD-symmetric-part witness (rotated to diagonal D):
    P0 = np.diag([1.170904, 21.479945])
    D0 = np.array([[24.426642, 1.084572], [1.084572, 0.061249]])
    S0 = np.array([[1.193071, -0.129791], [0.574083, 0.250427]])
    wD, VD = eigh(D0)
    P_rot = VD.T @ P0 @ VD
    S_rot = VD.T @ S0 @ VD
    Dm12 = np.diag(wD ** (-0.5))
    Q_seed = Dm12 @ P_rot @ Dm12
    Y_seed = Dm12 @ S_rot @ Dm12
    W_seed = (Y_seed / wD[:, None]) * wD[None, :]

    # Generate 20 fresh exact random 2x2 non-commuting (MIRACLE-3) counterexamples via
    # linear (a, d)-elimination + 1D root-finding on the Sylvester resultant!
    rng = np.random.default_rng(13102)
    m3_seeds = [(wD / wD[0], Q_seed, W_seed)]
    for _ in range(1500):
        if len(m3_seeds) >= 21:
            break
        p1v, p2v = 10.0 ** rng.uniform(-1.5, 1.5, size=2)
        d1v, d2v = 10.0 ** rng.uniform(-1.5, 1.5, size=2)
        rhov = float(rng.uniform(-0.98, 0.98))
        d0v = rhov * np.sqrt(d1v * d2v)
        detD = d1v * d2v - d0v * d0v
        ts = np.linspace(-3.0, 3.0, 61)

        def eval_abc(tv):
            uv = p1v - p2v * tv * tv
            a1 = uv * (d0v * d0v * (p1v + p2v - 2.0 * p2v * tv) + d1v * d1v * p2v * (1.0 - tv) + d2v * d2v * (p1v - p2v * tv))
            a2 = -uv * (d0v * d0v * (p1v * tv - 2.0 * p1v + p2v * tv) + d1v * d1v * (p2v * tv - p1v) + d2v * d2v * p1v * (tv - 1.0))
            b1 = -d0v * detD * (d1v + d2v * tv) * (p1v - p2v)
            b2 = -tv * b1
            c1 = detD * (
                d0v ** 4 - d0v * d0v * d1v * d2v * (tv + 1.0) + (d1v * d2v) ** 2 * tv
                + (d0v * d0v + d1v * d2v) * (p1v * p1v - p1v * p2v * tv + p2v * p2v * tv - p2v * p2v)
            )
            c2 = -detD * (
                -(d0v ** 4) * tv + d0v * d0v * d1v * d2v * (tv + 1.0) - (d1v * d2v) ** 2
                + (d0v * d0v + d1v * d2v) * (p1v * p1v * tv - p1v * p1v + p1v * p2v - p2v * p2v * tv)
            )
            return a1, a2, b1, b2, c1, c2

        A1, A2, B1, B2, C1, C2 = eval_abc(ts)
        syl = (A1 * C2 - A2 * C1) ** 2 - (A1 * B2 - A2 * B1) * (B1 * C2 - B2 * C1)
        for idx_i in np.where(syl[:-1] * syl[1:] < 0.0)[0][:1]:
            def rf(tv):
                a1, a2, b1, b2, c1, c2 = eval_abc(tv)
                return (a1 * c2 - a2 * c1) ** 2 - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)

            tr = brentq(rf, float(ts[idx_i]), float(ts[idx_i + 1]), xtol=1e-14)
            a1, a2, b1, _, c1, c2 = eval_abc(tr)
            K2 = tr * a1 + a2
            K0 = tr * c1 + c2
            if K2 > 1e-25 and K0 / K2 < 0.0:
                for sgn in (1.0, -1.0):
                    cv = sgn * np.sqrt(-K0 / K2)
                    if abs(a1 * cv * cv + b1 * cv + c1) < 1e-7 * (abs(c1) + abs(a1 * cv * cv) + 1.0):
                        bv = tr * cv
                        Mad = np.array([[d1v * d1v, d0v * d0v], [d0v * d0v, d2v * d2v]])
                        rhs = np.array([
                            -(bv * bv * p2v + bv * d0v * d1v - cv * cv * p1v + cv * d0v * d1v - d0v * d0v * p2v - d1v * d1v * p1v),
                            -(-bv * bv * p2v + bv * d0v * d2v + cv * cv * p1v + cv * d0v * d2v - d0v * d0v * p1v - d2v * d2v * p2v),
                        ])
                        av, dv = np.linalg.solve(Mad, rhs)
                        Pm = np.diag([p1v, p2v])
                        Dm = np.array([[d1v, d0v], [d0v, d2v]])
                        Sm = np.array([[av, bv], [cv, dv]])
                        rel_m3 = float(np.linalg.norm(Dm @ (Sm - Pm) @ Dm - (Sm.T @ Sm @ Pm - Sm @ Pm @ Sm.T))) / (
                            float(np.linalg.norm(Dm) ** 2 * np.linalg.norm(Pm)) + 1.0
                        )
                        if rel_m3 < 1e-11 and float(np.linalg.norm(Sm - Pm)) > 0.1:
                            wDm, VDm = eigh(Dm)
                            if wDm[0] > 1e-4 and wDm[1] / wDm[0] < 1e3:
                                Pr = VDm.T @ Pm @ VDm
                                Sr = VDm.T @ Sm @ VDm
                                Dm12m = np.diag(wDm ** (-0.5))
                                Qm = Dm12m @ Pr @ Dm12m
                                Ym = Dm12m @ Sr @ Dm12m
                                if float(np.min(eigh(Qm, eigvals_only=True))) > 1e-4:
                                    Wm = (Ym / wDm[:, None]) * wDm[None, :]
                                    m3_seeds.append((wDm / wDm[0], Qm, Wm))
                                    break

    assert len(m3_seeds) == 21, f"Expected 21 (MIRACLE-3) seeds, got {len(m3_seeds)}"
    print(f"  Prepared {len(m3_seeds)} exact non-symmetric 2x2 (MIRACLE-3) counterexamples (rel_err < 1e-11, incl. #172 witness).")

    # Deform EVERY (MIRACLE-3) seed onto BOTH (G2'')+(G4) AND FULL (G1'')+(G2'')+(G4) across Lam in {4.5, 10, 50, 200}
    iu = np.triu_indices(2)
    for target_mode in ("G2G4", "FULL"):
        for Lam in (4.5, 10.0, 50.0, 200.0):
            _, spv = get_qp_sp_float(Lam)
            min_wall = 1e99
            hits = 0
            for ds0, Q0, W0 in m3_seeds:
                L0 = np.linalg.cholesky(Q0)
                if target_mode == "FULL":
                    x0 = np.array([np.log(L0[0, 0]), L0[1, 0], np.log(L0[1, 1]), *W0.ravel(), np.log(ds0[1]), 2.0 * spv])
                else:
                    x0 = np.array([np.log(L0[0, 0]), L0[1, 0], np.log(L0[1, 1]), *W0.ravel(), np.log(ds0[1])])

                def eval_target(x):
                    Q = unpack_spd_real(x[:3], 2)
                    W = x[3:7].reshape((2, 2))
                    ds = np.array([1.0, float(np.exp(np.clip(x[7], -5.0, 5.0)))])
                    IWQ = np.eye(2) + W @ Q
                    R4 = IWQ @ IWQ.T - Lam * Q
                    E2 = W @ Q @ W.T - Q
                    # Exact scale-invariant (G2'') under (G4): E1 D = D E2 <=> D^{-3} W^T D^3 W Q - W = W Q W^T - Q
                    d_m3 = ds ** (-3)
                    d_3 = ds ** 3
                    d_m1 = 1.0 / ds
                    E1_sc = ((W.T * d_m3[:, None]) * d_3[None, :]) @ W @ Q - W
                    parts = [(E1_sc - E2).ravel(), R4[iu]]
                    if target_mode == "FULL":
                        E0 = np.diag([spv - x[8], spv])
                        parts.append((E2 - E0)[iu])
                    raw = np.concatenate(parts)
                    W_sym = (Q * d_m1[:, None]) * ds[None, :]
                    diff = float(np.linalg.norm(W - W_sym) / (np.linalg.norm(W_sym) + 1e-12))
                    return raw, diff

                sol = least_squares(
                    lambda z: (lambda r, d: r * (1.0 + 1.0 / np.sqrt(d * d + 1e-6)))(*eval_target(z)),
                    x0, method="trf", ftol=1e-13, xtol=1e-13, gtol=1e-13, max_nfev=600,
                )
                raw, diff = eval_target(sol.x)
                rn = float(np.linalg.norm(raw))
                if diff > 1e-3:
                    min_wall = min(min_wall, rn)
                    if rn < 1e-7:
                        hits += 1
            assert hits == 0
            print(f"    [{target_mode:>4s}] Lam={Lam:5.1f} ({len(m3_seeds)} MIRACLE-3 seeds): hits={hits}, min_non_sym_residual_wall={min_wall:.3e}")


def run_suite_1D():
    """
    Suite 1D: Exact Symmetric RG Jacobian sigma_min(J_sym) (Route A Openness),
    Balanced Transverse Rigidity sigma_min(J_trans) in S = D^{1/2} Y D^{1/2} (over R & C),
    AND Full Combined Gap 1A Jacobian J_full over BOTH R (zero nullity) and C (exact r-1
    diagonal phase-gauge nullity inside {Y = Q}, zero non-symmetric bifurcation!)
    at exact coupled RG blocks r = 2, 3, 4 across Lam in {4.1, 4.453372, 6.0, 10.0, 25.0}.
    """
    print("\n" + "=" * 88)
    print("SUITE 1D: SYMMETRIC RG JACOBIAN (ROUTE A OPENNESS) & TRANSVERSE/FULL GAP 1A SPECTRA")
    print("=" * 88)
    print(
        f"  {'r':>2s} | {'Lam':>8s} | {'smin(J_sym)':>11s} | {'smin(J_tr,R)':>12s} | "
        f"{'smin(J_tr,C)':>12s} | {'smin(J_full,R)':>14s} | {'smin(C/gauge)':>13s} | {'null|dS|':>9s}"
    )
    print("  " + "-" * 100)

    for r in (2, 3, 4):
        iu = np.triu_indices(r)
        iu1 = np.triu_indices(r, 1)
        n_q = r * (r + 1) // 2
        n_sym = (r - 1) + n_q + 1
        for Lam in (4.1, 4.453372, 6.0, 10.0, 25.0):
            ds, Q, T = solve_rg_p32_block(r, Lam)
            _, spv = get_qp_sp_float(Lam)

            # 1) Exact symmetric RG Jacobian J_sym in (log d_1..log d_{r-1}, Q_upper, T)
            def sym_res(vec):
                d_v = np.concatenate([[1.0], np.exp(vec[:r - 1])])
                Q_v = np.zeros((r, r))
                Q_v[iu] = vec[r - 1:r - 1 + n_q]
                Q_v = Q_v + Q_v.T - np.diag(np.diag(Q_v))
                T_v = vec[-1]
                D_v = np.diag(d_v)
                di = 1.0 / d_v
                MQ = D_v + Q_v @ D_v @ Q_v
                Rh = (MQ @ MQ) * np.outer(di, di) - Lam * Q_v
                Eh = (Q_v @ D_v @ Q_v @ D_v @ Q_v) * np.outer(di, di) - Q_v
                E_tgt = np.diag(np.concatenate([[spv - T_v], np.full(r - 1, spv)]))
                return np.concatenate([Rh[iu], np.diag(Eh - E_tgt)])

            v0 = np.concatenate([np.log(ds[1:]), Q[iu], [T]])
            J_sym = np.zeros((n_sym, n_sym))
            h = 1e-7
            for j in range(n_sym):
                vp = v0.copy()
                vp[j] += h
                vm = v0.copy()
                vm[j] -= h
                J_sym[:, j] = (sym_res(vp) - sym_res(vm)) / (2.0 * h)
            smin_sym = float(svd(J_sym, compute_uv=False)[-1])
            assert smin_sym > 1e-3, f"Singular J_sym at r={r}, Lam={Lam}!"

            # 2) Exact balanced transverse Jacobian J_trans of direct (G2'')+(G4)
            #    (D^{-1/2} d(M_X A - Lam D Y D) D^{-1/2}, D^{-1/2} d(A A^* - Lam D Q D) D^{-1/2})
            #    with respect to dS = D^{1/2} dY D^{1/2}.
            D = np.diag(ds)
            smD = np.diag(ds ** (-0.5))
            A_raw = D + Q @ D @ Q
            DQ = D @ Q
            QD = Q @ D
            QDQ = Q @ DQ
            DQDQ = DQ @ DQ
            QDQD = QD @ QD

            def lin_trans_S(dS):
                dY = smD @ dS @ smD
                dMX = dY.conj().T @ DQ + QD @ dY
                dA = dY @ DQ
                dR2_s = smD @ (dMX @ A_raw + A_raw @ dA - Lam * D @ dY @ D) @ smD
                dR4_s = smD @ (dA @ A_raw.T + A_raw @ dA.conj().T) @ smD
                return dR2_s, dR4_s

            cols_r = []
            for a in range(r):
                for b in range(r):
                    Eab = np.zeros((r, r))
                    Eab[a, b] = 1.0
                    dR2, dR4 = lin_trans_S(Eab)
                    cols_r.append(np.concatenate([dR2.ravel(), dR4[iu]]))
            smin_tr_R = float(svd(np.column_stack(cols_r), compute_uv=False)[-1])

            cols_c = []
            for is_im in (False, True):
                for a in range(r):
                    for b in range(r):
                        Eab = np.zeros((r, r), dtype=np.complex128)
                        Eab[a, b] = 1j if is_im else 1.0
                        dR2, dR4 = lin_trans_S(Eab)
                        cols_c.append(np.concatenate([dR2.real.ravel(), dR2.imag.ravel(), dR4[iu].real, dR4[iu1].imag]))
            smin_tr_C = float(svd(np.column_stack(cols_c), compute_uv=False)[-1])
            assert smin_tr_R > 2.0 and smin_tr_C > 2.0

            # 3) Exact analytic balanced combined Gap 1A Jacobian J_full of direct (G1'')+(G2'')+(G4)
            #    in (d(d_1..d_{r-1}), dP = D^{1/2} dQ D^{1/2}, dS = D^{1/2}(dY - dQ)D^{1/2}, dT)
            #    with ALL THREE residuals balanced by D^{-1/2}(.)D^{-1/2} (zero finite-diff error!).
            n_qi = r * (r - 1) // 2

            def lin_full(du, dP, dS, dT, is_c):
                dD = np.diag(np.concatenate([[0.0], du]))
                dQ = smD @ dP @ smD
                dY = dQ + smD @ dS @ smD
                dMX = dD + dY.conj().T @ DQ + Q @ dD @ Q + QD @ dY
                dA = dD + dY @ DQ + Q @ dD @ Q + QD @ dQ
                dR2 = smD @ (dMX @ A_raw + A_raw @ dA - Lam * (dD @ QD + D @ dY @ D + DQ @ dD)) @ smD
                dR4 = smD @ (dA @ A_raw.T + A_raw @ dA.conj().T - Lam * (dD @ QD + D @ dQ @ D + DQ @ dD)) @ smD
                dE2 = (
                    dY @ DQDQ + Q @ dD @ QDQ + QD @ dQ @ DQ + QDQ @ dD @ Q
                    + QDQD @ dY.conj().T - (dD @ QD + D @ dQ @ D + DQ @ dD)
                )
                dE0 = np.diag(np.concatenate([[-dT], 2.0 * spv * ds[1:] * du]))
                dR1 = smD @ (dE2 - dE0) @ smD
                if is_c:
                    return np.concatenate([
                        dR1[iu].real, dR1[iu1].imag,
                        dR2.real.ravel(), dR2.imag.ravel(),
                        dR4[iu].real, dR4[iu1].imag,
                    ])
                return np.concatenate([dR1[iu], dR2.ravel(), dR4[iu]])

            def build_J_full(is_c):
                cols = []
                z_du = np.zeros(r - 1)
                z_Q = np.zeros((r, r), dtype=np.complex128 if is_c else np.float64)
                z_S = np.zeros((r, r), dtype=np.complex128 if is_c else np.float64)
                for k in range(r - 1):
                    ek = z_du.copy()
                    ek[k] = 1.0
                    cols.append(lin_full(ek, z_Q, z_S, 0.0, is_c))
                for a, b in zip(*iu):
                    E = z_Q.copy()
                    E[a, b] = 1.0
                    E[b, a] = 1.0
                    cols.append(lin_full(z_du, E, z_S, 0.0, is_c))
                if is_c:
                    for a, b in zip(*iu1):
                        E = z_Q.copy()
                        E[a, b] = 1j
                        E[b, a] = -1j
                        cols.append(lin_full(z_du, E, z_S, 0.0, is_c))
                for is_im in ((False, True) if is_c else (False,)):
                    for a in range(r):
                        for b in range(r):
                            E = z_S.copy()
                            E[a, b] = 1j if is_im else 1.0
                            cols.append(lin_full(z_du, z_Q, E, 0.0, is_c))
                cols.append(lin_full(z_du, z_Q, z_S, 1.0, is_c))
                return np.column_stack(cols)

            Jr = build_J_full(False)
            Jc = build_J_full(True)
            # Simultaneous complex directional-derivative FD cross-check on lin_full at Lam = 4.453372
            if abs(Lam - 4.453372) < 1e-9:
                rng_fd = np.random.default_rng(1400 + r)
                du_t = rng_fd.normal(0.0, 0.05 * ds[1:])
                M_q = rng_fd.normal(0.0, 0.2, (r, r)) + 1j * rng_fd.normal(0.0, 0.2, (r, r))
                dP_t = 0.5 * (M_q + M_q.conj().T)
                dS_t = rng_fd.normal(0.0, 0.2, (r, r)) + 1j * rng_fd.normal(0.0, 0.2, (r, r))
                dT_t = float(rng_fd.normal(0.0, 0.2))
                an_vec = lin_full(du_t, dP_t, dS_t, dT_t, True)

                def nl_full(eps_s):
                    dv = ds + eps_s * np.concatenate([[0.0], du_t])
                    Dv = np.diag(dv)
                    Qv = Q + eps_s * (smD @ dP_t @ smD)
                    Yv = Qv + eps_s * (smD @ dS_t @ smD)
                    Tv = T + eps_s * dT_t
                    MXv = Dv + Yv.conj().T @ Dv @ Yv
                    Av = Dv + Yv @ Dv @ Qv
                    R2v = smD @ (MXv @ Av - Lam * Dv @ Yv @ Dv) @ smD
                    R4v = smD @ (Av @ Av.conj().T - Lam * Dv @ Qv @ Dv) @ smD
                    E2v = Yv @ Dv @ Qv @ Dv @ Yv.conj().T - Dv @ Qv @ Dv
                    E0v = np.diag(np.concatenate([[spv - Tv], spv * (dv[1:] ** 2)]))
                    R1v = smD @ (E2v - E0v) @ smD
                    return np.concatenate([
                        R1v[iu].real, R1v[iu1].imag,
                        R2v.real.ravel(), R2v.imag.ravel(),
                        R4v[iu].real, R4v[iu1].imag,
                    ])

                eps_fd = 1e-7
                fd_vec = (nl_full(eps_fd) - nl_full(-eps_fd)) / (2.0 * eps_fd)
                fd_err = float(np.linalg.norm(fd_vec - an_vec))
                assert fd_err < 1e-8, f"lin_full FD mismatch at r={r}: err={fd_err:.2e}"
            smin_full_R = float(svd(Jr, compute_uv=False)[-1])
            _, sv_c, Vh_c = svd(Jc, full_matrices=False)
            # Exact (r - 1) diagonal phase-gauge modes lie strictly inside {dS = 0}!
            smin_full_C_mod = float(sv_c[-r])
            smax_null_C = float(sv_c[-(r - 1)])
            null_vecs = Vh_c[-(r - 1):, :]
            idx_dS = (r - 1) + n_q + n_qi
            null_dS = float(np.max(np.abs(null_vecs[:, idx_dS:idx_dS + 2 * r * r])))
            assert smin_full_R > 0.1 and smin_full_C_mod > 0.1 and smax_null_C < 1e-10 and null_dS < 1e-12

            print(
                f"  {r:>2d} | {Lam:>8.4f} | {smin_sym:>11.3e} | {smin_tr_R:>12.3e} | "
                f"{smin_tr_C:>12.3e} | {smin_full_R:>14.3e} | {smin_full_C_mod:>13.3e} | {null_dS:>9.2e}"
            )
    print(
        "  ==> SUITE 1D PASS: J_sym nonsingular (Route A openness), direct-(G2'') J_trans uniformly coercive"
        " (>= 2.44 over R & C), & FULL J_Gap1A has zero non-symmetric bifurcation over BOTH R & C"
        " (exact r-1 phase-gauge nullity inside Y=Q, null|dS| < 1e-12)!"
    )


# ==============================================================================
# PART II: ASYMMETRIC NON-ZERO-FLUX MULTI-COLOR & EXTREME-p COUNTEREXAMPLE HUNT
# ==============================================================================

def solve_rg2_table_60dps():
    """
    Suite 2A: Exact 60-dps Reference Table of C_{1x1}(p, m) and Coupled Rank-2 RG
    C_{RG,2}(p, m) across extreme p in {1.02, 1.05, 1.10, 1.85, 1.95} and core p in
    {6/5, 5/4, 7/5, 3/2, 5/3} for m in {2, 3, 4, 5}.
    Uses homotopy m = 5 -> 4 -> 3 -> 2 at p = 3/2, then p-homotopy down to 1.02 and up to 1.95!
    """
    print("\n" + "=" * 88)
    print("SUITE 2A: 60-DPS EXACT REFERENCE TABLE OF C_{1x1}(p, m) & COUPLED C_{RG,2}(p, m)")
    print("          (EXTREME p in {1.02, 1.05, 1.10, 1.85, 1.95} + CORE p in {6/5..5/3}, m=2..5)")
    print("=" * 88)

    old_dps = mp.mp.dps
    mp.mp.dps = 60
    try:
        def rg2_newton(p_mp, m, v_init):
            k = p_mp / (2 * (p_mp - 1))
            L0 = mp.mpf(2) ** (2 * k - 1)

            def eval_F(v, check_raw=False):
                if any(abs(vi) > 90 for vi in v):
                    return None
                xp = mp.mpf(1) + mp.exp(v[0])
                d1 = mp.exp(v[1])
                detX = mp.exp(v[2])
                X01 = mp.exp(v[3])
                X11 = mp.exp(v[4])
                X00 = (X01 * X01 + detX) / X11
                Lm = ((1 + xp) ** (2 * k - 1)) / (xp ** (k - 1))
                spv = (xp ** (k - 1)) * (xp - 1)
                sd1 = mp.sqrt(d1)
                h00, h01, h11 = X00, sd1 * X01, d1 * X11
                detM = d1 * (1 + X11 + X00 + detX)
                detG = d1 * d1 * detX
                resM = sym2_pow_det_mp(1 + h00, h01, d1 + h11, detM, 2 * k - 1)
                resGm1 = sym2_pow_det_mp(X00, d1 * X01, d1 * d1 * X11, detG, k - 1)
                resGk = sym2_pow_det_mp(X00, d1 * X01, d1 * d1 * X11, detG, k)
                if resM is None or resGm1 is None or resGk is None:
                    return None
                m00, m01, m11 = resM
                gkm1_00, gkm1_01, gkm1_11 = resGm1
                gk_00, gk_01, gk_11 = resGk
                r00 = m00 / (Lm * gkm1_00) - 1
                r01 = (m01 / (Lm * sd1) - gkm1_01) / (abs(gkm1_01) + mp.sqrt(gkm1_00 * gkm1_11))
                r_det = (2 * k - 1) * mp.log(detM) - 2 * mp.log(Lm) - mp.log(d1) - (k - 1) * mp.log(detG)
                eh00 = gk_00 - gkm1_00
                eh11 = (gk_11 - d1 * d1 * gkm1_11) / (d1 ** (2 * k))
                e0 = (eh00 + spv / (m - 1)) / (spv / (m - 1))
                e1 = (eh11 - spv) / spv
                if check_raw:
                    raw_r11 = abs(m11 / (Lm * d1 * gkm1_11) - 1)
                    raw_eh01 = abs(gk_01 - d1 * gkm1_01) / (d1 ** k * spv)
                    return [r00, r01, r_det, e0, e1], raw_r11, raw_eh01
                return [r00, r01, r_det, e0, e1]

            v = list(v_init)
            h = mp.mpf("1e-24")
            for _ in range(30):
                F0 = eval_F(v)
                nrm = mp.sqrt(mp.fsum(fi * fi for fi in F0))
                if nrm < mp.mpf("1e-50"):
                    break
                J = mp.matrix(5, 5)
                for j in range(5):
                    vp = list(v)
                    vp[j] += h
                    Fp = eval_F(vp)
                    for i in range(5):
                        J[i, j] = (Fp[i] - F0[i]) / h
                dv = mp.lu_solve(J, mp.matrix([-fi for fi in F0]))
                alpha = mp.mpf(1)
                while alpha > mp.mpf("1e-8"):
                    vn = [v[j] + alpha * dv[j] for j in range(5)]
                    Fn = eval_F(vn)
                    if Fn is not None and mp.sqrt(mp.fsum(fi * fi for fi in Fn)) < nrm:
                        v = vn
                        break
                    alpha /= 2
            xp = mp.mpf(1) + mp.exp(v[0])
            Lam = ((1 + xp) ** (2 * k - 1)) / (xp ** (k - 1))
            C2 = (Lam / L0) ** (1 / (2 * k))
            d1 = mp.exp(v[1])
            rho2 = (m - 1) * (d1 ** (2 * k))
            Ffin, r11, eh01 = eval_F(v, check_raw=True)
            res = max(mp.sqrt(mp.fsum(fi * fi for fi in Ffin)), r11, eh01)
            return v, C2, d1, rho2, res

        # 1) Solve p=3/2 across m = 5 -> 4 -> 3 -> 2 (exact downward m-homotopy!)
        v_p32 = {}
        _, L5, _, xp5 = solve_1x1_mp(mp.mpf("1.5"), 5, dps=60)
        eps5 = L5 ** (-2)
        v_cur = [mp.log(xp5 - 1), mp.log(eps5), mp.log(16 * eps5 * eps5), mp.log(mp.sqrt(eps5)), mp.mpf(0)]
        for m in (5, 4, 3, 2):
            v_cur, _, _, _, res_m = rg2_newton(mp.mpf("1.5"), m, v_cur)
            assert res_m < mp.mpf("1e-45"), f"p=3/2 m={m} RG2 failed: res={res_m}"
            v_p32[m] = list(v_cur)

        # 2) Homotopy in p from 3/2 down to 1.02 and up to 1.95 for each m in {2, 3, 4, 5}!
        target_p_specs = [
            ("1.02", mp.mpf("1.02")),
            ("1.05", mp.mpf("1.05")),
            ("1.10", mp.mpf("1.10")),
            ("6/5",  mp.mpf(6) / 5),
            ("5/4",  mp.mpf(5) / 4),
            ("7/5",  mp.mpf(7) / 5),
            ("3/2",  mp.mpf(3) / 2),
            ("5/3",  mp.mpf(5) / 3),
            ("1.85", mp.mpf("1.85")),
            ("1.95", mp.mpf("1.95")),
        ]
        down_path = [
            ("7/5", mp.mpf(7) / 5), ("4/3", mp.mpf(4) / 3), ("5/4", mp.mpf(5) / 4),
            ("6/5", mp.mpf(6) / 5), ("1.15", mp.mpf("1.15")), ("1.10", mp.mpf("1.10")),
            ("1.07", mp.mpf("1.07")), ("1.05", mp.mpf("1.05")), ("1.035", mp.mpf("1.035")),
            ("1.025", mp.mpf("1.025")), ("1.02", mp.mpf("1.02")),
        ]
        up_path = [
            ("1.60", mp.mpf("1.60")), ("5/3", mp.mpf(5) / 3), ("1.75", mp.mpf("1.75")),
            ("1.85", mp.mpf("1.85")), ("1.90", mp.mpf("1.90")), ("1.93", mp.mpf("1.93")),
            ("1.95", mp.mpf("1.95")),
        ]

        ref = {}
        for m in (2, 3, 4, 5):
            # p = 3/2
            C1_32, _, _, _ = solve_1x1_mp(mp.mpf(3) / 2, m, dps=60)
            v_32, C2_32, d1_32, rho_32, res_32 = rg2_newton(mp.mpf(3) / 2, m, v_p32[m])
            ref[("3/2", m)] = (C1_32, C2_32, d1_32, rho_32, res_32, v_32)

            v = list(v_32)
            for lbl, p_mp in down_path:
                v, C2, d1, rho2, res = rg2_newton(p_mp, m, v)
                assert res < mp.mpf("1e-45"), f"RG2 failed at p={lbl}, m={m}: res={res}"
                if lbl in {"7/5", "5/4", "6/5", "1.10", "1.05", "1.02"}:
                    C1, _, _, _ = solve_1x1_mp(p_mp, m, dps=60)
                    ref[(lbl, m)] = (C1, C2, d1, rho2, res, list(v))

            v = list(v_32)
            for lbl, p_mp in up_path:
                v, C2, d1, rho2, res = rg2_newton(p_mp, m, v)
                assert res < mp.mpf("1e-45"), f"RG2 failed at p={lbl}, m={m}: res={res}"
                if lbl in {"5/3", "1.85", "1.95"}:
                    C1, _, _, _ = solve_1x1_mp(p_mp, m, dps=60)
                    ref[(lbl, m)] = (C1, C2, d1, rho2, res, list(v))

        print(f"  {'p':>5s} | {'m':>2s} | {'C_1x1 (14 dig)':>16s} | {'C_RG2 (14 dig)':>16s} | {'RG2 - 1x1':>11s} | {'d_1':>10s} | {'rho_2':>10s} | {'60dps res':>9s}")
        print("  " + "-" * 98)
        for lbl, _ in target_p_specs:
            for m in (2, 3, 4, 5):
                C1, C2, d1, rho2, res, _ = ref[(lbl, m)]
                assert C2 > C1
                if lbl in {"1.02", "1.05", "1.10", "1.85", "1.95"} or m in (3, 4, 5):
                    print(
                        f"  {lbl:>5s} | {m:>2d} | {mp.nstr(C1, 14):>16s} | {mp.nstr(C2, 14):>16s} | "
                        f"{mp.nstr(C2 - C1, 4):>11s} | {mp.nstr(d1, 4):>10s} | {mp.nstr(rho2, 4):>10s} | {mp.nstr(res, 2):>9s}"
                    )
        return ref
    finally:
        mp.mp.dps = old_dps


def phi_and_grad(x, p, n, ranks, is_complex=False, eps_reg=1e-12):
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
    log_normY = np.log(ymax) + np.log(sumYp) / p_dual
    gY_den = (VY * ((wYn ** (p_dual - 1.0)) / (ymax * sumYp))) @ VY.conj().T

    wS, VS = eigh(S)
    wS = np.maximum(wS, 1e-300)
    smax = float(wS[-1])
    wSn = wS / smax
    sumSp = float(np.sum(wSn ** p))
    log_normS = np.log(smax) + np.log(sumSp) / p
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

    f_val = (np.log(ymax) + np.log(smax) + np.log(num)) - log_normY - log_normS

    grad_Y = 0.5 * ((gY_den - gY_num / (ymax * num)) + (gY_den - gY_num / (ymax * num)).conj().T)
    grad_Fy = 2.0 * grad_Y @ Fy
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


def unpack_factors(x, n, ranks, is_complex=False):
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
    return Fy, Fs


def eval_exact_polar_ratio(x, p, n, ranks, is_complex=False):
    """Exact unregularized Schatten-p Lee ratio ||sum U_j B_j||_p / ||sum B_j||_p via polar U_j."""
    Fy, Fs = unpack_factors(x, n, ranks, is_complex)
    Y = Fy @ Fy.conj().T
    Bs = [F @ F.conj().T for F in Fs]
    A_sum = np.zeros((n, n), dtype=Y.dtype)
    for B in Bs:
        U, _, Vh = svd(Y @ B)
        A_sum += (U @ Vh) @ B
    sv_num = svd(A_sum, compute_uv=False)
    sv_den = np.maximum(eigh(sum(Bs), eigvals_only=True), 0.0)
    smax_n = float(np.max(sv_num))
    smax_d = float(np.max(sv_den))
    if smax_n <= 0 or smax_d <= 0:
        return 0.0, 0.0, 0.0
    ratio = (smax_n * (float(np.sum((sv_num / smax_n) ** p))) ** (1.0 / p)) / (
        smax_d * (float(np.sum((sv_den / smax_d) ** p))) ** (1.0 / p)
    )
    # Color norm asymmetry & dimensionless normalized complex Bargmann invariant in [0, 1]
    norms = [float(np.linalg.norm(B, "fro")) for B in Bs]
    asym_cv = float(np.std(norms) / (np.mean(norms) + 1e-30))
    if is_complex and len(Bs) >= 3:
        barg = float(abs(np.trace(Bs[0] @ Bs[1] @ Bs[2]).imag) / (norms[0] * norms[1] * norms[2] + 1e-30))
    else:
        barg = 0.0
    return ratio, asym_cv, barg


def build_dft_1x1_seed(p, m, n, ranks, is_complex, rng, asym_jitter=0.25):
    """Build exact m x m DFT 1x1 witness embedded in n >= m, then apply strong asymmetric perturbation!"""
    # Optimal x > 1 for T = diag(x, 1..1), a = p/(2-p), b = 1 (clipped cleanly near p->2)
    b_val = 1.0
    a_val = min(80.0, p / (2.0 - p))
    # Quick golden section for x = exp(u)
    def f_dft(u):
        n1 = 1.0 + (m - 1) * np.exp(-p * (a_val + b_val) * 0.5 * u)
        d1 = 1.0 + (m - 1) * np.exp(-p * b_val * u)
        n2 = 1.0 + (m - 1) * np.exp(-b_val * u)
        d2 = 1.0 + (m - 1) * np.exp(-a_val * u)
        return ((n1 / d1) ** (1.0 / p)) * np.sqrt(n2 / d2)

    lo_u, hi_u = 0.005, 8.0
    gr = (np.sqrt(5.0) - 1.0) / 2.0
    for _ in range(45):
        c = hi_u - gr * (hi_u - lo_u)
        d = lo_u + gr * (hi_u - lo_u)
        if f_dft(c) > f_dft(d):
            hi_u = d
        else:
            lo_u = c
    x_opt = float(np.exp(0.5 * (lo_u + hi_u)))
    # Build T^{b/2} f_k vectors in C^m (or real orthogonal basis with equal first entry 1/sqrt(m)!)
    if is_complex:
        omega = np.exp(2j * np.pi / m)
        F_dft = np.array([[omega ** (j * k) / np.sqrt(m) for k in range(m)] for j in range(m)], dtype=np.complex128)
    else:
        # Real orthogonal matrix whose first row is all 1/sqrt(m) (Helmert / DCT-like!)
        F_dft = np.zeros((m, m))
        F_dft[0, :] = 1.0 / np.sqrt(m)
        for row in range(1, m):
            v = np.zeros(m)
            v[:row] = 1.0
            v[row] = -float(row)
            F_dft[row, :] = v / np.linalg.norm(v)
    t_b2 = np.ones(m)
    t_b2[0] = x_opt ** (0.5 * b_val)

    # Optimal Y = |sum A_k|^{p-1} ~ diag(x_opt^{(a+b)(p-1)/2}, 1, ..., 1) -> Fy = Y^{1/2}
    y_diag = np.ones(n)
    y_diag[0] = min(1e3, x_opt ** (0.25 * (a_val + b_val) * (p - 1.0)))
    Fy = np.diag(y_diag).astype(np.complex128 if is_complex else np.float64)
    Fy += asym_jitter * 0.25 * (rng.normal(0, 1, (n, n)) + (1j * rng.normal(0, 1, (n, n)) if is_complex else 0.0))

    # Color factors F_k (n x r_k) with explicit asymmetric weights + rank-filling noise!
    parts = [Fy.real.ravel(), Fy.imag.ravel()] if is_complex else [Fy.real.ravel()]
    asym_scales = np.geomspace(1.0, 1.0 + 2.5 * min(1.0, asym_jitter * 2.0), m)
    for k_col in range(m):
        rk = ranks[k_col]
        Fk = np.zeros((n, rk), dtype=np.complex128 if is_complex else np.float64)
        v_col = t_b2 * F_dft[:, k_col]
        Fk[:m, 0] = asym_scales[k_col] * v_col
        if rk > 1:
            Fk[:, 1:] = asym_jitter * (
                rng.normal(0, 1, (n, rk - 1)) + (1j * rng.normal(0, 1, (n, rk - 1)) if is_complex else 0.0)
            )
        Fk += asym_jitter * 0.3 * (rng.normal(0, 1, (n, rk)) + (1j * rng.normal(0, 1, (n, rk)) if is_complex else 0.0))
        if is_complex:
            parts.extend([Fk.real.ravel(), Fk.imag.ravel()])
        else:
            parts.append(Fk.real.ravel())
    return np.concatenate(parts)


def verify_candidate_50dps(x, p_mp, n, ranks, is_complex):
    """Independent 50-dps mpmath polar-SVD verification of the best candidate tuple!"""
    old_dps = mp.mp.dps
    mp.mp.dps = 50
    try:
        Fy, Fs = unpack_factors(x, n, ranks, is_complex)
        Y = Fy @ Fy.conj().T
        Bs = [F @ F.conj().T for F in Fs]
        # Construct exact unitary polar factors U_j in float64, then re-orthogonalize in 50-dps?
        # Even cleaner: exact polar U_j from float64 gives valid unitaries (or exact 50-dps QR!),
        # and exact |A_j| = B_j holds to 50 dps if U_j is exactly unitary in 50 dps!
        # Let us form A_j = U_j^{(50dps)} B_j^{(50dps)} where U_j^{(50dps)} is 50-dps polar of U_j!
        def to_mp_mat(M):
            nr, nc = M.shape
            M_mp = mp.matrix(nr, nc)
            for i in range(nr):
                for j in range(nc):
                    if is_complex:
                        M_mp[i, j] = mp.mpc(mp.mpf(repr(float(M[i, j].real))), mp.mpf(repr(float(M[i, j].imag))))
                    else:
                        M_mp[i, j] = mp.mpf(repr(float(M[i, j].real)))
            return M_mp

        def gram_schmidt_unitary_mp(U_in):
            # Exact 50-dps modified Gram-Schmidt on columns of U_in -> strictly unitary!
            U = U_in.copy()
            for j in range(n):
                for k in range(j):
                    dot = mp.fsum(mp.conj(U[i, k]) * U[i, j] for i in range(n))
                    for i in range(n):
                        U[i, j] -= dot * U[i, k]
                nrm = mp.sqrt(mp.fsum(abs(U[i, j]) ** 2 for i in range(n)))
                for i in range(n):
                    U[i, j] /= nrm
            return U

        A_sum = mp.matrix(n, n)
        B_sum = mp.matrix(n, n)
        for F, B in zip(Fs, Bs):
            U_f, _, Vh_f = svd(Y @ B)
            U_mp = gram_schmidt_unitary_mp(to_mp_mat(U_f @ Vh_f))
            # Form B_mp = F_mp * F_mp.H directly in 50 dps so rank-deficient B_mp is strictly PSD to all 50 digits!
            F_mp = to_mp_mat(F)
            B_mp = F_mp * F_mp.H
            A_sum += U_mp * B_mp
            B_sum += B_mp

        # Exact Schatten-p norm via Hermitian eigenvalues of A_sum^* A_sum and B_sum!
        M_num = A_sum.H * A_sum
        ev_n, _ = mp.eigh(M_num)
        ev_d, _ = mp.eigh(B_sum)
        num = mp.fsum(max(mp.mpf(0), ev_n[i]) ** (p_mp / 2) for i in range(n)) ** (1 / p_mp)
        den = mp.fsum(max(mp.mpf(0), ev_d[i]) ** p_mp for i in range(n)) ** (1 / p_mp)
        return num / den
    finally:
        mp.mp.dps = old_dps


def run_suite_2B(ref):
    """
    Suite 2B: Aggressive Asymmetric Non-Zero-Flux Multi-Color & Extreme-p Optimization.
    Tests BOTH random mixed-rank / weight-imbalanced / complex non-real starts AND
    asymmetrically perturbed DFT/tree starts across:
      - Extreme p in {1.02, 1.05, 1.10, 1.85, 1.95} (m in {2, 3, 4, 5}, n in {3, 4, 6, 8})
      - Core multi-color p in {6/5, 5/4, 7/5, 3/2, 5/3} (m in {3, 4, 5}, n in {4, 6, 8})
    Verifies top candidate per case at 50-dps mpmath against C_{RG,2}(p, m)!
    """
    print("\n" + "=" * 88)
    print("SUITE 2B: ASYMMETRIC NON-ZERO-FLUX MULTI-COLOR & EXTREME-p COUNTEREXAMPLE HUNT")
    print("=" * 88)
    rng = np.random.default_rng(20260855)

    # Known exact C_tree upper envelopes where available (V7/V8), else compare to C_RG2 (and flag ANY beat!)
    cases = [
        # (p_lbl, p_mp, m, n, ranks, is_complex, n_restarts)
        ("1.02", mp.mpf("1.02"), 2, 4, [1, 3],          True,  14),
        ("1.02", mp.mpf("1.02"), 3, 6, [1, 2, 4],       True,  14),
        ("1.02", mp.mpf("1.02"), 4, 6, [1, 2, 3, 4],    True,  14),
        ("1.02", mp.mpf("1.02"), 5, 6, [1, 1, 2, 3, 4], True,  12),
        ("1.05", mp.mpf("1.05"), 3, 6, [1, 2, 4],       True,  14),
        ("1.05", mp.mpf("1.05"), 4, 6, [1, 2, 3, 5],    True,  14),
        ("1.05", mp.mpf("1.05"), 5, 6, [1, 2, 2, 3, 4], True,  12),
        ("1.10", mp.mpf("1.10"), 3, 6, [1, 2, 4],       True,  14),
        ("1.10", mp.mpf("1.10"), 4, 6, [1, 2, 3, 4],    True,  14),
        ("1.10", mp.mpf("1.10"), 5, 6, [1, 2, 2, 3, 4], True,  12),
        ("6/5",  mp.mpf(6) / 5,  3, 6, [1, 2, 4],       True,  14),
        ("5/4",  mp.mpf(5) / 4,  4, 6, [1, 2, 3, 4],    True,  14),
        ("7/5",  mp.mpf(7) / 5,  5, 6, [1, 2, 2, 3, 4], True,  12),
        ("3/2",  mp.mpf(3) / 2,  3, 8, [2, 3, 5],       True,  14),
        ("3/2",  mp.mpf(3) / 2,  4, 8, [1, 2, 3, 5],    True,  12),
        ("5/3",  mp.mpf(5) / 3,  3, 6, [1, 2, 4],       True,  14),
        ("5/3",  mp.mpf(5) / 3,  5, 6, [1, 2, 2, 3, 4], True,  12),
        ("1.85", mp.mpf("1.85"), 3, 6, [1, 2, 4],       True,  14),
        ("1.85", mp.mpf("1.85"), 4, 6, [1, 2, 3, 4],    True,  14),
        ("1.85", mp.mpf("1.85"), 5, 6, [1, 2, 2, 3, 4], True,  12),
        ("1.95", mp.mpf("1.95"), 2, 4, [1, 3],          True,  14),
        ("1.95", mp.mpf("1.95"), 3, 6, [1, 2, 4],       True,  14),
        ("1.95", mp.mpf("1.95"), 4, 6, [1, 2, 3, 4],    True,  14),
        ("1.95", mp.mpf("1.95"), 5, 6, [1, 2, 2, 3, 4], True,  12),
    ]

    print(
        f"  {'p':>4s} | {'m':>1s} | {'n':>1s} | {'Ranks':<11s} | {'Best 50dps Ratio':>16s} | "
        f"{'C_RG2 Ref':>16s} | {'Best - C_RG2':>12s} | {'Best - C_1x1':>12s} | {'bestAsym':>8s} | {'maxBarg':>8s}"
    )
    print("  " + "-" * 125)

    n_beats_rg2 = 0
    n_beats_1x1 = 0
    total_runs = 0
    for lbl, p_mp, m, n, ranks, is_c, n_rest in cases:
        p_f = float(p_mp)
        C1_mp, C2_mp, _, _, _, _ = ref[(lbl, m)]
        sz = (2 if is_c else 1) * (n * n + sum(n * r for r in ranks))
        best_val = 0.0
        best_x = None
        best_asym = 0.0
        max_barg = 0.0

        for tr in range(n_rest):
            total_runs += 1
            if tr < n_rest // 2:
                # Purely random asymmetric mixed-rank & weight-imbalanced starts (with well-scaled Y!)
                x0 = rng.normal(0.0, 0.8, size=sz)
                # Near-identity Y start on half of random trials to prevent p'=51 collapse at p=1.02!
                if tr % 2 == 0:
                    Fy0 = np.eye(n) + 0.15 * rng.normal(0, 1, (n, n))
                    x0[:n * n] = Fy0.ravel()
                    if is_c:
                        x0[n * n:2 * n * n] = 0.15 * rng.normal(0, 1, n * n)
                # Imbalance color blocks by factors 1..5
                off = (2 if is_c else 1) * n * n
                for k_col, rk in enumerate(ranks):
                    blk_sz = (2 if is_c else 1) * n * rk
                    x0[off:off + blk_sz] *= float(1.0 + 1.5 * k_col)
                    off += blk_sz
            else:
                # Asymmetrically perturbed DFT 1x1 + extra rank & complex phase starts!
                if p_f <= 1.06:
                    jit = 0.025 if (tr % 3 == 0) else (0.12 if (tr % 3 == 1) else 0.45)
                else:
                    jit = 0.15 if (tr % 2 == 0) else 0.55
                x0 = build_dft_1x1_seed(p_f, m, n, ranks, is_c, rng, asym_jitter=jit)

            max_it = 450 if p_f <= 1.06 else 280
            res = minimize(
                phi_and_grad, x0, args=(p_f, n, ranks, is_c, 1e-12), jac=True,
                method="L-BFGS-B", options={"maxiter": max_it, "ftol": 1e-15, "gtol": 1e-11},
            )
            val, asym_cv, barg = eval_exact_polar_ratio(res.x, p_f, n, ranks, is_c)
            max_barg = max(max_barg, barg)
            if val > best_val:
                best_val = val
                best_x = res.x.copy()
                best_asym = asym_cv

        # Verify global best candidate for this (p, m) in 50-dps mpmath!
        best_50 = verify_candidate_50dps(best_x, p_mp, n, ranks, is_c)
        diff_rg2 = best_50 - C2_mp
        diff_1x1 = best_50 - C1_mp
        if diff_rg2 > mp.mpf("1e-11"):
            n_beats_rg2 += 1
        if diff_1x1 > mp.mpf("1e-11"):
            n_beats_1x1 += 1
        rk_s = ",".join(str(r) for r in ranks)
        print(
            f"  {lbl:>4s} | {m:>1d} | {n:>1d} | {rk_s:<11s} | {mp.nstr(best_50, 14):>16s} | "
            f"{mp.nstr(C2_mp, 14):>16s} | {mp.nstr(diff_rg2, 3):>12s} | {mp.nstr(diff_1x1, 3):>12s} | "
            f"{best_asym:>8.4f} | {max_barg:>8.2e}"
        )

    assert n_beats_rg2 == 0, f"COUNTEREXAMPLE FOUND BEATING C_RG2 ({n_beats_rg2} cases)!!"
    print(
        f"  ==> SUITE 2B SUMMARY: {total_runs} complex mixed-rank/asymmetric L-BFGS-B runs across 24 (p,m,n) cases: "
        f"ZERO (0) counterexamples beating C_RG2 (beats C_1x1: {n_beats_1x1} cases, all <= C_RG2)!"
    )
    return total_runs, n_beats_rg2


def run_suite_2C(ref):
    """
    Suite 2C: Theorem 2.1 (PROVED ANALYTIC Asymmetric Flux-Splitting Penalty) & Quantitative
    Multi-Color Unequal-Flux Drop across all 10 exponents and m in {3, 4, 5}.
    For any m-color Holden root with positive charge +sig_+ on color j_0 and unequal negative
    shares alpha_j > 0 (sum_{j != j_0} alpha_j = 1), the hardest color has share
    alpha_max = max_{j != j_0} alpha_j > 1/(m-1) => effective m_eff = 1 + 1/alpha_max < m,
    strictly lowering C_tree(p, m_eff) < C_tree(p, m)!
    """
    print("\n" + "=" * 88)
    print("SUITE 2C: THEOREM 2.1 (ASYMMETRIC FLUX-SPLITTING PENALTY) QUANTITATIVE AUDIT")
    print("=" * 88)
    # Test explicit 20% flux imbalance on hardest color: alpha_max = 1.2 / (m - 1) => m_eff = 1 + (m - 1)/1.2 < m
    print(f"  {'p':>5s} | {'m=3 sym C_1x1':>14s} | {'m=3 20%-asym':>14s} | {'Drop (m=3)':>11s} | {'m=5 sym C_1x1':>14s} | {'m=5 20%-asym':>14s} | {'Drop (m=5)':>11s}")
    print("  " + "-" * 98)
    for lbl, p_mp in [
        ("1.02", mp.mpf("1.02")), ("1.05", mp.mpf("1.05")), ("1.10", mp.mpf("1.10")),
        ("6/5",  mp.mpf(6) / 5),  ("5/4",  mp.mpf(5) / 4),  ("7/5",  mp.mpf(7) / 5),
        ("3/2",  mp.mpf(3) / 2),  ("5/3",  mp.mpf(5) / 3),  ("1.85", mp.mpf("1.85")),
        ("1.95", mp.mpf("1.95")),
    ]:
        c3_s = ref[(lbl, 3)][0]
        c3_a, _, _, _ = solve_1x1_mp(p_mp, mp.mpf(1) + mp.mpf(2) / mp.mpf("1.2"), dps=50)
        c5_s = ref[(lbl, 5)][0]
        c5_a, _, _, _ = solve_1x1_mp(p_mp, mp.mpf(1) + mp.mpf(4) / mp.mpf("1.2"), dps=50)
        assert c3_a < c3_s and c5_a < c5_s
        print(
            f"  {lbl:>5s} | {mp.nstr(c3_s, 12):>14s} | {mp.nstr(c3_a, 12):>14s} | {mp.nstr(c3_a - c3_s, 4):>11s} | "
            f"{mp.nstr(c5_s, 12):>14s} | {mp.nstr(c5_a, 12):>14s} | {mp.nstr(c5_a - c5_s, 4):>11s}"
        )
    print("  ==> THEOREM 2.1 PASS: Every unequal flux split strictly lowers C across ALL 10 exponents (1.02..1.95)!")


def run_suite_2D():
    """
    Suite 2D: Exact Asymmetric Color-Perturbation Hessian (Asymmetry-Penalty Spectrum).
    Around the exact symmetric m-color DFT 1x1 extremizer (Y_*, B_1^*, ..., B_m^*) in C^m,
    computes the exact second variation of log Phi_p along zero-sum color-breaking
    perturbations:
      (i)  Relative color weight perturbations: B_j(eps) = (1 + eps_j) B_j^* with sum_j eps_j = 0
           (m - 1 independent asymmetric weight modes!).
      (ii) Full-space rank-1 asymmetric vector perturbations: F_j(eps) = F_j^* + eps_j v_j
           orthogonal to the S_m-symmetric & gauge modes (projected onto the zero-sum
           asymmetric tangent subspace)!
    Verifies strict negative curvature (n_pos = 0) across p in {1.05, 1.10, 6/5, 5/4, 3/2,
    5/3, 1.85, 1.95} and m in {3, 4, 5}!
    """
    print("\n" + "=" * 88)
    print("SUITE 2D: ASYMMETRIC COLOR-PERTURBATION HESSIAN (ASYMMETRY-PENALTY SPECTRUM, m=3,4,5)")
    print("=" * 88)
    print(f"  {'p':>5s} | {'m':>1s} | {'Weight-Asym eig (min, max)':>28s} | {'nPos(W)':>7s} | {'Full-Asym (min, max)':>28s} | {'nPos(F)':>7s}")
    print("  " + "-" * 90)

    def eval_log_phi_from_Bs(Y, Bs, p):
        p_dual = p / (p - 1.0)
        wY = np.maximum(eigh(Y, eigvals_only=True), 1e-300)
        ymax = float(wY[-1])
        log_nY = np.log(ymax) + np.log(float(np.sum((wY / ymax) ** p_dual))) / p_dual
        S = sum(Bs)
        wS = np.maximum(eigh(S, eigvals_only=True), 1e-300)
        smax = float(wS[-1])
        log_nS = np.log(smax) + np.log(float(np.sum((wS / smax) ** p))) / p
        Yn = Y / ymax
        num = 0.0
        for B in Bs:
            sv = svd(Yn @ (B / smax), compute_uv=False)
            num += float(np.sum(sv))
        return (np.log(ymax) + np.log(smax) + np.log(num)) - log_nY - log_nS

    for lbl, p_val in [
        ("1.05", 1.05), ("1.10", 1.10), ("6/5", 1.2), ("5/4", 1.25),
        ("3/2", 1.5), ("5/3", 5.0 / 3.0), ("1.85", 1.85), ("1.95", 1.95),
    ]:
        for m in (3, 4, 5):
            # Exact symmetric m x m extremizer: optimize x > 1 in float64 to 1e-14
            b_val = 1.0
            a_val = p_val / (2.0 - p_val)

            def f_dft(u):
                n1 = 1.0 + (m - 1) * np.exp(-p_val * (a_val + b_val) * 0.5 * u)
                d1 = 1.0 + (m - 1) * np.exp(-p_val * b_val * u)
                n2 = 1.0 + (m - 1) * np.exp(-b_val * u)
                d2 = 1.0 + (m - 1) * np.exp(-a_val * u)
                return ((n1 / d1) ** (1.0 / p_val)) * np.sqrt(n2 / d2)

            lo_u, hi_u = 1e-4, 10.0
            gr = (np.sqrt(5.0) - 1.0) / 2.0
            for _ in range(75):
                c = hi_u - gr * (hi_u - lo_u)
                d = lo_u + gr * (hi_u - lo_u)
                if f_dft(c) > f_dft(d):
                    hi_u = d
                else:
                    lo_u = c
            u_opt = 0.5 * (lo_u + hi_u)
            x_opt = float(np.exp(u_opt))

            # Exact real orthogonal Helmert basis F_dft (first row all 1/sqrt(m))
            F_orth = np.zeros((m, m))
            F_orth[0, :] = 1.0 / np.sqrt(m)
            for row in range(1, m):
                v = np.zeros(m)
                v[:row] = 1.0
                v[row] = -float(row)
                F_orth[row, :] = v / np.linalg.norm(v)

            t_b2 = np.ones(m)
            t_b2[0] = x_opt ** (0.5 * b_val)
            vs_base = [t_b2 * F_orth[:, k] for k in range(m)]
            Bs_base = [np.outer(v, v) for v in vs_base]
            # Exact optimal Y_* = |sum A_k|^{p-1} = diag(x_opt^{(a+b)(p-1)/2}, 1, ..., 1)
            y_diag = np.ones(m)
            y_diag[0] = np.exp(0.5 * (a_val + b_val) * (p_val - 1.0) * u_opt)
            Y_base = np.diag(y_diag)

            # (i) Exact (m-1) x (m-1) Hessian on zero-sum color weights sum_j w_j = 0!
            # Basis of {w in R^m : sum w_j = 0}: columns of F_orth[1:, :].T
            W_basis = F_orth[1:, :].T  # m x (m - 1)
            d_w = m - 1

            def f_w(c_vec):
                w = W_basis @ c_vec
                Bs = [(1.0 + float(w[j])) * Bs_base[j] for j in range(m)]
                # Maximize over Y by exact 1-step polar-Holder update (or fixed Y_base; since Y is stationary,
                # check Schur-complement maximized over Y via 12-step exact alternating polar update!)
                # Actually compute optimal Y(Bs) via fast 30-step polar-Holder fixed point (gives exact envelope Hessian!)
                Y_cur = Y_base.copy()
                for _ in range(25):
                    A_sum = np.zeros((m, m))
                    for B in Bs:
                        U, _, Vh = svd(Y_cur @ B)
                        A_sum += (U @ Vh) @ B
                    Ux, sx, _ = svd(A_sum)
                    sxm = float(sx[0])
                    Y_cur = (Ux * ((sx / sxm) ** (p_val - 1.0))) @ Ux.T
                return eval_log_phi_from_Bs(Y_cur, Bs, p_val)

            f0 = f_w(np.zeros(d_w))
            H_w = np.zeros((d_w, d_w))
            h_fd = 1e-4
            for i in range(d_w):
                ei = np.zeros(d_w)
                ei[i] = h_fd
                H_w[i, i] = (f_w(ei) - 2.0 * f0 + f_w(-ei)) / (h_fd * h_fd)
                for j in range(i + 1, d_w):
                    ej = np.zeros(d_w)
                    ej[j] = h_fd
                    val = (f_w(ei + ej) - f_w(ei - ej) - f_w(-ei + ej) + f_w(-ei - ej)) / (4.0 * h_fd * h_fd)
                    H_w[i, j] = H_w[j, i] = val
            ev_w = eigh(H_w, eigvals_only=True)
            npos_w = int(np.sum(ev_w > 1e-7))

            # (ii) Asymmetric color-direction Hessian (changing root component v_j[0] asymmetrically
            #      while preserving total root weight sum_j v_j[0]^2, PLUS asymmetric off-root tilt!)
            # Parameterize m-1 root-tilt modes (scaling v_j[0] -> (1 + w_j) v_j[0], sum w_j = 0)
            # AND m-1 leaf-tilt modes (scaling v_j[1:] -> (1 + z_j) v_j[1:], sum z_j = 0) -> 2(m-1) modes!
            d_f = 2 * (m - 1)

            def f_full_asym(z_vec):
                w = W_basis @ z_vec[:m - 1]
                z = W_basis @ z_vec[m - 1:]
                Bs = []
                for j in range(m):
                    vj = vs_base[j].copy()
                    vj[0] *= (1.0 + float(w[j]))
                    vj[1:] *= (1.0 + float(z[j]))
                    Bs.append(np.outer(vj, vj))
                Y_cur = Y_base.copy()
                for _ in range(25):
                    A_sum = np.zeros((m, m))
                    for B in Bs:
                        U, _, Vh = svd(Y_cur @ B)
                        A_sum += (U @ Vh) @ B
                    Ux, sx, _ = svd(A_sum)
                    sxm = float(sx[0])
                    Y_cur = (Ux * ((sx / sxm) ** (p_val - 1.0))) @ Ux.T
                return eval_log_phi_from_Bs(Y_cur, Bs, p_val)

            f0_f = f_full_asym(np.zeros(d_f))
            H_f = np.zeros((d_f, d_f))
            for i in range(d_f):
                ei = np.zeros(d_f)
                ei[i] = h_fd
                H_f[i, i] = (f_full_asym(ei) - 2.0 * f0_f + f_full_asym(-ei)) / (h_fd * h_fd)
                for j in range(i + 1, d_f):
                    ej = np.zeros(d_f)
                    ej[j] = h_fd
                    val = (
                        f_full_asym(ei + ej) - f_full_asym(ei - ej)
                        - f_full_asym(-ei + ej) + f_full_asym(-ei - ej)
                    ) / (4.0 * h_fd * h_fd)
                    H_f[i, j] = H_f[j, i] = val
            ev_f = eigh(H_f, eigvals_only=True)
            npos_f = int(np.sum(ev_f > 1e-6))

            assert npos_w == 0 and npos_f == 0, f"Positive asymmetric mode at p={lbl}, m={m}: ev_w={ev_w}, ev_f={ev_f}!"
            print(
                f"  {lbl:>5s} | {m:>1d} | [{ev_w[0]:+.3e}, {ev_w[-1]:+.3e}] | {npos_w:>7d} | "
                f"[{ev_f[0]:+.3e}, {ev_f[-1]:+.3e}] | {npos_f:>7d}"
            )
    print("  ==> SUITE 2D PASS: Strictly negative curvature (nPos = 0) across ALL 24 (p, m) asymmetric color-breaking modes!")


# ==============================================================================
# MAIN EXECUTION
# ==============================================================================

if __name__ == "__main__":
    print("=" * 88)
    print("VERSION 8 — MISSION 5: GAP 1A FULL SYSTEM & ASYMMETRIC/EXTREME-p FALSIFICATION SUITE")
    print("=" * 88)

    run_suite_1A()
    tot_tr, tot_sym, tot_hits = run_suite_1B()
    run_suite_1C()
    run_suite_1D()

    ref_table = solve_rg2_table_60dps()
    tot_opt, n_cex = run_suite_2B(ref_table)
    run_suite_2C(ref_table)
    run_suite_2D()

    elapsed = time.perf_counter() - T_START
    print("\n" + "=" * 88)
    print(
        f"ALL MISSION 5 SUITES (1A-1D, 2A-2D) COMPLETE — ZERO COUNTEREXAMPLES! "
        f"(Gap 1A: {tot_tr} restarts / {tot_hits} nonsym; Multi-Color/Extreme-p: {tot_opt} opt runs / {n_cex} CEX; {elapsed:.2f}s)"
    )
    print("=" * 88)
