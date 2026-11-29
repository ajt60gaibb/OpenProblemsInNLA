#!/usr/bin/env python3
"""
v9_p32_route_c_proof.py

Self-contained verification suite for Route C Continuum Theory & Route A -> Route C
Continuum Attainment at p = 3/2 (MI-20 /boost p=3/2 offensive, @p32-continuum).

Covers five independent verification suites (stdlib + numpy/scipy/mpmath/sympy only):
  Suite 1 (Exact SymPy over Q/Z):
      - Genus-0 hyperbolic uniformization of P_q(x) = 0, involutions iota_q, iota_x,
        multiplier tau'(s_+) = exp(2 i alpha_a), exact hyperbolic factorization of
        P(q(t), x(u)), and Fourier-sine Mercer verification of K_odd(t, u).
      - Exact trigonometric pole-sweeping identities: sin^2(phi_0), q(e^{i alpha_a}) = r_0,
        q(e^{i(alpha_a - phi_0)}) = z_1, cos(alpha_a + phi_0) = sqrt(a^2+1)/(2a),
        cos(2 alpha_a) - cos(phi_0) = (a^2+1)(a^2-a-1)(a^2+a-1)/(2a^6).
      - Exact Theorem 3 & Theorem 5 boundary/positivity identities:
        d_q P_q(x_apex)|_{q_e} > 0, P_dual(1/Lam, r_0) = (sig_+/Lam)(z_1 - r_0),
        r_0 - 4a = 2a/(a^2-1) > 0, d_gam P_dual(gam_crit, r_0) > 0,
        ((1+a^2)/a - q)(sig_+ - a^2 q) + 1 = a^2 (a - q)^2.
      - Exact rational partial-fraction representations of the 2-variable kernels
        B(q_1, q_2), C(q_1, q_2), K_ST(q_1, q_2) in terms of f_a(q) = (T_a^* 1_X)(q).
      - Independent exact Z_{>0}[t, u, v] certification of the uniform S_3 trace bound
        Inequality (I) (621 positive num / 375 positive den monomials, 0 negative).
  Suite 2 (100-dps mpmath):
      - Bilateral Laplace transform of (cosh s + cos alpha)^{-1} (Schoenberg PF_inf).
      - Positive 5x5..8x8 minors at exact integer angle alpha_a = pi/6 (a^6 - 3a^2 + 1 = 0).
      - Explicit 100-dps NEGATIVE 5x5 and 7x7 minors of BOTH M(q, x) and Phi(q, x) M(q, x)
        at m = 2 (a = 1.1027583306433794) and a = 1.01, disproving generic all-order STP.
  Suite 3 (16-Digit Conformal Disk Solver, Closed-Form Atoms, & Poisson Factorization):
      - 1-to-1 explicit disk Riemann map u = ((zeta - 1)/(zeta + 1))^2, exponential
        convergence at m = 2 (N = 100..600) to |T0_pri - T0_dual| ~ 1e-16 and
        ||C_K - D Q D Q D||_F, ||S_inf - P_inf||_F ~ 1e-15.
      - Primal balayage flatness <= 1.1e-14 across a in [1.01, 20.0].
      - Closed-form supercritical pole-sweeping x_k, z^(k), K(a) = ceil(phi_0/(2 alpha_a)) - 1
        across a in [1.1028, 5.0] + 50-dps large-a convergence x_k -> k, Lam^{2k} w_k -> (k!)^3.
      - Exact Poisson-kernel factorization of the dual RH density across a in [1.1028, 3.0].
  Suite 4 (All-Threshold Real-Analyticity Across a_1 = phi and a_2 = 2.064455):
      - Exact Schwarz reflection & real-analyticity of w_1^{an}(a) through 0 at a = phi
        (x(v_1(phi)) = 1/4 exact, g(v_1) - g(1/v_1) = 0).
      - Monotone smooth D^1, D^2, D^3 tables for M(a), E[x], and K_raw(a) straddling
        BOTH a_1 = phi (K: 0 -> 1) and a_2 = 2.064454559295 (K: 1 -> 2).
  Suite 5 (Route A -> Route C Operator-Norm Convergence & Compact-D_inf Rigidity):
      - Self-contained finite-r symmetric RG solver (r = 2..6 at fixed a_{m=2}) verified
        against 16-digit conformal (D_inf, P_inf, T_0): exponential operator-norm
        convergence ||D_r - D_inf||_op, ||P_r - P_inf||_op, |c_r - T_0| -> 0, exact
        bounded-operator Primal & Dual 1-Square Identities, Sylvester equation, and
        uniform trace bound Tr(D_r^3) < C_3(Lam_0).
      - Compact-D_inf regularized block-Schur inequality (D_delta = D_inf + delta I,
        4-line extension of #298) + conformal S_inf self-adjoint positivity check +
        explicit 2x2 witness showing [S^2, P] = 0 does NOT alone force [S, P] = 0.
"""

import time
import numpy as np
import mpmath as mp
import sympy as sp
from scipy.optimize import brentq, least_squares


# ==============================================================================
# Shared Elementary Helpers
# ==============================================================================

A_M2 = 1.1027583306433794
PHI_GOLD = 0.5 * (1.0 + np.sqrt(5.0))


def params_float(a_val):
    """Exact scalar parameters (Lam, sigp, b, cos_a, alpha, cos_p, phi0, r0, z1, q_e, beta)."""
    lam = (1.0 + a_val ** 2) ** 2 / a_val
    sigp = a_val * (a_val ** 2 - 1.0)
    b_val = np.sqrt(a_val ** 2 + 1.0)
    cos_a = (2.0 * a_val ** 2 - 1.0) * b_val / (2.0 * a_val ** 3)
    alpha = np.arccos(cos_a)
    cos_p = (a_val ** 4 + 2.0 * a_val ** 2 - 1.0) / (2.0 * a_val ** 4)
    phi0 = np.arccos(cos_p)
    r0 = 2.0 * a_val * (2.0 * a_val ** 2 - 1.0) / (a_val ** 2 - 1.0)
    z1 = lam + 1.0 / sigp
    q_e = 1.0 / (a_val * (b_val + a_val) ** 2)
    beta = np.pi / alpha - 1.0
    return lam, sigp, b_val, cos_a, alpha, cos_p, phi0, r0, z1, q_e, beta


def q_of_w_float(w, a_val, b_val, cos_a):
    """Dual rational uniformization q(w) = q(1/w)."""
    half_sum = 0.5 * (w + 1.0 / w)
    return a_val * (-half_sum - cos_a) / (-half_sum + b_val / (2.0 * a_val))


def x_of_z_float(z, a_val, cos_p):
    """Primal rational uniformization x(z) = x(1/z)."""
    half_sum = 0.5 * (z + 1.0 / z)
    return a_val ** 2 * (half_sum + cos_p) / (half_sum - 1.0)


def q_of_u_float(u_val, a_val, b_val, cos_a, alpha):
    """1-to-1 disk map u -> q(u) from D onto dual domain Omega."""
    xi = np.sqrt(complex(u_val))
    zeta = (1.0 + xi) / (1.0 - xi)
    return q_of_w_float(zeta ** (2.0 * alpha / np.pi), a_val, b_val, cos_a)


def hilbert_disk_s(v_vals, th, w_s, ds):
    """Exponentially accurate alternating-node unit-disk Hilbert transform in s-grid."""
    n_pts = len(v_vals)
    idx = np.arange(n_pts)
    u_out = np.zeros(n_pts)
    for i in range(n_pts):
        mask = ((idx - i) % 2) == 1
        u_out[i] = (ds / np.pi) * np.sum(
            v_vals[mask] / np.tan(0.5 * (th[mask] - th[i])) * w_s[mask]
        )
    return u_out


def solve_primal_conformal(a_val, n_half=400, s_max=30.0):
    """16-digit primal conformal disk solver on [q_edge(a), a]."""
    lam, sigp, b_val, cos_a, alpha, cos_p, _, _, _, _, beta = params_float(a_val)
    s_grid = np.linspace(-s_max, s_max, 2 * n_half + 1)
    ds = s_grid[1] - s_grid[0]
    th = 4.0 * np.arctan(np.exp(-s_grid))
    w_s = 2.0 / np.cosh(s_grid)
    su = s_grid[:n_half]

    zu = np.exp((2.0 * alpha / np.pi) * su - 1j * alpha)
    xu_p = x_of_z_float(zu, a_val, cos_p)
    if np.imag(xu_p[n_half // 2]) < 0.0:
        zu = np.conj(zu)
        xu_p = np.conj(xu_p)

    t_hyp = -(2.0 * alpha / np.pi) * su
    qu_p = a_val * (np.cosh(t_hyp) - cos_a) / (np.cosh(t_hyp) + b_val / (2.0 * a_val))
    dq_ds = (
        -a_val * (b_val / (2.0 * a_val) + cos_a) * np.sinh(t_hyp)
        / (np.cosh(t_hyp) + b_val / (2.0 * a_val)) ** 2
        * (2.0 * alpha / np.pi)
    )
    dx_ds = (
        a_val ** 2 * (-1.0 - cos_p) * (1.0 - 1.0 / zu ** 2)
        / (2.0 * (0.5 * (zu + 1.0 / zu) - 1.0) ** 2)
        * zu * (2.0 * alpha / np.pi)
    )
    dxi_dq = dx_ds / dq_ds
    wp = 1.0 / xu_p
    w_a2 = 1.0 / (a_val ** 2)
    x_apex = float(np.real(a_val ** 2 * (np.cos(alpha) + cos_p) / (np.cos(alpha) - 1.0)))
    # Compute phase & log-modulus of H_0 = (wp - 1/x_apex) * (w_a2 - wp)^beta without float64 underflow at large beta:
    arg_h0 = np.angle(wp - 1.0 / x_apex) + beta * np.angle(w_a2 - wp)
    log_abs_h0 = np.log(np.abs(wp - 1.0 / x_apex)) + beta * np.log(np.abs(w_a2 - wp))

    raw_phase = np.angle((lam - (1.0 + xu_p) * qu_p) / dxi_dq) - arg_h0
    vp_up = np.unwrap(raw_phase)
    vp_up -= round(vp_up[0] / (2.0 * np.pi)) * 2.0 * np.pi
    v_full = np.zeros_like(s_grid)
    v_full[:n_half] = vp_up
    v_full[n_half + 1:] = -vp_up[::-1]
    u_full = hilbert_disk_s(v_full, th, w_s, ds)

    ap_abs = np.abs(lam - (1.0 + xu_p) * qu_p) / (2.0 * qu_p ** 2 * np.imag(xu_p))
    log_pref = np.log(np.abs(dxi_dq) * np.abs(dq_ds) / ap_abs)
    best = None
    for sgn in (+1.0, -1.0):
        log_wq = log_abs_h0 + sgn * u_full[:n_half] + log_pref
        log_wq -= np.max(log_wq)
        w_q = np.exp(log_wq)
        w_q /= np.sum(w_q)
        vals = []
        for x_t in (0.0, 0.25 * a_val ** 2, 0.5 * a_val ** 2, 0.9 * a_val ** 2):
            k_t = sigp - qu_p * x_t + (1.0 + x_t) / (lam - (1.0 + x_t) * qu_p)
            vals.append(float(np.sum(w_q / k_t)))
        flat = (max(vals) - min(vals)) / vals[0]
        if best is None or flat < best[0]:
            best = (flat, 1.0 / vals[0], qu_p, w_q)
    return best


def solve_dual_conformal_full(a_val, n_half=400, s_max=30.0, use_poisson=True):
    """
    16-digit dual conformal disk solver for ALL non-threshold a > 1 (subcritical &
    supercritical), combining exact closed-form pole-sweeping atoms with the
    Poisson-kernel-factored continuous density from the pole-free u_ref = 0 base.
    """
    lam, sigp, b_val, cos_a, alpha, cos_p, phi0, r0, z1, _, beta = params_float(a_val)

    # Exact pole-sweeping for any supercritical a > phi:
    zk = z1
    ck = 1.0 / (sigp ** 2)
    atoms = []
    while zk > r0 + 1e-13:
        ca = lam * zk ** 2
        cb = 1.0 - zk ** 2 - (lam + sigp) * zk
        cc = zk + sigp
        disc = max(0.0, cb ** 2 - 4.0 * ca * cc)
        g_cand = (-cb + np.sqrt(disc)) / (2.0 * ca)
        if not (1.0 / lam + 1e-12 < g_cand < 1.0 / (4.0 * a_val)):
            g_cand = (-cb - np.sqrt(disc)) / (2.0 * ca)
        az = g_cand * (lam * g_cand - 1.0)
        bz = -((lam * g_cand - 1.0) + sigp * g_cand)
        cz = sigp + g_cand
        d2 = max(0.0, bz ** 2 - 4.0 * az * cz)
        rm = (-bz - np.sqrt(d2)) / (2.0 * az)
        rp = (-bz + np.sqrt(d2)) / (2.0 * az)
        ap_res = (1.0 - g_cand * rp) / (az * (rm - rp))
        am_res = (1.0 - g_cand * rm) / (az * (rp - rm))
        wk = ck / ap_res
        ck = -wk * am_res
        atoms.append((lam * g_cand - 1.0, wk))
        zk = rm

    k_cnt = len(atoms)
    psi0 = (np.pi / (2.0 * alpha)) * (alpha - phi0)
    u0 = -np.tan(0.5 * psi0) ** 2
    u_in = u0 if (k_cnt % 2 == 0) else (1.0 / u0)

    s_grid = np.linspace(-s_max, s_max, 2 * n_half + 1)
    ds = s_grid[1] - s_grid[0]
    th = 4.0 * np.arctan(np.exp(-s_grid))
    u_bd = np.exp(1j * th)
    w_s = 2.0 / np.cosh(s_grid)
    su = s_grid[:n_half]

    wu = np.exp((2.0 * alpha / np.pi) * su + 1j * alpha)
    qu_d = q_of_w_float(wu, a_val, b_val, cos_a)
    xu_d = a_val ** 2 * (np.cosh((2.0 * alpha / np.pi) * su) - cos_p) / (
        np.cosh((2.0 * alpha / np.pi) * su) + 1.0
    )
    gamu = (1.0 + xu_d) / lam
    dq_ds = (
        -a_val * (b_val / (2.0 * a_val) + cos_a) * (1.0 - 1.0 / wu ** 2)
        / (2.0 * (-0.5 * (wu + 1.0 / wu) + b_val / (2.0 * a_val)) ** 2)
        * wu * (2.0 * alpha / np.pi)
    )
    dx_ds = (
        a_val ** 2 * (1.0 + cos_p) * np.sinh((2.0 * alpha / np.pi) * su)
        * (2.0 * alpha / np.pi) / (np.cosh((2.0 * alpha / np.pi) * su) + 1.0) ** 2
    )
    dgam_ds = dx_ds / lam
    dq_dgam = dq_ds / dgam_ds
    f0d = (r0 - qu_d) * (qu_d - a_val) ** beta
    az_u = gamu * (lam * gamu - 1.0)
    wp_abs = np.abs(1.0 - gamu * qu_d) / (2.0 * az_u * np.imag(qu_d))

    if use_poisson:
        z_ref = float(np.real(q_of_u_float(0.0, a_val, b_val, cos_a, alpha)))
        vd_up = np.unwrap(np.angle((qu_d - z_ref) * (gamu * qu_d - 1.0) / (f0d * dq_dgam)))
        vd_up -= round(vd_up[0] / (2.0 * np.pi)) * 2.0 * np.pi
        v_full = np.zeros_like(s_grid)
        v_full[:n_half] = vd_up
        v_full[n_half + 1:] = -vd_up[::-1]
        u_full = hilbert_disk_s(v_full, th, w_s, ds)
        rho_base = np.abs(f0d) * np.exp(u_full[:n_half]) * np.abs(dq_dgam) / (
            np.abs(qu_d - z_ref) * wp_abs
        )
        lhs_ref = float(np.sum(rho_base / (sigp + gamu) * np.abs(dgam_ds)) * ds)
        rho_base_norm = rho_base * (1.0 / z_ref) / lhs_ref
        rho_raw = rho_base_norm / np.abs(u_bd[:n_half] - u_in) ** 2
        lhs0 = float(np.sum(rho_raw / (sigp + gamu) * np.abs(dgam_ds)) * ds)
        rho_eta = ck * rho_raw * (1.0 / zk) / lhs0
        k_raw = float((rho_eta[n_half // 2] * np.abs(u_bd[n_half // 2] - u0) ** 2)
                      / rho_base_norm[n_half // 2])
    else:
        vd_up = np.unwrap(np.angle((qu_d - zk) * (gamu * qu_d - 1.0) / (f0d * dq_dgam)))
        vd_up -= round(vd_up[0] / (2.0 * np.pi)) * 2.0 * np.pi
        v_full = np.zeros_like(s_grid)
        v_full[:n_half] = vd_up
        v_full[n_half + 1:] = -vd_up[::-1]
        u_full = hilbert_disk_s(v_full, th, w_s, ds)
        rho_raw = np.abs(f0d) * np.exp(u_full[:n_half]) * np.abs(dq_dgam) / (
            np.abs(qu_d - zk) * wp_abs
        )
        lhs0 = float(np.sum(rho_raw / (sigp + gamu) * np.abs(dgam_ds)) * ds)
        rho_eta = ck * rho_raw * (1.0 / zk) / lhs0
        k_raw = 0.0

    w_cont = rho_eta * np.abs(dgam_ds) * ds
    m_val = sum(w for _, w in atoms) + float(np.sum(w_cont))
    t0_dual = (1.0 + m_val) * sigp
    w0 = 1.0 / (1.0 + m_val)
    atom_x = np.array([0.0] + [x for x, _ in atoms])
    atom_w = np.array([w0] + [w0 * w for _, w in atoms])
    x_all = np.concatenate((atom_x, xu_d))
    w_x = np.concatenate((atom_w, w0 * w_cont))

    # Dual balayage check at q = 0.5 * a:
    qt = 0.5 * a_val
    p_t = gamu * (lam * gamu - 1.0) * qt ** 2 - ((lam * gamu - 1.0) + sigp * gamu) * qt + (sigp + gamu)
    bal_lhs = float(np.sum(w_cont * (1.0 - gamu * qt) / p_t))
    for xk, wk in atoms:
        gk = (1.0 + xk) / lam
        pk = gk * (lam * gk - 1.0) * qt ** 2 - ((lam * gk - 1.0) + sigp * gk) * qt + (sigp + gk)
        bal_lhs += wk * (1.0 - gk * qt) / pk
    bal_err = abs(bal_lhs - 1.0 / (sigp ** 2 * (z1 - qt)))

    return {
        "K": k_cnt,
        "u0": u0,
        "M": m_val,
        "T0": t0_dual,
        "Ex": float(np.sum(x_all * w_x) * (1.0 + m_val)),
        "K_raw": k_raw,
        "bal_err": bal_err,
        "x_all": x_all,
        "w_x": w_x,
        "atoms": atoms,
        "u_bd": u_bd[:n_half],
        "rho_eta": rho_eta,
    }


# ==============================================================================
# SUITE 1: Exact SymPy Symbolic Certifications over Q / Z (Zero Floats)
# ==============================================================================

def run_suite_1():
    print("=" * 78)
    print("SUITE 1: EXACT SYMPY CERTIFICATIONS OVER Q/Z (THEOREMS 1, 2, 3, 4, 5)")
    print("=" * 78)

    a, s, q, x, g, t_var, u_var, v_var = sp.symbols("a s q x g t u v", positive=True)
    lam = (1 + a ** 2) ** 2 / a
    sigp = a * (a ** 2 - 1)
    p_qx = (sigp - q * x) * (lam - (1 + x) * q) + (1 + x)
    p_dual = sp.expand(p_qx.subs(x, lam * g - 1) / lam)

    # 1A. Genus-0 rational uniformization & hyperbolic factorization
    q_s = 2 * (s - 2 * a ** 3 - a) / (s ** 2 - a ** 2)
    x_s = (a - s) * (a * s + a ** 2 - 2) / (4 * a)
    p_subs = sp.simplify(p_qx.subs({q: q_s, x: x_s}))
    assert p_subs == 0, f"P(q(s), x(s)) != 0: {p_subs}"

    # Involutions iota_q, iota_x and multiplier tau'(s_+)
    iota_q = a * ((2 * a ** 2 + 1) * s - a) / (s - 2 * a ** 3 - a)
    iota_x = 2 / a - s
    assert sp.simplify(q_s.subs(s, iota_q) - q_s) == 0
    assert sp.simplify(x_s.subs(s, iota_x) - x_s) == 0
    tau = sp.simplify(iota_x.subs(s, iota_q))
    r_sym = sp.sqrt((a ** 2 + 1) * (3 * a ** 2 - 1))
    b_sym = sp.sqrt(a ** 2 + 1)
    s_plus = (1 + sp.I * r_sym) / a
    assert sp.simplify(tau.subs(s, s_plus) - s_plus) == 0
    cos_a = (2 * a ** 2 - 1) * b_sym / (2 * a ** 3)
    sin_a = sp.sqrt(3 * a ** 2 - 1) / (2 * a ** 3)
    assert sp.simplify(cos_a ** 2 + sin_a ** 2 - 1) == 0
    tau_prime = sp.simplify(sp.diff(tau, s).subs(s, s_plus))
    e_2ia = sp.expand((cos_a + sp.I * sin_a) ** 2)
    assert sp.simplify(tau_prime - e_2ia) == 0

    # Hyperbolic kernel factorization P(q(t), x(u))
    ct, cu = sp.symbols("ct cu", positive=True)
    cos_p = (a ** 4 + 2 * a ** 2 - 1) / (2 * a ** 4)
    sin_p = (a ** 2 - 1) * r_sym / (2 * a ** 4)
    assert sp.simplify(cos_p ** 2 + sin_p ** 2 - 1) == 0
    q_hyp = a * (ct - cos_a) / (ct + b_sym / (2 * a))
    x_hyp = a ** 2 * (cu - cos_p) / (cu + 1)
    # Note: (cosh(t-u) + cos_a)(cosh(t+u) + cos_a) = (ct + cu*cos_a)^2 - (ct^2-1)*sin_a^2
    #       = ct^2 + cu^2 + 2*ct*cu*cos_a + cos_a^2 - 1
    p_hyp_lhs = sp.together(p_qx.subs({q: q_hyp, x: x_hyp}))
    p_hyp_rhs = (
        (a ** 2 + 1) ** 2 * (3 * a ** 2 - 1) ** 2
        / ((2 * a * ct + b_sym) ** 2 * (cu + 1) ** 2)
        * (ct ** 2 + cu ** 2 + 2 * ct * cu * cos_a + cos_a ** 2 - 1)
    )
    assert sp.simplify(p_hyp_lhs - p_hyp_rhs) == 0

    # Fourier-sine Mercer check for K_odd(t, u) at m = 2
    _, _, _, _, al_m2, _, _, _, _, _, _ = params_float(A_M2)
    t_tst, u_tst = 0.7, 1.3
    k_odd_ex = 1.0 / (np.cosh(t_tst - u_tst) + np.cos(al_m2)) - 1.0 / (
        np.cosh(t_tst + u_tst) + np.cos(al_m2)
    )
    w_grid = np.linspace(1e-7, 25.0, 4000)
    dw = w_grid[1] - w_grid[0]
    integrand = (
        (4.0 / np.sin(al_m2))
        * (np.sinh(al_m2 * w_grid) / np.sinh(np.pi * w_grid))
        * np.sin(w_grid * t_tst)
        * np.sin(w_grid * u_tst)
    )
    k_odd_int = float(np.trapezoid(integrand, dx=dw))
    mercer_err = abs(k_odd_ex - k_odd_int)
    assert mercer_err < 1e-11, f"Mercer error too large: {mercer_err}"
    print(f"  [1A] Genus-0 P(q(s),x(s)) = 0, tau'(s_+) = e^(2i alpha_a), P(q(t),x(u)) EXACT; Mercer err = {mercer_err:.2e}")

    # 1B. Exact trigonometric pole-sweeping identities
    z1 = sp.simplify(lam + 1 / sigp)
    r0 = sp.simplify(2 * a * (2 * a ** 2 - 1) / (a ** 2 - 1))

    def q_of_cos(c_th):
        return sp.simplify(a * (-c_th - cos_a) / (-c_th + b_sym / (2 * a)))

    assert sp.simplify(q_of_cos(cos_a) - r0) == 0
    cos_a_m_p = sp.simplify(cos_a * cos_p + sin_a * sin_p)
    cos_a_p_p = sp.simplify(cos_a * cos_p - sin_a * sin_p)
    assert sp.simplify(q_of_cos(cos_a_m_p) - z1) == 0
    assert sp.simplify(cos_a_p_p - b_sym / (2 * a)) == 0
    cos_2a_m_p = sp.factor(sp.simplify(2 * cos_a ** 2 - 1 - cos_p))
    assert sp.simplify(cos_2a_m_p - (a ** 2 + 1) * (a ** 2 - a - 1) * (a ** 2 + a - 1) / (2 * a ** 6)) == 0
    # Verify d/da (phi_0 / alpha_a) > 0 via exact derivative:
    # d(alpha)/da = -d(cos_a)/da / sin_a, d(phi_0)/da = -d(cos_p)/da / sin_p
    dal_da = sp.simplify(-sp.diff(cos_a, a) / sin_a)
    dph_da = sp.simplify(-sp.diff(cos_p, a) / sin_p)
    # Check signs on a = 1 + t_var: dal_da < 0 and dph_da > 0 => d(phi_0/alpha)/da > 0!
    dal_neg = sp.simplify((-dal_da * (a ** 2 + 1) * sp.sqrt(3 * a ** 2 - 1) / b_sym).subs(a, 1 + t_var))
    dph_pos = sp.simplify((dph_da * a * r_sym).subs(a, 1 + t_var))
    p_dal = sp.Poly(sp.together(dal_neg).as_numer_denom()[0], t_var)
    p_dph = sp.Poly(sp.together(dph_pos).as_numer_denom()[0], t_var)
    assert all(c > 0 for c in p_dal.coeffs()), f"dal_da sign fail: {p_dal}"
    assert all(c > 0 for c in p_dph.coeffs()), f"dph_da sign fail: {p_dph}"
    print(f"  [1B] q(e^(i alpha))=r0, q(e^(i(alpha-phi0)))=z1, cos(alpha+phi0)=b/(2a), cos(2alpha)-cos(phi0) EXACT; alpha'(a)<0 & phi0'(a)>0 in Z_>0[t]")

    # 1C. Exact Theorem 3 & Theorem 5 boundary / positivity identities
    # (i) d_q P_q(x_apex)|_{q_e} in u = a + sqrt(a^2+1) > 1 + sqrt(2)
    u_alg = sp.Symbol("u_alg", positive=True)
    a_u = (u_alg ** 2 - 1) / (2 * u_alg)
    q_e_u = sp.simplify(1 / (a_u * u_alg ** 2))
    # x_apex = -B_x / (2 A_x) at q = q_e
    p_u = sp.expand(p_qx.subs(a, a_u))
    poly_x = sp.Poly(p_u, x)
    ax_c, bx_c, _ = poly_x.all_coeffs()
    x_apex_u = sp.simplify((-bx_c / (2 * ax_c)).subs(q, q_e_u))
    dp_dq_apex = sp.factor(sp.diff(p_u, q).subs({q: q_e_u, x: x_apex_u}))
    expected_dp = (u_alg ** 2 - 3) ** 2 * (u_alg ** 2 + 1) ** 3 / (32 * u_alg)
    assert sp.simplify(dp_dq_apex - expected_dp) == 0

    # (ii) Dual boundary identities
    assert sp.simplify(p_dual.subs({g: 1 / lam, q: r0}) - (sigp / lam) * (z1 - r0)) == 0
    assert sp.simplify(r0 - 4 * a - 2 * a / (a ** 2 - 1)) == 0
    dp_dg_r0 = sp.factor(sp.diff(p_dual, g).subs({g: 1 / (4 * a), q: r0}))
    assert sp.simplify(dp_dg_r0 - (3 * a ** 2 - 1) ** 2 / (a ** 2 - 1) ** 2) == 0

    # (iii) Theorem 5 ker(X_0 - a^2 I) = {0} factorization
    ker_fac = sp.factor(((1 + a ** 2) / a - q) * (sigp - a ** 2 * q) + 1)
    assert sp.simplify(ker_fac - a ** 2 * (a - q) ** 2) == 0
    print(f"  [1C] d_q P(q_e,x_apex)=(u^2-3)^2(u^2+1)^3/(32u)>0, r0-4a=2a/(a^2-1)>0, d_g P_dual(g_c,r0)=(3a^2-1)^2/(a^2-1)^2>0, ker(X0-a^2I) factor a^2(a-q)^2 EXACT")

    # 1D. Exact rational partial-fraction representations of B, C, K_ST in terms of f(q)
    q1, q2, t0_s, f1, f2 = sp.symbols("q1 q2 T0 f1 f2", positive=True)
    phi1 = (1 + x) / (lam - (1 + x) * q1)
    phi2 = (1 + x) / (lam - (1 + x) * q2)
    m1 = 1 / (sigp - q1 * x + phi1)
    m2 = 1 / (sigp - q2 * x + phi2)
    assert sp.simplify(phi1 - phi2 - (q1 - q2) * phi1 * phi2) == 0
    c0 = -(q1 + q2) / (q1 * q2)
    c2 = (a ** 4 * q1 - a ** 4 * q2 - a ** 2 * q1 - 2 * a ** 2 * q2 + a * q1 * q2 - q2) / (a * q1 * (q1 - q2))
    c3 = (a ** 4 * q1 - a ** 4 * q2 + 2 * a ** 2 * q1 + a ** 2 * q2 - a * q1 * q2 + q1) / (a * q2 * (q1 - q2))
    assert sp.simplify((phi1 * m1 - phi2 * m2) / ((q1 - q2) * m1 * m2) - (c0 * (1 + x) + c2 * phi1 + c3 * phi2)) == 0
    d2 = (a ** 4 * q1 - a ** 4 * q2 - a ** 2 * q1 - 2 * a ** 2 * q2 + a * q1 * q2 + a - q2) / (a * (q1 - q2))
    d3 = (a ** 4 * q1 - a ** 4 * q2 + 2 * a ** 2 * q1 + a ** 2 * q2 - a * q1 * q2 - a + q1) / (a * (q1 - q2))
    assert sp.simplify((q1 * phi1 * m1 - q2 * phi2 * m2) / ((q1 - q2) * m1 * m2) - (-(1 + x) + d2 * phi1 + d3 * phi2)) == 0
    b_s, c_s, kst_s, kts_s = sp.symbols("B C KST KTS")
    sol_ker = sp.solve([
        sigp * b_s - q1 * c_s + kts_s - t0_s,
        sigp * b_s - q2 * c_s + kst_s - t0_s,
        c0 * (b_s + c_s) + c2 * kts_s + c3 * kst_s - t0_s * (f1 - f2) / (q1 - q2),
        -(b_s + c_s) + d2 * kts_s + d3 * kst_s - t0_s * (q1 * f1 - q2 * f2) / (q1 - q2),
    ], [b_s, c_s, kst_s, kts_s])
    assert sp.simplify(sol_ker[kts_s] - sol_ker[kst_s] - (q1 - q2) * sol_ker[c_s]) == 0
    assert sp.simplify(sol_ker[b_s].subs({q1: q2, q2: q1, f1: f2, f2: f1}, simultaneous=True) - sol_ker[b_s]) == 0
    assert sp.simplify(sol_ker[c_s].subs({q1: q2, q2: q1, f1: f2, f2: f1}, simultaneous=True) - sol_ker[c_s]) == 0
    print(f"  [1D] Exact rational partial-fraction kernels B(q1,q2), C(q1,q2), K_ST(q1,q2) in terms of f(q) CERTIFIED over Q")

    # 1E. Independent exact Z_{>0}[t, u, v] certification of S_3 trace bound Inequality (I)
    def m_mob_nd(av, qv, xv):
        lv = (1 + av ** 2) ** 2 / av
        sv = av * (av ** 2 - 1)
        expr_m = sp.cancel(1 / (sv - qv * xv + (1 + xv) / (lv - (1 + xv) * qv)))
        return sp.fraction(expr_m)

    a_m = 1 + t_var
    q_m = a_m * u_var / (1 + u_var)
    x_m = a_m ** 2 * v_var / (1 + v_var)
    n00, d00 = m_mob_nd(a_m, 0, 0)
    n0a, d0a = m_mob_nd(a_m, 0, a_m ** 2)
    nqa, dqa = m_mob_nd(a_m, q_m, a_m ** 2)
    na0, da0 = m_mob_nd(a_m, a_m, 0)
    nax, dax = m_mob_nd(a_m, a_m, x_m)
    nqx, dqx = m_mob_nd(a_m, q_m, x_m)
    # Factor 1 = M00 + M(q, a^2) - 2*M(0, a^2), Factor 2 = M00 + M(a, x) - 2*M(a, 0)
    f1_n, f1_d = sp.fraction(sp.cancel(n00 / d00 + nqa / dqa - 2 * n0a / d0a))
    f2_n, f2_d = sp.fraction(sp.cancel(n00 / d00 + nax / dax - 2 * na0 / da0))
    df_n, df_d = sp.fraction(sp.cancel(nqx / dqx - n00 / d00))
    # Clear denominators directly via polynomial arithmetic (fast & exact GCD):
    num_raw = sp.expand(f1_n * f2_n * (df_d ** 2) - (df_n ** 2) * f1_d * f2_d)
    den_raw = sp.expand(f1_d * f2_d * (df_d ** 2))
    g_cd = sp.gcd(num_raw, den_raw)
    num_i = sp.quo(num_raw, g_cd)
    den_i = sp.quo(den_raw, g_cd)
    num_poly = sp.Poly(num_i, t_var, u_var, v_var)
    den_poly = sp.Poly(den_i, t_var, u_var, v_var)
    num_coeffs = [int(c) for c in num_poly.coeffs()]
    den_coeffs = [int(c) for c in den_poly.coeffs()]
    if num_coeffs[0] < 0:
        num_coeffs = [-c for c in num_coeffs]
        den_coeffs = [-c for c in den_coeffs]
    assert min(num_coeffs) > 0 and min(den_coeffs) > 0
    print(
        f"  [1E] Trace-bound Ineq (I) in Z_>0[t,u,v]: {len(num_coeffs)} num terms (min={min(num_coeffs)}, 0 neg), "
        f"{len(den_coeffs)} den terms (min={min(den_coeffs)}, 0 neg)"
    )


# ==============================================================================
# SUITE 2: 100-dps mpmath Schoenberg Total-Positivity Dichotomy (Theorem 1)
# ==============================================================================

def run_suite_2():
    print("\n" + "=" * 78)
    print("SUITE 2: 100-DPS MPMATH SCHOENBERG TOTAL-POSITIVITY DICHOTOMY (THEOREM 1)")
    print("=" * 78)

    with mp.workdps(60):
        al_t = mp.mpf("0.65")
        xi_t = mp.mpf("0.37")
        lap_num = mp.quad(lambda sv: mp.exp(-xi_t * sv) / (mp.cosh(sv) + mp.cos(al_t)), [-mp.inf, mp.inf])
        lap_ex = (2 * mp.pi / mp.sin(al_t)) * (mp.sin(al_t * xi_t) / mp.sin(mp.pi * xi_t))
        lap_err = abs(lap_num - lap_ex)
        assert lap_err < mp.mpf("1e-45"), f"Laplace transform err: {lap_err}"
        print(f"  [2A] Bilateral Laplace transform of (cosh s + cos alpha)^(-1): err = {mp.nstr(lap_err, 3)} (60 dps)")

    def eval_minors_mp(a_mp, k_size, t0, h_step, shift):
        b_mp = mp.sqrt(a_mp ** 2 + 1)
        lam_mp = (1 + a_mp ** 2) ** 2 / a_mp
        sigp_mp = a_mp * (a_mp ** 2 - 1)
        cos_a = (2 * a_mp ** 2 - 1) * b_mp / (2 * a_mp ** 3)
        cos_p = (a_mp ** 4 + 2 * a_mp ** 2 - 1) / (2 * a_mp ** 4)
        ts = [t0 + j * h_step for j in range(k_size)]
        us = [t0 + shift + j * h_step for j in range(k_size)]
        qs = [a_mp * (mp.cosh(tv) - cos_a) / (mp.cosh(tv) + b_mp / (2 * a_mp)) for tv in ts]
        xs = [a_mp ** 2 * (mp.cosh(uv) - cos_p) / (mp.cosh(uv) + 1) for uv in us]
        mat_kodd = mp.matrix(k_size, k_size)
        mat_m = mp.matrix(k_size, k_size)
        mat_phim = mp.matrix(k_size, k_size)
        for i in range(k_size):
            for j in range(k_size):
                mat_kodd[i, j] = 1 / (mp.cosh(ts[i] - us[j]) + cos_a) - 1 / (mp.cosh(ts[i] + us[j]) + cos_a)
                phi_ij = (1 + xs[j]) / (lam_mp - (1 + xs[j]) * qs[i])
                m_ij = 1 / (sigp_mp - qs[i] * xs[j] + phi_ij)
                mat_m[i, j] = m_ij
                mat_phim[i, j] = phi_ij * m_ij
        return mp.det(mat_kodd), mp.det(mat_m), mp.det(mat_phim)

    with mp.workdps(100):
        # 2B. Exact integer angle alpha_a = pi/6 (a^6 - 3a^2 + 1 = 0): ALL minors > 0!
        a_pi6 = mp.findroot(lambda av: av ** 6 - 3 * av ** 2 + 1, mp.mpf("1.23777"))
        cos_a6 = (2 * a_pi6 ** 2 - 1) * mp.sqrt(a_pi6 ** 2 + 1) / (2 * a_pi6 ** 3)
        ratio6 = mp.pi / mp.acos(cos_a6)
        assert abs(ratio6 - 6) < mp.mpf("1e-90")
        print(f"  [2B] Exact integer angle alpha = pi/6: a = {mp.nstr(a_pi6, 16)}, pi/alpha = {mp.nstr(ratio6, 16)}")
        for k_sz in (5, 6, 7, 8):
            d_kodd, d_m, d_pm = eval_minors_mp(a_pi6, k_sz, mp.mpf("10"), mp.mpf("0.15"), mp.mpf("5"))
            assert d_kodd > 0 and d_m > 0 and d_pm > 0
            print(f"       k={k_sz}: det(K_odd) = {mp.nstr(d_kodd, 5)}, det(M) = {mp.nstr(d_m, 5)}, det(Phi*M) = {mp.nstr(d_pm, 5)}  [ALL > 0]")

        # 2C. Explicit 100-dps NEGATIVE minors for generic a (m = 2 and a = 1.01)
        a_m2_mp = mp.mpf("1.1027583306433794")
        cos_am2 = (2 * a_m2_mp ** 2 - 1) * mp.sqrt(a_m2_mp ** 2 + 1) / (2 * a_m2_mp ** 3)
        rat_m2 = mp.pi / mp.acos(cos_am2)
        d5_k, d5_m, d5_pm = eval_minors_mp(a_m2_mp, 5, mp.mpf("10"), mp.mpf("0.15"), mp.mpf("5"))
        d7_k, d7_m, d7_pm = eval_minors_mp(a_m2_mp, 7, mp.mpf("10"), mp.mpf("0.15"), mp.mpf("5"))
        assert d5_k < 0 and d5_m < 0 and d5_pm < 0
        assert d7_k < 0 and d7_m < 0 and d7_pm < 0

        a_101 = mp.mpf("1.01")
        cos_a101 = (2 * a_101 ** 2 - 1) * mp.sqrt(a_101 ** 2 + 1) / (2 * a_101 ** 3)
        rat_101 = mp.pi / mp.acos(cos_a101)
        e5_k, e5_m, e5_pm = eval_minors_mp(a_101, 5, mp.mpf("10"), mp.mpf("0.15"), mp.mpf("5"))
        assert e5_k < 0 and e5_m < 0 and e5_pm < 0
        print(f"  [2C] Generic STP DISPROOF (100 dps, t0=10, h=0.15, shift=5):")
        print(f"       a=1.10275833 (m=2, pi/alpha={mp.nstr(rat_m2, 6)}), k=5: det(K_odd)={mp.nstr(d5_k, 6)}, det(M)={mp.nstr(d5_m, 6)}, det(Phi*M)={mp.nstr(d5_pm, 6)}")
        print(f"       a=1.10275833 (m=2, pi/alpha={mp.nstr(rat_m2, 6)}), k=7: det(K_odd)={mp.nstr(d7_k, 6)}, det(M)={mp.nstr(d7_m, 6)}, det(Phi*M)={mp.nstr(d7_pm, 6)}")
        print(f"       a=1.01000000 (     pi/alpha={mp.nstr(rat_101, 6)}), k=5: det(K_odd)={mp.nstr(e5_k, 6)}, det(M)={mp.nstr(e5_m, 6)}, det(Phi*M)={mp.nstr(e5_pm, 6)}")


# ==============================================================================
# SUITE 3: 16-Digit Conformal Solver, Closed-Form Atoms, & Poisson Factorization
# ==============================================================================

def run_suite_3():
    print("\n" + "=" * 78)
    print("SUITE 3: 16-DIGIT CONFORMAL DISK SOLVER, CLOSED-FORM ATOMS, & POISSON KERNEL")
    print("=" * 78)

    # 3A. Exponential convergence table at m = 2
    lam_m2, sigp_m2, _, _, _, _, _, _, _, _, _ = params_float(A_M2)
    print("  [3A] Conformal disk convergence at m = 2 (a = 1.1027583306433794, K = 8):")
    print(f"       {'N':>5s} | {'flat_pri':>10s} | {'|T0p - T0d|':>11s} | {'||C-DQDQD||_F':>13s} | {'||S_inf-P_inf||_F':>17s} | {'||Y_inf-Q_inf||_F':>17s}")
    ref_conformal = None
    for n_h in (100, 200, 400, 600):
        s_mx = 24.0 if n_h == 100 else (28.0 if n_h == 200 else 30.0)
        flat_p, t0_p, qu_p, w_q = solve_primal_conformal(A_M2, n_half=n_h, s_max=s_mx)
        d_res = solve_dual_conformal_full(A_M2, n_half=n_h, s_max=s_mx, use_poisson=False)
        t0_d = d_res["T0"]
        x_all, w_x = d_res["x_all"], d_res["w_x"]
        k_mat = sigp_m2 - np.outer(x_all, qu_p) + (1.0 + x_all[:, None]) / (
            lam_m2 - np.outer(1.0 + x_all, qu_p)
        )
        m_mat = 1.0 / k_mat
        phi_mat = (1.0 + x_all[:, None]) / (lam_m2 - np.outer(1.0 + x_all, qu_p))
        s_op = t0_p * (np.sqrt(w_x)[:, None] * m_mat * np.sqrt(w_q)[None, :])
        t_op = t0_p * (np.sqrt(w_x)[:, None] * (phi_mat * m_mat) * np.sqrt(w_q)[None, :])
        u_sv, s_sv, vt_sv = np.linalg.svd(s_op, full_matrices=False)
        k_top = 8
        uk = u_sv[:, :k_top]
        vk = vt_sv[:k_top, :].T
        d_k = (s_sv[:k_top] ** 2) ** (1.0 / 3.0)
        q_k = vk.T @ (qu_p[:, None] * vk)
        p_k = np.diag(d_k ** 0.5) @ q_k @ np.diag(d_k ** 0.5)
        t_k = uk.T @ t_op @ vk
        s_inf_k = t_k @ np.diag(d_k ** (-0.5))
        y_inf_k = np.diag(d_k ** (-0.5)) @ t_k @ np.diag(d_k ** (-1.0))
        c_k = vk.T @ (s_op.T @ (x_all[:, None] * s_op)) @ vk
        dqdqd_k = np.diag(d_k) @ q_k @ np.diag(d_k) @ q_k @ np.diag(d_k)
        err_c = float(np.linalg.norm(c_k - dqdqd_k, "fro"))
        err_sp = float(np.linalg.norm(s_inf_k - p_k, "fro"))
        err_yq = float(np.linalg.norm(y_inf_k - q_k, "fro"))
        print(
            f"       {n_h:5d} | {flat_p:10.2e} | {abs(t0_p - t0_d):11.2e} | "
            f"{err_c:13.3e} | {err_sp:17.3e} | {err_yq:17.3e}"
        )
        if n_h == 600:
            assert flat_p < 5e-15
            assert abs(t0_p - t0_d) < 5e-15
            assert err_c < 5e-14
            assert err_sp < 5e-14
            assert err_yq < 1e-10
            ref_conformal = (t0_p, d_k, q_k, p_k, s_inf_k, s_sv, vt_sv, qu_p)

    # 3B. Primal flatness across a in [1.01, 20.0] (including right at a = phi)
    print("  [3B] Primal balayage flatness across all regimes a in [1.01, 20.0] (N=400):")
    max_flat_all = 0.0
    for av in (1.01, A_M2, 1.5, PHI_GOLD, 2.0, 3.0, 5.0, 10.0, 20.0):
        fl, t0_p, _, _ = solve_primal_conformal(av, n_half=400, s_max=30.0)
        max_flat_all = max(max_flat_all, fl)
        _, sp_v, _, _, _, _, _, _, _, _, _ = params_float(av)
        print(f"       a={av:8.5f}: T0_pri={t0_p:14.10f}, M_pri={t0_p/sp_v - 1.0:13.10f}, flat={fl:.2e}")
    assert max_flat_all < 5e-14

    # 3C. Closed-form supercritical pole-sweeping x_k, z^(k), K(a) = ceil(phi0/(2*alpha)) - 1
    print("  [3C] Exact closed-form supercritical pole-sweeping atoms x_k, z^(k), K(a):")
    for av in (A_M2, 1.5, PHI_GOLD, 1.65, 2.0, 3.0, 5.0):
        lam, sigp, b_v, cos_a, alpha, cos_p, phi0, r0, z1, _, _ = params_float(av)
        zk = z1
        xs_it, zs_it = [], [z1]
        while zk > r0 + 1e-13:
            ca = lam * zk ** 2
            cb = 1.0 - zk ** 2 - (lam + sigp) * zk
            cc = zk + sigp
            disc = max(0.0, cb ** 2 - 4.0 * ca * cc)
            g_c = (-cb + np.sqrt(disc)) / (2.0 * ca)
            if not (1.0 / lam + 1e-12 < g_c < 1.0 / (4.0 * av)):
                g_c = (-cb - np.sqrt(disc)) / (2.0 * ca)
            az = g_c * (lam * g_c - 1.0)
            bz = -((lam * g_c - 1.0) + sigp * g_c)
            cz = sigp + g_c
            rm = (-bz - np.sqrt(max(0.0, bz ** 2 - 4.0 * az * cz))) / (2.0 * az)
            xs_it.append(lam * g_c - 1.0)
            zk = rm
            zs_it.append(zk)
        k_form = int(np.ceil(phi0 / (2.0 * alpha) - 1e-13)) - 1
        assert len(xs_it) == k_form, f"K mismatch at a={av}: {len(xs_it)} vs {k_form}"
        max_ze = max(
            abs(zs_it[j] - av * (np.cos(phi0 - (2 * j + 1) * alpha) + cos_a)
                / (np.cos(phi0 - (2 * j + 1) * alpha) - b_v / (2.0 * av)))
            for j in range(len(zs_it))
        )
        max_xe = max(
            [0.0] + [
                abs(xs_it[j] - av ** 2 * (np.cos(phi0 - 2 * (j + 1) * alpha) - cos_p)
                    / (np.cos(phi0 - 2 * (j + 1) * alpha) + 1.0))
                for j in range(len(xs_it))
            ]
        )
        assert max_ze < 1e-11 and max_xe < 1e-11
        print(f"       a={av:8.5f}: K_iter={len(xs_it):2d}, K_form={k_form:2d}, max|z_err|={max_ze:.2e}, max|x_err|={max_xe:.2e}")

    # 3D. 50-dps Large-a Laguerre-Hardy limit: x_k -> k, Lam^{2k} w_k -> (k!)^3
    print("  [3D] 50-dps large-a pole-sweeping limit x_k -> k, Lam^(2k)*w_k -> (k!)^3:")
    with mp.workdps(50):
        for av_int in (5, 20, 100):
            am = mp.mpf(av_int)
            lm = (1 + am ** 2) ** 2 / am
            spm = am * (am ** 2 - 1)
            zm = lm + 1 / spm
            r0m = 2 * am * (2 * am ** 2 - 1) / (am ** 2 - 1)
            cm = 1 / spm ** 2
            xs_m, ws_m = [], []
            for _ in range(4):
                if zm <= r0m:
                    break
                ca = lm * zm ** 2
                cb = 1 - zm ** 2 - (lm + spm) * zm
                cc = zm + spm
                gm = (-cb + mp.sqrt(cb ** 2 - 4 * ca * cc)) / (2 * ca)
                if not (1 / lm + mp.mpf("1e-25") < gm < 1 / (4 * am)):
                    gm = (-cb - mp.sqrt(cb ** 2 - 4 * ca * cc)) / (2 * ca)
                az = gm * (lm * gm - 1)
                bz = -((lm * gm - 1) + spm * gm)
                cz = spm + gm
                rm = (-bz - mp.sqrt(bz ** 2 - 4 * az * cz)) / (2 * az)
                rp = (-bz + mp.sqrt(bz ** 2 - 4 * az * cz)) / (2 * az)
                ap_m = (1 - gm * rp) / (az * (rm - rp))
                am_m = (1 - gm * rm) / (az * (rp - rm))
                wk = cm / ap_m
                cm = -wk * am_m
                xs_m.append(float(lm * gm - 1))
                ws_m.append(float(wk * lm ** (2 * len(xs_m))))
                zm = rm
            print(
                f"       a={av_int:3d}: x_1..4 = [{', '.join(f'{v:.6f}' for v in xs_m)}], "
                f"Lam^(2k)w_k = [{', '.join(f'{v:.3f}' for v in ws_m)}] -> [1, 8, 216, 13824]"
            )
            if av_int == 100:
                for k_idx, (xv_k, wv_k) in enumerate(zip(xs_m, ws_m), 1):
                    assert abs(xv_k - k_idx) < 5e-3
                    assert abs(wv_k / (mp.factorial(k_idx) ** 3) - 1.0) < 5e-3

    # 3E. Exact Poisson-kernel factorization of dual density rho_{a, q(u_*)}
    print("  [3E] Exact Poisson-kernel factorization rho(u1)/rho(u2) = C * |u-u2|^2 / |u-u1|^2:")
    n_h, s_mx = 400, 28.0
    s_grid = np.linspace(-s_mx, s_mx, 2 * n_h + 1)
    ds = s_grid[1] - s_grid[0]
    th = 4.0 * np.arctan(np.exp(-s_grid))
    u_bd = np.exp(1j * th)
    w_s = 2.0 / np.cosh(s_grid)
    su = s_grid[:n_h]
    mask_mid = np.abs(su) < 15.0
    for av in (A_M2, 1.2, 1.5, 1.8, 3.0):
        lam, sigp, b_v, cos_a, alpha, cos_p, _, r0, _, _, beta = params_float(av)
        wu = np.exp((2.0 * alpha / np.pi) * su + 1j * alpha)
        qu_d = q_of_w_float(wu, av, b_v, cos_a)
        xu_d = av ** 2 * (np.cosh((2.0 * alpha / np.pi) * su) - cos_p) / (
            np.cosh((2.0 * alpha / np.pi) * su) + 1.0
        )
        gamu = (1.0 + xu_d) / lam
        dq_ds = (
            -av * (b_v / (2.0 * av) + cos_a) * (1.0 - 1.0 / wu ** 2)
            / (2.0 * (-0.5 * (wu + 1.0 / wu) + b_v / (2.0 * av)) ** 2)
            * wu * (2.0 * alpha / np.pi)
        )
        dx_ds = (
            av ** 2 * (1.0 + cos_p) * np.sinh((2.0 * alpha / np.pi) * su)
            * (2.0 * alpha / np.pi) / (np.cosh((2.0 * alpha / np.pi) * su) + 1.0) ** 2
        )
        dgam_ds = dx_ds / lam
        dq_dgam = dq_ds / dgam_ds
        f0d = (r0 - qu_d) * (qu_d - av) ** beta
        az_u = gamu * (lam * gamu - 1.0)
        wp_abs = np.abs(1.0 - gamu * qu_d) / (2.0 * az_u * np.imag(qu_d))

        rhos = []
        bals = []
        for u_st in (-0.3, +0.4):
            z_st = float(np.real(q_of_u_float(u_st, av, b_v, cos_a, alpha)))
            vd_up = np.unwrap(np.angle((qu_d - z_st) * (gamu * qu_d - 1.0) / (f0d * dq_dgam)))
            vd_up -= round(vd_up[0] / (2.0 * np.pi)) * 2.0 * np.pi
            vf = np.zeros_like(s_grid)
            vf[:n_h] = vd_up
            vf[n_h + 1:] = -vd_up[::-1]
            uf = hilbert_disk_s(vf, th, w_s, ds)
            rr = np.abs(f0d) * np.exp(uf[:n_h]) * np.abs(dq_dgam) / (np.abs(qu_d - z_st) * wp_abs)
            lhs0 = float(np.sum(rr / (sigp + gamu) * np.abs(dgam_ds)) * ds)
            rr = rr * (1.0 / z_st) / lhs0
            qt = 0.5 * av
            pt = gamu * (lam * gamu - 1.0) * qt ** 2 - ((lam * gamu - 1.0) + sigp * gamu) * qt + (sigp + gamu)
            bals.append(abs(float(np.sum(rr * (1.0 - gamu * qt) / pt * np.abs(dgam_ds)) * ds) - 1.0 / (z_st - qt)))
            rhos.append(rr)
        scaled = (rhos[0][mask_mid] / rhos[1][mask_mid]) / (
            np.abs(u_bd[:n_h][mask_mid] - 0.4) ** 2 / np.abs(u_bd[:n_h][mask_mid] + 0.3) ** 2
        )
        rel_sp = float((np.max(scaled) - np.min(scaled)) / np.mean(scaled))
        assert rel_sp < 1e-10 and max(bals) < 1e-13
        print(f"       a={av:8.5f}: bal_err=({bals[0]:.2e}, {bals[1]:.2e}), Poisson rel_spread = {rel_sp:.3e}")

    return ref_conformal


# ==============================================================================
# SUITE 4: All-Threshold Real-Analyticity Across a_1 = phi & a_2 = 2.064455
# ==============================================================================

def run_suite_4():
    print("\n" + "=" * 78)
    print("SUITE 4: ALL-THRESHOLD REAL-ANALYTICITY ACROSS a_1 = phi AND a_2 (THEOREM 4)")
    print("=" * 78)

    # 4A. Exact Schwarz reflection & real-analyticity of w_1^{an}(a) across a = phi
    print("  [4A] Analytic pole weight w_1^an(a) & symmetry g(v_1) == g(1/v_1) across a = phi:")
    for da in (-0.04, -0.02, -0.005, 0.0, +0.005, +0.02, +0.04):
        av = PHI_GOLD + da
        lam, sigp, b_v, cos_a, alpha, cos_p, phi0, _, z1, _, _ = params_float(av)

        def qg_an(u_neg):
            xi = 1j * np.sqrt(-u_neg)
            zeta = (1.0 + xi) / (1.0 - xi)
            psi = float(np.angle(zeta))
            if psi < 0.0:
                psi += 2.0 * np.pi
            w_val = np.exp(1j * (2.0 * alpha / np.pi) * psi)
            qv = float(np.real(q_of_w_float(w_val, av, b_v, cos_a)))
            zv = -w_val * np.exp(-1j * alpha)
            xv = float(np.real(x_of_z_float(zv, av, cos_p)))
            return qv, (1.0 + xv) / lam, xv

        psi_pos = (np.pi / (2.0 * alpha)) * (phi0 - alpha)
        v1 = -np.tan(0.5 * psi_pos) ** 2
        q_v1, g_v1, x_v1 = qg_an(v1)
        q_inv, g_inv, _ = qg_an(1.0 / v1)
        az = g_v1 * (lam * g_v1 - 1.0)
        w1_an = (1.0 / sigp ** 2) * az * (q_inv - q_v1) / (1.0 - g_v1 * q_v1)
        assert abs(q_v1 - z1) < 1e-13
        assert abs(g_v1 - g_inv) < 1e-15
        if da == 0.0:
            assert abs(v1 + 1.0) < 1e-14 and abs(x_v1 - 0.25) < 1e-14 and abs(w1_an) < 1e-14
        print(
            f"       da={da:+.3f}: v1={v1:+.6f}, q(v1)-z1={q_v1 - z1:+.2e}, "
            f"g(v1)-g(1/v1)={g_v1 - g_inv:+.2e}, x(v1)={x_v1:.6f}, w1_an={w1_an:+.10f}"
        )

    # 4B. Smooth monotone D^1, D^2, D^3 straddling a_1 = phi (K: 0->1) and a_2 (K: 1->2)
    def ratio_phi_2al(av):
        _, _, _, _, al, _, ph, _, _, _, _ = params_float(av)
        return ph / (2.0 * al)

    a_k2 = float(brentq(lambda av: ratio_phi_2al(av) - 2.0, 1.7, 2.5, xtol=1e-15))
    print(f"  [4B] Exact second threshold (phi_0 / (2*alpha) = 2): a_2 = {a_k2:.12f}")

    for label, a_crit, h_step in (
        ("a_1 = phi (K: 0 -> 1)", PHI_GOLD, 0.02),
        ("a_2 (K: 1 -> 2)", a_k2, 0.02),
    ):
        print(f"       Straddling {label} (h = {h_step}):")
        grid = [a_crit + (k + 0.5) * h_step for k in range(-3, 3)]
        m_list, ex_list = [], []
        for av in grid:
            res = solve_dual_conformal_full(av, n_half=1000, s_max=25.0, use_poisson=True)
            _, t0_p, _, _ = solve_primal_conformal(av, n_half=1000, s_max=25.0)
            m_list.append(res["M"])
            ex_list.append(res["Ex"])
            assert res["bal_err"] < 1e-11
            print(
                f"         a={av:.6f} (K={res['K']}, u0={res['u0']:+.5f}): "
                f"M={res['M']:.12f}, Ex={res['Ex']:.12f}, |T0p-T0d|={abs(t0_p - res['T0']):.2e}, bal={res['bal_err']:.2e}"
            )
        ms = np.array(m_list)
        exs = np.array(ex_list)
        d1_m = np.diff(ms) / h_step
        d2_m = np.diff(ms, 2) / h_step ** 2
        d3_m = np.diff(ms, 3) / h_step ** 3
        d3_ex = np.diff(exs, 3) / h_step ** 3
        # Check strict monotonicity of D1, D2, D3 right across the threshold!
        assert np.all(np.diff(d1_m) > 0) and np.all(np.diff(d2_m) < 0) and np.all(np.diff(d3_m) > 0)
        print(f"         D1(M) : [{', '.join(f'{v:+.8f}' for v in d1_m)}]")
        print(f"         D2(M) : [{', '.join(f'{v:+.8f}' for v in d2_m)}]")
        print(f"         D3(M) : [{', '.join(f'{v:+.8f}' for v in d3_m)}]")
        print(f"         D3(Ex): [{', '.join(f'{v:+.8f}' for v in d3_ex)}]")


# ==============================================================================
# SUITE 5: Route A -> Route C Operator-Norm Convergence & Compact-D_inf Rigidity
# ==============================================================================

def run_suite_5(ref_conformal):
    print("\n" + "=" * 78)
    print("SUITE 5: ROUTE A -> ROUTE C CONVERGENCE & COMPACT-D_INF RIGIDITY (THEOREM 5)")
    print("=" * 78)

    t0_p, _, _, _, s_inf_k, s_sv, vt_sv, qu_p = ref_conformal
    lam_fix, sigp_fix, _, _, _, _, _, _, _, _, _ = params_float(A_M2)
    k_pad = 10
    vk_pad = vt_sv[:k_pad, :].T
    d_inf_pad = (s_sv[:k_pad] ** 2) ** (1.0 / 3.0)
    q_inf_pad = vk_pad.T @ (qu_p[:, None] * vk_pad)
    p_inf_pad = np.diag(d_inf_pad ** 0.5) @ q_inf_pad @ np.diag(d_inf_pad ** 0.5)

    # Uniform S_3 trace bound C_3(Lam_0) from Theorem 5 Step 1
    m00 = 1.0 / (sigp_fix + 1.0 / lam_fix)
    m_0_a2 = 1.0 / (sigp_fix + (1.0 + A_M2 ** 2) / lam_fix)
    m_a_0 = 1.0 / (sigp_fix + 1.0 / (lam_fix - A_M2))
    c3_bound = 1.0 + (1.0 + 2.0 * t0_p * (m00 - m_0_a2)) * (1.0 + 2.0 * t0_p * (m00 - m_a_0))

    # 5A. Self-contained finite-r symmetric RG solver at fixed a = a_{m=2} (r = 2..6)
    def solve_k(rk, c_in, d_in, q_in):
        triu = np.triu_indices(rk)
        x0 = np.concatenate([[c_in], np.log(d_in[1:]), q_in[triu]])

        def unpack(xv):
            cv = xv[0]
            dd = np.concatenate([[1.0], np.exp(xv[1:rk])])
            qq = np.zeros((rk, rk))
            qq[triu] = xv[rk:]
            qq = qq + qq.T - np.diag(np.diag(qq))
            return cv, dd, qq

        def res(xv):
            cv, dd, qq = unpack(xv)
            d_m = np.diag(dd)
            h_m = qq @ d_m @ qq
            r1 = (d_m + h_m) @ (d_m + h_m) - lam_fix * d_m @ qq @ d_m
            f_m = qq @ d_m @ qq @ d_m @ qq - d_m @ qq @ d_m
            r2 = f_m - np.diag(np.concatenate([[sigp_fix - cv], sigp_fix * (dd[1:] ** 2)]))
            w_m = 1.0 / np.outer(dd, dd)
            return np.concatenate([(r1 * w_m)[triu], (r2 * w_m)[triu]])

        sol = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=8000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12
        return unpack(sol.x)

    ds = np.array([1.0, 0.075])
    q_mat = np.array([[0.45, -0.15], [-0.15, 0.50]])
    cr = 2.0 * sigp_fix * 0.9999
    print(f"  [5A] Finite-r RG blocks at fixed a_m2 vs 16-digit conformal (C_3(Lam_0) = {c3_bound:.6f}):")
    print(f"       {'r':>2s} | {'|c_r - T0|':>10s} | {'Tr(D_r^3)':>12s} | {'||D_r-D_inf||':>13s} | {'||P_r-P_inf||':>13s} | {'|P^2-Phi|':>9s} | {'1Sq_P/D/Syl':>11s}")
    prev_err_d = 1.0
    for rk in range(2, 7):
        if rk > 2:
            ratio = ds[-1] / ds[-2]
            ds_n = np.concatenate([ds, [ds[-1] * max(0.15, ratio * 0.9)]])
            q_n = np.zeros((rk, rk))
            q_n[:rk - 1, :rk - 1] = q_mat
            q_n[rk - 1, rk - 1] = min(0.98 * A_M2, q_mat[-1, -1] + 0.12)
            q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            q_n[rk - 1, :rk - 1] = q_n[:rk - 1, rk - 1]
            cr, ds, q_mat = solve_k(rk, cr, ds_n, q_n)
        else:
            cr, ds, q_mat = solve_k(2, cr, ds, q_mat)

        d_m = np.diag(ds)
        d12 = np.diag(ds ** 0.5)
        d32 = np.diag(ds ** 1.5)
        p_r = d12 @ q_mat @ d12
        # Check norm-continuous Phi_D(P) identity:
        ev, uv = np.linalg.eigh(d12 @ p_r @ d12)
        sqrt_m = (uv * np.sqrt(ev)) @ uv.T
        err_phi = float(np.linalg.norm(p_r @ p_r - d12 @ (np.sqrt(lam_fix) * sqrt_m - d_m) @ d12))

        # Check bounded Primal 1-Square, Dual 1-Square, and Sylvester equations (NO D^{-1}!):
        s0 = d32
        t0_op = d12 @ q_mat @ d_m
        x0 = np.diag(ds ** (-0.5)) @ q_mat @ d_m @ q_mat @ np.diag(ds ** (-0.5))
        wl = d12 @ q_mat @ np.diag(ds ** (-0.5))
        e0e0 = np.zeros((rk, rk))
        e0e0[0, 0] = 1.0
        xv_t = 0.4
        gam_t = (1.0 + xv_t) / lam_fix
        kq_t = sigp_fix * np.eye(rk) - xv_t * q_mat + (1.0 + xv_t) * np.linalg.inv(
            lam_fix * np.eye(rk) - (1.0 + xv_t) * q_mat
        )
        a_fac = t0_op - gam_t * s0 @ np.linalg.inv(np.eye(rk) - gam_t * q_mat)
        err_p1 = float(np.linalg.norm(
            d32 @ (kq_t - cr * e0e0) @ d32 - a_fac @ (q_mat @ (np.eye(rk) - gam_t * q_mat)) @ a_fac.T
        ))
        qv_t = 0.5
        kx_t = sigp_fix * np.eye(rk) - qv_t * x0 + (np.eye(rk) + x0) @ np.linalg.inv(
            lam_fix * np.eye(rk) - qv_t * (np.eye(rk) + x0)
        )
        b_fac = wl - (np.eye(rk) + x0) @ np.linalg.inv(lam_fix * np.eye(rk) - qv_t * (np.eye(rk) + x0))
        err_d1 = float(np.linalg.norm(
            (kx_t - cr * e0e0) - b_fac.T @ (lam_fix * np.linalg.inv(np.eye(rk) + x0) - qv_t * np.eye(rk)) @ b_fac
        ))
        syl_l = (
            lam_fix * sigp_fix * s0 + (np.eye(rk) + x0) @ s0
            - (lam_fix * x0 + sigp_fix * (np.eye(rk) + x0)) @ s0 @ q_mat
            + x0 @ (np.eye(rk) + x0) @ s0 @ q_mat @ q_mat
        )
        syl_r = cr * (lam_fix * e0e0 - (np.eye(rk) + x0) @ e0e0 @ q_mat)
        err_syl = float(np.linalg.norm(syl_l - syl_r))
        max_id = max(err_p1, err_d1, err_syl)

        # Operator-norm convergence against conformal (align +-1 eigenvector signs):
        d_pad = np.zeros(k_pad)
        d_pad[:rk] = ds
        sgn = np.ones(rk)
        for j in range(1, rk):
            if p_r[0, j] * p_inf_pad[0, j] < 0.0:
                sgn[j] = -1.0
        p_pad = np.zeros((k_pad, k_pad))
        p_pad[:rk, :rk] = (sgn[:, None] * p_r) * sgn[None, :]
        err_d = float(np.max(np.abs(d_pad - d_inf_pad)))
        err_p = float(np.linalg.norm(p_pad - p_inf_pad, 2))
        tr_d3 = float(np.sum(ds ** 3))
        assert tr_d3 < c3_bound and err_phi < 1e-14 and max_id < 1e-13 and err_d < prev_err_d
        prev_err_d = err_d
        print(
            f"       {rk:2d} | {abs(cr - t0_p):10.3e} | {tr_d3:12.10f} | "
            f"{err_d:13.3e} | {err_p:13.3e} | {err_phi:9.2e} | {max_id:11.2e}"
        )

    # 5B. Weapon 1 self-adjoint positivity & 4-line compact-D_inf regularized block-Schur check
    asym_s = float(np.linalg.norm(s_inf_k - s_inf_k.T, "fro"))
    min_eig_s = float(np.min(np.linalg.eigvalsh(0.5 * (s_inf_k + s_inf_k.T))))
    assert asym_s < 5e-14 and min_eig_s > 0.0
    print(f"  [5B] Conformal S_inf (K=8): ||S_inf - S_inf^*||_F = {asym_s:.3e}, min_eig(Sym(S_inf)) = {min_eig_s:.8f} > 0")

    # Verify the 4-line regularized block-Schur bound on a random compact-spectrum D_delta = D + delta I
    # with block-split S = S_+ (+) (-S_-) and arbitrary B_P != 0 (checking exact algebraic identity):
    rng = np.random.default_rng(2026)
    n_p, n_m = 3, 3
    n_tot = n_p + n_m
    u_rot, _ = np.linalg.qr(rng.standard_normal((n_tot, n_tot)))
    d_spec = np.array([1.0, 0.2, 0.04, 0.008, 0.001, 1e-4])
    d_op = u_rot @ np.diag(d_spec) @ u_rot.T
    s_plus = np.diag([1.2, 0.7, 0.3])
    bp_mat = rng.standard_normal((n_p, n_m))
    r_mat = 2.0 * (s_plus ** 2) @ bp_mat
    x_blk = np.block([[np.zeros((n_p, n_p)), r_mat], [r_mat.T, np.zeros((n_m, n_m))]])
    max_schur_viol = -np.inf
    for delta in (1e-1, 1e-3, 1e-5):
        d_inv = np.linalg.inv(d_op + delta * np.eye(n_tot))
        e_blk = d_inv[:n_p, :n_p]
        k_blk = -d_inv[:n_p, n_p:]
        h_blk = d_inv[n_p:, n_p:]
        t_del = d_inv @ x_blk @ d_inv
        b_del = -t_del[:n_p, n_p:]
        c_del = -t_del[n_p:, n_p:]
        # Verify exact #298 identities: B_del = -E R H - K R^* K, C_del = H R^* K + K^* R H
        assert np.linalg.norm(b_del - (-e_blk @ r_mat @ h_blk - k_blk @ r_mat.T @ k_blk)) < 1e-9 * np.linalg.norm(b_del)
        assert np.linalg.norm(c_del - (h_blk @ r_mat.T @ k_blk + k_blk.T @ r_mat @ h_blk)) < 1e-9 * np.linalg.norm(c_del)
        ev_h, uv_h = np.linalg.eigh(h_blk)
        h12 = (uv_h * np.sqrt(ev_h)) @ uv_h.T
        hm12 = (uv_h / np.sqrt(ev_h)) @ uv_h.T
        u_mat = h12 @ r_mat.T @ k_blk @ hm12
        lhs_tr = float(np.trace(r_mat.T @ b_del))
        rhs_bd = -0.5 * float(np.linalg.norm(u_mat + u_mat.T, "fro") ** 2)
        max_schur_viol = max(max_schur_viol, lhs_tr - rhs_bd)
    assert max_schur_viol < 1e-9
    # Also witness that [S^2, P] = 0 alone (without D(S-P)D) does NOT force [S, P] = 0:
    s_cex = np.diag([1.0, -1.0])
    p_cex = np.array([[2.0, 1.0], [1.0, 2.0]])
    assert np.linalg.norm(s_cex @ s_cex @ p_cex - p_cex @ s_cex @ s_cex) == 0.0
    assert np.linalg.norm(s_cex @ s_cex @ p_cex - s_cex @ p_cex @ s_cex) > 1.0
    print(f"  [5C] Compact-D_inf regularized block-Schur (delta=1e-1..1e-5): max(LHS - RHS) = {max_schur_viol:+.2e} <= 0; [S^2,P]=0 !=> [S,P]=0 witness verified")


def main():
    t0 = time.perf_counter()
    run_suite_1()
    run_suite_2()
    ref_conformal = run_suite_3()
    run_suite_4()
    run_suite_5(ref_conformal)
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL 5 SUITES PASSED (0 VIOLATIONS, 0 WARNINGS) IN {elapsed:.2f}s")
    print("=" * 78)


if __name__ == "__main__":
    main()
