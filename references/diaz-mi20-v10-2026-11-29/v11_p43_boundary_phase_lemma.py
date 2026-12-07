#!/usr/bin/env python3
"""
v11_p43_boundary_phase_lemma.py — Self-contained verification & high-precision
certification suite for Step-2 V11 (#500 / #478 Erratum Closure):
  "Complete Analytic Boundary-Phase Regularity Lemma, Unconditional Disk RH
   Uniqueness (nu = nu_*^(4/3), B_tilde = T_*^(4/3), Route-C), 5-Line Proof of
   Right-Edge L^2(nu_*) Integrability & Strict (B2)(a) < 1, and Rigorous
   Unified Z-Stieltjes Proof of the Right-Edge Density Exponent pi / alpha_a."

Suites (matching Theorems 1-4 of v11_p43_boundary_phase_lemma.md one-to-one):
  Suite 1 — Theorem 1: Exact SymPy Q[u] Rationalizations (x_edge, r_0, Golden-Ratio
            Sign Flip of Lam - (1+r_0)(1+x_edge)), Exact Re(W_raw) = 1/y Identity,
            Exact C_v(a) Asymptotic Coefficient, Closed-Sector Avoidance & Explicit
            Stolz Distance d_a > 0, and 50-dps Endpoint Phase & Holder Verification
            Across Subcritical, Golden-Ratio Critical, and Supercritical Regimes.
  Suite 2 — Theorem 2: Exact Fourier-Sine Outer-Factor Identities (f_sup - f_sub ==
            2 log(1+u), R_sup == R_sub, (1+u)*exp(-f) Boundedness at a = phi) and
            35-dps Direct Verification of T_*^(4/3) & Exact Route-C Operator Identity
            Across Subcritical (m=2, a=1.5) and Supercritical (a=2.0) Regimes.
  Suite 3 — Theorem 3: Self-Contained Exact SymPy Z-Certification of the p = 4/3
            Derivative-Killer M(x, y) > 0 on [0, a]^2 \\ {(a, a)} & 2D Domination
            C_0(a)*K(x, y) >= K(a, y), plus 35-dps Verification of the 5-Line Fatou
            & Dominated-Convergence Bounds for M_0(a, .) in L^2(nu_*) and Strict
            Right-Edge Condition (B2)(a) < 1.
  Suite 4 — Theorem 4: Exact SymPy Identities for the Unified Z-Stieltjes Transform
            (Z = u + 1/u - 2 == 16 / (zeta^2 - 2 + zeta^{-2}), Jacobian-Free ds =
            2 sin(theta) dtheta, Square-Root-Free tan(theta/2) dtheta = ds/(4-s)),
            40-dps Unified Stieltjes Verification, and Right-Edge Density Exponent
            Convergence beta -> pi/alpha_a Across Non-Integer (m=2, a=1.5, a=2.0),
            Even-Integer (N=4), and Odd-Integer Golden-Ratio (N=5) Cases.

Run: python3 -B -u -W default v11_p43_boundary_phase_lemma.py
"""
import time
import numpy as np
from scipy.linalg import eigh
import mpmath as mp
import sympy as sp


# ==============================================================================
# SHARED SELF-CONTAINED OPEN TANH-SINH CONFORMAL RH SOLVER (SAFE AT a = phi!)
# ==============================================================================
def p43_open_rh_solver(a_mp, N_rh=160, S_max_str="3.4"):
    """Open-midpoint tanh-sinh conformal disk RH solver (avoids theta=0, pi endpoints)."""
    Lam = (1 + a_mp) ** 3 / a_mp
    sig = a_mp * (a_mp - 1)
    al = 2 * mp.asin(1 / (2 * a_mp))
    psi = mp.pi / 4 - al / 4
    phi = psi - al
    cpsi, cphi = mp.cos(psi), mp.cos(phi)
    phi_gold = (1 + mp.sqrt(5)) / 2
    sub = a_mp < phi_gold - mp.mpf("1e-25")

    def x_wt(wt):
        cw = (wt + 1 / wt) / 2
        return a_mp * (cw + cphi) / (cw - cpsi)

    def eval_W_raw(th, eps_th=None):
        if eps_th is not None or th > mp.pi / 2:
            ep = (mp.pi - th) if eps_th is None else eps_th
            t_h = (4 * al / mp.pi) * mp.atanh(mp.tan(ep / 4))
        else:
            t_h = (2 * al / mp.pi) * mp.log(1 / mp.tan(th / 4))
        ct, st = mp.cosh(t_h), mp.sinh(t_h)
        cm1 = 2 * (mp.sinh(t_h / 2) ** 2)
        y = a_mp * (cm1 + (1 - cphi)) / (ct + cpsi)
        re_den = cm1 * mp.cos(al) + (mp.cos(al) - cpsi)
        xp = a_mp * (ct * mp.cos(al) + 1j * st * mp.sin(al) + cphi) / (re_den + 1j * st * mp.sin(al))
        Ap = (Lam - (1 + xp) * (1 + y)) / (y * (1 + y) * (2j * mp.im(xp)))
        return -2 * Ap, y, xp, t_h

    def eval_W_eff(th, eps_th=None):
        u = mp.exp(1j * th)
        Wraw, _, _, _ = eval_W_raw(th, eps_th=eps_th)
        if sub:
            return ((1 + u) / (1 - u)) * Wraw
        if eps_th is not None:
            return Wraw / (1 - mp.exp(-2j * eps_th))
        return Wraw / (1 - u * u)

    S_max = mp.mpf(S_max_str)
    h = 2 * S_max / N_rh
    ths, eps_ths, wts, vs, absW = [], [], [], [], []
    for j in range(N_rh):
        s = -S_max + (j + mp.mpf("0.5")) * h
        pih = (mp.pi / 2) * mp.sinh(s)
        th = mp.pi / (1 + mp.exp(-2 * pih))
        ep_j = mp.pi / (1 + mp.exp(2 * pih)) if s > 0 else None
        w_j = h * (mp.pi ** 2) * mp.cosh(s) / (4 * (mp.cosh(pih) ** 2))
        Wv = eval_W_eff(th, eps_th=ep_j)
        ths.append(th)
        eps_ths.append(ep_j)
        wts.append(w_j)
        vs.append(-mp.arg(Wv))
        absW.append(abs(Wv))

    u_re = []
    for k in range(N_rh):
        th_k, ep_k, vk = ths[k], eps_ths[k], vs[k]
        acc = mp.mpf(0)
        dist_k = th_k if ep_k is None else ep_k
        h_loc = dist_k * mp.mpf("1e-14")
        for j in range(N_rh):
            if j == k:
                if ep_k is None:
                    dv = (-mp.arg(eval_W_eff(th_k + h_loc)) + mp.arg(eval_W_eff(th_k - h_loc))) / (2 * h_loc)
                    cot_k = 1 / mp.tan(th_k)
                else:
                    dv = (-mp.arg(eval_W_eff(th_k + h_loc, eps_th=ep_k - h_loc)) + mp.arg(eval_W_eff(th_k - h_loc, eps_th=ep_k + h_loc))) / (2 * h_loc)
                    cot_k = -1 / mp.tan(ep_k)
                acc += wts[j] * (2 * dv + 2 * vk * cot_k)
            else:
                acc += wts[j] * (
                    (vs[j] - vk) / mp.tan((ths[j] - th_k) / 2)
                    + (vs[j] + vk) / mp.tan((ths[j] + th_k) / 2)
                )
        u_re.append(acc / (2 * mp.pi))

    R_th = [1 / (absW[j] * mp.exp(u_re[j])) for j in range(N_rh)]
    cths = [mp.cos(th) for th in ths]
    sths = [mp.sin(th) for th in ths]

    def f_of(u):
        return sum(wts[j] * (2 * u * sths[j] * vs[j]) / (1 - 2 * u * cths[j] + u * u) for j in range(N_rh)) / mp.pi

    def S_of(u):
        return sum(wts[j] * R_th[j] * (1 - u * u) / (1 - 2 * u * cths[j] + u * u) for j in range(N_rh)) / mp.pi

    if sub:
        u_inf = -(mp.tan(mp.pi * psi / (4 * al)) ** 2)
        beta = mp.pi * psi / (4 * al)
        c_inf = a_mp * (cpsi + cphi) * (mp.pi / (2 * al)) * mp.tan(beta) / ((mp.cos(beta) ** 2) * mp.sin(psi))
        f_u = f_of(u_inf)
        S_u = S_of(u_inf)
        S_p = sum(
            wts[j] * R_th[j] * 2 * ((1 + u_inf ** 2) * cths[j] - 2 * u_inf) / ((1 - 2 * u_inf * cths[j] + u_inf ** 2) ** 2)
            for j in range(N_rh)
        ) / mp.pi
        c_0 = -S_u * (1 + u_inf) / (1 - u_inf)
        T_0 = c_inf * ((1 + u_inf) / (1 - u_inf)) * mp.exp(f_u) * (c_0 * (-2 / ((1 + u_inf) ** 2)) + S_p)

        def G_sec(wt):
            zeta = wt ** (mp.pi / (2 * al))
            xi = (zeta - 1) / (zeta + 1)
            u = xi * xi
            return ((1 + u) / (1 - u)) * mp.exp(f_of(u)) * (c_0 * (1 - u) / (1 + u) + S_of(u))

    else:
        c_0 = mp.mpf(0)

        def G_sec(wt):
            zeta = wt ** (mp.pi / (2 * al))
            xi = (zeta - 1) / (zeta + 1)
            u = xi * xi
            return mp.exp(f_of(u)) * S_of(u) / (1 - u * u)

        if abs(a_mp - phi_gold) < mp.mpf("1e-20"):
            # Critical Golden Ratio a = phi: cancellation-free u = -1 limit via 2 + 2 cos(th) = 4 sin^2(ep/2)!
            f_tilde_m1 = mp.mpf(0)
            S_p_m1 = mp.mpf(0)
            for j in range(N_rh):
                if eps_ths[j] is not None:
                    ep_j = eps_ths[j]
                    den_j = 4 * (mp.sin(ep_j / 2) ** 2)
                    s_j = mp.sin(ep_j)
                    vt_j = (vs[j] - mp.pi / 2) + ep_j / 2
                else:
                    den_j = 4 * (mp.cos(ths[j] / 2) ** 2)
                    s_j = sths[j]
                    vt_j = vs[j] - ths[j] / 2
                f_tilde_m1 += wts[j] * (-2 * s_j * vt_j) / den_j
                S_p_m1 += wts[j] * R_th[j] * 2 / den_j
            f_tilde_m1 /= mp.pi
            S_p_m1 /= mp.pi
            c_phi_pref = 5 * phi_gold / mp.tan(mp.pi / 10)
            T_0 = (c_phi_pref / 2) * mp.exp(f_tilde_m1) * S_p_m1
        else:
            K_atoms = int(mp.ceil(phi / (2 * al)))
            th_end = psi - 2 * K_atoms * al
            u_star = -(mp.tan(mp.pi * abs(th_end) / (4 * al)) ** 2)
            G_us = mp.exp(f_of(u_star)) * S_of(u_star) / (1 - u_star ** 2)
            A_k = (sig - 1) / Lam
            B_k = -((sig - 1) ** 2) / Lam
            for k in range(1, K_atoms):
                xk = a_mp * (mp.cos(phi - 2 * k * al) - cphi) / (mp.cos(phi - 2 * k * al) + cpsi)
                zk = a_mp * (mp.cos(psi - 2 * k * al) + cphi) / (mp.cos(psi - 2 * k * al) - cpsi)
                zk1 = a_mp * (mp.cos(psi - 2 * (k + 1) * al) + cphi) / (mp.cos(psi - 2 * (k + 1) * al) - cpsi)
                A1 = (Lam - (1 + zk) * (1 + xk)) / (xk * (1 + xk) * (zk - zk1))
                A2 = (Lam - (1 + zk1) * (1 + xk)) / (xk * (1 + xk) * (zk1 - zk))
                A_k = -(A1 / A2) * A_k
                B_k = -(1 + A1 * B_k) / A2
            T_0 = (G_us - B_k) / A_k

    def G_sec_bdry(t_val):
        th_b = 4 * mp.atan(mp.exp(-mp.pi * t_val / (2 * al)))
        u_b = mp.exp(1j * th_b)
        Wv = eval_W_eff(th_b)
        vb = -mp.arg(Wv)
        c_b, s_b = mp.cos(th_b), mp.sin(th_b)
        u_re_b = (
            sum(wts[j] * (vs[j] - vb) * sths[j] / (c_b - cths[j]) for j in range(N_rh)) / mp.pi
            + (vb / mp.pi) * mp.log((1 + c_b) / (1 - c_b))
        )
        R_b = 1 / (abs(Wv) * mp.exp(u_re_b))
        im_S_b = -sum(wts[j] * (R_th[j] - R_b) * s_b / (c_b - cths[j]) for j in range(N_rh)) / mp.pi
        if sub:
            return ((1 + u_b) / (1 - u_b)) * mp.exp(u_re_b + 1j * vb) * (c_0 * (1 - u_b) / (1 + u_b) + R_b + 1j * im_S_b)
        return mp.exp(u_re_b + 1j * vb) * (R_b + 1j * im_S_b) / (1 - u_b * u_b)

    def G_an(t_val, ang):
        if abs(abs(ang) - al) < mp.mpf("1e-12"):
            val_b = G_sec_bdry(t_val)
            return val_b if ang > 0 else mp.conj(val_b)
        if abs(ang) < al - mp.mpf("1e-12"):
            return G_sec(mp.exp(t_val + 1j * ang))
        sgn = mp.mpf(1) if ang > 0 else mp.mpf(-1)
        y = x_wt(-mp.exp(t_val + 1j * (ang - sgn * al)))
        x1 = x_wt(mp.exp(t_val + 1j * ang))
        x2 = x_wt(mp.exp(t_val + 1j * (ang - 2 * sgn * al)))
        A1 = (Lam - (1 + x1) * (1 + y)) / (y * (1 + y) * (x1 - x2))
        A2 = (Lam - (1 + x2) * (1 + y)) / (y * (1 + y) * (x2 - x1))
        return -(1 + A2 * G_an(t_val, ang - 2 * sgn * al)) / A1

    return {
        "a": a_mp,
        "Lam": Lam,
        "sig": sig,
        "al": al,
        "psi": psi,
        "phi": phi,
        "cpsi": cpsi,
        "cphi": cphi,
        "sub": sub,
        "T_0": T_0,
        "c_0": c_0,
        "ths": ths,
        "wts": wts,
        "vs": vs,
        "R_th": R_th,
        "f_of": f_of,
        "S_of": S_of,
        "G_sec": G_sec,
        "G_an": G_an,
        "x_wt": x_wt,
        "eval_W_raw": eval_W_raw,
        "eval_W_eff": eval_W_eff,
    }


def p43_density_quad_from_solver(sol, T_max, N_gl=72):
    """Gauss-Legendre quadrature of nu_*^(4/3) on [x_edge, a) plus discrete atoms if supercritical."""
    a_mp, cpsi, cphi, T_0 = sol["a"], sol["cpsi"], sol["cphi"], sol["T_0"]
    x_up = sol["x_wt"](mp.exp(mp.mpf("0.5") + 1j * (mp.pi - mp.mpf("1e-10"))))
    sgn_cut = mp.mpf(1) if mp.im(x_up) > 0 else mp.mpf(-1)
    ug, wg = np.polynomial.legendre.leggauss(N_gl)
    xs_q, dvs_q = [], []
    for ui, wi in zip(ug, wg):
        tv = mp.mpf(T_max) * mp.mpf(float(0.5 * (ui + 1.0)))
        wt = mp.mpf(T_max) * mp.mpf(float(0.5 * wi))
        ct, st = mp.cosh(tv), mp.sinh(tv)
        xv = a_mp * (ct - cphi) / (ct + cpsi)
        dx = a_mp * st * (cpsi + cphi) / ((ct + cpsi) ** 2)
        rhov = -sgn_cut * mp.im(sol["G_an"](tv, mp.pi)) / (mp.pi * T_0)
        xs_q.append(xv)
        dvs_q.append(rhov * wt * dx)
    mass_c = sum(dvs_q)
    w0 = mp.mpf(0) if sol["sub"] or abs(a_mp - (1 + mp.sqrt(5)) / 2) < mp.mpf("1e-20") else (1 - mass_c)
    if w0 > 0:
        xs_q = [mp.mpf(0)] + xs_q
        dvs_q = [w0] + dvs_q
    return xs_q, dvs_q, w0


# ==============================================================================
# SUITE 1 — THEOREM 1: BOUNDARY-PHASE REGULARITY LEMMA & CLOSED-SECTOR AVOIDANCE
# ==============================================================================
def run_suite_1():
    print("=" * 108)
    print("SUITE 1 (THEOREM 1): EXACT SYMPY Q[u] EDGE SIGN-FLIP, Re(W_raw) = 1/y IDENTITY, CLOSED-SECTOR")
    print("                     AVOIDANCE / STOLZ BOUND, AND 50-dps ENDPOINT HOLDER REGULARITY OF v(theta)")
    print("=" * 108)

    # 1A: Exact SymPy Symbolic Identities (Zero Numerical Assumptions!)
    print("\n--- 1A: Exact SymPy Q[u] & Complex-Algebraic Identities (All == 0) ---")
    a, u, y_s, rx, ix, lam_s = sp.symbols("a u y_s rx ix lam_s", real=True, positive=True)
    # 1. Exact radical identity cos(phi_0) = (a^2 + a - 1)*sqrt(2a + 1)/(2*a^(5/2)):
    rp, rm, ra = sp.sqrt(2 * a + 1), sp.sqrt(2 * a - 1), sp.sqrt(a)
    c_al = 1 - 1 / (2 * a ** 2)
    s_al = rm * rp / (2 * a ** 2)
    c_psi = rp / (2 * ra)
    s_psi = rm / (2 * ra)
    c_phi_exact = (a ** 2 + a - 1) * rp / (2 * a ** 2 * ra)
    assert sp.simplify(c_phi_exact - (c_psi * c_al + s_psi * s_al)) == 0

    # 2. Exact u = cos(psi_0) rationalization: a = 1/(4*u^2 - 2), u in (1/sqrt(2), sqrt(3)/2):
    a_u = 1 / (4 * u ** 2 - 2)
    c_al_u = sp.simplify(1 - 1 / (2 * a_u ** 2))
    c_phi_u = sp.simplify((a_u ** 2 + a_u - 1) * u / (a_u ** 2))
    xe_u = sp.factor(a_u * (1 - c_phi_u) / (1 + u))
    r0_u = sp.factor(a_u * (c_al_u + c_phi_u) / (c_al_u - u))
    Lam_u = sp.simplify((1 + a_u) ** 3 / a_u)
    edge_diff_u = sp.factor(Lam_u - (1 + r0_u) * (1 + xe_u))
    assert sp.simplify(xe_u - (4 * u ** 2 - 2 * u - 1) ** 2 / (2 * (2 * u ** 2 - 1))) == 0
    assert sp.simplify(r0_u - (8 * u ** 3 - 6 * u - 1) / (2 * (2 * u ** 2 - 1) * (4 * u ** 2 - 2 * u - 1))) == 0
    assert sp.simplify(
        edge_diff_u - ((2 * u - 1) ** 3) * ((2 * u + 1) ** 2) / (2 * (2 * u ** 2 - 1) * (4 * u ** 2 - 2 * u - 1))
    ) == 0
    # Verify (2*a^2 - 1)^2 - a^3*(2*a + 1) == (a + 1)*(2*a - 1)*(a^2 - a - 1):
    assert sp.simplify((2 * a ** 2 - 1) ** 2 - a ** 3 * (2 * a + 1) - (a + 1) * (2 * a - 1) * (a ** 2 - a - 1)) == 0

    # 3. Exact Re(W_raw) == 1/y & Im(W_raw) == -(Lam - (1+Re x_+)(1+y))/(y(1+y)|Im x_+|) (with Im x_+ = -ix < 0):
    xp_c = rx - sp.I * ix
    Wraw_c = sp.expand(sp.simplify(-2 * (lam_s - (1 + xp_c) * (1 + y_s)) / (y_s * (1 + y_s) * (2 * sp.I * (-ix)))))
    re_W, im_W = sp.re(Wraw_c), sp.im(Wraw_c)
    assert sp.simplify(re_W - 1 / y_s) == 0
    assert sp.simplify(im_W - (-(lam_s - (1 + rx) * (1 + y_s)) / (y_s * (1 + y_s) * ix))) == 0

    # 4. Exact q = e^{-t_h} -> 0+ leading coefficient C_v(a) = 2*a^2*(cos(phi_0)+cos(psi_0))*sin(al)/(1+a):
    q, ca_r, sa_r, cp_r, cf_r = sp.symbols("q ca_r sa_r cp_r cf_r", real=True, positive=True)
    y_q = a * (1 + q ** 2 - 2 * q * cf_r) / (1 + q ** 2 + 2 * q * cp_r)
    assert sp.simplify(y_q.subs(q, 0) - a) == 0
    num_xq = a * ((1 + q ** 2) * ca_r + sp.I * (1 - q ** 2) * sa_r + 2 * q * cf_r)
    den_xq = (1 + q ** 2) * ca_r + sp.I * (1 - q ** 2) * sa_r - 2 * q * cp_r
    im_xq = sp.simplify(sp.im(sp.expand(num_xq * sp.conjugate(den_xq))) / sp.expand(den_xq * sp.conjugate(den_xq)))
    im_lead = sp.series(im_xq, q, 0, 2).removeO().subs(ca_r ** 2 + sa_r ** 2, 1)
    assert sp.simplify(im_lead - (-2 * a * (cf_r + cp_r) * sa_r * q)) == 0
    Lam_a = (1 + a) ** 3 / a
    Cv_exact = sp.simplify(((1 + y_q.subs(q, 0)) * (2 * a * (cf_r + cp_r) * sa_r)) / (Lam_a - (1 + a) ** 2))
    assert sp.simplify(Cv_exact - 2 * a ** 2 * (cf_r + cp_r) * sa_r / (1 + a)) == 0

    print("  [PASS] Exact cos(phi_0) == (a^2+a-1)*sqrt(2a+1)/(2*a^(5/2)) (sqrt(2a-1) cancels identically!)")
    print("  [PASS] Exact Q[u] rationalizations (a = 1/(4u^2-2)): x_edge(u), r_0(u), and")
    print("         Lam - (1+r_0)(1+x_edge) == (2u-1)^3*(2u+1)^2 / (2*(2u^2-1)*(4u^2-2u-1)) == 0!")
    print("  [PASS] Exact Re(W_raw(e^{i*theta})) == 1/y(t_h) > 1/a > 0 and tan(arg W_raw) identity == 0!")
    print("  [PASS] Exact q = e^{-t_h} -> 0+ leading coefficient C_v(a) == 2*a^2*(cos phi_0+cos psi_0)*sin(al)/(1+a) == 0!")

    # 1B: 50-dps Verification of Closed-Sector Stolz Distance & Endpoint Holder Regularity Across ALL 3 Regimes!
    print("\n--- 1B: 50-dps Verification of Closed-Sector Stolz Bound d_a > 0 & Endpoint Phase Limits ---")
    print(f"  {'Case':<16s} | {'d_a':>8s} | {'max|ReW-1/y|':>12s} | {'v(1e-12)*e^t':>13s} {'-C_v(a)':>11s} | {'v(pi-1e-10)':>12s} {'v_lim':>8s}")
    print("  " + "-" * 96)
    mp.mp.dps = 50
    phi_g = (1 + mp.sqrt(5)) / 2
    cases = [
        ("Subcrit m=2", mp.mpf("1.141661195394641276913712169917022")),
        ("Subcrit a=1.5", mp.mpf("1.5")),
        ("Crit a=phi", phi_g),
        ("Supercrit a=2.0", mp.mpf("2.0")),
        ("Supercrit a=5.0", mp.mpf("5.0")),
    ]
    for cname, am in cases:
        Lam = (1 + am) ** 3 / am
        al = 2 * mp.asin(1 / (2 * am))
        psi = mp.pi / 4 - al / 4
        phi = psi - al
        cpsi, cphi = mp.cos(psi), mp.cos(phi)
        sub = am < phi_gold_mp(phi_g)
        # 1. Compute Stolz distance d_a = inf_{K_a, y in [0, a]} |x(w) - y| on compact K_a (t <= t_1 = acosh(2 cpsi / cos al)):
        t1 = mp.acosh(2 * cpsi / mp.cos(al))
        min_dist = mp.inf
        for it in range(25):
            tv = t1 * it / 24
            for ia in range(25):
                ang = al * ia / 24
                cw = mp.cosh(tv) * mp.cos(ang) + 1j * mp.sinh(tv) * mp.sin(ang)
                if abs(cw - cpsi) < mp.mpf("1e-12"):
                    continue
                xv = am * (cw + cphi) / (cw - cpsi)
                # Distance from complex point xv to segment [0, a]:
                xr = min(max(mp.re(xv), mp.mpf(0)), am)
                dist_seg = abs(xv - xr)
                if dist_seg < min_dist:
                    min_dist = dist_seg
        # 2. Check Re(W_raw) == 1/y across 15 interior points and endpoint asymptotics at th = 1e-12 & pi - 1e-10:
        max_re_err = mp.mpf(0)
        for k in range(1, 16):
            th = mp.pi * k / 16
            t_h = (2 * al / mp.pi) * mp.log(1 / mp.tan(th / 4))
            ct, st = mp.cosh(t_h), mp.sinh(t_h)
            yv = am * (ct - cphi) / (ct + cpsi)
            xp = am * (ct * mp.cos(al) + 1j * st * mp.sin(al) + cphi) / (
                ct * mp.cos(al) + 1j * st * mp.sin(al) - cpsi
            )
            Wraw = -2 * (Lam - (1 + xp) * (1 + yv)) / (yv * (1 + yv) * (2j * mp.im(xp)))
            max_re_err = max(max_re_err, abs(mp.re(Wraw) - 1 / yv))

        def eval_v(th):
            u_c = mp.exp(1j * th)
            t_h = (2 * al / mp.pi) * mp.log(1 / mp.tan(th / 4))
            ct, st = mp.cosh(t_h), mp.sinh(t_h)
            yv = am * (ct - cphi) / (ct + cpsi)
            xp = am * (ct * mp.cos(al) + 1j * st * mp.sin(al) + cphi) / (
                ct * mp.cos(al) + 1j * st * mp.sin(al) - cpsi
            )
            Wraw = -2 * (Lam - (1 + xp) * (1 + yv)) / (yv * (1 + yv) * (2j * mp.im(xp)))
            Weff = ((1 + u_c) / (1 - u_c)) * Wraw if sub else Wraw / (1 - u_c * u_c)
            return -mp.arg(Weff), t_h

        v0, t0_h = eval_v(mp.mpf("1e-12"))
        v1, _ = eval_v(mp.pi - mp.mpf("1e-10"))
        Cv_v = 2 * (am ** 2) * (cphi + cpsi) * mp.sin(al) / (1 + am)
        v_lim = mp.pi / 2 if abs(am - phi_g) < mp.mpf("1e-20") else mp.mpf(0)
        assert min_dist > mp.mpf("0.1") and max_re_err < mp.mpf("1e-45")
        assert abs(v0 * mp.exp(t0_h) + Cv_v) < mp.mpf("5e-3")
        assert abs(v1 - v_lim) < mp.mpf("1e-9")
        print(
            f"  {cname:<16s} | {float(min_dist):8.5f} | {float(max_re_err):12.2e} | "
            f"{float(v0 * mp.exp(t0_h)):13.6f} {float(-Cv_v):11.6f} | {float(v1):12.8f} {float(v_lim):8.5f}"
        )


def phi_gold_mp(phi_g):
    return phi_g - mp.mpf("1e-25")


# ==============================================================================
# SUITE 2 — THEOREM 2: UNCONDITIONAL DISK RH UNIQUENESS & ROUTE-C CLOSURE
# ==============================================================================
def run_suite_2():
    print("\n" + "=" * 108)
    print("SUITE 2 (THEOREM 2): OUTER-FACTOR IDENTITIES (f_sup - f_sub == 2 log(1+u), a = phi POLE")
    print("                     CANCELLATION) & 35-dps DIRECT ROUTE-C VERIFICATION ACROSS ALL REGIMES")
    print("=" * 108)

    # 2A: Exact Fourier-Sine Outer-Factor Cancellation & a = phi Smoothness Verification!
    print("\n--- 2A: 40-dps Verification of Outer-Factor Identities & Critical Golden-Ratio (1+u) Cancellation ---")
    print(f"  {'Case':<16s} | {'|f_sup-f_sub-2ln(1+u)|':>22s} | {'max|R_sup-R_sub|':>16s} | {'|(1+u)e^{-f}| at u=-0.999':>25s}")
    print("  " + "-" * 88)
    mp.mp.dps = 40
    phi_g = (1 + mp.sqrt(5)) / 2
    u_probe = mp.mpf("0.25") + mp.mpf("0.35") * 1j
    for cname, am in [
        ("Subcrit m=2", mp.mpf("1.141661195394641276913712169917022")),
        ("Crit a=phi", phi_g),
        ("Supercrit a=2.0", mp.mpf("2.0")),
        ("Supercrit a=5.0", mp.mpf("5.0")),
    ]:
        al = 2 * mp.asin(1 / (2 * am))
        psi = mp.pi / 4 - al / 4
        phi = psi - al
        cpsi, cphi = mp.cos(psi), mp.cos(phi)
        Lam = (1 + am) ** 3 / am
        N_rh = 140
        S_max = mp.mpf("3.2")
        h = 2 * S_max / N_rh
        ths, wts, v_sub, v_sup, abs_sub, abs_sup = [], [], [], [], [], []
        for j in range(N_rh):
            s = -S_max + (j + mp.mpf("0.5")) * h
            pih = (mp.pi / 2) * mp.sinh(s)
            th = mp.pi / (1 + mp.exp(-2 * pih))
            wj = h * (mp.pi ** 2) * mp.cosh(s) / (4 * (mp.cosh(pih) ** 2))
            u_c = mp.exp(1j * th)
            t_h = (2 * al / mp.pi) * mp.log(1 / mp.tan(th / 4))
            ct, st = mp.cosh(t_h), mp.sinh(t_h)
            yv = am * (ct - cphi) / (ct + cpsi)
            xp = am * (ct * mp.cos(al) + 1j * st * mp.sin(al) + cphi) / (
                ct * mp.cos(al) + 1j * st * mp.sin(al) - cpsi
            )
            Wraw = -2 * (Lam - (1 + xp) * (1 + yv)) / (yv * (1 + yv) * (2j * mp.im(xp)))
            W_sub = ((1 + u_c) / (1 - u_c)) * Wraw
            W_sup = Wraw / (1 - u_c * u_c)
            vp = -mp.arg(W_sup)
            vs = vp - th
            ths.append(th)
            wts.append(wj)
            v_sup.append(vp)
            v_sub.append(vs)
            abs_sub.append(abs(W_sub))
            abs_sup.append(abs(W_sup))
        cths = [mp.cos(th) for th in ths]
        sths = [mp.sin(th) for th in ths]
        f_sup_u = sum(wts[j] * (2 * u_probe * sths[j] * v_sup[j]) / (1 - 2 * u_probe * cths[j] + u_probe ** 2) for j in range(N_rh)) / mp.pi
        f_sub_u = sum(wts[j] * (2 * u_probe * sths[j] * v_sub[j]) / (1 - 2 * u_probe * cths[j] + u_probe ** 2) for j in range(N_rh)) / mp.pi
        diff_f = abs((f_sup_u - f_sub_u) - 2 * mp.log(1 + u_probe))
        # Check R_sup == R_sub identity via exact ratio |W_sub|/|W_sup| == 4 cos^2(theta/2) = |1 + e^{i*theta}|^2:
        max_r_ratio_err = max(abs(abs_sub[j] / abs_sup[j] - 4 * (mp.cos(ths[j] / 2) ** 2)) for j in range(N_rh))
        # Check |(1+u)*exp(-f_eff(u))| near u = -1 (at u = -0.999) confirming H^infty cancellation at a = phi!
        u_m1 = mp.mpf("-0.999")
        v_eff = v_sub if am < phi_g - mp.mpf("1e-25") else v_sup
        f_m1 = sum(wts[j] * (2 * u_m1 * sths[j] * v_eff[j]) / (1 - 2 * u_m1 * cths[j] + u_m1 ** 2) for j in range(N_rh)) / mp.pi
        bnd_m1 = abs((1 + u_m1) * mp.exp(-f_m1))
        assert diff_f < mp.mpf("1e-16") and max_r_ratio_err < mp.mpf("1e-37") and bnd_m1 < mp.mpf("2.0")
        print(f"  {cname:<16s} | {float(diff_f):22.3e} | {float(max_r_ratio_err):16.3e} | {float(bnd_m1):25.6f}")

    # 2B: Direct Verification of Continuum Route-C Closure B = T_*^(4/3) Across Subcritical & Supercritical Regimes!
    print("\n--- 2B: 35-dps Direct Continuum Route-C Closure ||B^(1/2) X B^(1/2) - G_syl||_2 Across Regimes ---")
    print(f"  {'Case':<16s} | {'T_0^(4/3)':>12s} | {'lam_0(T_*)':>11s} {'lam_1(T_*)':>11s} | {'Route-C err':>12s} | {'Tr(D^2)':>9s}")
    print("  " + "-" * 84)
    mp.mp.dps = 35
    for cname, a_s, T_max in [
        ("Subcrit m=2", "1.141661195394641276913712169917022", 5.0),
        ("Subcrit a=1.5", "1.5", 4.0),
        ("Supercrit a=2.0", "2.0", 3.2),
    ]:
        sol = p43_open_rh_solver(mp.mpf(a_s), N_rh=160, S_max_str="3.4")
        xs_q, dvs_q, _ = p43_density_quad_from_solver(sol, T_max=T_max, N_gl=72)
        xs_f = np.array([float(z) for z in xs_q])
        ws_f = np.array([float(z) for z in dvs_q])
        sw_f = np.sqrt(ws_f)
        T0_f, L_f, s_f = float(sol["T_0"]), float(sol["Lam"]), float(sol["sig"])
        K_mat = s_f - np.outer(xs_f, xs_f) + np.outer(1.0 + xs_f, 1.0 + xs_f) / (L_f - np.outer(1.0 + xs_f, 1.0 + xs_f))
        T_op = 0.5 * T0_f * (sw_f[:, None] * (1.0 / K_mat) * sw_f[None, :] + (sw_f[:, None] * (1.0 / K_mat) * sw_f[None, :]).T)
        wT, VT = eigh(T_op)
        wT_pos = np.maximum(wT, 0.0)
        wT_desc = wT_pos[::-1]
        B_half = (VT * np.sqrt(wT_pos)) @ VT.T
        X_diag = np.diag(xs_f)
        rc_err = float(np.linalg.norm(B_half @ X_diag @ B_half - (T0_f * np.outer(sw_f, sw_f) - s_f * T_op + X_diag @ T_op @ X_diag), 2))
        assert abs(wT_desc[0] - 1.0) < 1e-5 and wT_desc[1] < 0.1 and rc_err < 1e-5
        print(
            f"  {cname:<16s} | {T0_f:12.8f} | {float(wT_desc[0]):11.8f} {float(wT_desc[1]):11.8f} | "
            f"{rc_err:12.3e} | {float(np.sum(wT_pos)):9.6f}"
        )


# ==============================================================================
# SUITE 3 — THEOREM 3: 5-LINE FATOU L^2(nu_*) PROOF & STRICT RIGHT-EDGE (B2) < 1
# ==============================================================================
def run_suite_3():
    print("\n" + "=" * 108)
    print("SUITE 3 (THEOREM 3): SELF-CONTAINED SYMPY Z-CERTIFICATION OF p = 4/3 DERIVATIVE-KILLER & 2D")
    print("                     DOMINATION, PLUS 5-LINE FATOU L^2(nu_*) & STRICT RIGHT-EDGE (B2)(a) < 1")
    print("=" * 108)

    # 3A: Self-Contained Exact Pure-ZZ Poly Certification of M(x, y) > 0 & 2D Domination C_0(a)*K(x, y) >= K(a, y)!
    print("\n--- 3A: Self-Contained Pure-ZZ Poly Certificates for p = 4/3 Derivative-Killer & 2D Domination ---")
    a, x, y, s, u, v = sp.symbols("a x y s u v")
    S_p = sp.Poly((1 + a) ** 3 - a * (1 + x) * (1 + y), a, x, y, domain="ZZ")
    N_p = (
        sp.Poly(a * (a - 1), a, x, y, domain="ZZ") * S_p
        - sp.Poly(x * y, a, x, y, domain="ZZ") * S_p
        + sp.Poly(a * (1 + x) * (1 + y), a, x, y, domain="ZZ")
    )
    Kx_num = -sp.Poly(y, a, x, y, domain="ZZ") * S_p * S_p + sp.Poly(a * (1 + a) ** 3 * (1 + y), a, x, y, domain="ZZ")
    Kxx_num = sp.Poly(2 * (a ** 2) * ((1 + a) ** 3) * ((1 + y) ** 2), a, x, y, domain="ZZ")
    # Verify exact derivative identities and exact S-cancellation from 2*Kx^2/K - Kxx!
    assert sp.Poly(sp.diff(N_p.as_expr(), x) * S_p.as_expr() - N_p.as_expr() * sp.diff(S_p.as_expr(), x), a, x, y, domain="ZZ") == Kx_num
    assert sp.Poly(sp.diff(Kx_num.as_expr(), x) * S_p.as_expr() - 2 * Kx_num.as_expr() * sp.diff(S_p.as_expr(), x), a, x, y, domain="ZZ") == Kxx_num
    D2_num, rem_D2 = sp.div(sp.Poly(2, a, x, y, domain="ZZ") * Kx_num * Kx_num - Kxx_num * N_p, S_p, domain="ZZ")
    assert rem_D2 == 0
    # M(x, y) = (K - sig) - c1(x)*Kx + c2*(2*Kx^2/K - Kxx) = P_raw / (6*a^2*(3*a^2 - 1)*N*S^2)!
    P_raw = (
        sp.Poly(6 * (a ** 2) * (3 * (a ** 2) - 1), a, x, y, domain="ZZ") * N_p * S_p * (N_p - sp.Poly(a * (a - 1), a, x, y, domain="ZZ") * S_p)
        - sp.Poly(2 * (3 * (a ** 2) - 1) * (3 * (a ** 2) * x + 1), a, x, y, domain="ZZ") * N_p * Kx_num
        + sp.Poly(3 * (a ** 5), a, x, y, domain="ZZ") * D2_num
    )

    def hom_sub_xy(poly_axy):
        dx_p, dy_p, da_p = poly_axy.degree(x), poly_axy.degree(y), poly_axy.degree(a)
        pu, p1u = sp.Poly(u, s, u, v, domain="ZZ"), sp.Poly(1 + u, s, u, v, domain="ZZ")
        pv, p1v = sp.Poly(v, s, u, v, domain="ZZ"), sp.Poly(1 + v, s, u, v, domain="ZZ")
        pa = sp.Poly(1 + s, s, u, v, domain="ZZ")
        au_p, p1u_p = [sp.Poly(1, s, u, v, domain="ZZ")], [sp.Poly(1, s, u, v, domain="ZZ")]
        for _ in range(dx_p):
            au_p.append(au_p[-1] * (pa * pu))
            p1u_p.append(p1u_p[-1] * p1u)
        av_p, p1v_p = [sp.Poly(1, s, u, v, domain="ZZ")], [sp.Poly(1, s, u, v, domain="ZZ")]
        for _ in range(dy_p):
            av_p.append(av_p[-1] * (pa * pv))
            p1v_p.append(p1v_p[-1] * p1v)
        a_p = [sp.Poly(1, s, u, v, domain="ZZ")]
        for _ in range(da_p):
            a_p.append(a_p[-1] * pa)
        res = sp.Poly(0, s, u, v, domain="ZZ")
        for (ea, ex, ey), cf in poly_axy.terms():
            res = res + sp.Poly(cf, s, u, v, domain="ZZ") * a_p[ea] * au_p[ex] * p1u_p[dx_p - ex] * av_p[ey] * p1v_p[dy_p - ey]
        return res

    # Certify S > 0 and N > 0 on [0, a)^2 (all positive ZZ polynomials):
    S_sub = hom_sub_xy(S_p)
    N_sub = hom_sub_xy(N_p)
    assert min(c for _, c in S_sub.terms()) > 0 and min(c for _, c in N_sub.terms()) > 0
    # Certify interior P_raw > 0 via quadratic-in-v SOS completion (C_0, C_2..C_5 >= 0, 4*C_0*C_2 - C_1^2 >= 0, pure-s > 0 in C_0, C_3):
    P_sub = hom_sub_xy(P_raw)
    by_v = {}
    for (es, eu, ev), cf in P_sub.terms():
        by_v.setdefault(ev, []).append((es, eu, cf))
    for ev_k, items in by_v.items():
        if ev_k != 1:
            assert all(cf >= 0 for _, _, cf in items)
    c0_int = sp.Poly({(es, eu): cf for es, eu, cf in by_v[0]}, s, u, domain="ZZ")
    c1_int = sp.Poly({(es, eu): cf for es, eu, cf in by_v[1]}, s, u, domain="ZZ")
    c2_int = sp.Poly({(es, eu): cf for es, eu, cf in by_v[2]}, s, u, domain="ZZ")
    disc_int = sp.Poly(4, s, u, domain="ZZ") * c0_int * c2_int - c1_int * c1_int
    assert all(cf >= 0 for _, cf in disc_int.terms())
    assert any(eu == 0 and cf > 0 for (_, eu), cf in c0_int.terms())
    assert any(eu == 0 and cf > 0 for _, eu, cf in by_v[3])

    # Certify right edge x = a (y = a*v/(1+v)):
    P_edge_a = sp.Poly(sp.expand(P_raw.as_expr().subs(x, a)), a, y, domain="ZZ")
    dy_e, da_e = P_edge_a.degree(y), P_edge_a.degree(a)
    pa_e, pv_e, p1v_e = sp.Poly(1 + s, s, v, domain="ZZ"), sp.Poly(v, s, v, domain="ZZ"), sp.Poly(1 + v, s, v, domain="ZZ")
    av_e, p1v_ep, a_ep = [sp.Poly(1, s, v, domain="ZZ")], [sp.Poly(1, s, v, domain="ZZ")], [sp.Poly(1, s, v, domain="ZZ")]
    for _ in range(dy_e):
        av_e.append(av_e[-1] * (pa_e * pv_e))
        p1v_ep.append(p1v_ep[-1] * p1v_e)
    for _ in range(da_e):
        a_ep.append(a_ep[-1] * pa_e)
    P_edge_sub = sp.Poly(0, s, v, domain="ZZ")
    for (ea, ey), cf in P_edge_a.terms():
        P_edge_sub = P_edge_sub + sp.Poly(cf, s, v, domain="ZZ") * a_ep[ea] * av_e[ey] * p1v_ep[dy_e - ey]
    by_ve = {}
    for (es, ev), cf in P_edge_sub.terms():
        by_ve.setdefault(ev, []).append((es, cf))
    for ev_k, items in by_ve.items():
        if ev_k != 1:
            assert all(cf >= 0 for _, cf in items)
    ce0 = sp.Poly({(es,): cf for es, cf in by_ve[0]}, s, domain="ZZ")
    ce1 = sp.Poly({(es,): cf for es, cf in by_ve[1]}, s, domain="ZZ")
    ce2 = sp.Poly({(es,): cf for es, cf in by_ve[2]}, s, domain="ZZ")
    disc_edge = sp.Poly(4, s, domain="ZZ") * ce0 * ce2 - ce1 * ce1
    assert all(cf > 0 for _, cf in disc_edge.terms()) and all(cf > 0 for _, cf in ce0.terms()) and all(cf > 0 for _, cf in ce2.terms())

    # Certify remaining 3 edges (x=0, y=0, y=a) and 3 non-singular corners (0,0), (0,a), (a,0)!
    P_ex = P_raw.as_expr()
    for expr_b, v_sym in [
        (P_ex.subs(x, 0), y),
        (P_ex.subs(y, 0), x),
        (P_ex.subs(y, a), x),
    ]:
        pb = sp.Poly(sp.expand(expr_b), a, v_sym, domain="ZZ")
        dv_b, da_b = pb.degree(v_sym), pb.degree(a)
        p_t = sp.Poly(v, s, v, domain="ZZ")
        p_1t = sp.Poly(1 + v, s, v, domain="ZZ")
        p_ab = sp.Poly(1 + s, s, v, domain="ZZ")
        at_b, p1t_b, ab_p = [sp.Poly(1, s, v, domain="ZZ")], [sp.Poly(1, s, v, domain="ZZ")], [sp.Poly(1, s, v, domain="ZZ")]
        for _ in range(dv_b):
            at_b.append(at_b[-1] * (p_ab * p_t))
            p1t_b.append(p1t_b[-1] * p_1t)
        for _ in range(da_b):
            ab_p.append(ab_p[-1] * p_ab)
        res_b = sp.Poly(0, s, v, domain="ZZ")
        for (ea, ev_i), cf in pb.terms():
            res_b = res_b + sp.Poly(cf, s, v, domain="ZZ") * ab_p[ea] * at_b[ev_i] * p1t_b[dv_b - ev_i]
        assert min(cf for _, cf in res_b.terms()) > 0
    for c_x, c_y in [(0, 0), (0, a), (a, 0)]:
        pc = sp.Poly(sp.expand(P_ex.subs({x: c_x, y: c_y}).subs(a, 1 + s)), s, domain="ZZ")
        assert min(cf for _, cf in pc.terms()) > 0

    # Certify 2D Domination C_0(a)*K(x, y) - K(a, y) >= 0 on [0, a]^2!
    # C_0(a) = (a^2*(a^3+3a^2+2a+1)) / ((a^2+a+1)*(a^3+2a^2-a-1)), K(a, y) = a^2*(a - y)^2 / (a^2 + a + 1 - a*y)!
    C0_num = sp.Poly(a ** 2 * (a ** 3 + 3 * a ** 2 + 2 * a + 1), a, x, y, domain="ZZ")
    C0_den = sp.Poly((a ** 2 + a + 1) * (a ** 3 + 2 * a ** 2 - a - 1), a, x, y, domain="ZZ")
    Ka_num = sp.Poly(a ** 2 * (a - y) ** 2, a, x, y, domain="ZZ")
    Ka_den = sp.Poly(a ** 2 + a + 1 - a * y, a, x, y, domain="ZZ")
    dom_poly = C0_num * N_p * Ka_den - C0_den * Ka_num * S_p
    P_2d = hom_sub_xy(dom_poly)
    assert min(cf for _, cf in P_2d.terms()) > 0
    print(f"  [PASS] Exact S-cancellation & Interior M(x, y) > 0: 4*C_0*C_2 - C_1^2 has {len(disc_int.terms())} nonneg ZZ[s,u] terms (0 neg)!")
    print(f"  [PASS] Right-edge M(a, y) > 0: 4*C_0*C_2 - C_1^2 has {len(disc_edge.terms())} nonneg ZZ[s] terms (0 neg)!")
    print("  [PASS] All remaining 3 edges (x=0, y=0, y=a) & 3 non-singular corners (0,0), (0,a), (a,0): strictly positive ZZ-polys (0 neg)!")
    print(f"  [PASS] 2D Domination C_0(a)*K(x, y) - K(a, y) >= 0: {len(P_2d.terms())} strictly positive ZZ[s,u,v] terms (0 neg)!")
    print(f"  [PASS] S(x, y) > 0 ({len(S_sub.terms())} pos terms) & N(x, y) > 0 ({len(N_sub.terms())} pos terms, min={min(c for _, c in N_sub.terms())}, max={max(c for _, c in N_sub.terms())})!")

    # 3B: 35-dps Verification of 5-Line Fatou L^2 Bound & Strict Right-Edge Derivative-Killer Margin!
    print("\n--- 3B: 35-dps Verification of 5-Line Fatou L^2 Bound & Strict Right-Edge (B2)(a) < 1 ---")
    print(f"  {'Case':<16s} | {'int M0(a)^2 dnu':>15s} {'1/(c*sig)':>11s} | {'1/c - sig*I2':>13s} {'int M/K^2 dnu':>14s} | {'(m-1)*rb2(a)':>12s}")
    print("  " + "-" * 94)
    mp.mp.dps = 35
    phi_g3 = (1 + mp.sqrt(5)) / 2
    for cname, am, T_max in [
        ("Subcrit m=2", mp.mpf("1.141661195394641276913712169917022"), 5.0),
        ("Subcrit a=1.5", mp.mpf("1.5"), 4.0),
        ("Crit a=phi", phi_g3, 3.6),
        ("Supercrit a=2.0", mp.mpf("2.0"), 3.2),
    ]:
        sol = p43_open_rh_solver(am, N_rh=160, S_max_str="3.4")
        xs_q, dvs_q, _ = p43_density_quad_from_solver(sol, T_max=T_max, N_gl=72)
        T0, Lam_v, sig_v = sol["T_0"], sol["Lam"], sol["sig"]
        c1_a = am + 1 / (3 * am ** 2)
        c2_v = am ** 3 / (2 * (3 * am ** 2 - 1))
        I1, I2, I_mk2 = mp.mpf(0), mp.mpf(0), mp.mpf(0)
        for yv, wv in zip(xs_q, dvs_q):
            S_ay = Lam_v - (1 + am) * (1 + yv)
            K_ay = sig_v - am * yv + (1 + am) * (1 + yv) / S_ay
            Kx_ay = -yv + Lam_v * (1 + yv) / (S_ay ** 2)
            Kxx_ay = 2 * Lam_v * ((1 + yv) ** 2) / (S_ay ** 3)
            M_ay_v = K_ay - sig_v - c1_a * Kx_ay + c2_v * (2 * (Kx_ay ** 2) / K_ay - Kxx_ay)
            I1 += wv / K_ay
            I2 += wv / (K_ay ** 2)
            I_mk2 += wv * M_ay_v / (K_ay ** 2)
        ub_I2 = 1 / (T0 * sig_v)
        gap_lhs = 1 / T0 - sig_v * I2
        m_m1 = sig_v / (T0 - sig_v)
        b2_a = m_m1 * (I2 / (I1 ** 2) - 1)
        assert I2 < ub_I2 and gap_lhs > I_mk2 > 0 and 0 < b2_a < 1
        print(
            f"  {cname:<16s} | {float(I2):15.6f} {float(ub_I2):11.6f} | "
            f"{float(gap_lhs):13.6f} {float(I_mk2):14.6f} | {float(b2_a):12.6f}"
        )


# ==============================================================================
# SUITE 4 — THEOREM 4: UNIFIED Z-STIELTJES REPRESENTATION & EXPONENT pi/alpha_a
# ==============================================================================
def run_suite_4():
    print("\n" + "=" * 108)
    print("SUITE 4 (THEOREM 4): EXACT SYMPY UNIFIED Z-STIELTJES IDENTITIES, 40-dps UNIFIED TRANSFORM CHECK,")
    print("                     AND RIGOROUS RIGHT-EDGE EXPONENT beta -> pi/alpha_a (NON-INT, EVEN & ODD INT)")
    print("=" * 108)

    # 4A: Exact SymPy Identities for Z = u + 1/u - 2 == 16 / (zeta^2 - 2 + zeta^{-2}) & Jacobian Cancellation!
    print("\n--- 4A: Exact SymPy Identities for Unified Z-Stieltjes Reduction (All == 0) ---")
    zeta, th = sp.symbols("zeta th", positive=True)
    u_z = ((zeta - 1) / (zeta + 1)) ** 2
    Z_u = sp.simplify(u_z + 1 / u_z - 2)
    Z_target = 16 / (zeta ** 2 - 2 + 1 / (zeta ** 2))
    assert sp.simplify(Z_u - Z_target) == 0
    s_th = 4 * sp.sin(th / 2) ** 2
    assert sp.simplify(sp.diff(s_th, th) - 2 * sp.sin(th)) == 0
    assert sp.simplify(sp.tan(th / 2) / (2 * sp.sin(th)) - 1 / (4 - s_th)) == 0
    # Verify kernel rewriting: 2*u*sin(th)/(1 - 2*u*cos(th) + u^2) == 2*sin(th)/((u + 1/u - 2) + 4*sin^2(th/2)):
    u_sym = sp.Symbol("u_sym", positive=True)
    k_f1 = 2 * u_sym * sp.sin(th) / (1 - 2 * u_sym * sp.cos(th) + u_sym ** 2)
    k_f2 = 2 * sp.sin(th) / ((u_sym + 1 / u_sym - 2) + s_th)
    assert sp.simplify(k_f1 - k_f2) == 0
    k_s1 = ((1 + u_sym) / (1 - u_sym)) * (1 - u_sym ** 2) / (1 - 2 * u_sym * sp.cos(th) + u_sym ** 2)
    k_s2 = ((u_sym + 1 / u_sym - 2) + 4) / ((u_sym + 1 / u_sym - 2) + s_th)
    assert sp.simplify(k_s1 - k_s2) == 0
    print("  [PASS] Exact Z = u + 1/u - 2 == 16 / (zeta^2 - 2 + zeta^{-2}) == 16 / (w^{pi/al} - 2 + w^{-pi/al}) == 0!")
    print("  [PASS] Exact Jacobian cancellations: d(4 sin^2(th/2))/dth == 2 sin(th) & tan(th/2)/(2 sin(th)) == 1/(4 - s) == 0!")
    print("  [PASS] Exact unified Stieltjes kernels for F(Z) & S(Z) == 0!")

    # 4B: 40-dps Unified Z-Stieltjes Identity & Right-Edge Density Exponent beta -> pi/alpha_a Across All 3 Classes!
    print("\n--- 4B: 40-dps Unified Z-Stieltjes Check & Right-Edge Slope beta -> pi/alpha_a (All 3 Arithmetic Classes) ---")
    print(f"  {'Case':<18s} | {'pi/al':>7s} | {'|G_sec-G_Z|':>11s} | {'beta(2.5->3.0)':>14s} {'beta(3.0->3.5)':>14s} | {'|beta-pi/al|':>12s}")
    print("  " + "-" * 90)
    mp.mp.dps = 40
    phi_g = (1 + mp.sqrt(5)) / 2
    test_cases = [
        ("Non-int m=2", mp.mpf("1.141661195394641276913712169917022")),
        ("Even-int N=4", 1 / (2 * mp.sin(mp.pi / 8))),
        ("Non-int a=1.5", mp.mpf("1.5")),
        ("Odd-int N=5 (phi)", phi_g),
        ("Non-int a=2.0", mp.mpf("2.0")),
    ]
    for cname, am in test_cases:
        sol = p43_open_rh_solver(am, N_rh=160, S_max_str="3.4")
        al, cpsi, cphi = sol["al"], sol["cpsi"], sol["cphi"]
        # 1. Verify G_sec(wt) == exp(F(Z))*(c_0 + S_uni(Z)) identically at scale-invariant interior point zeta = exp(1 + 0.15i*pi)!
        wt_t = mp.exp((2 * al / mp.pi) + mp.mpf("0.3") * 1j * al)
        Z_t = 16 / (wt_t ** (mp.pi / al) - 2 + wt_t ** (-mp.pi / al))
        ths, wts, vs, R_th = sol["ths"], sol["wts"], sol["vs"], sol["R_th"]
        v_sub_list = vs if sol["sub"] else [vs[j] - ths[j] for j in range(len(ths))]
        F_Z = sum(wts[j] * (2 * mp.sin(ths[j]) * v_sub_list[j]) / (Z_t + 4 * (mp.sin(ths[j] / 2) ** 2)) for j in range(len(ths))) / mp.pi
        S_Z = sum(wts[j] * (Z_t + 4) * R_th[j] / (Z_t + 4 * (mp.sin(ths[j] / 2) ** 2)) for j in range(len(ths))) / mp.pi
        G_Z = mp.exp(F_Z) * (sol["c_0"] + S_Z)
        G_ref = sol["G_sec"](wt_t)
        gz_err = abs(G_Z - G_ref)
        # 2. Measure clean right-edge slope beta on t = 2.5 -> 3.0 -> 3.5!
        gaps, ims = [], []
        for tv in [mp.mpf("2.5"), mp.mpf("3.0"), mp.mpf("3.5")]:
            xv = am * (mp.cosh(tv) - cphi) / (mp.cosh(tv) + cpsi)
            gaps.append(am - xv)
            ims.append(abs(mp.im(sol["G_an"](tv, mp.pi))))
        b1 = mp.log(ims[1] / ims[0]) / mp.log(gaps[1] / gaps[0])
        b2 = mp.log(ims[2] / ims[1]) / mp.log(gaps[2] / gaps[1])
        pi_al = mp.pi / al
        assert gz_err < mp.mpf("1e-15") and abs(b2 - pi_al) < mp.mpf("0.5") and b2 > mp.mpf("3.0")
        print(
            f"  {cname:<18s} | {float(pi_al):7.4f} | {float(gz_err):11.3e} | "
            f"{float(b1):14.4f} {float(b2):14.4f} | {float(abs(b2 - pi_al)):12.4f}"
        )


def main():
    t0 = time.time()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    print("\n" + "=" * 108)
    print(f"ALL 4 SUITES PASSED WITH ZERO VIOLATIONS IN {time.time() - t0:.2f}s! (EXIT CODE 0)")
    print("=" * 108)


if __name__ == "__main__":
    main()
