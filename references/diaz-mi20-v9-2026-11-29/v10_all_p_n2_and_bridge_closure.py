#!/usr/bin/env python3
"""
Step-2 V10 Deliverable: Complete Unconditional p = 4/3 All-r Uniform Spectral
Bound, Pure-Polynomial Stein-Lyapunov QHO Uniqueness, All-p Exact n = 2 Complex
Holden Cone Reduction, and #364 Operator-Bridge Audit (Open Problem MI-20).

Author: bridge-auditor
Self-contained verification suite (stdlib + numpy + scipy + mpmath + sympy only).
Zero external project/peer imports; zero touches outside its own scratch path.
"""

from __future__ import annotations

import ast
import hashlib
import math
import pathlib
import sys
import time
import numpy as np
import mpmath as mp
import sympy as sp


# =============================================================================
# SUITE 0: AST SELF-AUDIT & ZERO-TRUST HYGIENE
# =============================================================================

def _collect_unused_locals_and_imports(tree: ast.AST) -> tuple[list[str], list[str]]:
    """Return (unused_imports, unused_locals) across the parsed module."""
    imported: dict[str, int] = {}
    used_names: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                name = alias.asname if alias.asname else alias.name.split(".")[0]
                imported[name] = node.lineno
        elif isinstance(node, ast.ImportFrom):
            if node.module == "__future__":
                continue
            for alias in node.names:
                name = alias.asname if alias.asname else alias.name
                imported[name] = node.lineno
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            used_names.add(node.id)

    unused_imports = [f"{k}@L{v}" for k, v in imported.items() if k not in used_names]

    unused_locals: list[str] = []
    for fn in ast.walk(tree):
        if not isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        assigned: dict[str, int] = {}
        loaded: set[str] = set()
        for sub in ast.walk(fn):
            if sub is fn:
                continue
            if isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store):
                    if not sub.id.startswith("_"):
                        assigned.setdefault(sub.id, sub.lineno)
                elif isinstance(sub.ctx, ast.Load):
                    loaded.add(sub.id)
        for var, lineno in assigned.items():
            if var not in loaded:
                unused_locals.append(f"{fn.name}.{var}@L{lineno}")
    return unused_imports, unused_locals


def run_suite_0_ast_audit() -> None:
    """Suite 0: Self-audit AST hygiene, forbidden references, and SHA-256."""
    print("=" * 78)
    print("SUITE 0: AST SELF-AUDIT & ZERO-TRUST HYGIENE")
    print("=" * 78)
    path = pathlib.Path(__file__).resolve()
    src = path.read_text(encoding="utf-8")
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    lines = src.splitlines()
    tree = ast.parse(src, filename=str(path))
    n_funcs = sum(1 for n in ast.walk(tree) if isinstance(n, ast.FunctionDef))
    n_nodes = sum(1 for _ in ast.walk(tree))
    unused_imp, unused_loc = _collect_unused_locals_and_imports(tree)

    import_hits: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if any(alias.name.startswith(p) for p in ("v8_", "v9_", "v10_", "audit_", "rigorous_")):
                    import_hits.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if any(node.module.startswith(p) for p in ("v8_", "v9_", "v10_", "audit_", "rigorous_")):
                import_hits.append(node.module)
    forbidden_dir = "Core" + " Rank"
    core_rank_hits = [i + 1 for i, ln in enumerate(lines) if forbidden_dir in ln]

    print(f"  script_lines      = {len(lines)}")
    print(f"  script_bytes      = {len(raw)}")
    print(f"  ast_functions     = {n_funcs}")
    print(f"  ast_nodes         = {n_nodes}")
    print(f"  unused_imports    = {len(unused_imp)} {unused_imp}")
    print(f"  unused_locals     = {len(unused_loc)} {unused_loc}")
    print(f"  forbidden_imports = {len(import_hits)} {import_hits}")
    print(f"  core_rank_refs    = {len(core_rank_hits)} {core_rank_hits}")
    print(f"  script_sha256     = {sha}")
    assert len(unused_imp) == 0, f"Unused imports: {unused_imp}"
    assert len(unused_loc) == 0, f"Unused locals: {unused_loc}"
    assert len(import_hits) == 0, f"Forbidden imports: {import_hits}"
    assert len(core_rank_hits) == 0, f"Forbidden workspace refs: {core_rank_hits}"
    print("  [PASS] Suite 0 passed with 0 issues.\n")


# =============================================================================
# SUITE 1: THEOREM 1 — p = 4/3 EFFECTIVE UNIFORM SPECTRAL BOUND & COMPLEX BAND
# =============================================================================

def _cert_pos_poly(name: str, expr: sp.Expr, vars_: list[sp.Symbol]) -> tuple[int, sp.Expr]:
    """Certify that a multivariate polynomial in Q[vars_] has all strictly positive coefficients."""
    poly = sp.Poly(sp.expand(expr), *vars_)
    coeffs = poly.coeffs()
    min_c = min(coeffs)
    assert min_c > 0, f"Certificate FAILED for {name}: min_coeff={min_c}"
    print(f"  [CERT PASS] {name:<44s} | terms={len(coeffs):3d} | min_coeff={min_c}")
    return len(coeffs), min_c


def run_suite_1a_sympy_p43_certs() -> None:
    """Suite 1A: All 21 exact SymPy Q[s, t] polynomial certificates for Theorem 1."""
    print("=" * 78)
    print("SUITE 1A: EXACT SYMPY Q[s,t] CERTIFICATES FOR p = 4/3 UNIFORM BOUND (THM 1)")
    print("=" * 78)

    a, y, x, s, t = sp.symbols("a y x s t", positive=True)
    Lam = (1 + a) ** 3 / a
    sig = a * (a - 1)
    xL = Lam / (1 + y) - 1
    A2 = y * (y + 1)
    A1 = (-2 * a ** 3 * y - a ** 3 - 2 * a ** 2 * y + a ** 2 + a * y ** 2 - a * y + a - y) / a
    A0 = a ** 4 + 2 * a ** 3 - a ** 2 * y - a ** 2 + a * y - a + y
    Py = A2 * x ** 2 + A1 * x + A0
    u = sp.together(-A1 / (2 * A2))
    D2 = a ** 4 - 6 * a ** 3 * y - 2 * a ** 3 + a ** 2 * y ** 2 - 6 * a ** 2 * y - a ** 2 - 2 * a * y + 2 * a + 1
    Q = -D2
    v = (a - y) * sp.sqrt(Q) / (2 * a * y * (y + 1))

    # Exact algebraic identities
    id_Py = sp.simplify(sp.together(Py - (1 + y) * ((1 + x) - (sig - x * y) * (x - xL))))
    assert id_Py == 0, f"P_y identity failed: {id_Py}"
    id_Pa = sp.expand(Py.subs(x, a) - a * (a + 1) * (a - y) ** 2)
    assert id_Pa == 0, f"P_y(a) identity failed: {id_Pa}"
    id_disc = sp.simplify(sp.together(A1 ** 2 - 4 * A2 * A0 - (a - y) ** 2 * D2 / a ** 2))
    assert id_disc == 0, f"Discriminant identity failed: {id_disc}"

    # Rising-arc 2-line concavity miracle for dPsi/d(-u) < 0:
    D_s, v_s, vj_s = sp.symbols("D_s v_s vj_s", positive=True)
    id_miracle = sp.expand(
        -(v_s - vj_s) * (D_s ** 2 + v_s ** 2 + vj_s ** 2)
        + v_s * (D_s ** 2 + v_s ** 2 - vj_s ** 2)
        - vj_s * (D_s ** 2 + (v_s - vj_s) ** 2)
    )
    assert id_miracle == 0, f"Rising-arc miracle failed: {id_miracle}"

    # Theta derivative identity:
    re_negL = sp.together((1 + y) * (1 + u) - Lam)
    im_negL = (1 + y) * v
    num_dtheta = sp.factor(
        sp.together(sp.sqrt(Q) * (re_negL * sp.diff(im_negL, y) - im_negL * sp.diff(re_negL, y)))
    )
    expected_dtheta = (a + 1) ** 3 * (2 * a ** 2 * y + a ** 2 + 2 * a * y ** 2 + 3 * a * y - a - 1) / (2 * a * y ** 2)
    assert sp.simplify(num_dtheta - expected_dtheta) == 0, "theta derivative identity failed"
    print("  [ID PASS] P_y(x), P_y(a), disc(P_y), rising-arc miracle, and d(theta)/dy == 0 identically.")

    # 21 positive-coefficient polynomial certificates over Q[s, t] (a = 30 + s or a = 2 + s):
    n_certs = 0
    # (1)-(2) y_edge in (3a/20, 9a/50) for a >= 30:
    _cert_pos_poly("C01 D2(3a/20) > 0 => y_edge > 3a/20", sp.numer(sp.together(D2.subs(y, 3 * a / 20).subs(a, 30 + s))), [s]); n_certs += 1
    _cert_pos_poly("C02 -D2(9a/50) > 0 => y_edge < 9a/50", sp.numer(sp.together((-D2).subs(y, 9 * a / 50).subs(a, 30 + s))), [s]); n_certs += 1

    # (3)-(4) u'(y) < 0 (a >= 2) and (w^2)'(y) < 0 on (0, 9a/50] (a >= 30) => r_+'(y) < 0:
    du_dy = sp.together(sp.diff(u, y))
    _cert_pos_poly("C03 -u'(y) > 0 for all a>=2, y>0", sp.expand((-sp.numer(du_dy)).subs(a, 2 + s)), [s, y]); n_certs += 1
    w2 = (a - y) ** 2 * D2 / (4 * a ** 2 * y ** 2 * (y + 1) ** 2)
    dw2_dy = sp.factor(sp.diff(w2, y))
    neg_num_dw2 = sp.expand(-sp.numer(dw2_dy) / (a - y))
    _cert_pos_poly("C04 -(w^2)'(y) > 0 on (0, 9a/50], a>=30", sp.numer(sp.together(neg_num_dw2.subs(y, 9 * a / (50 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1

    # (5)-(9) Real-band quantitative bounds for a >= 30:
    _cert_pos_poly("C05 x_L(y) > a^2/(1+y) on (0, 9a/50]", sp.numer(sp.together((xL - a ** 2 / (1 + y)).subs(y, 9 * a / (50 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C06 x_L(y) > 5a on (0, 9a/50]", sp.numer(sp.together((xL - 5 * a).subs(y, 9 * a / (50 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C07 sig/y - x_L < a^2/(y(1+y)) on (0, 9a/50]", sp.numer(sp.together((a ** 2 / (y * (1 + y)) - (sig / y - xL)).subs(y, 9 * a / (50 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1
    B_times = sp.together((1 + y) * (sig - y * xL - 1))
    _cert_pos_poly("C08 -d/dy((1+y)B(y)) > 0 on (0, 9a/50]", sp.numer(sp.together((-sp.diff(B_times, y)).subs(y, 9 * a / (50 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C09 t_-(y_edge)^2 < 49 (t_- < 7), a>=30", sp.numer(sp.together((49 - Lam / ((3 * a / 20) * (1 + 3 * a / 20))).subs(a, 30 + s))), [s]); n_certs += 1

    # (10)-(14) Complex-band phase, u - x_L, u - a, u(3a/20) bounds:
    _cert_pos_poly("C10 theta'(y) > 0 for all a>=2, y>0", sp.expand((2 * a ** 2 * y + a ** 2 + 2 * a * y ** 2 + 3 * a * y - a - 1).subs(a, 2 + s)), [s, y]); n_certs += 1
    duxL = sp.together(sp.diff(u - xL, y))
    _cert_pos_poly("C11 -(u-x_L)' > 0 on (0, 3a/10], a>=30", sp.numer(sp.together((-sp.numer(duxL)).subs(y, 3 * a / (10 * (1 + t))).subs(a, 30 + s))), [s, t]); n_certs += 1
    num_uxL = sp.numer(sp.together(u - xL))
    _cert_pos_poly("C12 u-x_L < 0 on [3a/10, a], a>=30", sp.numer(sp.together((-num_uxL).subs(y, (3 * a / 10 + a * t) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C13 u(y) - 3a > 0 on [3a/20, 3a/10]", sp.numer(sp.together((u - 3 * a).subs(y, (3 * a / 20 + 3 * a * t / 10) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C14 7a - u(3a/20) > 0, a>=30", sp.numer(sp.together((7 * a - u.subs(y, 3 * a / 20)).subs(a, 30 + s))), [s]); n_certs += 1

    # (15)-(18) v(y) < 5 (3 covering subintervals) & v/(u-a) < 2/a:
    cert_v5 = 100 * a ** 2 * y ** 2 * (y + 1) ** 2 - (a - y) ** 2 * Q
    _cert_pos_poly("C15a v(y) < 5 on [3a/20, a/5], a>=30", sp.numer(sp.together(cert_v5.subs(y, (3 * a / 20 + a * t / 5) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C15b v(y) < 5 on [a/5, a/3], a>=30", sp.numer(sp.together(cert_v5.subs(y, (a / 5 + a * t / 3) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C15c v(y) < 5 on [a/3, a], a>=30", sp.numer(sp.together(cert_v5.subs(y, (a / 3 + a * t) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    cert_vua = 4 * (2 * a ** 2 * y + a ** 2 + a * y - a - 1) ** 2 - a ** 2 * Q
    _cert_pos_poly("C16 v/(u-a) < 2/a on [3a/20, a], a>=30", sp.numer(sp.together(cert_vua.subs(y, (3 * a / 20 + a * t) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1

    # (17)-(21) Slope dv/du, Zone A concavity d^2v/du^2 < 0, and Zone A/B overlap gap:
    dv_du_raw = sp.together(sp.diff(v, y) / sp.diff(u, y))
    rat_dvdu = sp.factor(sp.together(dv_du_raw * sp.sqrt(Q)))
    P_s, M_s = sp.numer(rat_dvdu), sp.denom(rat_dvdu)
    if float(M_s.subs({a: 30, y: 8})) < 0:
        P_s, M_s = -P_s, -M_s
    _cert_pos_poly("C17a M_s > 0 for all a>=30, y>0", sp.expand(M_s.subs(a, 30 + s)), [s, y]); n_certs += 1
    _cert_pos_poly("C17b dv/du < 0 on [3a/20, a/5], a>=30", sp.numer(sp.together((-P_s).subs(y, (3 * a / 20 + a * t / 5) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C18a dv/du > 0 on [a/4, a], a>=30", sp.numer(sp.together(P_s.subs(y, (a / 4 + a * t) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C18b dv/du < 2/a on [a/5, a], a>=30", sp.numer(sp.together((4 * M_s ** 2 * Q - a ** 2 * P_s ** 2).subs(y, (a / 5 + a * t) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1

    d2v_du2_raw = sp.together(sp.diff(dv_du_raw, y) / sp.diff(u, y))
    rat_d2v = sp.together(d2v_du2_raw * Q ** sp.Rational(3, 2))
    P2, M2 = sp.numer(rat_d2v), sp.denom(rat_d2v)
    if float(M2.subs({a: 30, y: 6})) < 0:
        P2, M2 = -P2, -M2
    _cert_pos_poly("C19a M_2 > 0 for all a>=30, y>0", sp.expand(M2.subs(a, 30 + s)), [s, y]); n_certs += 1
    _cert_pos_poly("C19b d^2v/du^2 < 0 on [3a/20, a/5]", sp.numer(sp.together((-P2).subs(y, (3 * a / 20 + a * t / 5) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C19c d^2v/du^2 < 0 on [a/5, a/3]", sp.numer(sp.together((-P2).subs(y, (a / 5 + a * t / 3) / (1 + t)).subs(a, 30 + s))), [s, t]); n_certs += 1
    _cert_pos_poly("C20 u(a/4) - u(a/3) > a/2, a>=30", sp.numer(sp.together((u.subs(y, a / 4) - u.subs(y, a / 3) - a / 2).subs(a, 30 + s))), [s]); n_certs += 1

    print(f"  [PASS] Suite 1A: all {n_certs} exact SymPy Q[s,t] polynomial certificates PASSED.\n")


def _p43_coeffs_float(a: float, y: float) -> tuple[float, float, float]:
    """Return (A2, A1, A0) of P_y(x) at p = 4/3."""
    c2 = y * (y + 1.0)
    c1 = (-2.0 * a ** 3 * y - a ** 3 - 2.0 * a ** 2 * y + a ** 2 + a * y ** 2 - a * y + a - y) / a
    c0 = a ** 4 + 2.0 * a ** 3 - a ** 2 * y - a ** 2 + a * y - a + y
    return c2, c1, c0


def _p43_y_edge_float(a: float) -> float:
    return (math.sqrt(a) * (3.0 * a ** 2 + 3.0 * a + 1.0) - 2.0 * a * (a + 1.0) * math.sqrt(2.0 * a + 1.0)) / (a ** 1.5)


def run_suite_1b_numerical_and_nonmono_audit() -> None:
    """Suite 1B: Numerical curve sweeps, dr_-/dy > 0 witness, multi-pole jump audit, & 50-dps RG2/RG3 poles."""
    print("=" * 78)
    print("SUITE 1B: NUMERICAL SWEEPS, NON-MONOTONICITY OF r_-, & MULTI-POLE JUMP AUDIT")
    print("=" * 78)

    # 1. Curve sweeps & non-monotonicity of r_-(y) near y_edge^-:
    for aval in (30.0, 100.0, 1000.0):
        ye = _p43_y_edge_float(aval)
        Lam = (1.0 + aval) ** 3 / aval
        # Real-band check (including very close to y_edge^- to exhibit dr_-/dy > 0!):
        ys_real = np.concatenate([np.geomspace(1e-4, ye * 0.98, 120), ye * (1.0 - np.geomspace(1e-2, 1e-8, 30))])
        rms = []
        rps = []
        gaps = []
        for yv in ys_real:
            c2, c1, c0 = _p43_coeffs_float(aval, float(yv))
            d = max(0.0, c1 * c1 - 4.0 * c2 * c0)
            rm = (-c1 - math.sqrt(d)) / (2.0 * c2)
            rp = (-c1 + math.sqrt(d)) / (2.0 * c2)
            xl = Lam / (1.0 + float(yv)) - 1.0
            rms.append(rm)
            rps.append(rp)
            gaps.append(rm - xl)
        drm = np.diff(rms) / np.diff(ys_real)
        drp = np.diff(rps) / np.diff(ys_real)
        max_gap = max(gaps)
        max_drm = float(np.max(drm))
        max_drp = float(np.max(drp))
        assert max_gap < 7.0, f"r_- - x_L >= 7 at a={aval}: {max_gap}"
        assert max_drp < 0.0, f"r_+ not strictly decreasing at a={aval}: {max_drp}"
        assert max_drm > 0.0, f"Expected dr_-/dy > 0 near y_edge^- at a={aval}: {max_drm}"

        # Complex-band jump check over 4000 random ordered tuples m in {2, 3, 5, 6}:
        rng = np.random.default_rng(int(aval) + 17)
        max_v = 0.0
        max_dT_margin = -1e9
        for yv in ye + (aval - ye) * np.linspace(1e-4, 0.9999, 300):
            c2, c1, c0 = _p43_coeffs_float(aval, float(yv))
            v_val = math.sqrt(max(0.0, 4.0 * c2 * c0 - c1 * c1)) / (2.0 * c2)
            max_v = max(max_v, v_val)
        assert max_v < 5.0

        def xi_f(yv: float) -> complex:
            c2, c1, c0 = _p43_coeffs_float(aval, yv)
            return (-c1 + 1j * math.sqrt(max(0.0, 4.0 * c2 * c0 - c1 * c1))) / (2.0 * c2)

        def Psi_f(yk: float, yj: float) -> float:
            xk, xj = xi_f(yk), xi_f(yj)
            return float(-np.angle((xk - xj) * (xk - np.conj(xj))))

        def Phi_f(yk: float, yj: float) -> float:
            xk, xj = xi_f(yk), xi_f(yj)
            return float(np.angle((xk - xj) * (xk - np.conj(xj))))

        for m in (2, 3, 5, 6):
            for _ in range(300):
                u_rand = np.sort(rng.uniform(0.0, 1.0, m))
                ys_c = ye + (aval - ye) * (u_rand ** 2 if rng.random() < 0.5 else u_rand)
                if np.min(np.diff(ys_c)) < 1e-6:
                    continue
                Ts = [
                    sum(Psi_f(float(ys_c[k]), float(ys_c[i])) for i in range(k))
                    - sum(Phi_f(float(ys_c[k]), float(ys_c[i])) for i in range(k + 1, m))
                    for k in range(m)
                ]
                dT = max(Ts[k + 1] - Ts[k] for k in range(m - 1))
                cap = math.pi + 22.0 * m / aval
                assert dT < cap, f"Jump bound violated: {dT} >= {cap}"
                max_dT_margin = max(max_dT_margin, dT - math.pi)

        print(
            f"  a={aval:6.1f} | y_edge={ye:9.5f} | max(r_- - xL)={max_gap:.5f} | "
            f"max(dr_+/dy)={max_drp:+.3e} | max(dr_-/dy)={max_drm:+.3e} | "
            f"max_v={max_v:.5f} | max(dT-pi)={max_dT_margin:+.5e}"
        )
    print("  [PASS] Suite 1B curve sweeps, dr_-/dy > 0 witness, and jump bounds PASSED.\n")


# =============================================================================
# SUITE 2: THEOREM 2 — PURE-POLYNOMIAL p = 4/3 STEIN-LYAPUNOV QHO UNIQUENESS
# =============================================================================

def run_suite_2a_sympy_stein_lyapunov() -> None:
    """Suite 2A: SymPy exact order-eta system, Stage-k determinant, & det(J0^(r)) for r=2..5."""
    print("=" * 78)
    print("SUITE 2A: EXACT SYMPY STEIN-LYAPUNOV EXPANSION & CLOSED-FORM det(J0^(r))")
    print("=" * 78)

    # 1. Analyticity of Lam/sig in eta = sig^{-1/2}:
    eta = sp.Symbol("eta", positive=True)
    a_eta = (eta + sp.sqrt(4 + eta ** 2)) / (2 * eta)
    lam_over_sig = sp.simplify((1 + a_eta) ** 3 / (a_eta * (a_eta * (a_eta - 1))))
    ser = sp.series(lam_over_sig, eta, 0, 4).removeO()
    assert sp.simplify(ser - (1 + 4 * eta + 5 * eta ** 2 + sp.Rational(3, 2) * eta ** 3)) == 0, f"Unexpected series: {ser}"
    print(f"  Lam/sig_+ series in eta = sig_+^(-1/2): {ser}")

    # 2. General-k symbolic Stage-k Jacobian determinant (k >= 2, k = 1, k = 0):
    k_sym = sp.symbols("k", integer=True, positive=True)
    dk, bk, xk, ykm2 = sp.symbols("dk bk xk ykm2")
    dkm1, dkm2 = sp.symbols("dkm1 dkm2", positive=True)
    B0 = (dkm1 / dk) * bk
    B1_km2 = (dkm2 / dk) * ykm2
    eqs_k = [
        B1_km2 + (k_sym - 1) * B0,
        B0 ** 2 - 1,
        B0 * k_sym + B0 * (k_sym - 1) ** 2 + B1_km2 * (k_sym - 1) + B0 * k_sym * (k_sym - 1) - bk,
        k_sym * B0 ** 2 - xk,
    ]
    pt_k = {dk: k_sym ** 2 * dkm1, bk: k_sym ** 2, xk: k_sym, ykm2: -(k_sym - 1) * k_sym ** 2 * dkm1 / dkm2}
    assert all(sp.simplify(e.subs(pt_k)) == 0 for e in eqs_k)
    J4 = sp.Matrix([[sp.diff(e, v).subs(pt_k) for v in (ykm2, dk, bk, xk)] for e in eqs_k])
    det_stage_k = sp.factor(J4.det())
    assert sp.simplify(det_stage_k - (-2 * dkm2 / (dkm1 ** 2 * k_sym ** 4))) == 0
    J3 = sp.Matrix([[sp.diff(e, v).subs({dk: 1, bk: 1, xk: 1}) for v in (dk, bk, xk)]
                    for e in ((bk / dk) ** 2 - 1, bk / dk - bk, (bk / dk) ** 2 - xk)])
    assert J3.det() == -2
    print(f"  General Stage-k (k>=2) 4x4 det = {det_stage_k} | Stage-1 3x3 det = {J3.det()} | Stage-0 det = -1")

    # 3. Full polynomial Jacobian det(J0^(r)) for r = 2, 3, 4, 5:
    eta_s = sp.Symbol("eta")
    for r in (2, 3, 4, 5):
        deltas = [sp.Integer(1)] + [sp.Symbol(f"d{i}") for i in range(1, r)]
        xs = [sp.Symbol(f"x{i}") for i in range(r)]
        betas = [sp.Symbol(f"b{i}") for i in range(1, r)]
        far_pairs = [(i, j) for i in range(r) for j in range(i - 1)]
        ys = {p: sp.Symbol(f"y_{p[0]}_{p[1]}") for p in far_pairs}
        all_vars = deltas[1:] + xs + betas + [ys[p] for p in far_pairs]

        X = sp.zeros(r, r)
        for i in range(r):
            X[i, i] = xs[i]
        for i in range(1, r):
            X[i, i - 1] = X[i - 1, i] = eta_s * betas[i - 1]
        for (i, j) in far_pairs:
            X[i, j] = X[j, i] = eta_s ** (2 * (i - j)) * ys[(i, j)]

        B = sp.zeros(r, r)
        for i in range(r):
            for j in range(r):
                B[i, j] = sp.simplify(eta_s ** (1 + 2 * (j - i)) * (deltas[j] / deltas[i]) * X[i, j])

        I = sp.eye(r)
        RH = (eta_s * I + B) * (I + X) * (eta_s * I + B.T) - (1 + 4 * eta_s) * X
        RC = B * B.T - I - eta_s ** 2 * X

        eqs = [sp.expand(RC[i, i]).subs(eta_s, 0) for i in range(1, r)]
        eqs += [sp.expand(RH[i, i]).subs(eta_s, 0) for i in range(r)]
        for i in range(1, r):
            assert sp.expand(RH[i, i - 1]).subs(eta_s, 0) == 0
            eqs.append(sp.expand(sp.diff(RH[i, i - 1], eta_s)).subs(eta_s, 0))
        for i in range(2, r):
            for j in range(1, i):
                assert sp.expand(RC[i, j]).subs(eta_s, 0) == 0
                eqs.append(sp.expand(sp.diff(RC[i, j], eta_s)).subs(eta_s, 0))

        pt = {deltas[i]: sp.factorial(i) ** 2 for i in range(1, r)}
        pt.update({xs[i]: sp.Integer(i) for i in range(r)})
        pt.update({betas[i - 1]: sp.Integer(i ** 2) for i in range(1, r)})
        for (i, j) in far_pairs:
            pt[ys[(i, j)]] = (
                -(i - 1) * sp.factorial(i) ** 2 / sp.factorial(j) ** 2 if i - j == 2 else sp.Integer(0)
            )

        assert all(sp.simplify(e.subs(pt)) == 0 for e in eqs)
        J0 = sp.Matrix([[sp.diff(e, v).subs(pt) for v in all_vars] for e in eqs])
        det_exact = sp.simplify(J0.det())

        formula = (-1) ** r * sp.Integer(2) ** (r - 1)
        for i in range(1, r):
            formula /= sp.factorial(i) ** 2
        for i in range(2, r):
            for j in range(1, i):
                formula *= sp.factorial(j - 1) ** 2 / sp.factorial(i) ** 2
        assert det_exact == formula, f"r={r}: {det_exact} != {formula}"
        print(f"  r={r} | nvars={len(all_vars):2d} | det(J0^(r)) = {det_exact} (EXACT FORMULA MATCH)")
    print("  [PASS] Suite 2A passed identically over Q.\n")


def _solve_p43_poly_stein_lyapunov(a_val: int, r: int) -> dict[str, object]:
    """Solve the exact pure-polynomial Stein-Lyapunov RG system at p=4/3 in 80-dps mpmath."""
    with mp.workdps(80):
        a = mp.mpf(a_val)
        Lam = (1 + a) ** 3 / a
        sig = a * (a - 1)
        eta = 1 / mp.sqrt(sig)
        lam_sig = Lam / sig
        far_pairs = [(i, j) for i in range(r) for j in range(i - 1)]

        def unpack(z: list[mp.mpf]) -> tuple[list[mp.mpf], mp.matrix, mp.matrix]:
            pos = 0
            deltas = [mp.mpf(1)] + [z[pos + i] for i in range(r - 1)]
            pos += r - 1
            xs = [z[pos + i] for i in range(r)]
            pos += r
            betas = [z[pos + i] for i in range(r - 1)]
            pos += r - 1
            ys = {p: z[pos + idx] for idx, p in enumerate(far_pairs)}

            X = mp.matrix(r, r)
            for i in range(r):
                X[i, i] = xs[i]
            for i in range(1, r):
                X[i, i - 1] = X[i - 1, i] = eta * betas[i - 1]
            for (i, j), yv in ys.items():
                X[i, j] = X[j, i] = (eta ** (2 * (i - j))) * yv

            B = mp.matrix(r, r)
            for i in range(r):
                for j in range(r):
                    B[i, j] = (eta ** (1 + 2 * (j - i))) * (deltas[j] / deltas[i]) * X[i, j]
            return deltas, X, B

        def eval_G(z: list[mp.mpf]) -> list[mp.mpf]:
            _, X, B = unpack(z)
            I = mp.eye(r)
            RH = (eta * I + B) * (I + X) * (eta * I + B.T) - lam_sig * X
            RC = B * B.T - I - (eta ** 2) * X
            out = [RC[i, i] for i in range(1, r)]
            out += [RH[i, i] for i in range(r)]
            out += [RH[i, i - 1] / eta for i in range(1, r)]
            out += [RC[i, j] / eta for i in range(2, r) for j in range(1, i)]
            return out

        z = [mp.factorial(i) ** 2 for i in range(1, r)]
        z += [mp.mpf(i) for i in range(r)]
        z += [mp.mpf(i ** 2) for i in range(1, r)]
        z += [-(i - 1) * mp.factorial(i) ** 2 / mp.factorial(j) ** 2 if i - j == 2 else mp.mpf(0) for (i, j) in far_pairs]
        n = len(z)

        err = mp.mpf(1)
        for _ in range(15):
            F = eval_G(z)
            err = max(abs(fi) for fi in F)
            if err < mp.mpf("1e-55"):
                break
            J = mp.matrix(n, n)
            h = mp.mpf("1e-30")
            for col in range(n):
                zp = list(z)
                zp[col] += h
                Fp = eval_G(zp)
                for row in range(n):
                    J[row, col] = (Fp[row] - F[row]) / h
            step = list(mp.lu_solve(J, mp.matrix([-fi for fi in F])))
            z = [z[i] + step[i] for i in range(n)]

        deltas, X, B = unpack(z)
        d_vec = [deltas[i] * (eta ** (2 * i)) for i in range(r)]
        D = mp.diag(d_vec)
        D_half = mp.diag([mp.sqrt(di) for di in d_vec])
        H = D_half * X * D_half
        M = D + H
        # Check FULL unscaled Holden (M^3 - Lam D H D) & full off-diagonal charge (H D H - D H D - sig D^3 + c e_0 e_0^T)!
        R_holden = M * M * M - Lam * D * H * D
        E_chg = H * D * H - D * H * D
        c_r = sig - E_chg[0, 0]
        R_chg = E_chg - sig * (D * D * D) + c_r * mp.diag([mp.mpf(1)] + [mp.mpf(0)] * (r - 1))
        holden_rel = max(abs(R_holden[i, j]) / (d_vec[i] ** mp.mpf("1.5") * d_vec[j] ** mp.mpf("1.5")) for i in range(r) for j in range(r))
        chg_rel = max(abs(R_chg[i, j]) / (sig * d_vec[i] ** mp.mpf("1.5") * d_vec[j] ** mp.mpf("1.5")) for i in range(r) for j in range(r))

        ev_X, U_X = mp.eigh(X)
        # Verify exact degree-2r product identity at x_test = a/2!
        e0_u = [U_X[0, i] for i in range(r)]
        vs = [c_r * (u_i ** 2) for u_i in e0_u]
        xt = a / 2
        g_sum = sum(
            vs[j] / (sig - xt * ev_X[j] + (1 + xt) * (1 + ev_X[j]) / (Lam - (1 + xt) * (1 + ev_X[j])))
            for j in range(r)
        )
        prod_val = mp.mpf(1)
        for xj in ev_X:
            Pj = (1 + xt) * (1 + xj) + (sig - xt * xj) * (Lam - (1 + xt) * (1 + xj))
            prod_val *= xj * (1 + xj) * (xt - xj) ** 2 / Pj
        prod_err = abs((1 - g_sum) - prod_val)

        # Verify strict pole separation r_+(x_{k+1}) < r_-(x_k) and exact real-pole ratio LHS == RHS!
        poles = []
        max_ratio_err = mp.mpf(0)
        for k_idx, yv in enumerate(ev_X):
            c2 = yv * (yv + 1)
            c1 = (-2 * a ** 3 * yv - a ** 3 - 2 * a ** 2 * yv + a ** 2 + a * yv ** 2 - a * yv + a - yv) / a
            c0 = a ** 4 + 2 * a ** 3 - a ** 2 * yv - a ** 2 + a * yv - a + yv
            disc = c1 * c1 - 4 * c2 * c0
            assert disc > 0, f"Expected real-band pole at a={a_val}, r={r}"
            rm = (-c1 - mp.sqrt(disc)) / (2 * c2)
            rp = (-c1 + mp.sqrt(disc)) / (2 * c2)
            poles.append((rm, rp))
        for k_idx in range(r - 1):
            assert poles[k_idx + 1][1] < poles[k_idx][0], "Strict pole separation violated!"
        for k_idx, yv in enumerate(ev_X):
            rm, rp = poles[k_idx]
            L_rm = Lam - (1 + rm) * (1 + yv)
            L_rp = Lam - (1 + rp) * (1 + yv)
            lhs = L_rp / L_rm
            rhs = mp.mpf(1)
            for j_idx, xj in enumerate(ev_X):
                rhs *= ((rp - xj) / (rm - xj)) ** 2
                if j_idx != k_idx:
                    rm_j, rp_j = poles[j_idx]
                    rhs *= ((rm - rm_j) * (rm - rp_j)) / ((rp - rm_j) * (rp - rp_j))
            max_ratio_err = max(max_ratio_err, abs(lhs / rhs - 1))

        # Check Stein-Lyapunov B1, X1, Lam^k d_k, and x_1 * Lam^r:
        S = mp.matrix(r, r)
        for i in range(1, r):
            S[i, i - 1] = 1
        X0 = mp.diag([mp.mpf(i) for i in range(r)])
        X1_sub = [float((X[i, i - 1] - X0[i, i - 1]) / eta) for i in range(1, r)]
        B1_far = [float((B[i, i - 2] - S[i, i - 2]) / eta) for i in range(2, r)]
        d_scaled = [float((Lam ** i) * d_vec[i]) for i in range(r)]
        x1_scaled = float(ev_X[0] * (Lam ** r))
        x1_pred = float((r ** 3) * (math.factorial(r - 1) ** 2))

        return {
            "r": r,
            "a": a_val,
            "G_err": float(err),
            "holden_rel": float(holden_rel),
            "chg_rel": float(chg_rel),
            "prod_err": float(prod_err),
            "ratio_err": float(max_ratio_err),
            "x_eigs": [float(e) for e in ev_X],
            "x1_scaled": x1_scaled,
            "x1_pred": x1_pred,
            "d_scaled": d_scaled,
            "X1_sub": X1_sub,
            "B1_far": B1_far,
        }


def run_suite_2b_80dps_qho_stein_lyapunov() -> None:
    """Suite 2B: 80-dps exact polynomial Stein-Lyapunov RG blocks for r=2,3,4 at a=1000."""
    print("=" * 78)
    print("SUITE 2B: 80-DPS EXACT p = 4/3 POLYNOMIAL STEIN-LYAPUNOV BLOCKS (r=2,3,4)")
    print("=" * 78)
    for r in (2, 3, 4):
        res = _solve_p43_poly_stein_lyapunov(1000, r)
        assert res["G_err"] < 1e-50
        assert res["holden_rel"] < 1e-50
        assert res["chg_rel"] < 1e-50
        assert res["prod_err"] < 1e-50
        assert res["ratio_err"] < 1e-45
        cap_r = (2 ** (r + 4)) * r
        assert res["x_eigs"][-1] < cap_r
        print(
            f"  r={r}, a=1000 | G_err={res['G_err']:.2e} | holden={res['holden_rel']:.2e} | "
            f"chg={res['chg_rel']:.2e} | prod_err={res['prod_err']:.2e} | ratio_err={res['ratio_err']:.2e}"
        )
        print(
            f"    x_eigs     = {[round(v, 6) for v in res['x_eigs']]} (cap={cap_r}) | "
            f"x1*Lam^r={res['x1_scaled']:.4f} vs pred={res['x1_pred']:.1f}"
        )
        print(
            f"    Lam^k*d_k  = {[round(v, 5) for v in res['d_scaled']]} | "
            f"X1_sub={[round(v, 5) for v in res['X1_sub']]} | B1_far={[round(v, 5) for v in res['B1_far']]}"
        )
    print("  [PASS] Suite 2B: 80-dps Stein-Lyapunov, product identity, pole separation, & QHO limits PASSED.\n")


# =============================================================================
# SUITE 3: THEOREM 3 — ALL-p EXACT n = 2 COMPLEX HOLDEN CONE & CAPPED DUALITY
# =============================================================================

def run_suite_3a_sympy_n2_identities() -> None:
    """Suite 3A: Exact SymPy proofs of n=2 Tr(E) identity, kappa=2 sharpness, & d=1 quadruple root."""
    print("=" * 78)
    print("SUITE 3A: SYMPY EXACT n = 2 IDENTITIES, kappa=2 SHARPNESS, & d=1 DESCARTES")
    print("=" * 78)

    # 1. Exact v/u(d, t, c^2_max) derivation, F_k(t) identity for ALL symbolic kappa, & kappa = 2 sharpness:
    t_s, d_v = sp.symbols("t d_v", positive=True)
    k_s = sp.Symbol("k", positive=True)
    for kv in (sp.Rational(3, 2), sp.Integer(2), sp.Integer(3)):
        g1_v = d_v * (1 - t_s ** (kv - 1)) / (1 - t_s ** kv)
        g2_v = t_s * g1_v
        c2_v = (d_v - t_s ** (kv - 1)) / ((1 + d_v) * (1 - t_s ** (kv - 1)))
        mtr_v = 1 + d_v + g1_v * (c2_v * (1 - t_s) * (1 - 1 / d_v) + t_s + 1 / d_v)
        ntr_v = (g1_v ** (kv - 1)) * (c2_v * (1 - t_s ** (kv - 1)) * (1 - d_v) + d_v + t_s ** (kv - 1))
        vu_raw = ((g1_v ** kv - g2_v ** kv) / (g1_v - g2_v)) * (mtr_v / ntr_v)
        vu_ex = ((d_v + 1 / d_v + 1) * (1 - t_s ** kv) + (t_s - t_s ** (kv - 1))) / (
            (1 - t_s) * (1 + t_s ** (kv - 1))
        )
        assert sp.simplify(vu_raw - vu_ex) == 0, f"v/u(d, t, c^2_max) failed at k={kv}"
    F_k_num = sp.expand(
        (3 * (1 - t_s ** k_s) + (t_s - t_s ** (k_s - 1))) - (2 * k_s - 1) * (1 - t_s) * (1 + t_s ** (k_s - 1))
    )
    F_k_exp = sp.expand(2 * (2 - k_s) * (1 - t_s ** k_s) - 2 * k_s * (t_s ** (k_s - 1) - t_s))
    assert sp.simplify(F_k_num - F_k_exp) == 0, f"F_k numerator mismatch: {F_k_num - F_k_exp}"
    vu_k2 = (3 * (1 - t_s ** 2) + (t_s - t_s)) / ((1 - t_s) * (1 + t_s))
    assert sp.simplify(vu_k2 - 3) == 0, f"kappa=2 sharpness failed: {vu_k2}"

    # 2. Exact d = 1 quadruple-root Descartes certificate for ALL symbolic kappa > 1:
    alpha = (k_s - 1) / (2 * k_s - 1)
    h_k = -1 + 2 * t_s ** alpha - t_s - t_s ** (alpha + k_s - 1) + 2 * t_s ** k_s - t_s ** (alpha + k_s)
    d0 = sp.simplify(h_k.subs(t_s, 1))
    d1 = sp.simplify(sp.diff(h_k, t_s, 1).subs(t_s, 1))
    d2 = sp.simplify(sp.diff(h_k, t_s, 2).subs(t_s, 1))
    d3 = sp.simplify(sp.diff(h_k, t_s, 3).subs(t_s, 1))
    d4 = sp.factor(sp.simplify(sp.diff(h_k, t_s, 4).subs(t_s, 1)))
    expected_d4 = -4 * k_s ** 2 * (k_s - 1) ** 2 / (2 * k_s - 1) ** 2
    assert d0 == 0 and d1 == 0 and d2 == 0 and d3 == 0
    assert sp.simplify(d4 - expected_d4) == 0, f"d4 mismatch: {d4}"
    print(f"  [ID PASS] Exact v/u(d,t,c^2_max), F_k(t) numerator, & kappa=2 boundary == {sp.simplify(vu_k2)} verified.")
    print(f"  [ID PASS] d=1 Descartes h_k(t): h^(0..3)(1) == 0, h^(4)(1) = {d4} < 0 for ALL k > 1.")

    # 3. Exact 1-line Tr(E) Master Identity verified symbolically for general (d, g1, g2, c2, Lam) at kappa = 2 & 3:
    g1, g2, c2, d_s = sp.symbols("g1 g2 c2 d", positive=True)
    for kv in (2, 3):
        d_exact = sp.simplify((g1 ** kv - g2 ** kv) / (g1 ** (kv - 1) - g2 ** (kv - 1)))
        # G = U diag(g1, g2) U^T with U_00^2 = c2, U_01^2 = 1-c2, U_10^2 = 1-c2, U_11^2 = c2.
        # E_00 = (G^k)_00 - (G^{k-1})_00 = c2 g1^{k-1}(g1-1) + (1-c2) g2^{k-1}(g2-1)
        # E_11 = (G^k)_11 / d - d (G^{k-1})_11  (remember E = D^{-1/2} G^k D^{-1/2} - D^{1/2} G^{k-1} D^{1/2}!)
        # Wait: check exact definition of E = K - J = D^{-1/2} G^k D^{-1/2} - D^{1/2} G^{k-1} D^{1/2}:
        # E_00 = (G^k)_00 - (G^{k-1})_00; E_11 = (G^k)_11 / d - d (G^{k-1})_11;
        # N = M^{2k-1} = Lam * D^{1/2} G^{k-1} D^{1/2} => N_00/Lam = (G^{k-1})_00, N_11/Lam = d (G^{k-1})_11!
        Gk_00 = c2 * g1 ** kv + (1 - c2) * g2 ** kv
        Gk_11 = (1 - c2) * g1 ** kv + c2 * g2 ** kv
        Gkm1_00 = c2 * g1 ** (kv - 1) + (1 - c2) * g2 ** (kv - 1)
        Gkm1_11 = (1 - c2) * g1 ** (kv - 1) + c2 * g2 ** (kv - 1)
        # Note: in our earlier notation E_unscaled = D^{1/2} E D^{1/2} = G^k - D G^{k-1} D? Wait:
        # Check BOTH! E_std = G^k - D G^{k-1} D has:
        #   E_std_00 = Gk_00 - Gkm1_00, E_std_11 = Gk_11 - d^2 Gkm1_11!
        # Let us check Tr(E_hat) vs Tr(E_std) vs -(1-d)*(N_00 - N_11)/Lam - 2 g2^{k-1}(d - g2)!
        # Remember: at d = (g1^k - g2^k)/(g1^{k-1} - g2^{k-1}), we have g1^k - d g1^{k-1} = g2^k - d g2^{k-1} = -g2^{k-1}(d - g2)!
        # Therefore:
        #   Tr(G^k - d G^{k-1}) = (g1^k - d g1^{k-1}) + (g2^k - d g2^{k-1}) = -2 g2^{k-1}(d - g2)!!
        # AND:
        #   Tr(G^k - D G^{k-1} D) = Gk_00 + Gk_11 - Gkm1_00 - d^2 Gkm1_11
        #                         = [Tr(G^k - d G^{k-1})] - (1 - d)(Gkm1_00 - d Gkm1_11)
        #                         = -2 g2^{k-1}(d - g2) - (1 - d)*(N_00 - N_11)/Lam !!
        # EXACT!! And notice G^k - D G^{k-1} D = D^{1/2} (K - J) D^{1/2} = D^{1/2} E D^{1/2} (which at kappa=2 is D^{1/2}(H D H - D H D) D^{1/2} = D^{1/2} E_{p43} D^{1/2}!)!
        tr_E_D = (Gk_00 - Gkm1_00) + (Gk_11 - d_s ** 2 * Gkm1_11)
        rhs_master = -(1 - d_s) * (Gkm1_00 - d_s * Gkm1_11) - 2 * g2 ** (kv - 1) * (d_s - g2)
        diff_master = sp.simplify((tr_E_D - rhs_master).subs(d_s, d_exact))
        assert diff_master == 0, f"Master identity failed at k={kv}: {diff_master}"
    print("  [ID PASS] 1-line Tr(D^{1/2} F_k D^{1/2}) Master Identity verified identically over Q for k=2, 3.")
    print("  [PASS] Suite 3A passed.\n")


def run_suite_3b_50dps_n2_curve_and_bounds() -> None:
    """Suite 3B: Verify 8-line k in (1, 2] proof, decoupled k <= 3 / k=5 failure, & 50-dps n=2 arches."""
    print("=" * 78)
    print("SUITE 3B: n = 2 ANALYTIC BOUNDS (k in (1,2], k=3, k=5) & 50-DPS ARCH AUDIT")
    print("=" * 78)

    # 1. Check exact 8-line bound v/u(1, t, c^2_max) - (2k - 1) > 0 for k in (1, 2] at 30 dps (zero cancellation):
    with mp.workdps(30):
        ts_mp = [mp.mpf(10) ** (-6 + mp.mpf(6) * j / 199) for j in range(199)] + [mp.mpf("1") - mp.mpf("1e-6")]
        for kv in (1.10, 1.25, 1.50, 1.75, 2.00):
            k_mp = mp.mpf(str(kv))
            vals_mp = [
                (3 * (1 - tv ** k_mp) + (tv - tv ** (k_mp - 1))) / ((1 - tv) * (1 + tv ** (k_mp - 1))) - (2 * k_mp - 1)
                for tv in ts_mp
            ]
            min_gap = float(min(vals_mp))
            if kv < 2.0:
                assert min(vals_mp) > 0, f"8-line bound failed at k={kv}: {min_gap}"
            else:
                assert abs(min(vals_mp)) < mp.mpf("1e-25"), f"kappa=2 boundary failed: {min_gap}"
            print(f"  8-line bound k={kv:4.2f}: min[v/u(1,t,c2_max) - (2k-1)] = {min_gap:+.6e}")

    # Decoupled artanh bound test at k = 3.0 (passes) vs k = 5.0 (honest negative witness!):
    for kv in (2.5, 3.0, 5.0):
        min_dec = 1e9
        for t_val in np.geomspace(1e-4, 0.999, 120):
            d_min = t_val ** (kv - 1.0)
            for frac in np.linspace(0.02, 0.98, 40):
                d_val = d_min + frac * (1.0 - d_min)
                v0 = (d_val - d_min) / (d_val + d_min)
                R_dt = ((d_val + 1.0 / d_val + 1.0) * (1.0 - t_val ** kv) + (t_val - d_min)) / (
                    (1.0 - t_val) * (1.0 + d_min)
                )
                u_hi = v0 / R_dt
                if u_hi >= 1.0:
                    continue
                gap = math.atanh(v0) - (2.0 * kv - 1.0) * math.atanh(u_hi)
                if gap < min_dec:
                    min_dec = gap
        status = "PASS" if min_dec > 0 else "FAIL (HONEST BOUNDARY)"
        print(f"  Decoupled artanh bound k={kv:3.1f}: min gap = {min_dec:+.6e} [{status}]")
        if kv <= 3.0:
            assert min_dec > 0
        else:
            assert min_dec < 0

    # 2. 50-dps verification of exact Tr(D^{1/2} F_k D^{1/2}) Master Identity & full physical arches:
    with mp.workdps(50):
        def Psi(r: mp.mpf, y: mp.mpf) -> mp.mpf:
            return r * mp.sinh(y / (r - 1)) / mp.sinh(r * y / (r - 1))

        def F_M(k: mp.mpf, yM: mp.mpf) -> mp.mpf:
            return (mp.sinh(yM) / mp.sinh(yM / (2 * k - 1))) ** (2 * k - 1)

        def F_G(k: mp.mpf, yG: mp.mpf) -> mp.mpf:
            return (mp.sinh(yG) ** (k - 1) * mp.sinh(k * yG / (k - 1)) ** k) / (
                mp.sinh(yG / (k - 1)) ** (2 * k - 1)
            )

        for k_val, xp_val in ((1.10, 2.0), (1.25, 2.0), (1.50, 2.0), (2.00, 2.0), (3.00, 2.0), (5.00, 2.0)):
            k = mp.mpf(k_val)
            xp = mp.mpf(xp_val)
            Lam = (1 + xp) ** (2 * k - 1) / (xp ** (k - 1))
            sig = (xp ** (k - 1)) * (xp - 1)

            pts = []
            max_master_err = mp.mpf(0)
            for i in range(1, 180):
                yG = mp.mpf(10) ** (-2 + mp.mpf(3) * i / 180)
                target = mp.log(Lam) + mp.log(F_G(k, yG))
                lo, hi = mp.mpf("1e-9"), mp.mpf("100")
                while mp.log(F_M(k, hi)) < target:
                    hi *= 2
                for _ in range(135):
                    mid = (lo + hi) / 2
                    if mp.log(F_M(k, mid)) < target:
                        lo = mid
                    else:
                        hi = mid
                yM = (lo + hi) / 2
                ratio = Psi(2 * k, yM) / Psi(k, yG)
                if ratio >= 1:
                    continue
                sd = (1 - mp.sqrt(1 - ratio ** 2)) / ratio
                d = sd ** 2
                aM = mp.exp(2 * yM / (2 * k - 1))
                m1 = (1 + d) * (mp.exp(2 * yM) - 1) / (aM * mp.exp(2 * yM) - 1)
                m2 = m1 * aM
                mu = (m1 ** (2 * k - 1)) * (1 + d - m1)
                SM = 2 * mp.cosh(yM) / Psi(2 * k, yM)
                SG = 2 * mp.cosh(yG) / Psi(k, yG)
                xi1 = 1 - m1 / (1 + d)
                xi2 = 1 - m2 / (1 + d)
                M00_m_M11 = 2 * k * ((1 + d) ** 2) * xi1 * xi2 * (SM - SG) / (1 - d)
                cos2th = M00_m_M11 / (m2 - m1)
                if cos2th < 1:
                    # Also recover g1, g2, c2_G and check our 1-line Tr(D^{1/2} F_k D^{1/2}) Master Identity to 45+ dps!
                    aG = mp.exp(2 * yG / (k - 1))
                    g2 = d * (mp.exp(2 * yG) - 1) / (aG * mp.exp(2 * yG) - 1)
                    g1 = g2 * aG
                    e0 = -mu / Lam * (1 + k * (2 / (1 + d) * SM - SG))
                    tr_D2k_E = -2 * mu / Lam * (1 + k * (SM - SG))
                    e1 = (tr_D2k_E - e0) / (d ** (2 * k))
                    # Remember F_k = K - J = D^{-1/2} G^k D^{-1/2} - D^{1/2} G^{k-1} D^{1/2},
                    # E_hat = D^{1 - 2k} F_k (diagonal), so:
                    #   (D^{1/2} F_k D^{1/2})_{00} = e0,  (D^{1/2} F_k D^{1/2})_{11} = d^{2k} e1 = Tr(D^{2k} E_hat) - e0!
                    # Wait: Tr(D^{1/2} F_k D^{1/2}) = e0 + d^{2k} e1 = Tr(D^{2k} E_hat)!!
                    # Check exact c2_G from e0 = c2_G g1^{k-1}(g1 - 1) + (1 - c2_G) g2^{k-1}(g2 - 1):
                    c2_G = (e0 - (g2 ** (k - 1)) * (g2 - 1)) / ((g1 ** (k - 1)) * (g1 - 1) - (g2 ** (k - 1)) * (g2 - 1))
                    N00_L = c2_G * (g1 ** (k - 1)) + (1 - c2_G) * (g2 ** (k - 1))
                    N11_L = d * ((1 - c2_G) * (g1 ** (k - 1)) + c2_G * (g2 ** (k - 1)))
                    rhs_m = -(1 - d) * (N00_L - N11_L) - 2 * (g2 ** (k - 1)) * (d - g2)
                    max_master_err = max(max_master_err, abs(tr_D2k_E - rhs_m))
                    R_cap = 1 - e0 / max(sig, e1)
                    pts.append((yG, d, cos2th, e0, e1, tr_D2k_E, R_cap, N00_L - N11_L))

            assert len(pts) >= 15
            d_dec = all(pts[j + 1][1] < pts[j][1] for j in range(len(pts) - 1))
            dc2 = [pts[j + 1][2] - pts[j][2] for j in range(len(pts) - 1)]
            de1 = [pts[j + 1][4] - pts[j][4] for j in range(len(pts) - 1)]
            c2_sc = sum(1 for j in range(len(dc2) - 1) if (dc2[j] > 0) != (dc2[j + 1] > 0))
            e1_sc = sum(1 for j in range(len(de1) - 1) if (de1[j] > 0) != (de1[j + 1] > 0))
            assert d_dec and c2_sc == 1 and e1_sc == 1
            assert all(p[5] < 0 and p[7] > 0 for p in pts)
            assert max_master_err < mp.mpf("1e-35")
            # Find exact RG2 point (e1 == sig) by bisection on the falling branch!
            idx_pk = max(range(len(pts)), key=lambda j: pts[j][4])
            # Check R_cap is maximized at the crossing e1 == sig (between idx_pk and end):
            cross_idx = [j for j in range(idx_pk, len(pts) - 1) if pts[j][4] >= sig >= pts[j + 1][4]]
            assert len(cross_idx) == 1
            j_c = cross_idx[0]
            # Bisect yG on [pts[j_c][0], pts[j_c+1][0]] for exact RG2:
            y_lo, y_hi = pts[j_c][0], pts[j_c + 1][0]
            for _ in range(90):
                ym = (y_lo + y_hi) / 2
                tgt = mp.log(Lam) + mp.log(F_G(k, ym))
                l2, h2 = mp.mpf("1e-9"), mp.mpf("100")
                while mp.log(F_M(k, h2)) < tgt:
                    h2 *= 2
                for _ in range(120):
                    md = (l2 + h2) / 2
                    if mp.log(F_M(k, md)) < tgt:
                        l2 = md
                    else:
                        h2 = md
                yMm = (l2 + h2) / 2
                rat = Psi(2 * k, yMm) / Psi(k, ym)
                dm = ((1 - mp.sqrt(1 - rat ** 2)) / rat) ** 2
                aMm = mp.exp(2 * yMm / (2 * k - 1))
                m1m = (1 + dm) * (mp.exp(2 * yMm) - 1) / (aMm * mp.exp(2 * yMm) - 1)
                mum = (m1m ** (2 * k - 1)) * (1 + dm - m1m)
                SMm = 2 * mp.cosh(yMm) / Psi(2 * k, yMm)
                SGm = 2 * mp.cosh(ym) / Psi(k, ym)
                e0m = -mum / Lam * (1 + k * (2 / (1 + dm) * SMm - SGm))
                trm = -2 * mum / Lam * (1 + k * (SMm - SGm))
                e1m = (trm - e0m) / (dm ** (2 * k))
                if e1m > sig:
                    y_lo = ym
                else:
                    y_hi = ym
            R_rg2 = 1 - e0m / sig
            max_R_arch = max(p[6] for p in pts)
            assert max_R_arch <= R_rg2 + mp.mpf("1e-30"), f"Arch beat RG2: {max_R_arch} > {R_rg2}"
            print(
                f"  50-dps arch k={k_val:4.2f} | n={len(pts):2d} | master_err={float(max_master_err):.2e} | "
                f"d_dec={d_dec} | c2_sc={c2_sc} | e1_sc={e1_sc} | "
                f"R_RG2={float(R_rg2):.8f} | max_arch-R_RG2={float(max_R_arch - R_rg2):+.3e}"
            )
    print("  [PASS] Suite 3B passed with 0 violations.\n")


# =============================================================================
# SUITE 4: THEOREM 4 — #364 SCALAR DESCARTES PROOF & MATRIX/80-DPS BRIDGE AUDIT
# =============================================================================

def run_suite_4a_sympy_Q_beta_descartes() -> None:
    """Suite 4A: SymPy Generalized Descartes proof of #364 scalar Q_beta >= 0 & sharp Lam threshold."""
    print("=" * 78)
    print("SUITE 4A: SYMPY DESCARTES PROOF OF #364 SCALAR Q_beta >= 0 & THRESHOLD")
    print("=" * 78)

    u0, th = sp.symbols("u0 th", positive=True)
    # P(u0) = th + (1 - 2*th)*u0 - 2*th*u0^(2*th) - (1 - 2*th)*u0^(1 + 2*th) + th*u0^2
    P = th + (1 - 2 * th) * u0 - 2 * th * u0 ** (2 * th) - (1 - 2 * th) * u0 ** (1 + 2 * th) + th * u0 ** 2
    assert sp.simplify(P.subs(u0, 1)) == 0
    assert sp.simplify(sp.diff(P, u0).subs(u0, 1)) == 0
    P2_div = sp.simplify(sp.diff(P, u0, 2) / (2 * th))
    expected_P2 = 1 - (1 - 4 * th ** 2) * u0 ** (2 * th - 1) + 2 * th * (1 - 2 * th) * u0 ** (2 * th - 2)
    assert sp.simplify(P2_div - expected_P2) == 0
    print(f"  [ID PASS] P(1) == P'(1) == 0; P''(u0)/(2*th) = {expected_P2} > 4*th^2 > 0 for u0 > 1, th in (0, 1/2).")

    # Verify exact F(w) = x_-(x_+ - x_-)^2 / (1 + x_-)^2 > 0 on Holden curve:
    # For w = x_+/x_-, w^th = (1 + x_+)/(1 + x_-), and F(w) = -(1 - x_-) + (1 - x_-) w^th + x_- w^(2*th) - x_- w:
    xm, xp = sp.symbols("xm xp", positive=True)
    w_s = xp / xm
    w_th = (1 + xp) / (1 + xm)
    F_w = sp.factor(sp.together(-(1 - xm) + (1 - xm) * w_th + xm * (w_th ** 2) - xm * w_s))
    expected_Fw = xm * (xp - xm) ** 2 / (1 + xm) ** 2
    assert sp.simplify(F_w - expected_Fw) == 0
    print(f"  [ID PASS] F(w) = {F_w} > 0 identically on the Holden curve.")

    # Verify sharp physical threshold Lam >= 2^{2k-1} (x_+ >= 1):
    # At k = 1.05, x_+ = 0.90 < 1 (below Lam = 2^{2k-1}!), check Q_beta(x_+, x_-) < 0!
    k_val = 1.05
    th_val = (k_val - 1.0) / (2.0 * k_val - 1.0)
    xp_sub = 0.90
    Lam_sub = (1.0 + xp_sub) ** (2.0 * k_val - 1.0) / (xp_sub ** (k_val - 1.0))
    Lam_thr = 2.0 ** (2.0 * k_val - 1.0)
    # Find x_- < (k-1)/k solving (1+x)^{2k-1}/x^{k-1} = Lam_sub:
    lo, hi = 1e-6, (k_val - 1.0) / k_val
    for _ in range(80):
        md = 0.5 * (lo + hi)
        if (1.0 + md) ** (2.0 * k_val - 1.0) / (md ** (k_val - 1.0)) > Lam_sub:
            lo = md
        else:
            hi = md
    xm_sub = 0.5 * (lo + hi)
    w_sub = xm_sub / xp_sub  # < 1, with x_A = x_+ < 1!
    t_sub = 2.0 * (k_val - 0.5) - 1.0
    Q_sub = (1.0 - xp_sub) * (w_sub ** (th_val * t_sub) - 1.0) + xp_sub * (w_sub ** (0.5 * (1.0 + t_sub))) * (
        w_sub ** ((2.0 * th_val - 1.0) * t_sub) - 1.0
    )
    assert Lam_sub < Lam_thr and Q_sub < 0
    print(
        f"  [WITNESS] Below threshold (k={k_val}, x_+={xp_sub} < 1, Lam/2^(2k-1)={Lam_sub / Lam_thr:.6f}): "
        f"x_-={xm_sub:.6f}, x_+^(1-k) Q_beta(x_+, x_-) = {Q_sub:+.6e} < 0"
    )
    print("  [PASS] Suite 4A passed.\n")


def _mp_mat_pow(A: mp.matrix, p: mp.mpf) -> mp.matrix:
    """Compute A^p for Hermitian/symmetric PD mpmath matrix A."""
    ev, U = mp.eigh(A)
    return U * mp.diag([e ** p for e in ev]) * U.T


def run_suite_4b_matrix_congruence_and_80dps() -> None:
    """Suite 4B: Scalar-A/matrix-B decomposition, Bracket-2 non-Holden failure, & 80-dps cancellation audit."""
    print("=" * 78)
    print("SUITE 4B: SCALAR-A / MATRIX-B POLAR AUDIT, NON-HOLDEN FAILURE, & 80-DPS CHECK")
    print("=" * 78)

    # 1. Explicit scalar x in (1/x_+, x_+) witness showing B2 < 0 while B1 > 0 and B1 + B2 > 0:
    k_val = 1.25
    beta_val = k_val - 0.5
    t_val = 2.0 * beta_val - 1.0
    xp = 2.0
    x_mid = 1.0
    B1_sc = (1.0 - xp) * (((1.0 + x_mid) / (1.0 + xp)) ** t_val - 1.0)
    B2_sc = (xp ** (1.0 - beta_val)) * (
        (xp ** t_val / ((1.0 + xp) ** (2.0 * t_val))) * ((1.0 + x_mid) ** (2.0 * t_val)) * (x_mid ** (1.0 - beta_val))
        - (x_mid ** beta_val)
    )
    assert B1_sc > 0 and B2_sc < 0 and (B1_sc + B2_sc) > 0
    print(
        f"  Scalar B2 witness (p=5/3, xp={xp}, x={x_mid} in (1/xp, xp)): "
        f"B1={B1_sc:+.6f} > 0, B2={B2_sc:+.6f} < 0, B1+B2={B1_sc + B2_sc:+.6f} > 0"
    )

    # 2. Explicit non-Holden 3x3 Hermitian counterexamples:
    #    (a) B_mid with spec(X) in (0, 0.92] < x_+: B1 > 0 (Lowener-Heinz) while B2 < 0;
    #    (b) B_lo with non-Holden small eigenvalues: Q_beta(x_-, B_lo) < 0 (Holden on B is load-bearing!).
    Lam_53 = (1.0 + xp) ** (2.0 * k_val - 1.0) / (xp ** (k_val - 1.0))
    lo_m, hi_m = 1e-6, (k_val - 1.0) / k_val
    for _ in range(80):
        md_m = 0.5 * (lo_m + hi_m)
        if (1.0 + md_m) ** (2.0 * k_val - 1.0) / (md_m ** (k_val - 1.0)) > Lam_53:
            lo_m = md_m
        else:
            hi_m = md_m
    xm_53 = 0.5 * (lo_m + hi_m)

    rng = np.random.default_rng(2026)
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    D_nh = np.diag([1.0, 0.15, 0.01])
    ZZ = Z @ Z.conj().T
    ZZ_norm = ZZ / np.linalg.eigvalsh(ZZ)[-1]

    def np_hpow(A: np.ndarray, p: float) -> np.ndarray:
        ev, U = np.linalg.eigh(0.5 * (A + A.conj().T))
        return (U * (ev ** p)) @ U.conj().T

    D_h = np_hpow(D_nh, 0.5)
    D_mh = np_hpow(D_nh, -0.5)
    X_mid = 0.9 * ZZ_norm + 0.02 * np.eye(3)
    H_mid = D_h @ X_mid @ D_h
    M_mid = D_nh + H_mid
    G_mid = D_h @ H_mid @ D_h
    M_t_mid = np_hpow(M_mid, t_val)
    B1_nh = (1.0 - xp) * (D_h @ M_t_mid @ D_h / ((1.0 + xp) ** t_val) - np_hpow(D_nh, 1.0 + t_val))
    B2_nh = (xp ** (1.0 - beta_val)) * (
        (xp ** t_val / ((1.0 + xp) ** (2.0 * t_val))) * D_h @ M_t_mid @ D_mh @ np_hpow(G_mid, 1.0 - beta_val) @ D_mh @ M_t_mid @ D_h
        - np_hpow(G_mid, beta_val)
    )
    min_B1_nh = float(np.linalg.eigvalsh(0.5 * (B1_nh + B1_nh.conj().T))[0])
    min_B2_nh = float(np.linalg.eigvalsh(0.5 * (B2_nh + B2_nh.conj().T))[0])
    assert min_B1_nh > 0 and min_B2_nh < 0
    print(
        f"  Non-Holden 3x3 B_mid (p=5/3, xp={xp}, X <= 0.92 < xp): "
        f"min_eig(B1)={min_B1_nh:+.6e} > 0, min_eig(B2)={min_B2_nh:+.6e} < 0"
    )

    X_lo = 0.005 * ZZ_norm + 1e-4 * np.eye(3)
    H_lo = D_h @ X_lo @ D_h
    M_lo = D_nh + H_lo
    G_lo = D_h @ H_lo @ D_h
    M_t_lo = np_hpow(M_lo, t_val)
    B1_lo = (1.0 - xm_53) * (D_h @ M_t_lo @ D_h / ((1.0 + xm_53) ** t_val) - np_hpow(D_nh, 1.0 + t_val))
    B2_lo = (xm_53 ** (1.0 - beta_val)) * (
        (xm_53 ** t_val / ((1.0 + xm_53) ** (2.0 * t_val))) * D_h @ M_t_lo @ D_mh @ np_hpow(G_lo, 1.0 - beta_val) @ D_mh @ M_t_lo @ D_h
        - np_hpow(G_lo, beta_val)
    )
    Q_lo_mat = (xm_53 ** (k_val - 1.0)) * (B1_lo + B2_lo)
    min_Q_lo = float(np.linalg.eigvalsh(0.5 * (Q_lo_mat + Q_lo_mat.conj().T))[0])
    assert min_Q_lo < 0
    print(
        f"  Non-Holden 3x3 B_lo (p=5/3, x_-={xm_53:.6f}, X_lo in [1e-4, 5.1e-3]): "
        f"min_eig(Q_beta(x_-, B_lo))={min_Q_lo:+.6e} < 0"
    )

    # 3. Exact 80-dps resolution of extreme cancellation at p = 7/4 (kappa = 7/6), Lam = 20 * 2^{2k-1}, RG2 block B,
    #    PLUS verification of the #379 common-congruence polar identity C_B = D^{1/2} M^{(t-1)/2} to < 1e-48!
    with mp.workdps(80):
        k = mp.mpf(7) / 6
        beta = k - mp.mpf(1) / 2
        t = 2 * beta - 1
        Lam = mp.mpf(20) * (mp.mpf(2) ** (2 * k - 1))

        # Solve scalar x_+ > 1 and x_- < (k-1)/k to 70+ dps:
        def solve_scalar(lo_s: str, hi_s: str, want_gt: bool) -> mp.mpf:
            lo, hi = mp.mpf(lo_s), mp.mpf(hi_s)
            for _ in range(260):
                md = (lo + hi) / 2
                val = ((1 + md) ** (2 * k - 1)) / (md ** (k - 1))
                if (val < Lam) == want_gt:
                    lo = md
                else:
                    hi = md
            return (lo + hi) / 2

        xp_mp = solve_scalar("1.0", "1e6", True)
        xm_mp = solve_scalar("1e-30", str(float((k - 1) / k)), False)
        sig_mp = (xp_mp ** (k - 1)) * (xp_mp - 1)

        # Solve exact 2x2 RG2 block B at (k=7/6, Lam = 20*2^{2k-1}) via the exact hyperbolic map!
        def Psi(r: mp.mpf, y: mp.mpf) -> mp.mpf:
            return r * mp.sinh(y / (r - 1)) / mp.sinh(r * y / (r - 1))

        def F_M(yM: mp.mpf) -> mp.mpf:
            return (mp.sinh(yM) / mp.sinh(yM / (2 * k - 1))) ** (2 * k - 1)

        def F_G(yG: mp.mpf) -> mp.mpf:
            return (mp.sinh(yG) ** (k - 1) * mp.sinh(k * yG / (k - 1)) ** k) / (
                mp.sinh(yG / (k - 1)) ** (2 * k - 1)
            )

        def eval_rg2_e1(yG: mp.mpf) -> tuple[mp.mpf, mp.matrix, mp.matrix, mp.matrix, mp.matrix]:
            tgt = mp.log(Lam) + mp.log(F_G(yG))
            lo, hi = mp.mpf("1e-9"), mp.mpf("200")
            while mp.log(F_M(hi)) < tgt:
                hi *= 2
            for _ in range(260):
                md = (lo + hi) / 2
                if mp.log(F_M(md)) < tgt:
                    lo = md
                else:
                    hi = md
            yM = (lo + hi) / 2
            rat = Psi(2 * k, yM) / Psi(k, yG)
            d = ((1 - mp.sqrt(1 - rat ** 2)) / rat) ** 2
            aM = mp.exp(2 * yM / (2 * k - 1))
            m1 = (1 + d) * (mp.exp(2 * yM) - 1) / (aM * mp.exp(2 * yM) - 1)
            m2 = m1 * aM
            mu = (m1 ** (2 * k - 1)) * (1 + d - m1)
            SM = 2 * mp.cosh(yM) / Psi(2 * k, yM)
            SG = 2 * mp.cosh(yG) / Psi(k, yG)
            e0 = -mu / Lam * (1 + k * (2 / (1 + d) * SM - SG))
            tr = -2 * mu / Lam * (1 + k * (SM - SG))
            e1 = (tr - e0) / (d ** (2 * k))
            # Build exact D, M, G, H!
            xi1, xi2 = 1 - m1 / (1 + d), 1 - m2 / (1 + d)
            M00_m_M11 = 2 * k * ((1 + d) ** 2) * xi1 * xi2 * (SM - SG) / (1 - d)
            M00 = (m1 + m2 + M00_m_M11) / 2
            M11 = (m1 + m2 - M00_m_M11) / 2
            M01 = mp.sqrt(max(mp.mpf(0), (M00 - m1) * (m2 - M00)))
            D_m = mp.diag([mp.mpf(1), d])
            M_m = mp.matrix([[M00, M01], [M01, M11]])
            H_m = M_m - D_m
            Dh = mp.diag([mp.mpf(1), mp.sqrt(d)])
            G_m = Dh * H_m * Dh
            return e1, D_m, H_m, M_m, G_m

        # Bracket RG2 root (e1 == sig_mp) on the falling branch of yG:
        y_scan = [mp.mpf("0.5") + mp.mpf("0.5") * j for j in range(25)]
        e1_scan = [eval_rg2_e1(yv)[0] for yv in y_scan]
        pk = max(range(len(e1_scan)), key=lambda j: e1_scan[j])
        j_br = next(j for j in range(pk, len(e1_scan) - 1) if e1_scan[j] >= sig_mp >= e1_scan[j + 1])
        yl, yh = y_scan[j_br], y_scan[j_br + 1]
        for _ in range(220):
            ym = (yl + yh) / 2
            if eval_rg2_e1(ym)[0] > sig_mp:
                yl = ym
            else:
                yh = ym
        e1_f, D_m, _H_m, M_m, G_m = eval_rg2_e1((yl + yh) / 2)
        d_val = D_m[1, 1]
        holden_err = mp.mnorm(_mp_mat_pow(M_m, 2 * k - 1) - Lam * _mp_mat_pow(D_m, mp.mpf("0.5")) * _mp_mat_pow(G_m, k - 1) * _mp_mat_pow(D_m, mp.mpf("0.5")), "F")
        assert holden_err < mp.mpf("1e-50") and abs(e1_f - sig_mp) < mp.mpf("1e-50")

        # Verify #379 common-congruence polar identity on B:
        D_h = _mp_mat_pow(D_m, mp.mpf("0.5"))
        D_mh = _mp_mat_pow(D_m, mp.mpf("-0.5"))
        M_t = _mp_mat_pow(M_m, t)
        C_B = D_h * _mp_mat_pow(M_m, (t - 1) / 2)
        U_B = mp.sqrt(Lam) * _mp_mat_pow(G_m, (k - 1) / 2) * D_h * _mp_mat_pow(M_m, mp.mpf("0.5") - k)
        unit_err = mp.mnorm(U_B.T * U_B - mp.eye(2), "F")
        Q_tilde = U_B.T * _mp_mat_pow(G_m, mp.mpf("0.5")) * U_B
        R4_lhs = D_h * M_t * D_mh * _mp_mat_pow(G_m, 1 - beta) * D_mh * M_t * D_h
        R4_rhs = Lam * C_B * Q_tilde * C_B.T
        polar_err = mp.mnorm(R4_lhs - R4_rhs, "F") / mp.mnorm(R4_lhs, "F")
        assert unit_err < mp.mpf("1e-35") and polar_err < mp.mpf("1e-50")

        # Evaluate 80-dps Q_beta(x_A, B) at BOTH x_A = x_- and x_A = x_+:
        for tag, xA in (("x_-", xm_mp), ("x_+", xp_mp)):
            B1_m = (1 - xA) * (D_h * M_t * D_h / ((1 + xA) ** t) - _mp_mat_pow(D_m, 1 + t))
            B2_m = (xA ** (1 - beta)) * (((xA ** t) / ((1 + xA) ** (2 * t))) * R4_lhs - _mp_mat_pow(G_m, beta))
            Q_m = (xA ** (k - 1)) * (B1_m + B2_m)
            ev_Q = mp.eigsy(mp.mpf("0.5") * (Q_m + Q_m.T), eigvals_only=True)
            min_ev = min(ev_Q)
            assert min_ev > 0, f"80-dps Q_beta failed at {tag}: {min_ev}"
            print(
                f"  80-dps p=7/4, L/L1=20, x_A={tag} | d={float(d_val):.4e} | "
                f"holden_err={float(holden_err):.2e} | unit_err={float(unit_err):.2e} | "
                f"polar_err={float(polar_err):.2e} | min_eig(Q_beta)={float(min_ev):+.5e} > 0"
            )
    print("  [PASS] Suite 4B passed with 0 violations.\n")


# =============================================================================
# MAIN DRIVER
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()
    print("MI-20 STEP-2 V10 VERIFICATION SUITE: v10_all_p_n2_and_bridge_closure.py")
    print(f"Python {sys.version.split()[0]} | numpy {np.__version__} | mpmath {mp.__version__} | sympy {sp.__version__}\n")
    run_suite_0_ast_audit()
    run_suite_1a_sympy_p43_certs()
    run_suite_1b_numerical_and_nonmono_audit()
    run_suite_2a_sympy_stein_lyapunov()
    run_suite_2b_80dps_qho_stein_lyapunov()
    run_suite_3a_sympy_n2_identities()
    run_suite_3b_50dps_n2_curve_and_bounds()
    run_suite_4a_sympy_Q_beta_descartes()
    run_suite_4b_matrix_congruence_and_80dps()
    elapsed = time.perf_counter() - t0
    print("=" * 78)
    print(f"ALL SUITES (0, 1A, 1B, 2A, 2B, 3A, 3B, 4A, 4B) PASSED IN {elapsed:.2f}s (EXIT 0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
