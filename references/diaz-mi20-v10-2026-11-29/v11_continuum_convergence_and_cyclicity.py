#!/usr/bin/env python3
"""
MI-20 V11 (bridge-auditor): Unconditional all-p in [4/3, 2) e_0-cyclicity, companion-pencil
(B1) / delta -> 0 normality, and S_{2k}(l^2) continuum compactness bridge.

Self-contained verification engine (stdlib + numpy + scipy only), matching Theorems 1-4 of
v11_continuum_convergence_and_cyclicity.md one-to-one:
  Suite 0: AST / SHA-256 hygiene self-audit (unused imports, locals, parameters, forbidden refs).
  Suite 1: Thm 1  All-1<p<2 strict spectral enclosure (Holden only, complex 3x3 + Furuta cubic
                  bound on Regime III + reducible saturation witness); exact Q_r & X_r weight
                  identities; unconditional full e_0-cyclicity of BOTH Q_r & X_r on p in [4/3, 2).
  Suite 2: Thm 2  Unconditional J_D > 0 (Regime I), J_P > 0 (Regime II), complex congruence,
                  strict invertibility K_op(t) > 0 on ALL [0, t_+], unconditional e_0-eigenvector
                  zero-gap identity & Exact Spectral Sum Rule for BOTH Dual and Primal.
  Suite 3: Thm 3  Universal 2r x 2r companion pencils T_pen^(D), T_pen^(P), exact monic degree-
                  (2r,2r) rational formula, exact double zeros + h''(t_k), zero real poles in
                  (-inf, t_+], complex-pole pairing law, Moore-Osgood delta -> 0 resolvent bound,
                  and deterministic 2x2 non-Holden K_op(t_+) negative witness.
  Suite 4: Thm 4  Universal right-edge operator bounds K_op(t_+) <= t_+(x_+^a I - Y/Z), exact
                  rational collapses at p in {3/2, 4/3}, universal Tr(D_r^{2k-1}) spectral-integral
                  bounds & unconditional Tr(D_r^{2k-1}) <= x_+/(x_+ - 1) at p in {3/2, 4/3},
                  stabilization / right-edge coercivity decay table, and non-Holden bridge witness.
Writes nothing; touches no frozen or peer file.
"""

import ast
import hashlib
import math
import os
import time

import numpy as np
from scipy.linalg import eig, eigh, expm, logm
from scipy.optimize import brentq, least_squares

P_LIST = (7.0 / 4.0, 5.0 / 3.0, 1.5, 7.0 / 5.0, 4.0 / 3.0, 5.0 / 4.0)
P_NAME = {
    7.0 / 4.0: "7/4",
    5.0 / 3.0: "5/3",
    1.5: "3/2",
    7.0 / 5.0: "7/5",
    4.0 / 3.0: "4/3",
    5.0 / 4.0: "5/4",
}
R_LIST = (2, 3, 4, 5)


# ==============================================================================
# SECTION 0: SELF-CONTAINED HOLDEN / RG INFRASTRUCTURE
# ==============================================================================

def herm(A):
    """Hermitian part."""
    return 0.5 * (A + A.conj().T)


def mpow(A, power):
    """Hermitian PD matrix power via spectral decomposition."""
    w, U = eigh(herm(A))
    return (U * (np.maximum(w, 1e-300) ** power)) @ U.conj().T


def kappa_of(p_val):
    """kappa = p / (2(p - 1))."""
    return p_val / (2.0 * (p_val - 1.0))


def scalar_roots(Lam, kap):
    """(x_-, x_+, sigma_+) for (1 + x)^(2k-1) = Lam x^(k-1)."""
    x0 = (kap - 1.0) / kap
    f = lambda x: (1.0 + x) ** (2.0 * kap - 1.0) - Lam * x ** (kap - 1.0)
    lo = 1e-15
    while f(lo) <= 0.0:
        lo *= 0.1
    xm = brentq(f, lo, x0, xtol=1e-15, rtol=1e-15)
    hi = max(2.0, 2.0 * Lam ** (1.0 / kap))
    while f(hi) <= 0.0:
        hi *= 2.0
    xp = brentq(f, x0, hi, xtol=1e-15, rtol=1e-15)
    return float(xm), float(xp), float(xp ** kap - xp ** (kap - 1.0))


def lam_1x1(kap, m_val):
    """1x1 critical Lambda with c_1 = (m/(m-1)) sigma_+."""
    L0 = 2.0 ** (2.0 * kap - 1.0)

    def g(Lam):
        xm, _, s_p = scalar_roots(Lam, kap)
        return (s_p - (xm ** kap - xm ** (kap - 1.0))) - (m_val / (m_val - 1.0)) * s_p

    hi = 1.5 * L0
    while g(hi) > 0.0:
        hi = L0 + 2.5 * (hi - L0)
    return float(brentq(g, L0 * (1.0 + 1e-12), hi, xtol=1e-14, rtol=1e-14))


def p32_anchors(r_max):
    """Irreducible p = 3/2, m = 2 RG blocks r = 2..r_max in Q-coordinates (H = Q D Q)."""
    Lam1 = lam_1x1(1.5, 2.0)
    xm1, _, _ = scalar_roots(Lam1, 1.5)

    def solve(rk, L_in, d_in, Q_in):
        iu = np.triu_indices(rk)
        z0 = np.concatenate([[L_in], np.log(d_in[1:]), Q_in[iu]])

        def unpack(z):
            dd = np.concatenate([[1.0], np.exp(z[1:rk])])
            QQ = np.zeros((rk, rk))
            QQ[iu] = z[rk:]
            QQ = QQ + QQ.T - np.diag(np.diag(QQ))
            return float(z[0]), dd, QQ

        def res(z):
            L, dd, QQ = unpack(z)
            if L <= 4.0 + 1e-10:
                return np.full(2 * len(iu[0]), 1e6)
            _, _, s_p = scalar_roots(L, 1.5)
            Dm = np.diag(dd)
            Hm = QQ @ Dm @ QQ
            R1 = (Dm + Hm) @ (Dm + Hm) - L * Dm @ QQ @ Dm
            R2 = QQ @ Dm @ QQ @ Dm @ QQ - Dm @ QQ @ Dm - np.diag(np.concatenate([[-s_p], s_p * dd[1:] ** 2]))
            wt = 1.0 / np.outer(dd, dd)
            return np.concatenate([(R1 * wt)[iu], (R2 * wt)[iu]])

        sol = least_squares(res, z0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000)
        assert float(np.linalg.norm(sol.fun)) < 1e-12
        return unpack(sol.x)

    out = {}
    Lam, ds, Q = solve(2, Lam1 + 5e-4, np.array([1.0, 0.075]), np.array([[math.sqrt(xm1), -0.15], [-0.15, 0.50]]))
    for rk in range(2, r_max + 1):
        if rk > 2:
            ratio = ds[-1] / ds[-2]
            ds_n = np.concatenate([ds, [ds[-1] * max(0.15, 0.9 * ratio)]])
            Q_n = np.zeros((rk, rk))
            Q_n[:rk - 1, :rk - 1] = Q
            _, xp_c, _ = scalar_roots(Lam, 1.5)
            Q_n[rk - 1, rk - 1] = min(0.97 * math.sqrt(xp_c), Q[-1, -1] + 0.12)
            Q_n[:rk - 1, rk - 1] = -0.015 * (0.35 ** np.arange(rk - 1)[::-1])
            Q_n[rk - 1, :rk - 1] = Q_n[:rk - 1, rk - 1]
            Lam, ds, Q = solve(rk, Lam, ds_n, Q_n)
        Hm = Q @ np.diag(ds) @ Q
        out[rk] = (Lam, ds.copy(), herm((ds ** -0.5)[:, None] * Hm * (ds ** -0.5)[None, :]))
    return out


def rg_step(p_val, m_val, r, Lam_in, d_in, X_in):
    """Polish a real symmetric rank-r RG block at (p, m) in log-X coordinates."""
    kap = kappa_of(p_val)
    iu = np.triu_indices(r)
    wX, VX = eigh(herm(X_in))
    S0 = (VX * np.log(np.maximum(wX, 1e-14))) @ VX.T
    L0 = 2.0 ** (2.0 * kap - 1.0)
    z0 = np.concatenate([[math.log(max(Lam_in - L0, 1e-9))], np.log(d_in[1:]), S0[iu]])

    def unpack(z):
        S = np.zeros((r, r))
        S[iu] = z[r:]
        S = S + S.T - np.diag(np.diag(S))
        return L0 + math.exp(z[0]), np.concatenate([[1.0], np.exp(z[1:r])]), S

    def res(z):
        Lam, d, S = unpack(z)
        sd = np.sqrt(d)
        Hm = (sd[:, None] * expm(S)) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        wM, VM = eigh(herm(np.diag(d) + Hm))
        wG, VG = eigh(herm(Gm))
        Gk1 = (VG * wG ** (kap - 1.0)) @ VG.T
        Rh = (VM * wM ** (2.0 * kap - 1.0)) @ VM.T - Lam * (sd[:, None] * Gk1) * sd[None, :]
        E = (VG * wG ** kap) @ VG.T - np.diag(d) @ Gk1 @ np.diag(d)
        Eh = (d ** -kap)[:, None] * E * (d ** -kap)[None, :]
        _, _, s_p = scalar_roots(Lam, kap)
        et = np.full(r, s_p)
        et[0] = -s_p / (m_val - 1.0)
        wh = 1.0 / np.outer(d ** (kap - 0.5), d ** (kap - 0.5))
        return np.concatenate([(Rh * wh)[iu], (Eh - np.diag(et))[iu]])

    sol = least_squares(res, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
    Lam, d, S = unpack(sol.x)
    return Lam, d, herm(expm(S)), float(np.linalg.norm(sol.fun))


def rg_block(p_val, m_val, r, anchors):
    """Continuation (m at p = 3/2, then kappa) from the p = 3/2, m = 2 anchor."""
    for refine in (1, 2, 4):
        try:
            Lc, dc, Xc = anchors[r][0], anchors[r][1].copy(), anchors[r][2].copy()
            if abs(m_val - 2.0) > 1e-12:
                n_m = refine * max(4, int(math.ceil(abs(math.log(m_val / 2.0)) * 5.0)))
                for s in range(1, n_m + 1):
                    Lc, dc, Xc, err = rg_step(1.5, 2.0 * (m_val / 2.0) ** (s / n_m), r, Lc, dc, Xc)
                    assert err < 1e-10
            kap_t = kappa_of(p_val)
            if abs(kap_t - 1.5) > 1e-12:
                n_p = refine * max(6, int(math.ceil(abs(kap_t - 1.5) * 16.0)))
                kap_prev = 1.5
                for s in range(1, n_p + 1):
                    kap_c = 1.5 + (kap_t - 1.5) * (s / n_p)
                    Lc, dc, Xc, err = rg_step(
                        2.0 * kap_c / (2.0 * kap_c - 1.0),
                        m_val,
                        r,
                        Lc * 2.0 ** (2.0 * (kap_c - kap_prev)),
                        dc,
                        Xc,
                    )
                    assert err < 1e-10
                    kap_prev = kap_c
            Lc, dc, Xc, err = rg_step(p_val, m_val, r, Lc, dc, Xc)
            assert err < 1e-9
            return Lc, dc, Xc
        except AssertionError:
            continue
    raise AssertionError(f"RG continuation failed at p={p_val}, m={m_val}, r={r}")


def block_data(p_val, Lam, d, X):
    """All derived operators of a block (D = diag(d), X)."""
    kap = kappa_of(p_val)
    sd = np.sqrt(d)
    H = (sd[:, None] * X) * sd[None, :]
    G = (sd[:, None] * H) * sd[None, :]
    M = np.diag(d).astype(H.dtype) + H
    xm, xp, s_p = scalar_roots(Lam, kap)
    Q = (d ** -0.5)[:, None] * mpow(G, 0.5) * (d ** -0.5)[None, :]
    E = mpow(G, kap) - np.diag(d) @ mpow(G, kap - 1.0) @ np.diag(d)
    return {
        "kap": kap,
        "d": d,
        "X": X,
        "H": H,
        "G": G,
        "M": M,
        "Q": Q,
        "E": E,
        "Lam": Lam,
        "xm": xm,
        "xp": xp,
        "sp": s_p,
    }


def holden_residual(B):
    """Equilibrated Holden residual."""
    kap, d = B["kap"], B["d"]
    sd = np.sqrt(d)
    R = mpow(B["M"], 2.0 * kap - 1.0) - B["Lam"] * (sd[:, None] * mpow(B["G"], kap - 1.0)) * sd[None, :]
    w = d ** (0.5 - kap)
    return float(np.linalg.norm((w[:, None] * R) * w[None, :]))


def charge_c(B):
    """c from E = sigma_+ D^{2k} - c e0 e0^* (read off the (0,0) entry)."""
    return float(B["sp"] - B["E"][0, 0].real)


def complex_holden(d, X_init, Lam, kap, max_nfev=400):
    """Complex Hermitian Holden block at fixed D = diag(d), parametrized by X = expm(S)."""
    n = len(d)
    sd = np.sqrt(d)
    w = d ** (0.5 - kap)

    def unpack(vv):
        Sm = np.zeros((n, n), dtype=complex)
        idx = 0
        for i in range(n):
            Sm[i, i] = vv[idx]
            idx += 1
        for i in range(n):
            for j in range(i + 1, n):
                Sm[i, j] = vv[idx] + 1j * vv[idx + 1]
                Sm[j, i] = vv[idx] - 1j * vv[idx + 1]
                idx += 2
        return Sm

    def pack(Sm):
        out = [Sm[i, i].real for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                out += [Sm[i, j].real, Sm[i, j].imag]
        return np.array(out, dtype=float)

    def res(vv):
        Xm = expm(unpack(vv))
        Hm = (sd[:, None] * Xm) * sd[None, :]
        Gm = (sd[:, None] * Hm) * sd[None, :]
        Rr = mpow(np.diag(d) + Hm, 2.0 * kap - 1.0) - Lam * (sd[:, None] * mpow(Gm, kap - 1.0)) * sd[None, :]
        return pack(herm((w[:, None] * Rr) * w[None, :]))

    sol = least_squares(
        res,
        pack(herm(logm(herm(X_init)))),
        method="trf",
        xtol=1e-14,
        ftol=1e-14,
        gtol=1e-14,
        max_nfev=max_nfev,
    )
    return herm(expm(unpack(sol.x)))


# ==============================================================================
# SECTION 1: KERNELS, INNER PENCILS, AND COMPANION PENCILS
# ==============================================================================

def dual_parts(B):
    """Y, P, W_1^{-1} for the Dual kernel."""
    kap, d, G, M = B["kap"], B["d"], B["G"], B["M"]
    Y = (d ** (0.5 - kap))[:, None] * mpow(G, kap - 0.5) * (d ** (0.5 - kap))[None, :]
    P = (d ** (kap - 1.5))[:, None] * mpow(G, 1.5 - kap) * (d ** (kap - 1.5))[None, :]
    W1i = (d ** (kap - 1.0))[:, None] * mpow(M, 2.0 - 2.0 * kap) * (d ** (kap - 1.0))[None, :]
    return Y, P, W1i


def dual_K(B, parts, t, delta=0.0):
    """Dual kernel K~_t(delta) = (sigma_+ + delta) I - t Y + (Lam W_1^{-1} - t P)^{-1}."""
    Y, P, W1i = parts
    n = len(B["d"])
    K0 = (B["sp"] + delta) * np.eye(n) - t * Y + np.linalg.inv(B["Lam"] * W1i - t * P)
    return herm(K0) if np.isreal(t) else K0


def dual_J_AB(B):
    """(A_J, B_J) for J_D(s) = A_J - s B_J."""
    kap, d, G = B["kap"], B["d"], B["G"]
    Gk = mpow(G, 0.5 - kap)
    innerA = mpow(G, -0.5) @ np.diag(d) + mpow(G, 0.5) @ np.diag(1.0 / d)
    AJ = herm((d ** -0.5)[:, None] * (innerA @ Gk) * (d ** -0.5)[None, :])
    BJ = herm((d ** -0.5)[:, None] * Gk * (d ** -0.5)[None, :])
    return AJ, BJ


def primal_parts(B):
    """Z, T_1, T_2 for the Primal kernel."""
    kap, d, G, M = B["kap"], B["d"], B["G"], B["M"]
    Z = (d ** (1.0 - kap))[:, None] * mpow(G, kap - 1.0) * (d ** (1.0 - kap))[None, :]
    T1 = (d ** (kap - 1.5))[:, None] * mpow(M, 3.0 - 2.0 * kap) * (d ** (kap - 1.5))[None, :]
    T2 = (d ** (kap - 2.0))[:, None] * mpow(G, 2.0 - kap) * (d ** (kap - 2.0))[None, :]
    return Z, T1, T2


def primal_K(B, parts, x, delta=0.0):
    """Primal kernel K_x(delta) = (sigma_+ + delta) I - x Z + g (T_1 - g T_2)^{-1}, g = (1 + x)/Lam."""
    Z, T1, T2 = parts
    n = len(B["d"])
    g = (1.0 + x) / B["Lam"]
    K0 = (B["sp"] + delta) * np.eye(n) - x * Z + g * np.linalg.inv(T1 - g * T2)
    return herm(K0) if np.isreal(x) else K0


def primal_J_AB(B):
    """(A_J, B_J) for J_P(x) = A_J - x B_J."""
    kap, d, G, X = B["kap"], B["d"], B["G"], B["X"]
    n = len(d)
    IX = np.eye(n) + X
    BJ = herm((1.0 / d)[:, None] * mpow(G, 1.0 - kap) * (1.0 / d)[None, :])
    AJ = herm(IX @ mpow(G, -kap) @ IX - BJ)
    return AJ, BJ


def companion_pencil(A_op, AJ, BJ, c):
    """2r x 2r companion pencil T_pen = [[A + c B_J e0 e0^*, B_J A - A_J], [c e0 e0^*, A]]."""
    r = A_op.shape[0]
    e0e0 = np.zeros((r, r), dtype=A_op.dtype)
    e0e0[0, 0] = c
    top = np.hstack([A_op + BJ @ e0e0, BJ @ A_op - AJ])
    bot = np.hstack([e0e0, A_op])
    return np.vstack([top, bot])


# ==============================================================================
# SUITE 0: AST / HYGIENE SELF-AUDIT
# ==============================================================================

def run_suite_0():
    """AST self-audit: unused imports, unused locals, unused params, forbidden references."""
    print("=" * 78)
    print("SUITE 0: AST / HYGIENE SELF-AUDIT")
    print("=" * 78)
    path = os.path.abspath(__file__)
    with open(path, "rb") as fh:
        raw = fh.read()
    src = raw.decode("utf-8")
    tree = ast.parse(src)
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                imported.add((a.asname or a.name).split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            for a in node.names:
                imported.add(a.asname or a.name)
    used_names = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}
    used_attr_roots = {
        n.value.id
        for n in ast.walk(tree)
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name)
    }
    unused_imports = sorted(imported - used_names - used_attr_roots)
    unused_locals = []
    unused_params = []
    for fn in ast.walk(tree):
        if isinstance(fn, (ast.FunctionDef, ast.Lambda)):
            stored, loaded = set(), set()
            for sub in ast.walk(fn):
                if isinstance(sub, ast.Name):
                    (stored if isinstance(sub.ctx, ast.Store) else loaded).add(sub.id)
            for nm in sorted(stored - loaded):
                if not nm.startswith("_"):
                    unused_locals.append(nm)
            params = {a.arg for a in fn.args.args}
            for pm in sorted(params - loaded):
                if not pm.startswith("_"):
                    unused_params.append(pm)
    forbidden_imports = sorted(
        mod for mod in imported if mod.startswith("v1") or mod.startswith("v9") or mod.startswith("v10")
    )
    bad_tok = "Core" + " Rank"
    workspace_refs = src.count(bad_tok)
    n_fn = sum(1 for n in ast.walk(tree) if isinstance(n, ast.FunctionDef))
    n_top = sum(1 for n in tree.body if isinstance(n, ast.FunctionDef))
    print(f"  script_lines      = {len(src.splitlines())}")
    print(f"  script_bytes      = {len(raw)}")
    print(f"  top_functions     = {n_top}")
    print(f"  total_functions   = {n_fn}")
    print(f"  ast_nodes         = {sum(1 for _ in ast.walk(tree))}")
    print(f"  unused_imports    = {len(unused_imports)} {unused_imports}")
    print(f"  unused_locals     = {len(unused_locals)} {unused_locals}")
    print(f"  unused_params     = {len(unused_params)} {unused_params}")
    print(f"  forbidden_imports = {len(forbidden_imports)} {forbidden_imports}")
    print(f"  workspace_refs    = {workspace_refs}")
    print(f"  script_sha256     = {hashlib.sha256(raw).hexdigest()}")
    assert not unused_imports and not unused_locals and not unused_params
    assert not forbidden_imports and workspace_refs == 0
    print("  [PASS] Suite 0.\n")


# ==============================================================================
# SUITE 1: THEOREM 1 -- ALL-1<p<2 STRICT ENCLOSURE & FULL Q/X CYCLICITY
# ==============================================================================

def qx_identity_stats(B, c):
    """Verify exact Q_r & X_r identities and quantitative weight lower bounds."""
    kap, d, xp, s_p, Lam = B["kap"], B["d"], B["xp"], B["sp"], B["Lam"]
    q, U = eigh(herm(B["Q"]))
    x, V = eigh(herm(B["X"]))
    Gk1 = mpow(B["G"], kap - 1.0)
    M2k2 = mpow(B["M"], 2.0 * kap - 2.0)

    q_res, q_rat, mu_min = 0.0, np.inf, np.inf
    for k in range(len(d)):
        u = U[:, k]
        a = np.sqrt(d) * u
        jt = float(np.real(a.conj() @ Gk1 @ a))
        dt = float(np.real(u.conj() @ (d ** (2.0 * kap - 1.0) * u)))
        mu = float(abs(u[0]) ** 2)
        lhs = c * mu
        rhs = s_p * dt - (q[k] ** 2 - 1.0) * jt
        q_res = max(q_res, abs(lhs - rhs) / abs(s_p * dt))
        if kap <= 2.0:
            lb = xp ** (kap - 1.0) * (xp - max(q[k] ** 2, 1.0)) * dt
            q_rat = min(q_rat, lhs / lb)
        elif q[k] <= 1.0:
            q_rat = min(q_rat, lhs / (s_p * dt))
        mu_min = min(mu_min, mu)

    x_res, x_rat, nu_min = 0.0, np.inf, np.inf
    for k in range(len(d)):
        v = V[:, k]
        b = np.sqrt(d) * v
        mt = float(np.real(b.conj() @ M2k2 @ b))
        dt = float(np.real(v.conj() @ (d ** (2.0 * kap - 1.0) * v)))
        nu = float(abs(v[0]) ** 2)
        lhs = Lam * c * nu
        rhs = Lam * s_p * dt - (x[k] ** 2 - 1.0) * mt
        x_res = max(x_res, abs(lhs - rhs) / abs(Lam * s_p * dt))
        if kap <= 2.0:
            lb = ((xp ** 2 - max(x[k] ** 2, 1.0)) / (xp ** 2 - 1.0)) * s_p * dt
            x_rat = min(x_rat, c * nu / lb)
        elif x[k] <= 1.0:
            x_rat = min(x_rat, c * nu / (s_p * dt))
        nu_min = min(nu_min, nu)

    q_gap = float(np.min(np.diff(q))) if len(q) > 1 else np.inf
    x_gap = float(np.min(np.diff(x))) if len(x) > 1 else np.inf
    return {
        "q_res": q_res,
        "x_res": x_res,
        "q_rat": q_rat,
        "x_rat": x_rat,
        "mu_min": mu_min,
        "nu_min": nu_min,
        "q_edge": float(q[-1] / math.sqrt(xp)),
        "x_edge": float(x[-1] / xp),
        "q_gap": q_gap,
        "x_gap": x_gap,
    }


def run_suite_1(blocks):
    """Thm 1: strict enclosure (RG + complex Holden + Furuta cubic + reducible witness) & full Q/X cyclicity."""
    print("=" * 78)
    print("SUITE 1: THM 1 -- STRICT ENCLOSURE & UNCONDITIONAL FULL Q_r / X_r CYCLICITY")
    print("=" * 78)
    print(
        "  p    | r | holden   | Qid_res | Xid_res | min Q_rat | min X_rat | qmax/sq(x+) | xmax/x+  | min mu_k  | min nu_k"
    )
    for p_val in P_LIST:
        for r in R_LIST:
            B, c = blocks[(p_val, r)]
            hres = holden_residual(B)
            st = qx_identity_stats(B, c)
            assert hres < 1e-9 and st["q_res"] < 1e-12 and st["x_res"] < 1e-12
            assert st["q_edge"] < 1.0 and st["x_edge"] < 1.0
            assert st["mu_min"] > 0.0 and st["nu_min"] > 0.0 and st["q_gap"] > 0.0 and st["x_gap"] > 0.0
            assert st["q_rat"] >= 1.0 - 1e-12 and st["x_rat"] >= 1.0 - 1e-12
            print(
                f"  {P_NAME[p_val]:4s} | {r} | {hres:.1e}  | {st['q_res']:.1e} | {st['x_res']:.1e} | "
                f"{st['q_rat']:9.6f} | {st['x_rat']:9.6f} | {st['q_edge']:.6f}    | {st['x_edge']:.6f} | "
                f"{st['mu_min']:.3e} | {st['nu_min']:.3e}"
            )

    # Reducible saturation witness: RG_3 (+) (d_B, x_+ d_B)
    for p_val in (5.0 / 3.0, 4.0 / 3.0):
        B3, c3 = blocks[(p_val, 3)]
        dB = 0.5 * B3["d"][-1]
        d4 = np.concatenate([B3["d"], [dB]])
        X4 = np.zeros((4, 4))
        X4[:3, :3] = B3["X"]
        X4[3, 3] = B3["xp"]
        B4 = block_data(p_val, B3["Lam"], d4, X4)
        q4, U4 = eigh(herm(B4["Q"]))
        x4, V4 = eigh(herm(B4["X"]))
        topQ, topX = U4[:, -1], V4[:, -1]
        e_err = float(
            np.max(
                np.abs(
                    B4["E"]
                    - np.diag(np.concatenate([[B4["sp"] - c3], B4["sp"] * d4[1:] ** (2.0 * B4["kap"])]))
                )
            )
        )
        assert abs(q4[-1] / math.sqrt(B4["xp"]) - 1.0) < 1e-12 and abs(x4[-1] / B4["xp"] - 1.0) < 1e-12
        assert abs(topQ[0]) < 1e-12 and abs(topX[0]) < 1e-12 and e_err < 1e-9
        print(
            f"  [REDUCIBLE WITNESS p={P_NAME[p_val]}] RG3 (+) (d_B, x_+ d_B): "
            f"qmax/sq(x+)={q4[-1] / math.sqrt(B4['xp']):.12f}, xmax/x+={x4[-1] / B4['xp']:.12f}, "
            f"|u0|={abs(topQ[0]):.1e}, |v0|={abs(topX[0]):.1e}, charge_err={e_err:.1e}"
        )

    # Complex 3x3 Hermitian Holden-only blocks (Holden only, non-RG) via log-X perturbations of RG_3
    rng = np.random.default_rng(20261129)
    complex_blocks = {}
    for p_val in (7.0 / 4.0, 1.5, 4.0 / 3.0, 5.0 / 4.0):
        B3, _ = blocks[(p_val, 3)]
        kap, Lam, xp = B3["kap"], B3["Lam"], B3["xp"]
        S3 = herm(logm(herm(B3["X"]))).astype(complex)
        n_ok, w_x, w_q, furuta_min = 0, 0.0, 0.0, np.inf
        saved = None
        for _ in range(12):
            if n_ok >= 6:
                break
            d_pert = B3["d"] * np.exp(rng.normal(0.0, 0.003, size=3))
            d_pert[0] = 1.0
            N0 = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
            X_seed = herm(expm(S3 + 0.003 * (N0 + N0.conj().T)))
            Xc = complex_holden(d_pert, X_seed, Lam, kap)
            ph3 = np.diag([1.0, np.exp(1j * rng.uniform(0.3, 5.8)), np.exp(1j * rng.uniform(0.3, 5.8))])
            Xc = herm(ph3 @ Xc @ ph3.conj().T)
            Bc = block_data(p_val, Lam, d_pert, Xc)
            imag_mag = float(np.max(np.abs(Xc.imag)))
            if holden_residual(Bc) < 1e-10 and min(abs(Xc[0, 1]), abs(Xc[1, 2])) > 1e-5 and imag_mag > 1e-4:
                xmax = float(eigh(herm(Bc["X"]))[0][-1])
                qmax = float(eigh(herm(Bc["Q"]))[0][-1])
                assert xmax < xp and qmax < math.sqrt(xp)
                w_x = max(w_x, xmax / xp)
                w_q = max(w_q, qmax / math.sqrt(xp))
                if kap >= 2.0:
                    rhs_c = (Lam * xmax ** (kap - 1.0)) ** (3.0 / (2.0 * kap - 1.0)) * np.diag(d_pert ** 3)
                    f_eig = float(eigh(herm(rhs_c - mpow(Bc["M"], 3.0)))[0][0])
                    assert f_eig >= -1e-11
                    furuta_min = min(furuta_min, f_eig)
                if saved is None:
                    saved = Bc
                n_ok += 1
        assert n_ok >= 6 and saved is not None
        complex_blocks[p_val] = saved
        extra = f", Furuta cubic min_eig={furuta_min:+.3e}" if kap >= 2.0 else ""
        print(
            f"  [COMPLEX 3x3 HOLDEN p={P_NAME[p_val]}] {n_ok} irred blocks: "
            f"max xmax/x+={w_x:.6f} < 1, max qmax/sq(x+)={w_q:.6f} < 1{extra}"
        )
    print("  [PASS] Suite 1.\n")
    return complex_blocks


# ==============================================================================
# SUITE 2: THEOREM 2 -- UNCONDITIONAL J_D/J_P > 0, K_op > 0, e0-ID, SUM RULE
# ==============================================================================

def run_suite_2(blocks, complex_blocks):
    """Thm 2: unconditional inner floors, complex congruence, 1-square, K_op > 0, e0-id & Sum Rule (Dual & Primal)."""
    print("=" * 78)
    print("SUITE 2: THM 2 -- UNCONDITIONAL J > 0, K_op > 0, e0-ID & SUM RULE (DUAL + PRIMAL)")
    print("=" * 78)

    # Complex Hermitian congruence checks for Dual F_D^{-*} D_D F_D^{-1} = J_D and Primal (U^*)^{-1}(B^{-1}-A_0^{-1})U^{-1} = D_P
    for p_val, mode in ((7.0 / 4.0, "DUAL"), (1.5, "DUAL"), (4.0 / 3.0, "PRI")):
        Bc = complex_blocks[p_val]
        kap, d, G, xp = Bc["kap"], Bc["d"], Bc["G"], Bc["xp"]
        if mode == "DUAL":
            s_test = 0.5 * math.sqrt(xp)
            _, P, W1i = dual_parts(Bc)
            DD = (d ** -kap)[:, None] * (Bc["Lam"] * W1i - s_test * P) * (d ** -kap)[None, :]
            FD = (d ** 0.5)[:, None] * mpow(G, 0.5) * (d ** -1.5)[None, :]
            FDi = np.linalg.inv(FD)
            AJ, BJ = dual_J_AB(Bc)
            JD = AJ - s_test * BJ
            err_c = float(np.max(np.abs(FDi.conj().T @ DD @ FDi - JD))) / float(np.max(np.abs(JD)))
            assert err_c < 1e-11
            print(f"  [COMPLEX CONGRUENCE p={P_NAME[p_val]} DUAL] rel err F_D^(-*) D_D F_D^(-1) == J_D: {err_c:.2e}")
        else:
            x_test = 0.5 * xp
            _, T1, T2 = primal_parts(Bc)
            g = (1.0 + x_test) / Bc["Lam"]
            DP = (1.0 / g) * (d ** -kap)[:, None] * (T1 - g * T2) * (d ** -kap)[None, :]
            IX = np.eye(len(d)) + Bc["X"]
            A0 = IX @ mpow(G, -kap) @ IX
            Bm = (1.0 + x_test) * (1.0 / d)[:, None] * mpow(G, 1.0 - kap) * (1.0 / d)[None, :]
            U = mpow(G, kap) @ np.linalg.inv(IX) - np.diag(d) @ mpow(G, kap - 1.0) @ np.diag(d)
            Ui = np.linalg.inv(U)
            diff_inv = np.linalg.inv(Bm) - np.linalg.inv(A0)
            err_c = float(np.max(np.abs(Ui.conj().T @ diff_inv @ Ui - DP))) / float(np.max(np.abs(DP)))
            assert err_c < 1e-11
            print(f"  [COMPLEX CONGRUENCE p={P_NAME[p_val]} PRI ] rel err U^(-*)(B^-1 - A0^-1)U^-1 == D_P: {err_c:.2e}")

    print(
        "  p    | mode | r | floor_gap | min eig J  | 1sq_res | min K(spec) | min K(t+)  | e0_id_res | sumrule_err"
    )
    configs = [
        (7.0 / 4.0, "DUAL"),
        (5.0 / 3.0, "DUAL"),
        (1.5, "DUAL"),
        (1.5, "PRI"),
        (7.0 / 5.0, "PRI"),
        (4.0 / 3.0, "PRI"),
    ]
    for p_val, mode in configs:
        for r in R_LIST:
            B, c = blocks[(p_val, r)]
            kap, d, xp = B["kap"], B["d"], B["xp"]
            e0 = np.eye(r)[0]
            if mode == "DUAL":
                tp = math.sqrt(xp)
                A_op = B["Q"]
                parts = dual_parts(B)
                _, P, W1i = parts
                floor_gap = float(eigh(herm(B["Lam"] * W1i - tp * P))[0][0]) - xp ** (1.0 - kap)
                AJ, BJ = dual_J_AB(B)
                K_fn = lambda t_val: dual_K(B, parts, t_val)
            else:
                tp = xp
                A_op = B["X"]
                parts = primal_parts(B)
                _, T1, T2 = parts
                gp = (1.0 + xp) / B["Lam"]
                floor_gap = float(eigh(herm(T1 - gp * T2))[0][0]) - (1.0 + xp) ** (2.0 - 2.0 * kap)
                AJ, BJ = primal_J_AB(B)
                K_fn = lambda t_val: primal_K(B, parts, t_val)

            j_min, res1 = np.inf, 0.0
            for t_val in np.linspace(0.0, tp, 21):
                Jt = herm(AJ - t_val * BJ)
                j_min = min(j_min, float(eigh(Jt)[0][0]))
                AmT = A_op - t_val * np.eye(r)
                rhs = (
                    c * np.outer(e0, e0)
                    + (d ** -kap)[:, None] * (AmT @ np.linalg.inv(Jt) @ AmT) * (d ** -kap)[None, :]
                )
                Kt = K_fn(t_val)
                res1 = max(res1, float(np.max(np.abs(Kt - herm(rhs)))) / max(1.0, float(np.max(np.abs(rhs)))))

            ev, U = eigh(herm(A_op))
            acc = np.zeros(r)
            srule = 0.0
            k_spec_min = np.inf
            for k in range(r):
                Kk = K_fn(ev[k])
                k_spec_min = min(k_spec_min, float(eigh(Kk)[0][0]))
                u = np.linalg.solve(Kk, e0)
                w_k = float(U[0, k] ** 2)
                acc += w_k * c * u
                b, Rp = Kk[1:, 0], Kk[1:, 1:]
                srule += w_k * float(np.sum(np.linalg.solve(Rp, b) ** 2))
            e0_err = float(np.max(np.abs(acc - e0)))
            sr_err = abs(srule - float(np.sum(d[1:] ** (2.0 * kap))))
            k_tp = float(eigh(K_fn(tp))[0][0])
            assert floor_gap >= -1e-11 and j_min > 0.0 and res1 < 1e-9
            assert k_spec_min > 0.0 and k_tp > 0.0 and e0_err < 1e-9 and sr_err < 1e-10
            print(
                f"  {P_NAME[p_val]:4s} | {mode:4s} | {r} | {floor_gap:+.2e} | {j_min:.4e} | {res1:.1e} | "
                f"{k_spec_min:.5e} | {k_tp:.4e} | {e0_err:.1e}   | {sr_err:.2e}"
            )
    print("  [PASS] Suite 2.\n")


# ==============================================================================
# SUITE 3: THEOREM 3 -- COMPANION PENCILS, DOUBLE ZEROS, MOORE-OSGOOD, OBSTRUCTION
# ==============================================================================

def run_suite_3(blocks):
    """Thm 3: Dual/Primal companion pencils, double zeros & h'', pole pairing, Moore-Osgood, non-Holden witness."""
    print("=" * 78)
    print("SUITE 3: THM 3 -- COMPANION PENCILS, DOUBLE ZEROS, POLE PAIRING & MOORE-OSGOOD")
    print("=" * 78)
    print(
        "  p    | mode | r | pen_err | h(tk)   | h''_err | h(t+)      | minR/t+  | minRe/t+ | pair_err | MO_rat   | sup||R^-1b||^2"
    )
    configs = [
        (7.0 / 4.0, "DUAL"),
        (5.0 / 3.0, "DUAL"),
        (1.5, "DUAL"),
        (7.0 / 5.0, "PRI"),
        (4.0 / 3.0, "PRI"),
    ]
    for p_val, mode in configs:
        for r in R_LIST:
            B, c = blocks[(p_val, r)]
            xp = B["xp"]
            e0 = np.eye(r)[0]
            if mode == "DUAL":
                tp = math.sqrt(xp)
                A_op = B["Q"]
                parts = dual_parts(B)
                AJ, BJ = dual_J_AB(B)
                K_fn = lambda z, delta=0.0: dual_K(B, parts, z, delta)
            else:
                tp = xp
                A_op = B["X"]
                parts = primal_parts(B)
                AJ, BJ = primal_J_AB(B)
                K_fn = lambda z, delta=0.0: primal_K(B, parts, z, delta)

            Tpen = companion_pencil(A_op, AJ, BJ, c)
            ev, U = eigh(herm(A_op))

            # 1) Exact rational identity h_r(z) = 1 - c F_r(z; 0) = (1 + c Phi_r(z))^{-1} = prod(z-tk)^2 / det(zI - Tpen)
            pen_err = 0.0
            for z in (0.3 * tp + 0.4j, 0.8 * tp - 0.5j, 1.2 * tp + 0.7j):
                Kz = K_fn(z)
                hz_direct = 1.0 - c * complex(np.linalg.solve(Kz, e0)[0])
                vz = np.linalg.solve(A_op - z * np.eye(r), e0)
                phiz = complex(vz @ (AJ - z * BJ) @ vz)
                hz_phi = 1.0 / (1.0 + c * phiz)
                num = complex(np.prod((z - ev) ** 2))
                den = complex(np.linalg.det(z * np.eye(2 * r) - Tpen))
                hz_pen = num / den
                assert abs(hz_direct - hz_phi) < 1e-12
                pen_err = max(pen_err, abs(hz_phi - hz_pen) / abs(hz_phi))

            # 2) Double zeros h(tk) = h'(tk) = 0 and exact h''(tk) = 2 / (c |u_{k,0}|^2 <u_k, J(tk) u_k>)
            #    verified cancellation-free against 2 prod_{j!=k}(tk - tj)^2 / det(tk I - T_pen) and Phi_r(tk +/- step).
            hmax, hpp_err = 0.0, 0.0
            for k in range(r):
                hk = 1.0 - c * float(np.linalg.solve(K_fn(ev[k]), e0)[0])
                hmax = max(hmax, abs(hk))
                uk = U[:, k]
                jkk = float(uk @ (AJ - ev[k] * BJ) @ uk)
                hpp_ex = 2.0 / (c * float(uk[0] ** 2) * jkk)
                prod_other = float(np.prod([(ev[k] - ev[j]) ** 2 for j in range(r) if j != k]))
                det_tk = float(np.real(np.linalg.det(ev[k] * np.eye(2 * r) - Tpen)))
                hpp_pen = 2.0 * prod_other / det_tk
                hpp_err = max(hpp_err, abs(hpp_pen - hpp_ex) / abs(hpp_ex))
                step = 1e-6 * max(1.0, abs(ev[k]))
                def h_phi(t_pt):
                    v_res = np.linalg.solve(A_op - t_pt * np.eye(r), e0)
                    phi_val = float(v_res @ (AJ - t_pt * BJ) @ v_res)
                    return 1.0 / (1.0 + c * phi_val)
                hp, hm = h_phi(ev[k] + step), h_phi(ev[k] - step)
                hpp_fd = (hp + hm) / (step ** 2)
                assert abs(hpp_fd - hpp_ex) / abs(hpp_ex) < 1e-4

            htp = 1.0 - c * float(np.linalg.solve(K_fn(tp), e0)[0])

            # 3) Zero real poles in (-inf, t_+] + exact complex-pole pairing identity <eta, xi> = b/2 - i(a - tb + c0)/(2y)
            poles, vecs = eig(Tpen)
            real_poles = [float(z.real) for z in poles if abs(z.imag) < 1e-9]
            min_real_rat = min(real_poles) / tp if real_poles else np.inf
            min_re_rat = float(np.min(poles.real)) / tp
            pair_err = 0.0
            for idx, z in enumerate(poles):
                if abs(z.imag) >= 1e-7:
                    # T_pen = B_pen^{-1} A_pen, so T_pen v = z v <=> (z B_pen - A_pen) v = 0 with v = (eta, xi)
                    v = vecs[:, idx]
                    eta, xi = v[:r], v[r:]
                    a_val = float(np.real(xi.conj() @ AJ @ xi))
                    b_val = float(np.real(xi.conj() @ BJ @ xi))
                    c0_val = c * float(abs(eta[0]) ** 2)
                    rhs_pair = 0.5 * b_val - 1j * (a_val - z.real * b_val + c0_val) / (2.0 * z.imag)
                    lhs_pair = complex(eta.conj() @ xi)
                    pair_err = max(pair_err, abs(lhs_pair - rhs_pair) / abs(rhs_pair))

            # 4) Moore-Osgood resolvent bound across [0, t_+] and delta in {1e-4, 1e-2, 1e-1}
            mo_rat, sup_rb2 = 0.0, 0.0
            for t_val in np.linspace(0.0, tp, 25):
                K0 = K_fn(t_val, 0.0)
                f0 = float(np.linalg.solve(K0, e0)[0])
                rb2 = float(np.sum(np.linalg.solve(K0[1:, 1:], K0[1:, 0]) ** 2))
                sup_rb2 = max(sup_rb2, rb2)
                for dl in (1e-4, 1e-2, 1e-1):
                    fd = float(np.linalg.solve(K_fn(t_val, dl), e0)[0])
                    diff = c * (f0 - fd)
                    ub = (dl / c) * (1.0 + rb2)
                    assert diff >= -1e-14 and diff <= ub * (1.0 + 1e-10)
                    mo_rat = max(mo_rat, diff / ub)

            assert pen_err < 1e-9 and hmax < 1e-9 and hpp_err < 1e-11 and htp > 0.0
            assert min_real_rat > 1.0 and pair_err < 1e-9 and mo_rat <= 1.0 + 1e-10
            print(
                f"  {P_NAME[p_val]:4s} | {mode:4s} | {r} | {pen_err:.1e} | {hmax:.1e} | {hpp_err:.1e} | "
                f"{htp:.4e} | {min_real_rat:8.4f} | {min_re_rat:+8.4f} | {pair_err:.1e}  | "
                f"{mo_rat:.6f} | {sup_rb2:.6f}"
            )

    # Explicit deterministic 2x2 non-Holden negative witness: D = diag(1, 0.45), ang = 0.4, X = U diag(0.995 x_+, 0.005) U^T
    ang = 0.4
    U2 = np.array([[math.cos(ang), -math.sin(ang)], [math.sin(ang), math.cos(ang)]])
    for p_val in (7.0 / 4.0, 5.0 / 3.0, 7.0 / 5.0):
        kap = kappa_of(p_val)
        Lam = 3.0 * 2.0 ** (2.0 * kap - 1.0)
        _, xp, _ = scalar_roots(Lam, kap)
        X2 = U2 @ np.diag([0.995 * xp, 0.005]) @ U2.T
        B2 = block_data(p_val, Lam, np.array([1.0, 0.45]), X2)
        K2 = dual_K(B2, dual_parts(B2), math.sqrt(xp)) if kap <= 1.5 else primal_K(B2, primal_parts(B2), xp)
        lmin2 = float(eigh(K2)[0][0])
        assert lmin2 < -0.005
        print(
            f"  [NON-HOLDEN WITNESS p={P_NAME[p_val]}] 2x2 (0 < X < x_+ I): "
            f"lmin(K_op(t_+)) = {lmin2:+.6f} < 0 (holden_res = {holden_residual(B2):.4f})"
        )
    print("  [PASS] Suite 3.\n")


# ==============================================================================
# SUITE 4: THEOREM 4 -- RIGHT-EDGE DOMINANCE, TRACE BOUNDS, S_{2k} BRIDGE
# ==============================================================================

def run_suite_4(blocks, anchors):
    """Thm 4: right-edge operator dominance, Tr(D^{2k-1}) bounds, p={3/2,4/3} closure, stabilization & obstruction."""
    print("=" * 78)
    print("SUITE 4: THM 4 -- RIGHT-EDGE DOMINANCE, TRACE BOUNDS & S_{2k} CONTINUUM BRIDGE")
    print("=" * 78)

    # 1) Universal right-edge operator upper bounds + exact rational collapses at p in {3/2, 4/3}
    print("  p    | mode | r | dom_min_eig | res_bound_rat | Tr(D^(2k-1)) | Q_tr_ub    | X_tr_ub    | anchor_ub")
    configs = [
        (7.0 / 4.0, "DUAL"),
        (5.0 / 3.0, "DUAL"),
        (1.5, "DUAL"),
        (7.0 / 5.0, "PRI"),
        (4.0 / 3.0, "PRI"),
    ]
    for p_val, mode in configs:
        for r in R_LIST:
            B, c = blocks[(p_val, r)]
            kap, d, xp, s_p = B["kap"], B["d"], B["xp"], B["sp"]
            e0 = np.eye(r)[0]
            q, Uq = eigh(herm(B["Q"]))
            x, Vx = eigh(herm(B["X"]))
            if mode == "DUAL":
                tp = math.sqrt(xp)
                Y, _, _ = dual_parts(B)
                Kt = dual_K(B, dual_parts(B), tp)
                G_ub = tp * (xp ** (kap - 0.5) * np.eye(r) - Y)
                dom_min = float(eigh(herm(G_ub - Kt))[0][0])
                res_lhs = float(np.linalg.solve(xp ** (kap - 0.5) * np.eye(r) - Y, e0)[0])
                res_rhs = tp / c
            else:
                tp = xp
                Z, _, _ = primal_parts(B)
                Kt = primal_K(B, primal_parts(B), tp)
                G_ub = xp * (xp ** (kap - 1.0) * np.eye(r) - Z)
                dom_min = float(eigh(herm(G_ub - Kt))[0][0])
                res_lhs = float(np.linalg.solve(xp ** (kap - 1.0) * np.eye(r) - Z, e0)[0])
                res_rhs = xp / c

            tr_val = float(np.sum(d ** (2.0 * kap - 1.0)))
            q_tr_ub = (c * math.sqrt(xp) / s_p) * float(np.sum(Uq[0] ** 2 / (math.sqrt(xp) - q)))
            x_tr_ub = (c * xp / s_p) * float(np.sum(Vx[0] ** 2 / (xp - x)))
            assert dom_min >= -1e-11 and res_lhs <= res_rhs * (1.0 + 1e-11)
            assert tr_val <= q_tr_ub * (1.0 + 1e-11) and tr_val <= x_tr_ub * (1.0 + 1e-11)

            anc_str = "   --    "
            if abs(p_val - 1.5) < 1e-12:
                # Exact rational collapse at p = 3/2: K(sqrt(x_+)) = x_+^{3/2} (x_+I-X)^2 ((1+x_+)I + x_+(x_+I-X))^{-1}
                S = xp * np.eye(r) - B["X"]
                K_ex = (xp ** 1.5) * (S @ S) @ np.linalg.inv((1.0 + xp) * np.eye(r) + xp * S)
                assert float(np.max(np.abs(Kt - herm(K_ex)))) < 1e-11
                inv2 = float(np.sum(Vx[0] ** 2 / (xp - x) ** 2))
                assert inv2 <= (xp ** 1.5) / ((1.0 + xp) * c) * (1.0 + 1e-11)
                anc_ub = xp / (xp - 1.0)
                assert tr_val <= anc_ub
                anc_str = f"{anc_ub:9.6f}"
            elif abs(p_val - 4.0 / 3.0) < 1e-12:
                # Exact rational collapse at p = 4/3: K(x_+) = (x_+/(1+x_+))^2 (x_+I-X)^2 (I - g_+(I+X))^{-1}
                S = xp * np.eye(r) - B["X"]
                gp = (1.0 + xp) / B["Lam"]
                K_ex = (xp / (1.0 + xp)) ** 2 * (S @ S) @ np.linalg.inv(np.eye(r) - gp * (np.eye(r) + B["X"]))
                assert float(np.max(np.abs(Kt - herm(K_ex)))) < 1e-11
                inv2 = float(np.sum(Vx[0] ** 2 / (xp - x) ** 2))
                assert inv2 <= (xp ** 2) / ((1.0 + xp) * c) * (1.0 + 1e-11)
                anc_ub = xp / (xp - 1.0)
                assert tr_val <= anc_ub
                anc_str = f"{anc_ub:9.6f}"

            print(
                f"  {P_NAME[p_val]:4s} | {mode:4s} | {r} | {dom_min:+.4e} | {res_lhs / res_rhs:13.6f} | "
                f"{tr_val:12.6f} | {q_tr_ub:10.6f} | {x_tr_ub:10.6f} | {anc_str}"
            )

    # Check m-independence of unconditional Tr(D_r^{2k-1}) <= x_+/(x_+ - 1) at p in {3/2, 4/3}, m in {2, 10, 50}
    for p_val in (1.5, 4.0 / 3.0):
        kap = kappa_of(p_val)
        parts_str = []
        for m_val in (2.0, 10.0, 50.0):
            Lm, dm, Xm = rg_block(p_val, m_val, 4, anchors)
            Bm = block_data(p_val, Lm, dm, Xm)
            trv = float(np.sum(dm ** (2.0 * kap - 1.0)))
            ubv = Bm["xp"] / (Bm["xp"] - 1.0)
            assert trv <= ubv
            parts_str.append(f"m={int(m_val)}:{trv:.5f}<={ubv:.5f}")
        print(f"  [ANCHOR m-SWEEP p={P_NAME[p_val]}, r=4] " + ", ".join(parts_str))

    # 2) Stabilization & right-edge coercivity decay table
    print(
        "\n  p    | r | Tr(D)      | Tr(D^k)    | Tr(D_perp^2k) | max d_k/d_{k-1} | rho_r      | K(t+)/(t+I-A) | lam_min K(t+)"
    )
    for p_val, mode in configs:
        prev_edge = np.inf
        for r in R_LIST:
            B, c = blocks[(p_val, r)]
            kap, d, xp = B["kap"], B["d"], B["xp"]
            m_eff = c / (c - B["sp"])
            trd2k = float(np.sum(d[1:] ** (2.0 * kap)))
            if mode == "DUAL":
                tp, A_op = math.sqrt(xp), B["Q"]
                Kt = dual_K(B, dual_parts(B), tp)
            else:
                tp, A_op = xp, B["X"]
                Kt = primal_K(B, primal_parts(B), tp)
            S = tp * np.eye(r) - A_op
            lmax_rat = float(eigh(herm(mpow(S, -0.5) @ Kt @ mpow(S, -0.5)))[0][-1])
            lmin = float(eigh(Kt)[0][0])
            ratio = float(np.max(d[1:] / d[:-1]))
            assert lmin > 0.0 and lmin < prev_edge and ratio < 1.0
            prev_edge = lmin
            print(
                f"  {P_NAME[p_val]:4s} | {r} | {np.sum(d):.8f} | {np.sum(d ** kap):.8f} | "
                f"{trd2k:.6e}  | {ratio:.6f}        | {(m_eff - 1.0) * trd2k:.4e} | {lmax_rat:.6f}      | {lmin:.6e}"
            )

    # 3) Explicit non-Holden dimension-growth witness for (I - D^{-th} G^th D^{-th}) / (I - Q)
    for th in (0.75, 1.0):
        vals = []
        for n in (2, 4):
            d_g = (1e-2) ** np.arange(n)
            X_g = np.eye(n) - 1e-4 * (1e-3 * np.eye(n) + np.ones((n, n)))
            G_g = (d_g[:, None] * X_g) * d_g[None, :]
            Q_g = (d_g ** -0.5)[:, None] * mpow(G_g, 0.5) * (d_g ** -0.5)[None, :]
            rhs_g = np.eye(n) - Q_g
            lhs_g = np.eye(n) - (d_g ** -th)[:, None] * mpow(G_g, th) * (d_g ** -th)[None, :]
            val = float(eigh(herm(mpow(rhs_g, -0.5) @ lhs_g @ mpow(rhs_g, -0.5)))[0][-1])
            vals.append(val)
        assert vals[1] > vals[0]
        print(
            f"  [NON-HOLDEN BRIDGE GROWTH th={th:.2f}] max (I - D^(-th)G^th D^(-th))/(I - Q): "
            f"n=2 -> {vals[0]:.4f}, n=4 -> {vals[1]:.4f} (grows with n)"
        )
    print("  [PASS] Suite 4.\n")


# ==============================================================================
# MAIN
# ==============================================================================

def main():
    t0 = time.perf_counter()
    print("MI-20 V11 VERIFICATION SUITE: v11_continuum_convergence_and_cyclicity.py")
    print(f"numpy {np.__version__}\n")
    run_suite_0()
    anchors = p32_anchors(max(R_LIST))
    blocks = {}
    for p_val in P_LIST:
        for r in R_LIST:
            Lam, d, X = rg_block(p_val, 2.0, r, anchors)
            B = block_data(p_val, Lam, d, X)
            blocks[(p_val, r)] = (B, charge_c(B))
    complex_blocks = run_suite_1(blocks)
    run_suite_2(blocks, complex_blocks)
    run_suite_3(blocks)
    run_suite_4(blocks, anchors)
    print("=" * 78)
    print(f"ALL SUITES (0-4) PASSED IN {time.perf_counter() - t0:.2f}s (EXIT 0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
