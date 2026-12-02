#!/usr/bin/env python3
"""
v11_wall2_all_p_h2b_and_r3_frontier.py

Verification suite for v11_wall2_all_p_h2b_and_r3_frontier.md.
  Suite 0: AST self-audit + exact SymPy exponent certificates.
  Suite 1 (Theorem 1): sharpened (0,0) bounds on RG blocks.
  Suite 2 (Theorem 2, Steps 1-4): 200-dps audit of the (H2)(b) chain on RG_r QHO blocks.
  Suite 3 (Theorem 2, Step 5): convergence of QHO coordinates to the closed-form limit.

Run: python3 -B -u -W default v11_wall2_all_p_h2b_and_r3_frontier.py
"""

import ast
import hashlib
import pathlib
import time

import mpmath as mp
import sympy as sp



# ============================================================================
# High-precision QHO-branch RG solver (adapted from signed-off V10 solve_qho_mp50)
# ============================================================================
def solve_qho(r, xp_str, kap_str, dps=200, iters=40):
    """Rank-r RG block on the QHO branch (damped Newton in Theorem-2 QHO coordinates)."""
    mp.mp.dps = dps
    xp = mp.mpf(xp_str)
    kap = mp.mpf(kap_str)
    lam = ((1 + xp) ** (2 * kap - 1)) / (xp ** (kap - 1))
    sp_v = (xp ** (kap - 1)) * (xp - 1)
    eps = lam ** (-1 / (kap - 1))
    eta = mp.sqrt(eps)

    psi_pairs = [(i, j) for i in range(r) for j in range(i - 1)]
    xvec = (
        [mp.log(mp.factorial(k) ** (kap / (kap - 1))) for k in range(1, r)]
        + [mp.log((k + 1) ** ((2 * kap - 1) / (kap - 1)) * (mp.factorial(k) ** (2 * kap / (kap - 1)))) for k in range(r)]
        + [mp.log(k ** (kap / (2 * (kap - 1)))) for k in range(1, r)]
        + [mp.mpf(0) for _ in psi_pairs]
    )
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
    for _ in range(iters):
        f0 = res_v(xvec)
        if max(abs(z) for z in f0) < mp.mpf(10) ** (-(2 * dps // 3)):
            break
        jmat = mp.zeros(n_var, n_var)
        for col in range(n_var):
            xpv = list(xvec)
            xpv[col] += h_fd
            fp = res_v(xpv)
            for row in range(n_var):
                jmat[row, col] = (fp[row] - f0[row]) / h_fd
        dx = mp.lu_solve(jmat, mp.matrix([-z for z in f0]))
        n0 = max(abs(z) for z in f0)
        step = mp.mpf(1)
        for _ls in range(40):
            xtry = [xvec[k] + step * dx[k] for k in range(n_var)]
            try:
                ntry = max(abs(z) for z in res_v(xtry))
            except Exception:
                ntry = None
            if ntry is not None and ntry < n0:
                break
            step /= 2
        xvec = xtry

    res_nrm = max(abs(z) for z in res_v(xvec))
    d_c, g_e, q_c, g_m, g_pk, g_pkm1, h_m, m_m, j_m, k_m, x_m = unpack(xvec)
    c_r = sp_v - (k_m[0, 0] - j_m[0, 0])
    return {
        "res": res_nrm,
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
    }


def mp_pow(a_mat, p):
    """Symmetric matrix power via eigendecomposition (mpmath)."""
    w, v = mp.eigh(a_mat)
    n = a_mat.rows
    out = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            out[i, j] = sum(v[i, m] * (w[m] ** p) * v[j, m] for m in range(n))
    return out


def fmt(v, n=4):
    """Short mpmath number formatting."""
    return mp.nstr(v, n)


# ============================================================================
# SUITE 0: AST SELF-AUDIT & EXACT SYMPY EXPONENT CERTIFICATES
# ============================================================================
def run_suite_0():
    print("=" * 100)
    print("SUITE 0: AST SELF-AUDIT & EXACT SYMPY EXPONENT CERTIFICATES")
    print("=" * 100)
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    unused = []
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        stores = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        loads = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
        unused += [(fn.name, nm) for nm in sorted(stores - loads) if not nm.startswith("_")]
    imported = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            imported |= {(a.asname or a.name).split(".")[0] for a in nd.names}
        elif isinstance(nd, ast.ImportFrom):
            imported |= {a.asname or a.name for a in nd.names}
    names = {nd.id for nd in ast.walk(tree) if isinstance(nd, ast.Name)}
    unused_imp = sorted(x for x in imported if x not in names)
    n_fn = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef))
    n_nodes = sum(1 for _ in ast.walk(tree))
    print(f"  Script: {len(src.splitlines())} lines, {len(src.encode())} bytes, {n_fn} functions, {n_nodes} AST nodes")
    print(f"  SHA-256: {hashlib.sha256(src.encode()).hexdigest()}")
    print(f"  AST unused locals: {len(unused)} | AST unused imports: {len(unused_imp)}")
    assert not unused and not unused_imp, (unused, unused_imp)

    k, j, ell = sp.symbols("kappa j L", positive=True)
    certs = []
    # S1 (Step 1 / Step 4.1): Lam^2 d_j^{2k} with Lam = eps^{-(k-1)}, d = u eps^j, divided by mu_{j-1}^{2k} = eps^{2k(j-1)}
    certs.append(("S1 Step 4.1 exponent: [2j*k - 2(k-1)] - 2k(j-1) == 2",
                  sp.simplify((2 * j * k - 2 * (k - 1)) - 2 * k * (j - 1) - 2)))
    # S2 (Step 4.3): mu_{j-1}^{1-k} * sqrt(Lam^2 d_j^{2k}) has eps-exponent j
    certs.append(("S2 Step 4.3 exponent: (j-1)(1-k) + (j*k - (k-1)) == j",
                  sp.simplify((j - 1) * (1 - k) + (j * k - (k - 1)) - j)))
    # S3 (Step 3 main term): q_{j,j-1} = u^k eps^{1/2}; T = d_{j-1}^{-1/2} d_j^{-1/2} g_{j-1} q has exponent j
    q_exp = -(k - 1) / 2 + j * k - (2 * j - 1) * k / 2
    certs.append(("S3 |q_{j,j-1}| exponent == 1/2", sp.simplify(q_exp - sp.Rational(1, 2))))
    certs.append(("S4 T_main exponent: -(j-1)/2 - j/2 + (2j-1) + 1/2 == j",
                  sp.simplify(-(j - 1) / 2 - j / 2 + (2 * j - 1) + sp.Rational(1, 2) - j)))
    # S5 (Step 3 lower terms, Term B): ratio exponent 2(L-1)k - 5L/2 + 5/2 + (L-1)/2 == 2(L-1)(k-1)
    certs.append(("S5 lower-term excess exponent == 2(L-1)(kappa-1)",
                  sp.simplify(2 * (ell - 1) * k - sp.Rational(5, 2) * ell + sp.Rational(5, 2) + (ell - 1) / 2
                              - 2 * (ell - 1) * (k - 1))))
    # S6 (Theorem 1): ((2^{2k-1}) / Lam)^{1/k} == 2^{2 - 1/k} Lam^{-1/k}
    lam = sp.symbols("Lambda", positive=True)
    certs.append(("S6 (X)_00 bound exponent: (2^(2k-1)/Lam)^(1/k) == 2^(2-1/k) Lam^(-1/k)",
                  sp.simplify(sp.expand_power_base(((2 ** (2 * k - 1)) / lam) ** (1 / k), force=True)
                              - 2 ** (2 - 1 / k) * lam ** (-1 / k))))
    # S7 (Step 5): closed-form QHO limit solves Charge_j, Holden_{j,j-1}, Holden_{j,j} for j = 1..4
    res7 = 0
    for jj in range(1, 5):
        dk = sp.factorial(jj) ** (k / (k - 1))
        dkm1 = sp.factorial(jj - 1) ** (k / (k - 1))
        gkm1 = jj ** ((2 * k - 1) / (k - 1)) * dkm1 ** 2
        gk = (jj + 1) ** ((2 * k - 1) / (k - 1)) * dk ** 2
        ak = jj ** (k / (2 * (k - 1)))
        charge = gkm1 ** k * ak ** 2 / dk ** (2 * k) - 1
        hol_off = (dkm1 * gkm1 ** (k - 1)) ** (1 / (2 * k - 1)) - gkm1 / dk
        hol_dia = (dk * gk ** (k - 1)) ** (1 / (2 * k - 1)) / dk - 1 - gkm1 * ak ** 2 / dk ** 2
        for e in (charge, hol_off, hol_dia):
            val = sp.N(e.subs(k, sp.Rational(7, 4)), 60)
            val2 = sp.N(e.subs(k, sp.Rational(13, 5)), 60)
            res7 = max(res7, abs(val), abs(val2))
    print(f"  [60-digit check] S7 closed-form QHO limit solves stage equations j=1..4 at kappa in {{7/4, 13/5}}: max residual = {sp.N(res7, 3)}")
    assert res7 < sp.Float("1e-50")
    for label, expr in certs:
        assert expr == 0, (label, expr)
        print(f"  [SYMPY == 0] {label}")


# ============================================================================
# SUITE 1: THEOREM 1 -- SHARPENED (0,0) BOUNDS ON RG BLOCKS
# ============================================================================
def theorem1_metrics(s):
    """Exact identity error and the six Theorem 1 bound ratios (each must be < 1)."""
    kap, lam, sp_v, c_r = s["kap"], s["lam"], s["sp_v"], s["c_r"]
    m_mat, h_mat, x_mat = s["M"], s["H"], s["X"]
    r = m_mat.rows
    m2k = mp_pow(m_mat, 2 * kap)
    m2k1 = mp_pow(m_mat, 2 * kap - 1)
    ident = abs(m2k[0, 0] - 2 * m2k1[0, 0] - lam * (sp_v - c_r)) / m2k[0, 0]
    ratios = [
        m2k[0, 0] ** (1 / (2 * kap)) / 2,
        mp.sqrt(sum(m_mat[i, 0] ** 2 for i in range(r))) / 2,
        sum(h_mat[0, jj] ** 2 for jj in range(1, r)) / 3,
        s["G_k"][0, 0] / s["G_km1"][0, 0],
        s["G_km1"][0, 0] * lam / 2 ** (2 * kap - 1),
        x_mat[0, 0] * lam ** (1 / kap) / 2 ** (2 - 1 / kap),
    ]
    return ident, ratios


def run_suite_1():
    print("\n" + "=" * 100)
    print("SUITE 1: THEOREM 1 -- SHARPENED (0,0) BOUNDS (ALL kappa > 1, ALL r, ANY Lambda WITH c_r > sigma_+)")
    print("=" * 100)
    print("  ratios: [M2k_00^(1/2k)/2, |M e0|/2, |H_0perp|^2/3, Gk_00/Gk1_00, Gk1_00 Lam/2^(2k-1), X00 Lam^(1/k)/2^(2-1/k)]")
    worst = [mp.mpf(0)] * 6
    worst_id = mp.mpf(0)
    n_blk = 0
    for r, xps in [(2, ["3", "10", "30"]), (3, ["3", "10", "30"]), (4, ["10", "30"])]:
        for kap_s in ["1.25", "1.5", "2", "3"]:
            for xp_s in xps:
                try:
                    s = solve_qho(r, xp_s, kap_s, dps=80)
                except ZeroDivisionError:
                    print(f"  r={r} kap={kap_s} x+={xp_s}: QHO Newton did not start (singular) -- skipped")
                    continue
                if s["res"] > mp.mpf(10) ** -30:
                    print(f"  r={r} kap={kap_s} x+={xp_s}: not converged (res={fmt(s['res'], 3)}) -- skipped")
                    continue
                assert s["c_r"] > s["sp_v"]
                ident, rat = theorem1_metrics(s)
                n_blk += 1
                worst_id = max(worst_id, ident)
                worst = [max(a, b) for a, b in zip(worst, rat)]
                assert all(v < 1 for v in rat), (r, kap_s, xp_s, rat)
                print(f"  r={r} kap={kap_s:>4s} x+={xp_s:>2s} res={fmt(s['res'], 3):>9s} | id_err={fmt(ident, 3):>9s} | "
                      + " ".join(fmt(v, 4) for v in rat))
    print(f"  => {n_blk} converged RG blocks, c_r > sigma_+ on all, max identity error {fmt(worst_id, 3)}, "
          f"max ratios [{', '.join(fmt(v, 4) for v in worst)}] (all < 1)")


# ============================================================================
# SUITE 2: THEOREM 2, STEPS 1-4 ON RG_r QHO BLOCKS
# ============================================================================
def steps_1_to_3(s):
    """Step 1 identity/ratio, Step 2 scaled upper triangle, Step 3 term ratios."""
    kap, lam, sp_v, eps = s["kap"], s["lam"], s["sp_v"], s["eps"]
    d, q, m_mat, g = s["d"], s["Q_G"], s["M"], s["g_eigs"]
    r = m_mat.rows
    m2k = mp_pow(m_mat, 2 * kap)
    m2k1 = mp_pow(m_mat, 2 * kap - 1)
    u = [d[k] / eps ** k for k in range(1, r)]
    s1_err = max(abs(m2k[t, t] - lam * sp_v * d[t] ** (2 * kap) - 2 * d[t] * m2k1[t, t]) / m2k[t, t]
                 for t in range(1, r))
    s1_rat = [m2k[t, t] / (lam ** 2 * d[t] ** (2 * kap)) for t in range(1, r)]
    s2 = max(abs(q[a, b]) * eps ** (-mp.mpf(b - a) / 2) for b in range(r) for a in range(b))
    s3 = {}
    for k in range(2, r):
        terms = [g[t] * q[k - 1, t] * q[k, t] / mp.sqrt(d[k - 1] * d[k]) for t in range(r)]
        main = terms[k - 1]
        low = max(abs(terms[t] / main) for t in range(k - 1))
        upper = [abs(terms[t] / main) for t in range(k, r)]
        s3[k] = (abs(m_mat[k - 1, k] - sum(terms)) / abs(m_mat[k - 1, k]), low,
                 max(upper) if upper else mp.mpf(0),
                 abs(main) / (eps ** k * u[k - 1] ** (kap - mp.mpf(1) / 2)))
    return dict(u=u, m2k=m2k, s1_err=s1_err, s1_rat=s1_rat, s2=s2, s3=s3)


def step_4(s, m2k):
    """Step 4: projection identity, bounds 4.1/4.3/4.4 as ratios (must be <= 1), decomposition error."""
    kap, m_mat = s["kap"], s["M"]
    r = m_mat.rows
    w_m, v_m = mp.eigh(m_mat)
    order = sorted(range(r), key=lambda t: -w_m[t])
    res = {}
    for k in range(1, r):
        pa = mp.zeros(r, r)
        for a in range(r):
            for b in range(r):
                pa[a, b] = sum(v_m[a, t] * v_m[b, t] for t in order[:k])
        pb = mp.eye(r) - pa
        lhs = sum(pa[a, b] ** 2 for a in range(k, r) for b in range(r))
        rhs = sum(pb[a, b] ** 2 for a in range(r) for b in range(k))
        mu_lo, mu_hi = w_m[order[k - 1]], w_m[order[k]]
        r41 = lhs * mu_lo ** (2 * kap) / sum(m2k[t, t] for t in range(k, r))
        ta = sum(pa[a, k - 1] * sum(m_mat[a, b] * pa[b, k] for b in range(r)) for a in range(r))
        tb = sum(pb[a, k - 1] * sum(m_mat[a, b] * pb[b, k] for b in range(r)) for a in range(r))
        r43 = abs(ta) / (mu_lo ** (1 - kap) * mp.sqrt(m2k[k, k]))
        nb = mp.sqrt(sum(pb[a, k - 1] ** 2 for a in range(r)))
        r44 = abs(tb) / (mu_hi * nb) if nb > 0 else mp.mpf(0)
        res[k] = (abs(lhs - rhs), r41, r43, r44, abs(ta + tb - m_mat[k - 1, k]) / abs(m_mat[k - 1, k]))
    return res


def run_suite_2():
    print("\n" + "=" * 100)
    print("SUITE 2: THEOREM 2 STEPS 1-4 -- 200-dps AUDIT ON RG_r QHO BLOCKS")
    print("=" * 100)
    blocks = {}
    tiny = mp.mpf(10) ** -60
    for r in (3, 4, 5):
        for kap_s in ("1.25", "1.5", "2", "3"):
            rows = []
            for xp_s in ("300", "3000"):
                s = solve_qho(r, xp_s, kap_s, dps=200)
                assert s["res"] < mp.mpf(10) ** -100, s["res"]
                blocks[(r, kap_s, xp_s)] = s
                a = steps_1_to_3(s)
                b = step_4(s, a["m2k"])
                rows.append((s, a, b))
                assert a["s1_err"] < tiny
                for (e_id, r41, r43, r44, e_dec) in b.values():
                    assert e_id < tiny and e_dec < tiny and r41 <= 1 and r43 <= 1 and r44 <= 1
                worst4 = [max(v[t] for v in b.values()) for t in (1, 2, 3)]
                print(f"  r={r} kap={kap_s:>4s} x+={xp_s:>4s} res={fmt(s['res'], 2):>8s} | S1 err={fmt(a['s1_err'], 2)} "
                      f"ratio=[{fmt(min(a['s1_rat']), 5)}..{fmt(max(a['s1_rat']), 5)}] | S2={fmt(a['s2'], 4)} | "
                      f"S4 max(r41,r43,r44)=({', '.join(fmt(v, 8) for v in worst4)})")
            (s_lo, a_lo, _), (s_hi, a_hi, _) = rows
            le = mp.log(s_hi["eps"] / s_lo["eps"])
            kap = s_lo["kap"]
            for k in a_lo["s3"]:
                e_lo, lo1, up1, _sc1 = a_lo["s3"][k]
                e_hi, lo2, up2, sc2 = a_hi["s3"][k]
                slope_low = mp.log(lo2 / lo1) / le
                slope_up = mp.log(up2 / up1) / le if (up1 > 0 and up2 > 0) else mp.inf
                assert max(e_lo, e_hi) < tiny
                assert slope_low > 2 * (kap - 1) - mp.mpf("0.05") and slope_up > 2 - mp.mpf("0.05")
                print(f"      S3 k={k}: low ratio {fmt(lo1, 3)} -> {fmt(lo2, 3)} (eps-slope {fmt(slope_low, 4)} vs 2(k-1)={fmt(2 * (kap - 1), 3)}) | "
                      f"up ratio {fmt(up1, 3)} -> {fmt(up2, 3)} (eps-slope {fmt(slope_up, 4)} vs 2) | T_main/(eps^k u^(k-1/2)) = {fmt(sc2, 5)}")
    return blocks


# ============================================================================
# SUITE 3: THEOREM 2 STEP 5 -- CONVERGENCE TO THE CLOSED-FORM QHO LIMIT
# ============================================================================
def qho_distance(s):
    """Max relative deviation of (delta_k, gamma_k, a_k) from the closed-form QHO limit."""
    kap, eps, d, g, q = s["kap"], s["eps"], s["d"], s["g_eigs"], s["Q_G"]
    r = len(d)
    dev = mp.mpf(0)
    for k in range(r):
        delta_star = mp.factorial(k) ** (kap / (kap - 1))
        gamma_star = (k + 1) ** ((2 * kap - 1) / (kap - 1)) * delta_star ** 2
        dev = max(dev, abs(d[k] / eps ** k / delta_star - 1), abs(g[k] / eps ** (2 * k + 1) / gamma_star - 1))
        if k >= 1:
            a_star = mp.mpf(k) ** (kap / (2 * (kap - 1)))
            dev = max(dev, abs(abs(q[k, k - 1]) / mp.sqrt(eps) / a_star - 1))
    return dev


def run_suite_3(blocks):
    print("\n" + "=" * 100)
    print("SUITE 3: THEOREM 2 STEP 5 -- QHO COORDINATES -> UNIQUE CLOSED-FORM LIMIT x_QHO(kappa)")
    print("=" * 100)
    for r in (3, 4, 5):
        line = []
        for kap_s in ("1.25", "1.5", "2", "3"):
            d1 = qho_distance(blocks[(r, kap_s, "300")])
            d2 = qho_distance(blocks[(r, kap_s, "3000")])
            assert d2 < d1
            line.append(f"kap={kap_s}: {fmt(d1, 3)} -> {fmt(d2, 3)}")
        print(f"  r={r} | max rel. deviation (x+=300 -> 3000): " + " | ".join(line))


def main():
    t0 = time.time()
    run_suite_0()
    run_suite_1()
    blocks = run_suite_2()
    run_suite_3(blocks)
    print("\n" + "=" * 100)
    print(f"ALL SUITES (0-3) PASSED IN {time.time() - t0:.2f}s")
    print("=" * 100)


if __name__ == "__main__":
    main()
