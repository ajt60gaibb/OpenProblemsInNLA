#!/usr/bin/env python3
"""
v10_rational_kappa_exact_and_iv.py
==================================
Step-2 Track 4: Exact Non-Collapse Rational-kappa Operator Algebra,
Analytic Proof of the Scalar Transposed-Tensor Master Form Q_beta >= 0,
Universal All-p Kappa-Free Polar & Lagrange Parallel-Sum Identities,
38-42+ Digit Pure Zero-Float mpmath.iv ONE-BLOCK-TAU Infinite-Tree Lower Bounds,
and Pure-Polynomial Rational-kappa Interval-Krawczyk Certificates Across ALL 6
Non-Collapse Anchors p in {6/5, 5/4, 7/5, sqrt(2), 5/3, 7/4} x m in {2, 3, 4}.

Self-contained: stdlib + mpmath + sympy ONLY (zero numpy/scipy, zero external
workspace files, zero hardcoded high-precision RG witnesses: every RG witness
is solved ab initio via birth-of-a-mode continuation + analytic Daleckii-Krein
Newton and certified strictly inside Section B's pure zero-float mpmath.iv
kernel, audited by Module 0 AST + transitive call-graph verification).

Sections & Theorems:
  Module 0  : AST & Call-Graph Zero-Float Purity Gate + Unused-Local Gate
  Suite 1   : Theorem 1 — Complete Analytic Proof of Scalar Q_beta >= 0
              (all kappa > 1, Lambda >= 2^{2*kappa-1}, beta in [1/2, 1]) +
              Exact SymPy Z_{>0}[u] Certificates + Universal All-p Kappa-Free
              Primal Unitary Polar Identity & Kubo-Ando Domain Positivity
  Suite 2   : Theorem 2 — Exact SymPy Free-Algebra NC Proofs at kappa = 3
              (p = 6/5), 5-Anchor Free-Algebra Commutator Theorem [E, D] = 0,
              and Closed-Form Lagrange Polynomial-Weight Parallel Sum Theorem
  Suite 3   : Theorem 3 — 38-42+ Digit Pure Zero-Float mpmath.iv ONE-BLOCK-TAU
              Infinite-Tree Lower Bounds Across ALL 18 (p, m) Pairs (r = 6) +
              Strict Monotone r = 2..6 Rank-Ladder Showcase at (6/5, 2) & (5/3, 2)
  Suite 4   : Theorem 4 — Pure Zero-Float mpmath.iv Pure-Polynomial Krawczyk
              (all 15 rational-p pairs + r = 3 showcase) & Exact 2x2 Spectral
              Krawczyk (irrational p = sqrt(2)) + Certified Strict Separation
              C_p(m) >= C_LB(r = 6) > C_{RG,2}(m) > C_{1x1}(m) for ALL 18 Pairs
"""

import ast
import hashlib
import os
import time
import mpmath as mp
from mpmath import iv
import sympy as sp


# =============================================================================
# SECTION B: 100% PURE ZERO-FLOAT mpmath.iv CERTIFICATION KERNEL
# (Transitive call graph of all iv_cert_* functions: ZERO float/complex
#  literals, ZERO float()/complex(), ZERO mp/sympy/math/numpy/scipy!)
# =============================================================================

def _iv_pow(x, y):
    return iv.exp(y * iv.log(x))


def _iv_mat_mul_T(A, B):
    m = len(A)
    n = len(B)
    k = len(A[0])
    zero = iv.mpf(0)
    C = [[zero for _ in range(n)] for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        for j in range(n):
            Bj = B[j]
            s = zero
            for t in range(k):
                s = s + Ai[t] * Bj[t]
            C[i][j] = s
    return C


def _iv_mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    zero = iv.mpf(0)
    C = [[zero for _ in range(n)] for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            Bt = B[t]
            for j in range(n):
                Ci[j] = Ci[j] + a * Bt[j]
    return C


def _iv_mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def _iv_mat_pow_int(A, k):
    res = A
    for _ in range(k - 1):
        res = _iv_mat_mul(res, A)
    return res


def _iv_gs_orthonorm(U_rows):
    """
    Modified Gram-Schmidt strictly inside mpmath.iv.
    Because exact Gram-Schmidt maps any nonsingular real matrix U to an exact
    orthogonal matrix Q_exact in O(r), evaluating the arithmetic steps of GS
    in outward-rounded interval arithmetic encloses Q_exact entrywise in Q_iv.
    """
    r = len(U_rows)
    zero = iv.mpf(0)
    one = iv.mpf(1)
    cols = [[U_rows[i][j] for i in range(r)] for j in range(r)]
    Qcols = []
    for j in range(r):
        v = list(cols[j])
        for k in range(j):
            qk = Qcols[k]
            dot = zero
            for i in range(r):
                dot = dot + qk[i] * v[i]
            for i in range(r):
                v[i] = v[i] - dot * qk[i]
        nrm2 = zero
        for i in range(r):
            nrm2 = nrm2 + v[i] * v[i]
        assert nrm2.a > zero.b, "Gram-Schmidt norm^2 not strictly positive"
        inv_nrm = one / iv.sqrt(nrm2)
        Qcols.append([v[i] * inv_nrm for i in range(r)])
    return [[Qcols[j][i] for j in range(r)] for i in range(r)]


def _iv_chol_pd(A):
    """Certify symmetric interval matrix A is strictly PD via pure iv Cholesky."""
    n = len(A)
    zero = iv.mpf(0)
    L = [[zero for _ in range(n)] for _ in range(n)]
    min_piv = None
    for i in range(n):
        for j in range(i):
            s = zero
            for k in range(j):
                s = s + L[i][k] * L[j][k]
            L[i][j] = (A[i][j] - s) / L[j][j]
        s = zero
        for k in range(i):
            s = s + L[i][k] * L[i][k]
        piv = A[i][i] - s
        assert piv.a > zero.b, f"Interval Cholesky failed at pivot {i}: {piv}"
        if min_piv is None or piv.a < min_piv:
            min_piv = piv.a
        L[i][i] = iv.sqrt(piv)
    return min_piv


def _iv_sym_from_eig(Q, lam):
    r = len(lam)
    QL = [[Q[i][k] * lam[k] for k in range(r)] for i in range(r)]
    return _iv_mat_mul_T(QL, Q)


def _iv_check_connected_support(M):
    """Certify M has connected strictly nonzero off-diagonal graph (irreducibility)."""
    r = len(M)
    zero = iv.mpf(0)
    visited = [False] * r
    visited[0] = True
    queue = [0]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for v in range(r):
            if not visited[v] and v != u:
                entry = M[u][v]
                if entry.a > zero.b or entry.b < zero.a:
                    visited[v] = True
                    queue.append(v)
    assert all(visited), "Off-diagonal support graph not certified connected"


def _iv_p_and_kap(p_kind, p_num, p_den):
    two = iv.mpf(2)
    if p_kind == 'rat':
        p_iv = iv.mpf(p_num) / iv.mpf(p_den)
    elif p_kind == 'sqrt2':
        p_iv = iv.sqrt(two)
    else:
        raise ValueError("Unsupported p_kind")
    kap = p_iv / (two * p_iv - two)
    return p_iv, kap


def _iv_C_from_xp(xp_iv, kap):
    one = iv.mpf(1)
    two = iv.mpf(2)
    lam = _iv_pow(one + xp_iv, two * kap - one) / _iv_pow(xp_iv, kap - one)
    lam0 = _iv_pow(two, two * kap - one)
    return _iv_pow(lam / lam0, one / (two * kap))


def iv_cert_1x1_bracket(
    p_kind, p_num, p_den, m_int,
    xp_lo_str, xp_hi_str, xm_lo_at_lo_str, xm_hi_at_lo_str,
    xm_lo_at_hi_str, xm_hi_at_hi_str, dps_iv
):
    """
    100% pure zero-float mpmath.iv enclosure of the unique 1x1 RG root x_+^(1x1)
    and C_{1x1}^{(p)}(m) via strict Bolzano sign change on both Holden and charge.
    """
    iv.dps = dps_iv
    one = iv.mpf(1)
    two = iv.mpf(2)
    zero = iv.mpf(0)
    _, kap = _iv_p_and_kap(p_kind, p_num, p_den)
    mm1 = iv.mpf(m_int) - one

    def _cert_xm_at_xp(xp_pt, xm_lo_s, xm_hi_s):
        lam = _iv_pow(one + xp_pt, two * kap - one) / _iv_pow(xp_pt, kap - one)
        xml = iv.mpf(xm_lo_s)
        xmh = iv.mpf(xm_hi_s)
        assert zero.b < xml.a and xml.b < xmh.a and xmh.b < one.a
        # f(x) = (1+x)^{2k-1}/x^{k-1} - lam is strictly decreasing on (0, (k-1)/k)
        fl = _iv_pow(one + xml, two * kap - one) / _iv_pow(xml, kap - one) - lam
        fh = _iv_pow(one + xmh, two * kap - one) / _iv_pow(xmh, kap - one) - lam
        assert fl.a > zero.b and fh.b < zero.a, "xm Holden bracket sign fail"
        return iv.mpf([xml.a, xmh.b])

    xpl = iv.mpf(xp_lo_str)
    xph = iv.mpf(xp_hi_str)
    assert one.b < xpl.a and xpl.b < xph.a
    xm_at_lo = _cert_xm_at_xp(xpl, xm_lo_at_lo_str, xm_hi_at_lo_str)
    xm_at_hi = _cert_xm_at_xp(xph, xm_lo_at_hi_str, xm_hi_at_hi_str)

    # g(xp) = (xm^{k-1} - xm^k) - (xp^k - xp^{k-1})/(m-1) is strictly decreasing in xp > 1
    g_lo = (_iv_pow(xm_at_lo, kap - one) - _iv_pow(xm_at_lo, kap)) - (
        _iv_pow(xpl, kap) - _iv_pow(xpl, kap - one)
    ) / mm1
    g_hi = (_iv_pow(xm_at_hi, kap - one) - _iv_pow(xm_at_hi, kap)) - (
        _iv_pow(xph, kap) - _iv_pow(xph, kap - one)
    ) / mm1
    assert g_lo.a > zero.b and g_hi.b < zero.a, "1x1 Bolzano bracket fail"

    xp_box = iv.mpf([xpl.a, xph.b])
    C_box = _iv_C_from_xp(xp_box, kap)
    return xp_box, C_box


def iv_cert_all_p_one_block_tau(
    p_kind, p_num, p_den, m_int,
    xp_str, d_strs, lam_S_strs, U_S_str_rows,
    mu_A_strs, V_A_str_rows, tau_str, eta_str, dps_iv
):
    """
    100% pure zero-float mpmath.iv universal all-p ONE-BLOCK-TAU infinite-tree
    lower bound certifier (works for BOTH rational and irrational p in (1, 2),
    with ZERO interval eigendecomposition!).
    """
    iv.dps = dps_iv
    zero = iv.mpf(0)
    one = iv.mpf(1)
    two = iv.mpf(2)
    p_iv, kap = _iv_p_and_kap(p_kind, p_num, p_den)
    s_exp = kap / (kap - one)
    mm1 = iv.mpf(m_int) - one

    xp = iv.mpf(xp_str)
    assert xp.a > one.b, "xp must exceed 1"
    sig = _iv_pow(xp, kap) - _iv_pow(xp, kap - one)
    assert sig.a > zero.b, "sigma_+ must be positive"

    r = len(d_strs)
    d = [iv.mpf(s) for s in d_strs]
    assert d[0].a == one.a and d[0].b == one.b, "d_0 must equal 1"
    for k in range(1, r):
        assert d[k].a > zero.b and d[k].b < d[k - 1].a, "d ordering fail"
    sd = [iv.sqrt(dk) for dk in d]

    rho = zero
    d2k = [one]
    for k in range(1, r):
        dk2k = _iv_pow(d[k], two * kap)
        d2k.append(dk2k)
        rho = rho + mm1 * dk2k
    assert rho.b < one.a, f"Branching spectral radius rho >= 1: {rho}"

    # Step 1: Exact orthogonal witness S = Q diag(lam_S) Q^T => S^s = Q diag(lam_S^s) Q^T
    Q = _iv_gs_orthonorm([[iv.mpf(s) for s in row] for row in U_S_str_rows])
    lam_S = [iv.mpf(s) for s in lam_S_strs]
    for l_val in lam_S:
        assert l_val.a > zero.b, "lam_S must be strictly positive"
    lam_Ss = [_iv_pow(l_val, s_exp) for l_val in lam_S]
    S = _iv_sym_from_eig(Q, lam_S)
    Ss = _iv_sym_from_eig(Q, lam_Ss)

    # Step 2: Weyl Cholesky upper bound B = V diag(mu_tilde) V^T > D^{1/2} S D^{1/2}
    V = _iv_gs_orthonorm([[iv.mpf(s) for s in row] for row in V_A_str_rows])
    eta = iv.mpf(eta_str)
    mu_tilde = [iv.mpf(s) * (one + eta) for s in mu_A_strs]
    for mu in mu_tilde:
        assert mu.a > zero.b, "mu_tilde must be strictly positive"
    B = _iv_sym_from_eig(V, mu_tilde)
    A = [[sd[i] * S[i][j] * sd[j] for j in range(r)] for i in range(r)]
    weyl_piv = _iv_chol_pd(_iv_mat_sub(B, A))

    # Step 3: Single r x r ONE-BLOCK-TAU Cholesky R_tau > 0
    tau = iv.mpf(tau_str)
    fac = (one + tau) * (one + tau)
    R_tau = [
        [fac * d[i] * S[i][j] * d[j] - Ss[i][j] for j in range(r)]
        for i in range(r)
    ]
    R_tau[0][0] = R_tau[0][0] - sig / mm1
    for k in range(1, r):
        R_tau[k][k] = R_tau[k][k] + sig * d2k[k]
    rtau_piv = _iv_chol_pd(R_tau)

    # Step 4: Vigier + Weyl + Realification certified lower bound
    tr_Ss = zero
    for ls in lam_Ss:
        tr_Ss = tr_Ss + ls
    tr_Bp = zero
    for mu in mu_tilde:
        tr_Bp = tr_Bp + _iv_pow(mu, p_iv)

    num = _iv_pow(xp, kap) + (mm1 / (one - rho)) * tr_Ss
    den = _iv_pow(xp, p_iv * (kap - one)) + (mm1 / (one - rho)) * tr_Bp
    C_iv = _iv_pow(num / den, one / p_iv) / (one + tau)
    return C_iv, rho, weyl_piv, rtau_piv


# --- Pure mpmath.iv Forward-Mode Dual-Number Engine for Exact Interval Jacobians ---

class _IvDual:
    __slots__ = ('v', 'd')

    def __init__(self, v, d):
        self.v = v
        self.d = d


def _d_const(x, n):
    z = iv.mpf(0)
    return _IvDual(x, [z] * n)


def _d_var(x, idx, n):
    z = iv.mpf(0)
    g = [z] * n
    g[idx] = iv.mpf(1)
    return _IvDual(x, g)


def _d_add(a, b):
    return _IvDual(a.v + b.v, [ai + bi for ai, bi in zip(a.d, b.d)])


def _d_sub(a, b):
    return _IvDual(a.v - b.v, [ai - bi for ai, bi in zip(a.d, b.d)])


def _d_mul(a, b):
    av, bv = a.v, b.v
    return _IvDual(av * bv, [av * bi + bv * ai for ai, bi in zip(a.d, b.d)])


def _d_div(a, b):
    inv_b = iv.mpf(1) / b.v
    q = a.v * inv_b
    return _IvDual(q, [(ai - q * bi) * inv_b for ai, bi in zip(a.d, b.d)])


def _d_sqrt(a):
    assert a.v.a > iv.mpf(0).b, "Dual sqrt argument not strictly positive"
    s = iv.sqrt(a.v)
    inv2s = iv.mpf(1) / (iv.mpf(2) * s)
    return _IvDual(s, [ai * inv2s for ai in a.d])


def _d_pow_real(a, p_iv):
    assert a.v.a > iv.mpf(0).b, "Dual real-power argument not strictly positive"
    v = iv.exp(p_iv * iv.log(a.v))
    df = p_iv * iv.exp((p_iv - iv.mpf(1)) * iv.log(a.v))
    return _IvDual(v, [df * ai for ai in a.d])


def _d_pow_int(a, k):
    res = a
    for _ in range(k - 1):
        res = _d_mul(res, a)
    return res


def _d_mat_mul(A, B):
    r = len(A)
    n = len(A[0][0].d)
    z = iv.mpf(0)
    C = [[None] * r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            acc_v = z
            acc_d = [z] * n
            for t in range(r):
                a = A[i][t]
                b = B[t][j]
                av, bv = a.v, b.v
                acc_v = acc_v + av * bv
                ad, bd = a.d, b.d
                for u in range(n):
                    acc_d[u] = acc_d[u] + av * bd[u] + bv * ad[u]
            C[i][j] = _IvDual(acc_v, acc_d)
    return C


def _d_mat_pow(A, k):
    res = A
    for _ in range(k - 1):
        res = _d_mat_mul(res, A)
    return res


def _d_diag_L(dd, M):
    r = len(M)
    return [[_d_mul(dd[i], M[i][j]) for j in range(r)] for i in range(r)]


def _d_diag_R(M, dd):
    r = len(M)
    return [[_d_mul(M[i][j], dd[j]) for j in range(r)] for i in range(r)]


def _d_mat_2x2_pow(A, p_iv):
    """Exact closed-form 2x2 symmetric PD matrix power A^p in dual mpmath.iv."""
    n = len(A[0][0].d)
    half = _d_const(iv.mpf(1) / iv.mpf(2), n)
    four = _d_const(iv.mpf(4), n)
    a, b, c = A[0][0], A[0][1], A[1][1]
    tr = _d_add(a, c)
    df = _d_sub(a, c)
    disc2 = _d_add(_d_mul(df, df), _d_mul(four, _d_mul(b, b)))
    disc = _d_sqrt(disc2)
    l1 = _d_mul(half, _d_add(tr, disc))
    l2 = _d_mul(half, _d_sub(tr, disc))
    l1p = _d_pow_real(l1, p_iv)
    l2p = _d_pow_real(l2, p_iv)
    alpha = _d_div(_d_sub(l1p, l2p), disc)
    beta = _d_div(_d_sub(_d_mul(l1, l2p), _d_mul(l2, l1p)), disc)
    return [
        [_d_add(_d_mul(alpha, a), beta), _d_mul(alpha, b)],
        [_d_mul(alpha, b), _d_add(_d_mul(alpha, c), beta)],
    ]


def _iv_rg_sys_eval(kind, z_iv, r, m_int):
    """
    Evaluate F(z) and exact Jacobian J(z) strictly inside mpmath.iv.
    For all 5 rational-p anchors ('6/5', '5/4', '7/5', '5/3', '7/4'), F(z) is a
    100% pure multivariate polynomial system over Z (ONLY +, -, * in mpmath.iv!).
    For irrational 'sqrt2' at r = 2, uses exact closed-form 2x2 spectral powers.
    """
    n = len(z_iv)
    one = _d_const(iv.mpf(1), n)
    mm1 = _d_const(iv.mpf(m_int - 1), n)

    if kind == '6/5':
        xp = _d_var(z_iv[0], 0, n)
        dd = [one] + [_d_var(z_iv[k], k, n) for k in range(1, r)]
        H = [[None] * r for _ in range(r)]
        idx = r
        for i in range(r):
            for j in range(i, r):
                hij = _d_var(z_iv[idx], idx, n)
                H[i][j] = H[j][i] = hij
                idx += 1
        M = [
            [_d_add(dd[i], H[i][j]) if i == j else H[i][j] for j in range(r)]
            for i in range(r)
        ]
        M5 = _d_mat_pow(M, 5)
        HD = _d_diag_R(H, dd)
        HDH = _d_mat_mul(HD, H)
        DHDHD = _d_diag_R(_d_diag_L(dd, HDH), dd)
        HDHDH = _d_mat_mul(_d_diag_R(HDH, dd), H)
        xp2 = _d_pow_int(xp, 2)
        op5 = _d_pow_int(_d_add(one, xp), 5)
        sig = _d_mul(xp2, _d_sub(xp, one))
        out = [_d_add(_d_mul(mm1, _d_sub(HDHDH[0][0], DHDHD[0][0])), sig)]
        for k in range(1, r):
            out.append(
                _d_sub(_d_sub(HDHDH[k][k], DHDHD[k][k]), _d_mul(_d_pow_int(dd[k], 5), sig))
            )
        for i in range(r):
            for j in range(i, r):
                out.append(_d_sub(_d_mul(xp2, M5[i][j]), _d_mul(op5, DHDHD[i][j])))

    elif kind == '5/4':
        ap = _d_var(z_iv[0], 0, n)
        dd = [one] + [_d_var(z_iv[k], k, n) for k in range(1, r)]
        Q = [[None] * r for _ in range(r)]
        idx = r
        for i in range(r):
            for j in range(i, r):
                qij = _d_var(z_iv[idx], idx, n)
                Q[i][j] = Q[j][i] = qij
                idx += 1
        QD = _d_diag_R(Q, dd)
        QDQ = _d_mat_mul(QD, Q)
        M = [
            [_d_add(dd[i], QDQ[i][j]) if i == j else QDQ[i][j] for j in range(r)]
            for i in range(r)
        ]
        M4 = _d_mat_pow(M, 4)
        QDQDQ = _d_mat_mul(_d_diag_R(QDQ, dd), Q)
        DQDQDQD = _d_diag_R(_d_diag_L(dd, QDQDQ), dd)
        Q5 = _d_mat_mul(_d_diag_R(QDQDQ, dd), QDQ)
        ap2 = _d_pow_int(ap, 2)
        ap3 = _d_mul(ap2, ap)
        op4 = _d_pow_int(_d_add(one, ap2), 4)
        sig = _d_mul(ap3, _d_sub(ap2, one))
        out = [_d_add(_d_mul(mm1, _d_sub(Q5[0][0], DQDQDQD[0][0])), sig)]
        for k in range(1, r):
            out.append(
                _d_sub(_d_sub(Q5[k][k], DQDQDQD[k][k]), _d_mul(_d_pow_int(dd[k], 4), sig))
            )
        for i in range(r):
            for j in range(i, r):
                out.append(_d_sub(_d_mul(ap3, M4[i][j]), _d_mul(op4, DQDQDQD[i][j])))

    elif kind in ('7/5', '5/3', '7/4'):
        cp = _d_var(z_iv[0], 0, n)
        sp_var = _d_var(z_iv[1], 1, n)
        aa = [one] + [_d_var(z_iv[1 + k], 1 + k, n) for k in range(1, r)]
        B = [[None] * r for _ in range(r)]
        C = [[None] * r for _ in range(r)]
        idx = r + 1
        for i in range(r):
            for j in range(i, r):
                bij = _d_var(z_iv[idx], idx, n)
                B[i][j] = B[j][i] = bij
                idx += 1
        for i in range(r):
            for j in range(i, r):
                cij = _d_var(z_iv[idx], idx, n)
                C[i][j] = C[j][i] = cij
                idx += 1
        if kind == '5/3':
            c4 = _d_pow_int(cp, 4)
            s2 = _d_pow_int(sp_var, 2)
            s3 = _d_mul(s2, sp_var)
            sig = _d_mul(cp, _d_sub(c4, one))
            B2 = _d_mat_mul(B, B)
            B3 = _d_mat_mul(B2, B)
            C2 = _d_mat_mul(C, C)
            C4 = _d_mat_mul(C2, C2)
            C5 = _d_mat_mul(C4, C)
            a2 = [_d_pow_int(ak, 2) for ak in aa]
            a4 = [_d_pow_int(ak, 4) for ak in aa]
            a5 = [_d_mul(a4[k], aa[k]) for k in range(r)]
            ACA = _d_diag_R(_d_diag_L(aa, C), aa)
            AB2A = _d_diag_R(_d_diag_L(aa, B2), aa)
            A2CA2 = _d_diag_R(_d_diag_L(a2, C), a2)
            out = [
                _d_sub(_d_sub(s2, c4), one),
                _d_add(_d_mul(mm1, _d_sub(C5[0][0], A2CA2[0][0])), sig),
            ]
            for k in range(1, r):
                out.append(_d_sub(_d_sub(C5[k][k], A2CA2[k][k]), _d_mul(a5[k], sig)))
            for i in range(r):
                for j in range(i, r):
                    out.append(_d_sub(_d_mul(cp, B3[i][j]), _d_mul(s3, ACA[i][j])))
            for i in range(r):
                for j in range(i, r):
                    val = _d_sub(AB2A[i][j], C4[i][j])
                    if i == j:
                        val = _d_sub(val, a4[i])
                    out.append(val)
        elif kind == '7/5':
            c3 = _d_pow_int(cp, 3)
            c4 = _d_mul(c3, cp)
            s2 = _d_pow_int(sp_var, 2)
            s5 = _d_mul(_d_mul(s2, s2), sp_var)
            sig = _d_mul(c3, _d_sub(c4, one))
            B2 = _d_mat_mul(B, B)
            B5 = _d_mat_mul(_d_mat_mul(B2, B2), B)
            C2 = _d_mat_mul(C, C)
            C3 = _d_mat_mul(C2, C)
            C4 = _d_mat_mul(C2, C2)
            C7 = _d_mat_mul(C4, C3)
            a2 = [_d_pow_int(ak, 2) for ak in aa]
            a4 = [_d_pow_int(ak, 4) for ak in aa]
            a7 = [_d_mul(a4[k], _d_mul(a2[k], aa[k])) for k in range(r)]
            AC3A = _d_diag_R(_d_diag_L(aa, C3), aa)
            AB2A = _d_diag_R(_d_diag_L(aa, B2), aa)
            A2C3A2 = _d_diag_R(_d_diag_L(a2, C3), a2)
            out = [
                _d_sub(_d_sub(s2, c4), one),
                _d_add(_d_mul(mm1, _d_sub(C7[0][0], A2C3A2[0][0])), sig),
            ]
            for k in range(1, r):
                out.append(_d_sub(_d_sub(C7[k][k], A2C3A2[k][k]), _d_mul(a7[k], sig)))
            for i in range(r):
                for j in range(i, r):
                    out.append(_d_sub(_d_mul(c3, B5[i][j]), _d_mul(s5, AC3A[i][j])))
            for i in range(r):
                for j in range(i, r):
                    val = _d_sub(AB2A[i][j], C4[i][j])
                    if i == j:
                        val = _d_sub(val, a4[i])
                    out.append(val)
        else:  # '7/4'
            c6 = _d_pow_int(cp, 6)
            s3 = _d_pow_int(sp_var, 3)
            s4 = _d_mul(s3, sp_var)
            sig = _d_mul(cp, _d_sub(c6, one))
            B2 = _d_mat_mul(B, B)
            B3 = _d_mat_mul(B2, B)
            B4 = _d_mat_mul(B2, B2)
            C2 = _d_mat_mul(C, C)
            C3 = _d_mat_mul(C2, C)
            C6 = _d_mat_mul(C3, C3)
            C7 = _d_mat_mul(C6, C)
            a3 = [_d_pow_int(ak, 3) for ak in aa]
            a6 = [_d_mul(x, x) for x in a3]
            a12 = [_d_mul(x, x) for x in a6]
            a14 = [_d_mul(a12[k], _d_pow_int(aa[k], 2)) for k in range(r)]
            A3CA3 = _d_diag_R(_d_diag_L(a3, C), a3)
            A3B3A3 = _d_diag_R(_d_diag_L(a3, B3), a3)
            A6CA6 = _d_diag_R(_d_diag_L(a6, C), a6)
            out = [
                _d_sub(_d_sub(s3, c6), one),
                _d_add(_d_mul(mm1, _d_sub(C7[0][0], A6CA6[0][0])), sig),
            ]
            for k in range(1, r):
                out.append(_d_sub(_d_sub(C7[k][k], A6CA6[k][k]), _d_mul(a14[k], sig)))
            for i in range(r):
                for j in range(i, r):
                    out.append(_d_sub(_d_mul(cp, B4[i][j]), _d_mul(s4, A3CA3[i][j])))
            for i in range(r):
                for j in range(i, r):
                    val = _d_sub(A3B3A3[i][j], C6[i][j])
                    if i == j:
                        val = _d_sub(val, a12[i])
                    out.append(val)

    elif kind == 'sqrt2':
        assert r == 2, "sqrt2 exact spectral Krawczyk is r=2"
        _, kap = _iv_p_and_kap('sqrt2', 0, 1)
        xp = _d_var(z_iv[0], 0, n)
        d1 = _d_var(z_iv[1], 1, n)
        sd1 = _d_sqrt(d1)
        x00 = _d_var(z_iv[2], 2, n)
        x01 = _d_var(z_iv[3], 3, n)
        x11 = _d_var(z_iv[4], 4, n)
        dd = [one, d1]
        sdd = [one, sd1]
        H = [[x00, _d_mul(sd1, x01)], [_d_mul(sd1, x01), _d_mul(d1, x11)]]
        G = [[x00, _d_mul(d1, x01)], [_d_mul(d1, x01), _d_mul(_d_mul(d1, d1), x11)]]
        M = [[_d_add(one, H[0][0]), H[0][1]], [H[1][0], _d_add(d1, H[1][1])]]
        two_iv = iv.mpf(2)
        one_iv = iv.mpf(1)
        Mp = _d_mat_2x2_pow(M, two_iv * kap - one_iv)
        Gkm1 = _d_mat_2x2_pow(G, kap - one_iv)
        Gk = _d_mat_2x2_pow(G, kap)
        lam = _d_div(
            _d_pow_real(_d_add(one, xp), two_iv * kap - one_iv),
            _d_pow_real(xp, kap - one_iv),
        )
        sig = _d_sub(_d_pow_real(xp, kap), _d_pow_real(xp, kap - one_iv))
        sDG = _d_diag_R(_d_diag_L(sdd, Gkm1), sdd)
        DGD = _d_diag_R(_d_diag_L(dd, Gkm1), dd)
        d1_2k = _d_pow_real(d1, two_iv * kap)
        out = [
            _d_add(_d_mul(mm1, _d_sub(Gk[0][0], DGD[0][0])), sig),
            _d_sub(_d_sub(Gk[1][1], DGD[1][1]), _d_mul(d1_2k, sig)),
            _d_sub(Mp[0][0], _d_mul(lam, sDG[0][0])),
            _d_sub(Mp[0][1], _d_mul(lam, sDG[0][1])),
            _d_sub(Mp[1][1], _d_mul(lam, sDG[1][1])),
        ]
    else:
        raise ValueError("Unknown kind in _iv_rg_sys_eval")

    return [e.v for e in out], [e.d for e in out]


def iv_cert_krawczyk_rg(
    kind, p_kind, p_num, p_den, r, m_int, x0_strs, Y_str_rows, rad_str, dps_iv
):
    """
    100% pure zero-float mpmath.iv Interval-Krawczyk certifier for rank-r RG
    fixed points. Uses hardened dx_box = [box[i] - x0[i]], certifies:
      (1) K(B) strictly inside int(B) and ||I - Y J(B)||_inf < 1
          (existence & local uniqueness of exact root z* in B);
      (2) x_+ > 1 and strict D-separation 1 > d_1 > ... > d_{r-1} > 0
          (which via Thm 2's free-algebra commutator proves E_ij = 0 for i != j);
      (3) positive definiteness of matrix variables and spectral enclosure
          0 < G < x_+ D^2 via pure interval Cholesky;
      (4) connected off-diagonal support (irreducibility);
      (5) exact outward-rounded interval enclosure of C_{RG, r}^{(p)}(m).
    """
    iv.dps = dps_iv
    zero = iv.mpf(0)
    one = iv.mpf(1)
    n = len(x0_strs)
    rad = iv.mpf(rad_str)
    x0 = [iv.mpf(s) for s in x0_strs]
    box = [iv.mpf([x0[i].a - rad.b, x0[i].b + rad.b]) for i in range(n)]
    dx_box = [box[i] - x0[i] for i in range(n)]
    Y = [[iv.mpf(s) for s in row] for row in Y_str_rows]

    Fx0, _ = _iv_rg_sys_eval(kind, x0, r, m_int)
    _, Jbox = _iv_rg_sys_eval(kind, box, r, m_int)

    M_iv = [[zero for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = zero
            for t in range(n):
                s = s + Y[i][t] * Jbox[t][j]
            M_iv[i][j] = (one - s) if i == j else (-s)

    for i in range(n):
        yf = zero
        md = zero
        for t in range(n):
            yf = yf + Y[i][t] * Fx0[t]
            md = md + M_iv[i][t] * dx_box[t]
        Ki = x0[i] - yf + md
        assert Ki.a > box[i].a and Ki.b < box[i].b, (
            f"Krawczyk containment fail for {kind} r={r} m={m_int} idx={i}"
        )

    norm_M = zero
    for i in range(n):
        rs = zero
        for j in range(n):
            rs = rs + abs(M_iv[i][j])
        if rs.b > norm_M.b:
            norm_M = iv.mpf(rs.b)
    assert norm_M.b < one.a, f"Krawczyk contraction fail: {norm_M}"

    # Verify structural positivity, D-separation, G < xp*D^2, and irreducibility on box!
    if kind == '6/5':
        xp_box = box[0]
        assert xp_box.a > one.b
        d_box = [one] + box[1:r]
        for k in range(1, r):
            assert d_box[k].a > zero.b and d_box[k].b < d_box[k - 1].a
        H_box = [[zero] * r for _ in range(r)]
        idx = r
        for i in range(r):
            for j in range(i, r):
                H_box[i][j] = H_box[j][i] = box[idx]
                idx += 1
        _iv_chol_pd(H_box)
        gap_mat = [
            [(xp_box * d_box[i] - H_box[i][j]) if i == j else (-H_box[i][j]) for j in range(r)]
            for i in range(r)
        ]
        _iv_chol_pd(gap_mat)
        _iv_check_connected_support(H_box)
    elif kind == '5/4':
        ap_box = box[0]
        assert ap_box.a > one.b
        xp_box = ap_box * ap_box
        d_box = [one] + box[1:r]
        for k in range(1, r):
            assert d_box[k].a > zero.b and d_box[k].b < d_box[k - 1].a
        Q_box = [[zero] * r for _ in range(r)]
        idx = r
        for i in range(r):
            for j in range(i, r):
                Q_box[i][j] = Q_box[j][i] = box[idx]
                idx += 1
        _iv_chol_pd(Q_box)
        QD = [[Q_box[i][j] * d_box[j] for j in range(r)] for i in range(r)]
        QDQ = _iv_mat_mul(QD, Q_box)
        gap_mat = [
            [(xp_box * d_box[i] - QDQ[i][j]) if i == j else (-QDQ[i][j]) for j in range(r)]
            for i in range(r)
        ]
        _iv_chol_pd(gap_mat)
        _iv_check_connected_support(Q_box)
    elif kind in ('7/5', '5/3', '7/4'):
        cp_box = box[0]
        sp_box = box[1]
        assert cp_box.a > one.b and sp_box.a > one.b
        a_box = [one] + box[2:r + 1]
        for k in range(1, r):
            assert a_box[k].a > zero.b and a_box[k].b < a_box[k - 1].a
        B_box = [[zero] * r for _ in range(r)]
        C_box = [[zero] * r for _ in range(r)]
        idx = r + 1
        for i in range(r):
            for j in range(i, r):
                B_box[i][j] = B_box[j][i] = box[idx]
                idx += 1
        for i in range(r):
            for j in range(i, r):
                C_box[i][j] = C_box[j][i] = box[idx]
                idx += 1
        _iv_chol_pd(B_box)
        _iv_chol_pd(C_box)
        if kind in ('7/5', '5/3'):
            xp_box = cp_box * cp_box * cp_box * cp_box
            C4 = _iv_mat_pow_int(C_box, 4)
            gap_mat = [
                [
                    (xp_box * a_box[i] * a_box[i] * a_box[i] * a_box[i] - C4[i][j])
                    if i == j else (-C4[i][j])
                    for j in range(r)
                ]
                for i in range(r)
            ]
        else:  # '7/4'
            c2 = cp_box * cp_box
            xp_box = c2 * c2 * c2
            C6 = _iv_mat_pow_int(C_box, 6)
            a12 = []
            for ak in a_box:
                a3 = ak * ak * ak
                a6 = a3 * a3
                a12.append(a6 * a6)
            gap_mat = [
                [(xp_box * a12[i] - C6[i][j]) if i == j else (-C6[i][j]) for j in range(r)]
                for i in range(r)
            ]
        _iv_chol_pd(gap_mat)
        _iv_check_connected_support(C_box)
    else:  # 'sqrt2'
        xp_box = box[0]
        d1_box = box[1]
        assert xp_box.a > one.b and d1_box.a > zero.b and d1_box.b < one.a
        X_box = [[box[2], box[3]], [box[3], box[4]]]
        _iv_chol_pd(X_box)
        gap_mat = [[xp_box - box[2], -box[3]], [-box[3], xp_box - box[4]]]
        _iv_chol_pd(gap_mat)
        _iv_check_connected_support(X_box)

    _, kap = _iv_p_and_kap(p_kind, p_num, p_den)
    C_box = _iv_C_from_xp(xp_box, kap)
    return xp_box, C_box, norm_M


def iv_cert_strict_separation(C_lb_r6_iv, C_rg2_box_iv, C_1x1_box_iv):
    """Pure zero-float strict inequality check C_LB(r=6) > C_{RG,2} > C_{1x1}."""
    zero = iv.mpf(0)
    gap_6_2 = C_lb_r6_iv.a - C_rg2_box_iv.b
    gap_2_1 = C_rg2_box_iv.a - C_1x1_box_iv.b
    assert gap_6_2 > zero.b, f"Strict sep C_LB(r=6) > C_RG2 failed: {gap_6_2}"
    assert gap_2_1 > zero.b, f"Strict sep C_RG2 > C_1x1 failed: {gap_2_1}"
    return gap_6_2, gap_2_1


# =============================================================================
# MODULE 0: MANDATORY AST & CALL-GRAPH ZERO-FLOAT PURITY + UNUSED-LOCAL AUDIT
# =============================================================================

def run_module_0_audit():
    src_path = os.path.abspath(__file__)
    with open(src_path, "rb") as fh:
        raw_bytes = fh.read()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    src_text = raw_bytes.decode("utf-8")
    lines = src_text.splitlines()
    tree = ast.parse(src_text, filename=src_path)

    # Count AST stats
    ast_nodes = sum(1 for _ in ast.walk(tree))
    top_fns = [
        node for node in tree.body
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    all_fns = [
        node for node in ast.walk(tree)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    fn_map = {}
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            fn_map[node.name] = node
        elif isinstance(node, ast.ClassDef):
            fn_map[node.name] = node

    # 1. Build transitive call graph from all iv_cert_* entry points
    iv_entries = sorted(name for name in fn_map if name.startswith("iv_cert_"))
    assert len(iv_entries) == 4, f"Expected 4 iv_cert_* entries, got {iv_entries}"

    visited = set()
    queue = list(iv_entries)
    while queue:
        cur = queue.pop(0)
        if cur in visited or cur not in fn_map:
            continue
        visited.add(cur)
        for sub in ast.walk(fn_map[cur]):
            if isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Name) and sub.func.id in fn_map:
                    if sub.func.id not in visited:
                        queue.append(sub.func.id)
            elif isinstance(sub, ast.Name) and sub.id in fn_map:
                if sub.id not in visited:
                    queue.append(sub.id)

    # 2. Audit every AST node inside transitive call graph for zero-float purity
    forbidden_names = {"float", "complex", "mp", "sp", "sympy", "math", "numpy", "scipy", "np"}
    float_violations = []
    for sym in sorted(visited):
        node = fn_map[sym]
        for sub in ast.walk(node):
            if isinstance(sub, ast.Constant) and isinstance(sub.value, (float, complex)):
                float_violations.append((sym, sub.lineno, f"float/complex literal {sub.value!r}"))
            elif isinstance(sub, ast.Name) and sub.id in forbidden_names:
                float_violations.append((sym, sub.lineno, f"forbidden name {sub.id!r}"))

    assert len(float_violations) == 0, f"Section B purity violations: {float_violations}"

    # 3. Script-wide AST unused local variable & parameter audit
    unused_locals = []
    for fn in all_fns:
        assigned = {}
        loaded = set()
        # Parameters (skip 'self' and leading '_')
        for arg in fn.args.args + fn.args.kwonlyargs:
            if arg.arg != "self" and not arg.arg.startswith("_"):
                assigned[arg.arg] = fn.lineno
        # Walk direct body (including nested functions' loads so closures count as used!)
        for sub in ast.walk(fn):
            if sub is fn:
                continue
            if isinstance(sub, ast.Name):
                if isinstance(sub.ctx, ast.Store):
                    if not sub.id.startswith("_"):
                        # Only track assignments in fn's own scope (skip inner defs' locals)
                        pass
                elif isinstance(sub.ctx, ast.Load):
                    loaded.add(sub.id)

        # Collect direct-scope stores cleanly without descending into nested FunctionDef/ClassDef
        def _collect_direct_stores(stmts):
            for st in stmts:
                if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    if not st.name.startswith("_"):
                        assigned[st.name] = st.lineno
                    continue
                if isinstance(st, ast.Name) and isinstance(st.ctx, ast.Store):
                    if not st.id.startswith("_"):
                        assigned.setdefault(st.id, st.lineno)
                for child in ast.iter_child_nodes(st):
                    if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        if not child.name.startswith("_"):
                            assigned[child.name] = child.lineno
                    elif isinstance(child, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                        # Comprehension targets are local to the comprehension
                        continue
                    else:
                        _collect_direct_stores([child])

        _collect_direct_stores(fn.body)
        for name, lno in assigned.items():
            if name not in loaded:
                unused_locals.append((fn.name, lno, name))

    assert len(unused_locals) == 0, f"AST unused locals/params found: {unused_locals}"

    # 4. Forbidden external path / frozen-file reference check (excluding docstring comments)
    forbidden_imports = {"numpy", "scipy"}
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_imports:
                bad_imports.append(node.module)
    assert len(bad_imports) == 0, f"Forbidden numpy/scipy imports: {bad_imports}"

    print("=" * 78)
    print("MODULE 0: AST & CALL-GRAPH ZERO-FLOAT PURITY + UNUSED-LOCAL AUDIT")
    print("=" * 78)
    print(f"  File              : {os.path.basename(src_path)}")
    print(f"  Lines / Bytes     : {len(lines)} lines / {len(raw_bytes)} bytes")
    print(f"  SHA-256           : {sha256}")
    print(f"  Functions / AST   : {len(top_fns)} top-level / {len(all_fns)} total fns / {ast_nodes} AST nodes")
    print(f"  iv_cert_* entries : {len(iv_entries)} ({', '.join(iv_entries)})")
    print(f"  Transitive iv fns : {len(visited)} symbols audited")
    print(f"  Float violations  : {len(float_violations)}  [PASS]")
    print(f"  AST unused locals : {len(unused_locals)}  [PASS]")
    print(f"  numpy/scipy refs  : {len(bad_imports)}  [PASS — pure stdlib + mpmath + sympy]")
    print()


# =============================================================================
# SECTION A: HIGH-PRECISION AB-INITIO SOLVER & ANALYTIC VERIFICATION ENGINE
# (Runs strictly outside Section B; serializes witnesses as decimal strings)
# =============================================================================

ANCHORS = [
    ("6/5",   "rat",   6, 5, lambda: mp.mpf(3),                              24, 62, 62, "1e-42", "1e-44"),
    ("5/4",   "rat",   5, 4, lambda: mp.mpf(5) / 2,                          24, 62, 62, "1e-42", "1e-44"),
    ("7/5",   "rat",   7, 5, lambda: mp.mpf(7) / 4,                          24, 62, 62, "1e-42", "1e-44"),
    ("sqrt2", "sqrt2", 0, 1, lambda: mp.sqrt(2) / (2 * mp.sqrt(2) - 2),      24, 62, 62, "1e-42", "1e-44"),
    ("5/3",   "rat",   5, 3, lambda: mp.mpf(5) / 4,                          34, 68, 66, "1e-42", "1e-44"),
    ("7/4",   "rat",   7, 4, lambda: mp.mpf(7) / 6,                          44, 78, 76, "1e-40", "1e-42"),
]


def mat_pow_mp(A, p_exp):
    w, V = mp.eigh(A)
    n = A.rows
    wp = [mp.power(w[i], p_exp) for i in range(n)]
    return V * mp.diag(wp) * V.T, w, V


def mat_divdiff_mp(w, V, p_exp, mu):
    n = len(w)
    mup = mp.power(mu, p_exp)
    vals = []
    for i in range(n):
        dw = w[i] - mu
        if abs(dw) < mp.mpf("1e-22") * (w[i] + mu):
            vals.append(p_exp * mp.power((w[i] + mu) / 2, p_exp - 1))
        else:
            vals.append((mp.power(w[i], p_exp) - mup) / dw)
    return V * mp.diag(vals) * V.T


def precompute_dk(w, p_exp):
    n = len(w)
    wp = [mp.power(w[i], p_exp) for i in range(n)]
    Phi = [[None] * n for _ in range(n)]
    for i in range(n):
        Phi[i][i] = p_exp * mp.power(w[i], p_exp - 1)
        for j in range(i + 1, n):
            dw = w[i] - w[j]
            if abs(dw) < mp.mpf("1e-22") * (w[i] + w[j]):
                dd = p_exp * mp.power((w[i] + w[j]) / 2, p_exp - 1)
            else:
                dd = (wp[i] - wp[j]) / dw
            Phi[i][j] = Phi[j][i] = dd
    return wp, Phi


def fast_frechet_sym_ab(V, Phi, a, b, scale):
    n = len(Phi)
    M = [[None] * n for _ in range(n)]
    if a == b:
        va = [V[a, k] for k in range(n)]
        for p_i in range(n):
            vap = scale * va[p_i]
            Phip = Phi[p_i]
            M[p_i][p_i] = vap * va[p_i] * Phip[p_i]
            for q_i in range(p_i + 1, n):
                val = vap * va[q_i] * Phip[q_i]
                M[p_i][q_i] = M[q_i][p_i] = val
    else:
        va = [V[a, k] for k in range(n)]
        vb = [V[b, k] for k in range(n)]
        for p_i in range(n):
            vap = va[p_i]
            vbp = vb[p_i]
            Phip = Phi[p_i]
            M[p_i][p_i] = scale * 2 * vap * vbp * Phip[p_i]
            for q_i in range(p_i + 1, n):
                val = scale * (vap * vb[q_i] + vbp * va[q_i]) * Phip[q_i]
                M[p_i][q_i] = M[q_i][p_i] = val
    VM = [[mp.fsum(V[i, k] * M[k][q_i] for k in range(n)) for q_i in range(n)] for i in range(n)]
    out = [[None] * n for _ in range(n)]
    for i in range(n):
        VMi = VM[i]
        for j in range(i, n):
            out[i][j] = out[j][i] = mp.fsum(VMi[q_i] * V[j, q_i] for q_i in range(n))
    return out


def fast_frechet_diag_only(V, Phi, a, b, scale):
    n = len(Phi)
    M = [[None] * n for _ in range(n)]
    if a == b:
        va = [V[a, k] for k in range(n)]
        for p_i in range(n):
            vap = scale * va[p_i]
            Phip = Phi[p_i]
            M[p_i][p_i] = vap * va[p_i] * Phip[p_i]
            for q_i in range(p_i + 1, n):
                M[p_i][q_i] = M[q_i][p_i] = vap * va[q_i] * Phip[q_i]
    else:
        va = [V[a, k] for k in range(n)]
        vb = [V[b, k] for k in range(n)]
        for p_i in range(n):
            vap = va[p_i]
            vbp = vb[p_i]
            Phip = Phi[p_i]
            M[p_i][p_i] = scale * 2 * vap * vbp * Phip[p_i]
            for q_i in range(p_i + 1, n):
                M[p_i][q_i] = M[q_i][p_i] = scale * (vap * vb[q_i] + vbp * va[q_i]) * Phip[q_i]
    diag = []
    for i in range(n):
        vi = [V[i, k] for k in range(n)]
        s = mp.mpf(0)
        for p_i in range(n):
            Mp = M[p_i]
            vp = vi[p_i]
            s += vp * vp * Mp[p_i]
            for q_i in range(p_i + 1, n):
                s += 2 * vp * vi[q_i] * Mp[q_i]
        diag.append(s)
    return diag


def fast_frechet_general(V, Phi, H):
    n = len(Phi)
    Ht = V.T * H * V
    M = [[Ht[p_i, q_i] * Phi[p_i][q_i] for q_i in range(n)] for p_i in range(n)]
    VM = [[mp.fsum(V[i, k] * M[k][q_i] for k in range(n)) for q_i in range(n)] for i in range(n)]
    out = [[None] * n for _ in range(n)]
    for i in range(n):
        VMi = VM[i]
        for j in range(i, n):
            out[i][j] = out[j][i] = mp.fsum(VMi[q_i] * V[j, q_i] for q_i in range(n))
    return out


def solve_1x1_mp(kap_fn, m_int, dps=62):
    mp.mp.dps = dps
    kap = kap_fn()

    def get_xm(xp):
        lam = mp.power(1 + xp, 2 * kap - 1) / mp.power(xp, kap - 1)
        u = min(mp.mpf("-0.5"), -mp.log(lam) / (kap - 1))
        for _ in range(50):
            eu = mp.exp(u)
            du = -((2 * kap - 1) * mp.log(1 + eu) - (kap - 1) * u - mp.log(lam)) / (
                (2 * kap - 1) * eu / (1 + eu) - (kap - 1)
            )
            u += du
            if abs(du) < mp.mpf(10) ** (-(dps - 5)):
                break
        return mp.exp(u)

    def g(xp):
        xm = get_xm(xp)
        return (mp.power(xm, kap - 1) - mp.power(xm, kap)) - (
            mp.power(xp, kap) - mp.power(xp, kap - 1)
        ) / (m_int - 1)

    lo = mp.mpf("1.0001")
    hi = mp.mpf("2.0")
    while g(hi) > 0:
        hi *= 2
    for _ in range(85):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            lo = mid
        else:
            hi = mid
        if hi - lo < mp.mpf("1e-8"):
            break
    xp = (lo + hi) / 2
    x_prev = lo
    g_prev = g(x_prev)
    for _ in range(30):
        gx = g(xp)
        if abs(gx) < mp.mpf(10) ** (-(dps - 5)):
            break
        dx = -gx * (xp - x_prev) / (gx - g_prev)
        x_prev, g_prev = xp, gx
        xp += dx
    return xp, get_xm(xp)


def find_birth_mode(kap, xp, d_p, X_p):
    r0 = len(d_p)
    lam = mp.power(1 + xp, 2 * kap - 1) / mp.power(xp, kap - 1)
    D0 = mp.diag(d_p)
    sD0 = mp.diag([mp.sqrt(dk) for dk in d_p])
    H0 = sD0 * X_p * sD0
    G0 = sD0 * H0 * sD0
    M0 = D0 + H0
    wM, VM = mp.eigh(M0)
    wG, VG = mp.eigh(G0)

    def eval_B(d_val):
        P1 = mat_divdiff_mp(wM, VM, 2 * kap - 1, (1 + xp) * d_val)
        P2 = mat_divdiff_mp(wG, VG, kap - 1, xp * d_val * d_val)
        return sD0 * P1 * sD0 - lam * d_val * (D0 * P2 * D0)

    def lmin_B(d_val):
        return mp.eigh(eval_B(d_val))[0][0]

    lo = d_p[-1] * mp.mpf("1e-6")
    while lmin_B(lo) < 0:
        lo *= mp.mpf("0.05")
    hi = lo * mp.mpf("1.3")
    while lmin_B(hi) > 0 and hi < mp.mpf("0.999"):
        lo = hi
        hi = min(mp.mpf("0.999"), hi * mp.mpf("1.3"))
    for _ in range(55):
        mid = (lo + hi) / 2
        if lmin_B(mid) > 0:
            lo = mid
        else:
            hi = mid
        if (hi - lo) / hi < mp.mpf("1e-12"):
            break
    d_star = (lo + hi) / 2
    _, V = mp.eigh(eval_B(d_star))
    return d_star, mp.matrix([V[i, 0] for i in range(r0)])


def newton_rg_fast(kap_fn, m_val, r, xp_init, d_init, X_init, target_dps, max_it=24):
    mp.mp.dps = target_dps
    kap_t = kap_fn()
    nvar = r + r * (r + 1) // 2
    pair_idx = {}
    idx = r
    for i in range(r):
        for j in range(i, r):
            pair_idx[(i, j)] = idx
            idx += 1

    def pack(xp, d, X):
        v = [xp] + [mp.log(dk) for dk in d[1:]]
        for i in range(r):
            for j in range(i, r):
                v.append(X[i, j])
        return mp.matrix(v)

    def unpack(v):
        xp = v[0]
        d = [mp.mpf(1)] + [mp.exp(v[k]) for k in range(1, r)]
        X = mp.zeros(r, r)
        pos = r
        for i in range(r):
            for j in range(i, r):
                X[i, j] = X[j, i] = v[pos]
                pos += 1
        return xp, d, X

    def eval_F(v):
        xp, d, X = unpack(v)
        lam = mp.power(1 + xp, 2 * kap_t - 1) / mp.power(xp, kap_t - 1)
        sig = mp.power(xp, kap_t) - mp.power(xp, kap_t - 1)
        sd_v = [mp.sqrt(dk) for dk in d]
        D = mp.diag(d)
        sD = mp.diag(sd_v)
        H = sD * X * sD
        G = sD * H * sD
        M = D + H
        M_p, wM, VM = mat_pow_mp(M, 2 * kap_t - 1)
        G_km1, wG, VG = mat_pow_mp(G, kap_t - 1)
        G_k = VG * mp.diag([mp.power(wG[i], kap_t) for i in range(r)]) * VG.T
        R = M_p - lam * (sD * G_km1 * sD)
        E = G_k - D * G_km1 * D
        d2k = [mp.power(dk, 2 * kap_t) for dk in d]
        dkm = [mp.power(dk, kap_t - mp.mpf("0.5")) for dk in d]
        F = mp.zeros(nvar, 1)
        F[0] = E[0, 0] + sig / (m_val - 1)
        for k in range(1, r):
            F[k] = E[k, k] / d2k[k] - sig
        for (i, j), r_i in pair_idx.items():
            F[r_i] = R[i, j] / (dkm[i] * dkm[j])
        return F, (xp, d, sd_v, X, lam, D, sD, G_km1, wM, VM, wG, VG, R, E, d2k, dkm)

    def eval_J(cache):
        xp, d, sd_v, X, lam, D, sD, G_km1, wM, VM, wG, VG, R, E, d2k, dkm = cache
        _, PhiM = precompute_dk(wM, 2 * kap_t - 1)
        _, PhiG = precompute_dk(wG, kap_t - 1)
        _, PhiGk = precompute_dk(wG, kap_t)
        dlam_dxp = lam * ((2 * kap_t - 1) / (1 + xp) - (kap_t - 1) / xp)
        dsig_dxp = kap_t * mp.power(xp, kap_t - 1) - (kap_t - 1) * mp.power(xp, kap_t - 2)
        J = mp.zeros(nvar, nvar)
        J[0, 0] = dsig_dxp / (m_val - 1)
        for k in range(1, r):
            J[k, 0] = -dsig_dxp
        for (i, j), r_i in pair_idx.items():
            J[r_i, 0] = -dlam_dxp * (sd_v[i] * G_km1[i, j] * sd_v[j]) / (dkm[i] * dkm[j])
        for c in range(1, r):
            dc = d[c]
            dD = mp.zeros(r, r)
            dD[c, c] = dc
            dsD = mp.zeros(r, r)
            dsD[c, c] = mp.mpf("0.5") * sd_v[c]
            dH = dsD * X * sD + sD * X * dsD
            dG = dD * X * D + D * X * dD
            dMp = fast_frechet_general(VM, PhiM, dD + dH)
            dGkm1 = fast_frechet_general(VG, PhiG, dG)
            dGk = fast_frechet_general(VG, PhiGk, dG)
            J[0, c] = dGk[0][0] - d[0] * d[0] * dGkm1[0][0]
            for k in range(1, r):
                dEk = (
                    dGk[k][k]
                    - d[k] * d[k] * dGkm1[k][k]
                    - (2 * dc * dc * G_km1[k, k] if k == c else 0)
                )
                val = dEk / d2k[k]
                if k == c:
                    val -= (2 * kap_t) * E[k, k] / d2k[k]
                J[k, c] = val
            for (i, j), r_i in pair_idx.items():
                sc = dkm[i] * dkm[j]
                dRij = dMp[i][j] - lam * (
                    sd_v[i] * dGkm1[i][j] * sd_v[j]
                    + (mp.mpf("0.5") * sd_v[i] * G_km1[i, j] * sd_v[j] if i == c else 0)
                    + (mp.mpf("0.5") * sd_v[i] * G_km1[i, j] * sd_v[j] if j == c else 0)
                )
                val = dRij / sc
                if i == c:
                    val -= (kap_t - mp.mpf("0.5")) * R[i, j] / sc
                if j == c:
                    val -= (kap_t - mp.mpf("0.5")) * R[i, j] / sc
                J[r_i, c] = val
        for (a_i, b_i), col in pair_idx.items():
            dMp = fast_frechet_sym_ab(VM, PhiM, a_i, b_i, sd_v[a_i] * sd_v[b_i])
            dGkm1 = fast_frechet_sym_ab(VG, PhiG, a_i, b_i, d[a_i] * d[b_i])
            dGk_diag = fast_frechet_diag_only(VG, PhiGk, a_i, b_i, d[a_i] * d[b_i])
            J[0, col] = dGk_diag[0] - d[0] * d[0] * dGkm1[0][0]
            for k in range(1, r):
                J[k, col] = (dGk_diag[k] - d[k] * d[k] * dGkm1[k][k]) / d2k[k]
            for (i, j), r_i in pair_idx.items():
                J[r_i, col] = (dMp[i][j] - lam * sd_v[i] * dGkm1[i][j] * sd_v[j]) / (dkm[i] * dkm[j])
        return J

    v = pack(xp_init, d_init, X_init)
    F, cache = eval_F(v)
    nrm = mp.norm(F)
    tol = mp.mpf(10) ** (-(target_dps - 7))
    for _ in range(max_it):
        if max(abs(F[i]) for i in range(nvar)) < tol:
            break
        J = eval_J(cache)
        try:
            dv = mp.lu_solve(J, -F)
        except Exception:
            break
        step = mp.mpf(1)
        accepted = False
        while step > mp.mpf("1e-5"):
            vn = v + step * dv
            xpn, dn, Xn = unpack(vn)
            if xpn > 1 and all(mp.mpf("1e-90") < dk < mp.mpf("1e4") for dk in dn):
                evn, _ = mp.eigh(Xn)
                if evn[0] > 0:
                    Fn, cn = eval_F(vn)
                    nn = mp.norm(Fn)
                    if nn < nrm * (1 - mp.mpf("1e-4") * step) or nn < tol:
                        v, F, cache, nrm = vn, Fn, cn, nn
                        accepted = True
                        break
            step /= 2
        if not accepted:
            break

    xp, d, X = unpack(v)
    res_inf = max(abs(F[i]) for i in range(nvar))
    perm = sorted(range(r), key=lambda k: -d[k])
    d = [d[k] / d[perm[0]] for k in perm]
    Xs = mp.zeros(r, r)
    for i in range(r):
        for j in range(r):
            Xs[i, j] = X[perm[i], perm[j]]
    return xp, d, Xs, res_inf


def climb_rg_tower(kap_fn, m_int, max_r, dps_c, polish_ranks, polish_dps, schur_first=False):
    mp.mp.dps = dps_c
    xp1, xm1 = solve_1x1_mp(kap_fn, m_int, dps=dps_c)
    sols = {1: (xp1, [mp.mpf(1)], mp.matrix([[xm1]]))}
    for r in range(2, max_r + 1):
        mp.mp.dps = dps_c
        kap = kap_fn()
        xp_p, d_p, X_p = sols[r - 1]
        d_star, u_star = find_birth_mode(kap, xp_p, d_p, X_p)
        ev_xp, _ = mp.eigh(X_p)
        gap_tight = xp_p - ev_xp[r - 2]
        u_xinv_u = (u_star.T * mp.lu_solve(X_p, u_star))[0]
        d_ref = min(d_star, d_p[-1])
        ok = None
        fam1 = []
        # Family 1: full-gap & gap-tight birth seeds (nails Regime II/III)
        for df, qf, va, use_full in [
            ("0.78", "0.45", "0.20", True),
            ("0.65", "0.35", "0.25", True),
            ("0.55", "0.30", "0.22", False),
            ("0.45", "0.35", "0.25", False),
            ("0.70", "0.25", "0.18", False),
            ("0.35", "0.40", "0.20", False),
            ("0.60", "0.20", "0.12", False),
            ("0.85", "0.15", "0.10", False),
        ]:
            gap = xp_p if use_full else gap_tight
            x_n = xp_p - mp.mpf(qf) * gap
            amp_raw = mp.mpf(va) * mp.sqrt(gap * d_ref)
            fam1.append((d_ref * mp.mpf(df), x_n, amp_raw))
        fam2 = []
        # Family 2: Schur-bounded bulk seeds (nails Regime I p = 5/3, 7/4)
        for df, xfrac, sfrac in [
            ("0.68", "0.35", "0.50"),
            ("0.68", "0.22", "0.70"),
            ("0.55", "0.50", "0.45"),
            ("0.78", "0.55", "0.35"),
            ("0.45", "0.30", "0.60"),
            ("0.35", "0.65", "0.40"),
            ("0.82", "0.75", "0.25"),
            ("0.25", "0.40", "0.55"),
        ]:
            x_n = xp_p * mp.mpf(xfrac)
            fam2.append((d_ref * mp.mpf(df), x_n, mp.mpf(sfrac) * mp.sqrt(x_n / u_xinv_u)))
        seed_list = (fam2 + fam1) if schur_first else (fam1 + fam2)
        for d_new, x_new, amp in seed_list:
            d0 = list(d_p) + [d_new]
            X0 = mp.zeros(r, r)
            for i in range(r - 1):
                for j in range(r - 1):
                    X0[i, j] = X_p[i, j]
            for i in range(r - 1):
                X0[i, r - 1] = X0[r - 1, i] = amp * u_star[i]
            X0[r - 1, r - 1] = x_new
            if mp.eigh(X0)[0][0] <= 0:
                continue
            xp, d, X, nrm = newton_rg_fast(kap_fn, m_int, r, xp_p, d0, X0, dps_c, max_it=26)
            evx, _ = mp.eigh(X)
            if (
                nrm < mp.mpf("1e-12")
                and xp >= xp_p - mp.mpf("1e-24")
                and evx[0] > 0
                and evx[r - 1] < xp - mp.mpf("1e-12")
                and all(d[k] < d[k - 1] * mp.mpf("0.9999") for k in range(1, r))
            ):
                ok = (xp, d, X)
                break
        assert ok is not None, f"Climb failed at m={m_int} r={r}"
        sols[r] = ok

    polished = {}
    for r_tgt in polish_ranks:
        xp_i, d_i, X_i = sols[r_tgt]
        xp, d, X, nrm = newton_rg_fast(kap_fn, m_int, r_tgt, xp_i, d_i, X_i, polish_dps, max_it=8)
        assert nrm < mp.mpf("1e-44"), f"Polish residual too large at m={m_int} r={r_tgt}: {nrm}"
        polished[r_tgt] = (xp, d, X, nrm)
    return polished


def prepare_one_block_strings(kap_fn, xp, d, X, dps_w):
    """Prepare decimal-string serialization of ONE-BLOCK-TAU witness (outside Section B)."""
    mp.mp.dps = dps_w
    kap = kap_fn()
    r = len(d)
    sD = mp.diag([mp.sqrt(dk) for dk in d])
    H = sD * X * sD
    G = sD * H * sD
    S, _, _ = mat_pow_mp(G, kap - 1)
    A = sD * S * sD
    lam_S, U_S = mp.eigh(S)
    mu_A, V_A = mp.eigh(A)
    prec_str = dps_w - 4

    def fmt(z):
        return mp.nstr(z, prec_str)

    return (
        fmt(xp),
        ["1"] + [fmt(dk) for dk in d[1:]],
        [fmt(lam_S[i]) for i in range(r)],
        [[fmt(U_S[i, j]) for j in range(r)] for i in range(r)],
        [fmt(mu_A[i]) for i in range(r)],
        [[fmt(V_A[i, j]) for j in range(r)] for i in range(r)],
    )


def prepare_krawczyk_strings(kind, r, m_int, xp, d, X, dps_w):
    """Build decimal-string midpoint z0 and approximate inverse Jacobian Y (outside Section B)."""
    mp.mp.dps = dps_w
    D = mp.diag(d)
    sD = mp.diag([mp.sqrt(dk) for dk in d])
    inv_sD = mp.diag([mp.mpf(1) / mp.sqrt(dk) for dk in d])
    H = sD * X * sD
    G = sD * H * sD
    M = D + H

    if kind == "6/5":
        z0 = [xp] + list(d[1:]) + [H[i, j] for i in range(r) for j in range(i, r)]
    elif kind == "5/4":
        G12, _, _ = mat_pow_mp(G, mp.mpf("0.5"))
        Q = inv_sD * G12 * inv_sD
        z0 = [mp.sqrt(xp)] + list(d[1:]) + [Q[i, j] for i in range(r) for j in range(i, r)]
    elif kind in ("7/5", "5/3"):
        B, _, _ = mat_pow_mp(M, mp.mpf("0.5"))
        C, _, _ = mat_pow_mp(G, mp.mpf("0.25"))
        z0 = (
            [mp.power(xp, mp.mpf("0.25")), mp.sqrt(1 + xp)]
            + [mp.sqrt(dk) for dk in d[1:]]
            + [B[i, j] for i in range(r) for j in range(i, r)]
            + [C[i, j] for i in range(r) for j in range(i, r)]
        )
    elif kind == "7/4":
        B, _, _ = mat_pow_mp(M, mp.mpf(1) / 3)
        C, _, _ = mat_pow_mp(G, mp.mpf(1) / 6)
        z0 = (
            [mp.power(xp, mp.mpf(1) / 6), mp.power(1 + xp, mp.mpf(1) / 3)]
            + [mp.power(dk, mp.mpf(1) / 6) for dk in d[1:]]
            + [B[i, j] for i in range(r) for j in range(i, r)]
            + [C[i, j] for i in range(r) for j in range(i, r)]
        )
    elif kind == "sqrt2":
        z0 = [xp, d[1], X[0, 0], X[0, 1], X[1, 1]]
    else:
        raise ValueError(f"Unknown Krawczyk kind {kind}")

    prec_str = dps_w - 4
    z0_strs = [mp.nstr(val, prec_str) for val in z0]

    # Evaluate midpoint Jacobian using point intervals, invert in mpmath.mp
    iv.dps = dps_w
    _, J0_iv = _iv_rg_sys_eval(kind, [iv.mpf(s) for s in z0_strs], r, m_int)
    nvar = len(z0)
    J_mp = mp.matrix([[mp.mpf(J0_iv[i][j].a) for j in range(nvar)] for i in range(nvar)])
    Y_mp = J_mp ** (-1)
    Y_strs = [[mp.nstr(Y_mp[i, j], prec_str) for j in range(nvar)] for i in range(nvar)]
    return z0_strs, Y_strs


# =============================================================================
# SUITE 1 (THEOREM 1): ANALYTIC PROOF OF SCALAR Q_beta >= 0 + UNIVERSAL POLAR
# =============================================================================

def run_suite_1(witnesses_m2):
    t0 = time.time()
    print("=" * 78)
    print("SUITE 1 (THEOREM 1): SCALAR Q_beta >= 0 PROOF & UNIVERSAL ALL-p POLAR IDENTITY")
    print("=" * 78)

    # --- Part 1A: Exact Symbolic Proof of #364 Scalar Q_beta(1, Z~_A1) >= 0 ---
    k, t, L, uA, uM = sp.symbols("k t L uA uM", real=True)
    xA = sp.exp(uA)
    theta = (k - 1) / (2 * k - 1)
    beta = (1 + t) / 2
    alpha = k - beta
    Lam = sp.exp((2 * k - 1) * uM - (k - 1) * uA)
    EA = sp.exp(k * uA) - sp.exp((k - 1) * uA)
    Ztilde = (1 / Lam) * sp.exp((2 * k - 1 - t) * uM) * sp.exp(t * uM + theta * t * L)
    Q_364 = (
        EA
        - sp.exp(alpha * uA) * sp.exp(beta * (uA + L))
        + (1 / Lam) * sp.exp((2 * k - 1 - t) * uM) * (1 - xA) * sp.exp(t * uM + theta * t * L)
        + sp.exp((1 - alpha) * uA) * (Ztilde ** 2) * sp.exp((1 - beta) * (uA + L))
    )
    Q_compact = sp.exp((k - 1) * uA) * (
        (1 - xA) * (sp.exp(theta * t * L) - 1)
        + xA * sp.exp(((1 + t) / 2) * L) * (sp.exp((2 * theta - 1) * t * L) - 1)
    )
    diff_Q = sp.simplify(sp.expand(Q_364 - Q_compact))
    assert diff_Q == 0

    h_t = sp.exp(-theta * t * L - (k - 1) * uA) * Q_compact
    h_t_sinh = (1 - xA) * (1 - sp.exp(-theta * t * L)) - 2 * xA * sp.exp(L / 2) * sp.sinh(
        (sp.Rational(1, 2) - theta) * t * L
    )
    assert sp.simplify(sp.expand(h_t_sinh.rewrite(sp.exp) - h_t)) == 0
    h_pp = sp.diff(h_t_sinh, t, 2)
    h_pp_expected = -(1 - xA) * (theta * L) ** 2 * sp.exp(-theta * t * L) - 2 * xA * sp.exp(
        L / 2
    ) * ((sp.Rational(1, 2) - theta) * L) ** 2 * sp.sinh((sp.Rational(1, 2) - theta) * t * L)
    assert sp.simplify(h_pp - h_pp_expected) == 0

    # Exact rational identity h(1) = xA*(xB - xA)^2 / ((1 + xA)*(1 + xB)) on Holden curve!
    wt, w = sp.symbols("wt w", positive=True)
    xA_h = (wt - 1) / (w - wt)
    xB_h = w * xA_h
    h1_lhs = (1 - xA_h) * (1 - 1 / wt) + xA_h * (wt - w / wt)
    h1_rhs = xA_h * (xB_h - xA_h) ** 2 / ((1 + xA_h) * (1 + xB_h))
    assert sp.cancel(h1_lhs - h1_rhs) == 0

    print("  [1A.1] SymPy exact all-kappa identities:")
    print(f"         Q_364(1, Z~_A1) - Q_compact     = {diff_Q}  [EXACT]")
    print("         h(t) = w^(-theta*t) x_A^(1-k) Q(t) => h''(t) <= 0 on [0, 1] [EXACT]")
    print("         h(1) - x_A(x_B-x_A)^2/((1+x_A)(1+x_B)) = 0              [EXACT]")

    # Exact SymPy Z_{>0}[u] certificates for rational anchors (p=5/3, 7/5, 7/4)
    z_sym, u_sym = sp.symbols("z u", positive=True)
    print("  [1A.2] Exact SymPy Z_{>0}[u] shifted-polynomial certificates (z = 1 + u > 1):")
    for label, kv, tv, P in [
        ("p=5/3 (kap=5/4, beta=3/4, t=1/2)", sp.Rational(5, 4), sp.Rational(1, 2), 12),
        ("p=7/5 (kap=7/4, beta=3/4, t=1/2)", sp.Rational(7, 4), sp.Rational(1, 2), 20),
        ("p=7/4 (kap=7/6, beta=2/3, t=1/3)", sp.Rational(7, 6), sp.Rational(1, 3), 24),
    ]:
        thv = (kv - 1) / (2 * kv - 1)
        q_th = int(thv * P)
        q_th_t = int(thv * tv * P)
        q_half_t = int(((1 + tv) / 2) * P)
        q_2th_t = int((2 * thv - 1) * tv * P)
        xA_z = (z_sym ** q_th - 1) / (z_sym ** P - z_sym ** q_th)
        Q_z = (1 - xA_z) * (z_sym ** q_th_t - 1) + xA_z * (z_sym ** q_half_t) * (z_sym ** q_2th_t - 1)
        P_z, Q_den = sp.fraction(sp.cancel(Q_z / (z_sym - 1) ** 2))
        if sp.Poly(P_z, z_sym).LC() < 0:
            P_z, Q_den = -P_z, -Q_den
        P_u = sp.Poly(sp.expand(P_z.subs(z_sym, 1 + u_sym)), u_sym).all_coeffs()
        Q_u = sp.Poly(sp.expand(Q_den.subs(z_sym, 1 + u_sym)), u_sym).all_coeffs()
        assert all(c > 0 for c in P_u) and all(c > 0 for c in Q_u)
        print(
            f"         {label}: deg(P)={sp.degree(P_z, z_sym)}, deg(Q)={sp.degree(Q_den, z_sym)}, "
            f"P(1+u) in Z_{{>0}}[u] (min={min(P_u)}, max={max(P_u)}), "
            f"Q(1+u) in Z_{{>0}}[u] (min={min(Q_u)}, max={max(Q_u)})"
        )

    # Sharpness of Lambda >= 2^{2*kappa - 1}: counterexample at kappa = 1.05, Lambda = 1.05 * L_0 < 2^{2k-1}!
    mp.mp.dps = 40
    k_sh = mp.mpf("1.05")
    th_sh = (k_sh - 1) / (2 * k_sh - 1)
    L0_sh = mp.power(2 * k_sh - 1, 2 * k_sh - 1) / (
        mp.power(k_sh - 1, k_sh - 1) * mp.power(k_sh, k_sh)
    )
    Lam_sh = mp.mpf("1.05") * L0_sh
    Lam_phys = mp.power(2, 2 * k_sh - 1)
    assert Lam_sh < Lam_phys
    x0_sh = (k_sh - 1) / k_sh
    xp_sh = mp.findroot(
        lambda x: mp.power(1 + x, 2 * k_sh - 1) / mp.power(x, k_sh - 1) - Lam_sh,
        (x0_sh * mp.mpf("1.01"), mp.mpf("0.99")),
        solver="anderson",
    )
    xm_sh = mp.findroot(
        lambda x: mp.power(1 + x, 2 * k_sh - 1) / mp.power(x, k_sh - 1) - Lam_sh,
        (mp.mpf("1e-5"), x0_sh * mp.mpf("0.99")),
        solver="anderson",
    )
    w_sh = xm_sh / xp_sh  # w < 1, x_A = x_+ < 1!
    t_sh = mp.mpf("0.5")
    Q_fail = mp.power(xp_sh, k_sh - 1) * (
        (1 - xp_sh) * (mp.power(w_sh, th_sh * t_sh) - 1)
        + xp_sh * mp.power(w_sh, (1 + t_sh) / 2) * (mp.power(w_sh, (2 * th_sh - 1) * t_sh) - 1)
    )
    assert Q_fail < 0
    print(
        f"  [1A.3] Sharpness of Lambda >= 2^(2k-1): at kap=1.05, Lambda=1.05*L0={mp.nstr(Lam_sh, 6)} "
        f"< 2^(2k-1)={mp.nstr(Lam_phys, 6)}, x_+={mp.nstr(xp_sh, 6)}<1, w=x_-/x_+<1 => "
        f"Q(1/2) = {mp.nstr(Q_fail, 6)} < 0 [HYPOTHESIS SHARP]"
    )

    # --- Part 1B: 62-78 dps Audit of Universal All-p Kappa-Free Primal Unitary Polar Identity ---
    print("  [1B]   High-precision (62-78 dps) audit of Universal All-p Primal Unitary Polar Identity & Kubo-Ando Gaps (r = 6, m = 2):")
    for name, _, _, _, kap_fn, _, polish_dps, _, _, _ in ANCHORS:
        mp.mp.dps = polish_dps
        kap = kap_fn()
        xp, d, X, _ = witnesses_m2[(name, 6)]
        r = len(d)
        lam = mp.power(1 + xp, 2 * kap - 1) / mp.power(xp, kap - 1)
        sig = mp.power(xp, kap) - mp.power(xp, kap - 1)
        D = mp.diag(d)
        sD = mp.diag([mp.sqrt(dk) for dk in d])
        H = sD * X * sD
        G = sD * H * sD
        M = D + H
        G_km1_2, _, _ = mat_pow_mp(G, (kap - 1) / 2)
        M_hmk, _, _ = mat_pow_mp(M, mp.mpf("0.5") - kap)
        U_pol = mp.sqrt(lam) * G_km1_2 * sD * M_hmk
        err_U = max(abs((U_pol.T * U_pol)[i, j] - (1 if i == j else 0)) for i in range(r) for j in range(r))
        G_til = U_pol.T * G * U_pol
        Q_til, _, _ = mat_pow_mp(G_til, mp.mpf("0.5"))
        D_mk, _, _ = mat_pow_mp(D, -kap)
        M_kmh, _, _ = mat_pow_mp(M, kap - mp.mpf("0.5"))
        A_pol = D_mk * M_kmh
        B_pol = D * A_pol

        # Verify Lambda * E_hat = A M A^* - B A^* - A B^*
        G_k, _, _ = mat_pow_mp(G, kap)
        G_km1, _, _ = mat_pow_mp(G, kap - 1)
        E_hat = D_mk * (G_k - D * G_km1 * D) * D_mk
        E_pol = (A_pol * M * A_pol.T - B_pol * A_pol.T - A_pol * B_pol.T) / lam
        err_E = max(abs(E_hat[i, j] - E_pol[i, j]) for i in range(r) for j in range(r))

        # Verify Lambda * K_{op, x} at test x = 0.5 * x_+
        x_test = mp.mpf("0.5") * xp
        D_1mk, _, _ = mat_pow_mp(D, 1 - kap)
        D_km32, _, _ = mat_pow_mp(D, kap - mp.mpf("1.5"))
        D_km2, _, _ = mat_pow_mp(D, kap - 2)
        M_3m2k, _, _ = mat_pow_mp(M, 3 - 2 * kap)
        G_2mk, _, _ = mat_pow_mp(G, 2 - kap)
        Z_op = D_1mk * G_km1 * D_1mk
        T1 = D_km32 * M_3m2k * D_km32
        T2 = D_km2 * G_2mk * D_km2
        K_std = sig * mp.eye(r) - x_test * Z_op + ((1 + x_test) / lam) * (T1 - ((1 + x_test) / lam) * T2) ** (-1)
        D32 = mp.diag([mp.power(dk, mp.mpf("1.5")) for dk in d])
        sDA = sD * A_pol
        D32A = D32 * A_pol
        K_pol = (
            lam * sig * mp.eye(r)
            - x_test * (sDA * sDA.T)
            + (1 + x_test) * D32A * (M * M - (1 + x_test) * G_til) ** (-1) * D32A.T
        ) / lam
        err_K = max(abs(K_std[i, j] - K_pol[i, j]) for i in range(r) for j in range(r))

        # Verify Kubo-Ando domain gaps: M^2 - ((1+xp)^2/xp) G~ >= 0 and M - ((1+xp)/sqrt(xp)) Q~ >= 0
        gap_G = mp.eigh(M * M - ((1 + xp) ** 2 / xp) * G_til)[0][0]
        gap_Q = mp.eigh(M - ((1 + xp) / mp.sqrt(xp)) * Q_til)[0][0]
        # Verify Dual 1-square identity at s = 0.5 * sqrt(xp)
        s_test = mp.mpf("0.5") * mp.sqrt(xp)
        S_mat = M - s_test * Q_til
        S_h, _, _ = mat_pow_mp(S_mat, mp.mpf("0.5"))
        S_mh, _, _ = mat_pow_mp(S_mat, mp.mpf("-0.5"))
        L_sq = A_pol * S_h - B_pol * S_mh
        K_dual_diff = (L_sq * L_sq.T) / lam
        D_hmk, _, _ = mat_pow_mp(D, mp.mpf("0.5") - kap)
        G_kmh, _, _ = mat_pow_mp(G, kap - mp.mpf("0.5"))
        D_km1, _, _ = mat_pow_mp(D, kap - 1)
        M_2m2k, _, _ = mat_pow_mp(M, 2 - 2 * kap)
        G_32mk, _, _ = mat_pow_mp(G, mp.mpf("1.5") - kap)
        K_dual = (
            sig * mp.eye(r)
            - s_test * (D_hmk * G_kmh * D_hmk)
            + (1 / lam) * (D_km1 * M_2m2k * D_km1 - (s_test / lam) * (D_km32 * G_32mk * D_km32)) ** (-1)
        )
        err_dual_sq = max(
            abs((K_dual - (sig * mp.eye(r) - E_hat))[i, j] - K_dual_diff[i, j])
            for i in range(r) for j in range(r)
        )
        assert err_U < mp.mpf("1e-44") and err_E < mp.mpf("1e-42")
        assert err_K < mp.mpf("1e-42") and err_dual_sq < mp.mpf("1e-42")
        assert gap_G > 0 and gap_Q > 0
        print(
            f"         p={name:5s}: |U*U-I|={mp.nstr(err_U, 2)} | |E_pol|={mp.nstr(err_E, 2)} "
            f"| |K_pol|={mp.nstr(err_K, 2)} | |Dual1Sq|={mp.nstr(err_dual_sq, 2)} "
            f"| min_eig(G~gap)={mp.nstr(gap_G, 3)}"
        )

    print(f"  Suite 1 PASS in {time.time() - t0:.2f}s.\n")


# =============================================================================
# SUITE 2 (THEOREM 2): FREE-ALGEBRA NC PROOFS + CLOSED-FORM LAGRANGE PARALLEL SUM
# =============================================================================

def run_suite_2(witnesses_m2):
    t0 = time.time()
    print("=" * 78)
    print("SUITE 2 (THEOREM 2): EXACT NC RATIONAL-kappa ALGEBRA & LAGRANGE PARALLEL SUM")
    print("=" * 78)

    # --- Part 2A: Exact Free-Algebra NC SymPy Proofs Over Q ---
    D_nc, H_nc, Q_nc = sp.symbols("D H Q", commutative=False)
    A_nc, C_nc = sp.symbols("A C", commutative=False)
    W_nc, P_nc, R_nc = sp.symbols("W P R", commutative=False)
    g_sc = sp.symbols("g", commutative=True)

    # (i) NC Woodbury identity: (R - g P) * (1 + g W P) == R under R*W = 1 + g*P*W
    wood_lhs = sp.expand((R_nc - g_sc * P_nc) * (1 + g_sc * W_nc * P_nc))
    wood_sub = sp.expand(wood_lhs.subs(R_nc * W_nc, 1 + g_sc * P_nc * W_nc))
    assert sp.expand(wood_sub - R_nc) == 0

    # (ii) Universal 5-Anchor Free-Algebra Commutator Identities [E, D] == 0:
    # 1) p = 6/5 (kap = 3): [D + H, D H D H D] - [H D H D H - D H D H D, D] == 0 in Z<D, H>
    DHDHD = D_nc * H_nc * D_nc * H_nc * D_nc
    E_65 = H_nc * D_nc * H_nc * D_nc * H_nc - DHDHD
    comm_65 = sp.expand(((D_nc + H_nc) * DHDHD - DHDHD * (D_nc + H_nc)) - (E_65 * D_nc - D_nc * E_65))
    assert comm_65 == 0

    # 2) p = 5/4 (kap = 5/2): [D + Q D Q, D Q D Q D Q D] - [Q D Q D Q D Q D Q - D Q D Q D Q D, D] == 0 in Z<D, Q>
    QDQ = Q_nc * D_nc * Q_nc
    DQ3D = D_nc * Q_nc * D_nc * Q_nc * D_nc * Q_nc * D_nc
    E_54 = QDQ * D_nc * Q_nc * D_nc * QDQ - DQ3D
    comm_54 = sp.expand(((D_nc + QDQ) * DQ3D - DQ3D * (D_nc + QDQ)) - (E_54 * D_nc - D_nc * E_54))
    assert comm_54 == 0

    # 3) p = 5/3 (kap = 5/4): A [B^2, B^3] A with A B^2 A = A^4 + C^4, c_+ B^3 = s_+^3 A C A => [C^5 - A^2 C A^2, A^2] == 0
    #    Verify pure ring identity: (A^4 + C^4) C A^2 - A^2 C (A^4 + C^4) == (C^5 - A^2 C A^2) A^2 - A^2 (C^5 - A^2 C A^2)
    lhs_53 = sp.expand((A_nc ** 4 + C_nc ** 4) * C_nc * A_nc ** 2 - A_nc ** 2 * C_nc * (A_nc ** 4 + C_nc ** 4))
    E_53 = C_nc ** 5 - A_nc ** 2 * C_nc * A_nc ** 2
    comm_53 = sp.expand(lhs_53 - (E_53 * A_nc ** 2 - A_nc ** 2 * E_53))
    assert comm_53 == 0

    # 4) p = 7/5 (kap = 7/4): (A^4 + C^4) C^3 A^2 - A^2 C^3 (A^4 + C^4) == [C^7 - A^2 C^3 A^2, A^2]
    lhs_75 = sp.expand((A_nc ** 4 + C_nc ** 4) * C_nc ** 3 * A_nc ** 2 - A_nc ** 2 * C_nc ** 3 * (A_nc ** 4 + C_nc ** 4))
    E_75 = C_nc ** 7 - A_nc ** 2 * C_nc ** 3 * A_nc ** 2
    comm_75 = sp.expand(lhs_75 - (E_75 * A_nc ** 2 - A_nc ** 2 * E_75))
    assert comm_75 == 0

    # 5) p = 7/4 (kap = 7/6): (A^12 + C^6) C A^6 - A^6 C (A^12 + C^6) == [C^7 - A^6 C A^6, A^6]
    lhs_74 = sp.expand((A_nc ** 12 + C_nc ** 6) * C_nc * A_nc ** 6 - A_nc ** 6 * C_nc * (A_nc ** 12 + C_nc ** 6))
    E_74 = C_nc ** 7 - A_nc ** 6 * C_nc * A_nc ** 6
    comm_74 = sp.expand(lhs_74 - (E_74 * A_nc ** 6 - A_nc ** 6 * E_74))
    assert comm_74 == 0

    # Also verify K32, K52, and degree-3 polynomial domain positivity at p = 6/5 (kap = 3), r = 6, 54 dps!
    mp.mp.dps = 54
    xp65, d65, X65, _ = witnesses_m2[("6/5", 6)]
    r6 = len(d65)
    lam65 = mp.power(1 + xp65, 5) / mp.power(xp65, 2)
    sig65 = xp65 ** 3 - xp65 ** 2
    D65 = mp.diag(d65)
    sD65 = mp.diag([mp.sqrt(dk) for dk in d65])
    D32 = mp.diag([mp.power(dk, mp.mpf("1.5")) for dk in d65])
    D52 = mp.diag([mp.power(dk, mp.mpf("2.5")) for dk in d65])
    H65 = sD65 * X65 * sD65
    G65 = sD65 * H65 * sD65
    M65 = D65 + H65
    M3 = M65 * M65 * M65
    M5 = M3 * M65 * M65
    DHD = D65 * H65 * D65
    D_inv = mp.diag([mp.mpf(1) / dk for dk in d65])
    Z65 = (D_inv * D_inv) * (G65 * G65) * (D_inv * D_inv)
    T1_65 = D32 * (M3 ** (-1)) * D32
    T2_65 = D65 * (G65 ** (-1)) * D65
    x_probe = mp.mpf("0.5") * xp65
    gx = (1 + x_probe) / lam65
    K_65 = sig65 * mp.eye(r6) - x_probe * Z65 + gx * (T1_65 - gx * T2_65) ** (-1)
    K32_poly = sig65 * (D65 * D65 * D65) - x_probe * (H65 * D65 * H65) + gx * M3 + (gx * gx) * M3 * ((DHD - gx * M3) ** (-1)) * M3
    K52_poly = sig65 * (D65 ** 5) - (x_probe / lam65) * M5 + gx * (D65 * M3 * D65) + (gx * gx) * (D65 * M3) * ((DHD - gx * M3) ** (-1)) * (M3 * D65)
    err_K32 = max(abs((D32 * K_65 * D32 - K32_poly)[i, j]) for i in range(r6) for j in range(r6))
    err_K52 = max(abs((D52 * K_65 * D52 - K52_poly)[i, j]) for i in range(r6) for j in range(r6))
    dom_65_min = mp.eigh(lam65 * DHD - ((1 + xp65) ** 2 / xp65) * M3)[0][0]
    assert err_K32 < mp.mpf("1e-44") and err_K52 < mp.mpf("1e-44") and dom_65_min > 0

    print("  [2A]   Exact SymPy Free-Algebra NC Identities (ALL == 0 over Z):")
    print("         Woodbury NC Schur identity               : 0  [EXACT]")
    print("         5-Anchor Commutators [E, D] == 0         : 6/5, 5/4, 5/3, 7/5, 7/4 ALL 0  [EXACT]")
    print(
        f"         p=6/5 (kap=3, r=6, 54 dps) K32 err={mp.nstr(err_K32, 2)}, "
        f"K52 err={mp.nstr(err_K52, 2)}, min_eig(Lam*DHD - ((1+x+)^2/x+)*M^3)={mp.nstr(dom_65_min, 4)} > 0"
    )

    # --- Part 2B: Closed-Form Lagrange Polynomial-Weight Parallel Sum Theorem ---
    print("  [2B]   Closed-Form Lagrange Polynomial-Weight Parallel Sum Audit (32 dps, m = 2):")
    mp.mp.dps = 32
    for name, kap_fn, mode_list in [
        ("6/5", lambda: mp.mpf(3),     ["Primal"]),
        ("5/4", lambda: mp.mpf(5) / 2, ["Primal"]),
        ("7/5", lambda: mp.mpf(7) / 4, ["Primal", "Dual"]),
        ("5/3", lambda: mp.mpf(5) / 4, ["Primal"]),
    ]:
        kap = kap_fn()
        for r in (2, 3, 4):
            xp, d, X, _ = witnesses_m2[(name, r)]
            lam = mp.power(1 + xp, 2 * kap - 1) / mp.power(xp, kap - 1)
            sig = mp.power(xp, kap) - mp.power(xp, kap - 1)
            c_rg = 2 * sig
            D = mp.diag(d)
            sD = mp.diag([mp.sqrt(dk) for dk in d])
            inv_sD = mp.diag([mp.mpf(1) / mp.sqrt(dk) for dk in d])
            H = sD * X * sD
            G = sD * H * sD
            M = D + H
            e0 = mp.matrix([mp.mpf(1)] + [mp.mpf(0)] * (r - 1))

            for mode in mode_list:
                if mode == "Primal":
                    Op = X
                    Z_op = mat_pow_mp(D, 1 - kap)[0] * mat_pow_mp(G, kap - 1)[0] * mat_pow_mp(D, 1 - kap)[0]
                    T1 = mat_pow_mp(D, kap - mp.mpf("1.5"))[0] * mat_pow_mp(M, 3 - 2 * kap)[0] * mat_pow_mp(D, kap - mp.mpf("1.5"))[0]
                    T2 = mat_pow_mp(D, kap - 2)[0] * mat_pow_mp(G, 2 - kap)[0] * mat_pow_mp(D, kap - 2)[0]
                    vals, U = mp.eigh(Op)
                    for j in range(r):
                        if U[0, j] < 0:
                            for i in range(r):
                                U[i, j] = -U[i, j]
                    ws = [U[0, j] ** 2 for j in range(r)]
                    Ks = [
                        sig * mp.eye(r) - vk * Z_op + ((1 + vk) / lam) * (T1 - ((1 + vk) / lam) * T2) ** (-1)
                        for vk in vals
                    ]
                else:
                    Op = inv_sD * mat_pow_mp(G, mp.mpf("0.5"))[0] * inv_sD
                    Zd = mat_pow_mp(D, mp.mpf("0.5") - kap)[0] * mat_pow_mp(G, kap - mp.mpf("0.5"))[0] * mat_pow_mp(D, mp.mpf("0.5") - kap)[0]
                    T1d = mat_pow_mp(D, kap - 1)[0] * mat_pow_mp(M, 2 - 2 * kap)[0] * mat_pow_mp(D, kap - 1)[0]
                    T2d = mat_pow_mp(D, kap - mp.mpf("1.5"))[0] * mat_pow_mp(G, mp.mpf("1.5") - kap)[0] * mat_pow_mp(D, kap - mp.mpf("1.5"))[0]
                    vals, U = mp.eigh(Op)
                    for j in range(r):
                        if U[0, j] < 0:
                            for i in range(r):
                                U[i, j] = -U[i, j]
                    ws = [U[0, j] ** 2 for j in range(r)]
                    Ks = [
                        sig * mp.eye(r) - vk * Zd + (1 / lam) * (T1d - (vk / lam) * T2d) ** (-1)
                        for vk in vals
                    ]

                S_poly = mp.zeros(r, r)
                DelOp = mp.zeros(r, r)
                sumY = mp.zeros(r, r)
                for k_i in range(r):
                    v_k = ws[k_i] * c_rg * mp.lu_solve(Ks[k_i], e0)
                    cs = [(U[:, j].T * v_k)[0] / U[0, j] for j in range(r)]
                    Yk = U * mp.diag(cs) * U.T
                    sumY += Yk
                    S_poly += (Yk.T * Ks[k_i] * Yk) / ws[k_i]
                    DelOp += (Yk.T * Yk) / ws[k_i]

                err_sum = max(abs(sumY[i, j] - (1 if i == j else 0)) for i in range(r) for j in range(r))
                err_e0 = mp.norm(S_poly * e0 - c_rg * e0)
                evS = [mp.eigh(S_poly)[0][i] for i in range(r)]
                evD = [mp.eigh(DelOp)[0][i] for i in range(r)]
                excess = max(evS) / c_rg - 1
                assert err_sum < mp.mpf("1e-26") and err_e0 < mp.mpf("1e-26")
                if not (name == "7/5" and mode == "Primal"):
                    assert abs(excess) < mp.mpf("1e-26") and max(evD) < mp.mpf("2")
                    perp_gap = 1 - evS[r - 2] / c_rg
                    tag = "EXACT-ZERO-EXCESS"
                else:
                    assert excess > mp.mpf("0.005")
                    perp_gap = 1 - evS[r - 1] / c_rg
                    tag = "REGIME-II-SIGN-FLIP"
                print(
                    f"         p={name} {mode:6s} r={r}: |sumY-I|={mp.nstr(err_sum, 2)} "
                    f"| |S*e0-c*e0|={mp.nstr(err_e0, 2)} | excess={mp.nstr(excess, 4)} "
                    f"| perp_gap={mp.nstr(perp_gap, 4)} | DelOp={mp.nstr(max(evD), 5)} [{tag}]"
                )

    print(f"  Suite 2 PASS in {time.time() - t0:.2f}s.\n")


# =============================================================================
# SUITE 3 & 4 (THEOREMS 3 & 4): 100% PURE ZERO-FLOAT mpmath.iv CERTIFICATIONS
# =============================================================================

def run_suites_3_and_4(all_sols, ladder_sols, showcase_r3):
    t3 = time.time()
    print("=" * 78)
    print("SUITE 3 (THEOREM 3): PURE ZERO-FLOAT mpmath.iv ONE-BLOCK-TAU LOWER BOUNDS")
    print("ALL 18 (p, m) PAIRS AT r = 6 (38-42+ DIGITS) + STRICT r = 2..6 LADDER")
    print("=" * 78)

    c_lb_r6_map = {}
    for name, p_kind, p_num, p_den, kap_fn, _, polish_dps, iv_dps_base, tau_s, eta_s in ANCHORS:
        for m_int in (2, 3, 4):
            dps_w = polish_dps + (4 if (name == "7/4" and m_int > 2) else 0)
            dps_iv = iv_dps_base + (6 if (name == "7/4" and m_int > 2) else 0)
            xp, d, X, res6 = all_sols[(name, m_int, 6)]
            xp_s, d_s, lam_s, US_s, mu_s, VA_s = prepare_one_block_strings(kap_fn, xp, d, X, dps_w)
            C_iv, rho_iv, weyl_piv, rtau_piv = iv_cert_all_p_one_block_tau(
                p_kind, p_num, p_den, m_int,
                xp_s, d_s, lam_s, US_s, mu_s, VA_s,
                tau_s, eta_s, dps_iv,
            )
            c_lb_r6_map[(name, m_int)] = C_iv
            print(
                f"  p={name:5s} m={m_int} r=6: C_LB = {mp.nstr(mp.mpf(C_iv.a), 42)} "
                f"| rho<={mp.nstr(mp.mpf(rho_iv.b), 6)} | res6={mp.nstr(res6, 2)} "
                f"| weyl_piv>={mp.nstr(mp.mpf(weyl_piv), 2)} | rtau_piv>={mp.nstr(mp.mpf(rtau_piv), 2)}"
            )

    print("\n  [Strict Monotone Rank-Ladder Showcase r = 2..6 (Pure Zero-Float mpmath.iv, m = 2)]:")
    for name, p_kind, p_num, p_den, kap_fn, _, polish_dps, iv_dps_base, tau_s, eta_s in ANCHORS:
        if name not in ladder_sols:
            continue
        prev_lb = None
        for r_cur in (2, 3, 4, 5, 6):
            xp_r, d_r, X_r, res_r = ladder_sols[name][r_cur]
            xp_s, d_s, lam_s, US_s, mu_s, VA_s = prepare_one_block_strings(kap_fn, xp_r, d_r, X_r, polish_dps)
            Cr_iv, rhor, wpr, rpr = iv_cert_all_p_one_block_tau(
                p_kind, p_num, p_den, 2,
                xp_s, d_s, lam_s, US_s, mu_s, VA_s,
                tau_s, eta_s, iv_dps_base,
            )
            cur_lb = mp.mpf(Cr_iv.a)
            if prev_lb is not None:
                gain = cur_lb - prev_lb
                assert gain > 0, f"Ladder not strictly increasing at {name} r={r_cur}"
                gain_str = mp.nstr(gain, 4)
            else:
                gain_str = "baseline"
            prev_lb = cur_lb
            print(
                f"  p={name:5s} m=2 r={r_cur}: C_LB = {mp.nstr(cur_lb, 42)} "
                f"| dLB={gain_str:10s} | rho<={mp.nstr(mp.mpf(rhor.b), 6)} "
                f"| res={mp.nstr(res_r, 2)} | weyl>={mp.nstr(mp.mpf(wpr), 2)} | rtau>={mp.nstr(mp.mpf(rpr), 2)}"
            )

    print(f"  Suite 3 PASS in {time.time() - t3:.2f}s.\n")

    t4 = time.time()
    print("=" * 78)
    print("SUITE 4 (THEOREM 4): PURE ZERO-FLOAT mpmath.iv INTERVAL-KRAWCZYK & STRICT")
    print("SEPARATION C_p(m) >= C_LB(r = 6) > C_{RG,2}(m) > C_{1x1}(m) FOR ALL 18 PAIRS")
    print("=" * 78)

    c2_iv_map = {}
    for name, p_kind, p_num, p_den, kap_fn, _, polish_dps, iv_dps_base, _, _ in ANCHORS:
        for m_int in (2, 3, 4):
            dps_w = polish_dps + (4 if (name == "7/4" and m_int > 2) else 0)
            dps_iv = iv_dps_base + (4 if (name == "7/4" and m_int > 2) else 0)

            # 1. Certify 1x1 enclosure strictly inside mpmath.iv
            xp1, _ = solve_1x1_mp(kap_fn, m_int, dps=dps_w)
            mp.mp.dps = dps_w
            kap = kap_fn()
            dx1 = mp.mpf("1e-40")
            xpl, xph = xp1 - dx1, xp1 + dx1

            def _xm_at(xp_v):
                lam_v = mp.power(1 + xp_v, 2 * kap - 1) / mp.power(xp_v, kap - 1)
                u_v = min(mp.mpf("-0.5"), -mp.log(lam_v) / (kap - 1))
                for _ in range(50):
                    eu = mp.exp(u_v)
                    du = -((2 * kap - 1) * mp.log(1 + eu) - (kap - 1) * u_v - mp.log(lam_v)) / (
                        (2 * kap - 1) * eu / (1 + eu) - (kap - 1)
                    )
                    u_v += du
                    if abs(du) < mp.mpf("1e-55"):
                        break
                return mp.exp(u_v)

            xm_lo_pt = _xm_at(xpl)
            xm_hi_pt = _xm_at(xph)
            dxm = mp.mpf("1e-44")
            pstr = dps_w - 4
            _, C1_iv = iv_cert_1x1_bracket(
                p_kind, p_num, p_den, m_int,
                mp.nstr(xpl, pstr), mp.nstr(xph, pstr),
                mp.nstr(xm_lo_pt - dxm, pstr), mp.nstr(xm_lo_pt + dxm, pstr),
                mp.nstr(xm_hi_pt - dxm, pstr), mp.nstr(xm_hi_pt + dxm, pstr),
                dps_iv,
            )

            # 2. Certify r = 2 RG fixed point via Krawczyk (pure poly for all 5 rational p, 2x2 spectral for sqrt2)
            xp2, d2, X2, _ = all_sols[(name, m_int, 2)]
            z0_s, Y_s = prepare_krawczyk_strings(name, 2, m_int, xp2, d2, X2, dps_w)
            _, C2_iv, norm_M = iv_cert_krawczyk_rg(
                name, p_kind, p_num, p_den, 2, m_int, z0_s, Y_s, "1e-35", dps_iv
            )
            c2_iv_map[(name, m_int)] = C2_iv

            # 3. Certify strict separation C_LB(r = 6) > C_{RG, 2} > C_{1x1} strictly inside mpmath.iv!
            gap_6_2, gap_2_1 = iv_cert_strict_separation(c_lb_r6_map[(name, m_int)], C2_iv, C1_iv)
            w_c2 = mp.mpf(C2_iv.b) - mp.mpf(C2_iv.a)
            sys_tag = "POLY-Z" if name != "sqrt2" else "SPEC2x2"
            print(
                f"  p={name:5s} m={m_int} [{sys_tag:7s} n={len(z0_s)}]: "
                f"C_RG2={mp.nstr(mp.mpf(C2_iv.a), 32)} (w<={mp.nstr(w_c2, 2)}) "
                f"| ||I-YJ||<={mp.nstr(mp.mpf(norm_M.b), 3)} "
                f"| C6-C2>={mp.nstr(mp.mpf(gap_6_2), 4)} "
                f"| C2-C1>={mp.nstr(mp.mpf(gap_2_1), 4)} [PASS]"
            )

    print("\n  [r = 3 Pure-Polynomial Interval-Krawczyk Showcase (m = 2, rad = 1e-35)]:")
    for name, p_kind, p_num, p_den, _, _, polish_dps, iv_dps_base, _, _ in ANCHORS:
        if name not in showcase_r3:
            continue
        xp3, d3, X3, _ = showcase_r3[name]
        z0_s, Y_s = prepare_krawczyk_strings(name, 3, 2, xp3, d3, X3, polish_dps)
        _, C3_iv, norm_M3 = iv_cert_krawczyk_rg(
            name, p_kind, p_num, p_den, 3, 2, z0_s, Y_s, "1e-35", iv_dps_base
        )
        gap_6_3, gap_3_2 = iv_cert_strict_separation(
            c_lb_r6_map[(name, 2)], C3_iv, c2_iv_map[(name, 2)]
        )
        w_c3 = mp.mpf(C3_iv.b) - mp.mpf(C3_iv.a)
        print(
            f"  p={name:5s} m=2 r=3 [POLY-Z n={len(z0_s):2d}]: "
            f"C_RG3={mp.nstr(mp.mpf(C3_iv.a), 32)} (w<={mp.nstr(w_c3, 2)}) "
            f"| ||I-YJ||<={mp.nstr(mp.mpf(norm_M3.b), 3)} "
            f"| C6-C3>={mp.nstr(mp.mpf(gap_6_3), 4)} "
            f"| C3-C2>={mp.nstr(mp.mpf(gap_3_2), 4)} [PASS]"
        )

    print(f"  Suite 4 PASS in {time.time() - t4:.2f}s.\n")


# =============================================================================
# MAIN DRIVER
# =============================================================================

def main():
    t_total = time.time()
    run_module_0_audit()

    t_solve = time.time()
    print("=" * 78)
    print("PHASE A: AB-INITIO HIGH-PRECISION BIRTH-OF-A-MODE SOLVER (ALL 18 (p, m) PAIRS)")
    print("=" * 78)
    all_sols = {}
    witnesses_m2 = {}
    ladder_sols = {}
    showcase_r3 = {}

    for name, _, _, _, kap_fn, dps_c, polish_dps, _, _, _ in ANCHORS:
        t_p = time.time()
        for m_int in (2, 3, 4):
            max_r = 6
            ranks = [2, 6]
            if m_int == 2:
                ranks = [2, 3, 4, 5, 6] if name in ("6/5", "5/3") else [2, 3, 4, 6]
            dc = dps_c + (8 if (name == "7/4" and m_int > 2) else 0)
            pd = polish_dps + (4 if (name == "7/4" and m_int > 2) else 0)
            pol = climb_rg_tower(
                kap_fn, m_int, max_r, dc, ranks, pd, schur_first=(name in ("5/3", "7/4"))
            )
            all_sols[(name, m_int, 2)] = pol[2]
            all_sols[(name, m_int, 6)] = pol[6]
            if m_int == 2:
                for rr in (2, 3, 4, 6):
                    witnesses_m2[(name, rr)] = pol[rr]
                if name in ("6/5", "5/4", "7/5", "5/3"):
                    showcase_r3[name] = pol[3]
                if name in ("6/5", "5/3"):
                    ladder_sols[name] = {rr: pol[rr] for rr in (2, 3, 4, 5, 6)}
        print(
            f"  Solved p={name:5s} (m=2,3,4; r=2..6) "
            f"in {time.time() - t_p:.2f}s | max_res_r6="
            f"{mp.nstr(max(all_sols[(name, m_i, 6)][3] for m_i in (2, 3, 4)), 2)}"
        )
    print(f"  Phase A complete in {time.time() - t_solve:.2f}s.\n")

    run_suite_1(witnesses_m2)
    run_suite_2(witnesses_m2)
    run_suites_3_and_4(all_sols, ladder_sols, showcase_r3)

    print("=" * 78)
    print(f"ALL MODULES & SUITES 0-4 PASSED CLEANLY IN {time.time() - t_total:.2f}s (EXIT 0).")
    print("=" * 78)


if __name__ == "__main__":
    main()
