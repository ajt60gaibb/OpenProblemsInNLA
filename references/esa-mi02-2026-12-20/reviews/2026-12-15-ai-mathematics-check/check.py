"""Reproducible intermediate checks for the specified MI-02 proof; no network.

All floating-point results are numerical evidence, not universal certificates.
Inputs are stored with Python's round-trip float serialization (17 digits as needed).
"""
import json
import itertools
import math
import platform
import time
from pathlib import Path

import numpy as np
import scipy
from numpy.linalg import eigh, eigvalsh, norm, svd
from scipy.integrate import quad, quad_vec

OUT = Path(__file__).resolve().parent
SEED = 2026121502
rng = np.random.default_rng(SEED)
stats = {}
inputs = []
unresolved_cutoffs = []
start = time.monotonic()


def herm(a):
    return (a + a.conj().T) / 2


def fun(a, f):
    w, v = eigh(herm(a))
    return herm((v * f(w)) @ v.conj().T)


def power(a, p):
    return fun(a, lambda w: np.maximum(w, 0) ** p)


def logm(a):
    return fun(a, np.log)


def expm(a):
    return fun(a, np.exp)


def phi(v):
    v = np.asarray(v)
    if np.min(v) < -1e-11 or np.max(v) >= 0.5:
        raise ValueError(('phi domain', v))
    v = np.maximum(v, 0)
    x = (v + np.sqrt(v * (v + 4))) / 2
    small = x < 1e-3
    safe = np.where(small, 0, x)
    direct = -safe - 1.5 * np.log1p(-safe) - 0.5 * np.log1p(safe)
    series = sum((1.5 + 0.5 * (-1) ** k) * x ** k / k for k in range(2, 12))
    return np.where(small, series, direct)


def phip(v):
    return (1 + v + np.sqrt(v * (v + 4))) / (1 - 2 * v)


def f(x):
    return x / (1 + x)


def d(x):
    return x * f(x)


def omega(x):
    return np.log1p(x) - np.log1p(-x)


def beta(x):
    return x * (1 + x) / 2


def kf(a):
    return np.cumsum(svd(a, compute_uv=False))


def ep(a):
    return np.cumsum(eigvalsh(herm(a))[::-1])


def record(name, violation, scale, case):
    v = float(np.max(np.asarray(violation))) / max(1., float(scale))
    entry = stats.setdefault(name, {'count': 0, 'max_signed_violation': -math.inf,
                                    'worst_case': None})
    entry['count'] += 1
    if v > entry['max_signed_violation']:
        entry['max_signed_violation'] = v
        entry['worst_case'] = case


def equal(name, a, b, case):
    record(name, norm(np.asarray(a) - np.asarray(b)),
           max(norm(np.asarray(a)), norm(np.asarray(b))), case)


def le(name, a, b, case):
    record(name, np.asarray(a) - np.asarray(b),
           max(norm(np.asarray(a)), norm(np.asarray(b))), case)


def psd(name, a, case):
    record(name, -eigvalsh(herm(a))[0], norm(a), case)


def serial(a):
    return {'real': a.real.tolist(), 'imag': a.imag.tolist()}


def unitary(n):
    q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
    return q


def matrix(vals, u=None):
    if u is None:
        u = unitary(len(vals))
    return herm((u * vals) @ u.conj().T)


def trace_checks(a, b, tag):
    """The power implication, exterior-product comparison, and trace expansion."""
    n = len(a)
    aa, ua = eigh(herm(a))
    bb, ub = eigh(herm(b))
    aa, bb = np.maximum(aa, 0), np.maximum(bb, 0)
    ab = power(a, .5) @ b @ power(a, .5)
    for p in (1., 1.125, 1.5, 2., 3.25):
        ap = power(a, p / 2) @ power(b, p) @ power(a, p / 2)
        # Products are computed in logs, only above the numerical rank threshold.
        av, pv = eigvalsh(herm(ab)), eigvalsh(herm(ap))
        if min(av) > 1e-11 * max(1., max(av)) and min(pv) > 1e-11 * max(1., max(pv)):
            le('trace_power_log_initial_products',
               p * np.cumsum(np.log(av[::-1])),
               np.cumsum(np.log(pv[::-1])), tag + [p])
        le('trace_power_op', max(av) ** p, max(pv), tag + [p])
        lhs = np.sum(np.maximum(av, 0) ** p)
        rhs = np.trace(power(a, p) @ power(b, p)).real
        expanded = np.sum(abs(ua.conj().T @ ub) ** 2 * aa[:, None] ** p * bb[None, :] ** p)
        equal('trace_power_eigenbasis_expansion', rhs, expanded, tag + [p])
        le('trace_power_trace', lhs, rhs, tag + [p])
        if min(aa)>1e-8 and min(bb)>1e-8:
            # Scale E until D^(p/2) E^p D^(p/2) <= I, then verify
            # every implication used in the proof of the trace bound.
            Es = b / max(pv)**(1/p)
            psd('power_implication_premise',np.eye(n)-power(a,p/2)@power(Es,p)@power(a,p/2),tag+[p])
            psd('power_implication_congruence',power(a,-p)-power(Es,p),tag+[p])
            psd('power_implication_root_order',np.linalg.inv(a)-Es,tag+[p])
    if max(aa) * max(bb) < .5:
        lhs = np.sum(phi(np.maximum(eigvalsh(herm(ab)), 0)))
        rhs = np.sum(abs(ua.conj().T @ ub) ** 2 * phi(aa[:, None] * bb[None, :]))
        le('trace_phi', lhs, rhs, tag)


def rational_checks(D, Z, tag, check_derivative=False):
    n = len(D)
    I = np.eye(n)
    H = I + 2 * D
    R = np.linalg.inv(H)
    T = D @ np.linalg.inv(I + D)
    dv, du = eigh(herm(D))
    dv = np.maximum(dv, 0)
    # Use the same spectral decomposition for both square roots on a kernel.
    L = herm((du * np.sqrt(dv / (1 + 2*dv))) @ du.conj().T)
    sqrtD = herm((du * np.sqrt(dv)) @ du.conj().T)
    hs, hi = power(H, .5), power(H, -.5)
    S = I + D + Z @ D @ Z
    psi = herm(2 * hs @ np.linalg.inv(H + Z @ H @ Z) @ hs - I)
    X = sqrtD @ np.linalg.inv(S) @ (D - Z @ D @ Z) @ sqrtD
    K = hs @ Z @ hi
    G = -.5 * logm(K.conj().T @ K)
    V = K @ expm(G)
    equal('normal_X', X, L @ psi @ L @ H, tag)
    equal('normal_L2', L @ L, T @ np.linalg.inv(I + T), tag)
    equal('normal_dD', D @ D @ np.linalg.inv(I + D), H @ T @ T @ np.linalg.inv(I + T), tag)
    equal('normal_R', R, (I - T) @ np.linalg.inv(I + T), tag)
    equal('K_involution', K @ K, I, tag)
    equal('K_H_Kstar', K @ H @ K.conj().T, H, tag)
    equal('polar_K', K, V @ expm(-G), tag)
    equal('V_unitary', V.conj().T @ V, I, tag)
    equal('V_hermitian', V, V.conj().T, tag)
    equal('VGV', V @ G @ V, -G, tag)
    equal('VRV', V @ R @ V, expm(G) @ R @ expm(G), tag)
    equal('psi_K', psi, 2 * np.linalg.inv(I + K.conj().T @ K) - I, tag)
    equal('psi_tanh', psi, fun(G, np.tanh), tag)
    gx, gu = eigh(G)
    tx, tu = eigh(herm(T))
    tx = np.maximum(tx, 0)
    rho = abs(np.tanh(gx))
    equal('G_spectral_symmetry', gx, -gx[::-1], tag)
    equal('logR_T', logm(R), fun(T, lambda x: -omega(np.maximum(x, 0))), tag)
    abspsi = fun(psi, np.abs)
    W = herm(L @ abspsi @ L)
    W0 = herm(T @ T @ np.linalg.inv(I + T))
    w, w0 = eigvalsh(W)[::-1], eigvalsh(W0)[::-1]
    w, w0 = np.maximum(w, 0), np.maximum(w0, 0)
    p = abs(tu.conj().T @ gu) ** 2
    equal('overlap_rows', p.sum(axis=1), np.ones(n), tag)
    equal('overlap_columns', p.sum(axis=0), np.ones(n), tag)
    psd('W_psd', W, tag)
    le('W_W0_domain', [max(w), max(w0)], [.5, .5], tag)
    logR = logm(R)
    diaglog = np.diag(gu.conj().T @ logR @ gu).real
    thresholds = (0., 1e-9, .05, .5, .95, 1 - 1e-9,
                  float(np.median(rho)), float(np.max(rho)))
    for theta in thresholds:
        tj = tag + [theta]
        e = np.maximum(rho, theta)
        E = (gu * e) @ gu.conj().T
        Wt = herm(L @ E @ L)
        At = theta * L @ L
        Bt = (tu * (f(tx) * np.maximum(tx, theta))) @ tu.conj().T
        lhs = np.sum(phi(np.maximum(eigvalsh(Wt), 0)))
        rhs = np.sum(phi(f(tx) * np.maximum(tx, theta)))
        le('raised_trace', lhs, rhs, tj)
        expansion = np.sum(p * (phi(f(tx)[:, None] * e[None, :])
                           - phi(f(tx) * np.maximum(tx, theta))[:, None]))
        le('raised_trace_expansion', lhs - rhs, expansion, tj)
        braces = phi(f(tx)[:, None] * e[None, :]) - phi(f(tx) * np.maximum(tx, theta))[:, None]
        kept = rho > theta
        le('raised_discard_nonpositive', braces[:, ~kept], 0, tj) if np.any(~kept) else None
        if np.any(kept):
            Fr = phi(f(tx)[:, None] * rho[None, :]) - phi(d(tx))[:, None]
            le('raised_replace_by_F', braces[:, kept], Fr[:, kept], tj)
            bound = np.where(gx > 0, beta(rho) * (2 * gx + diaglog), -beta(rho) * diaglog)
            le('raised_sign_scalar_bounds', (p * Fr).sum(axis=0)[kept], bound[kept], tj)
            le('raised_expansion_to_signed_total', expansion, sum(bound[kept]), tj)
        bv = np.sign(gx) * beta(rho) * kept
        bG = herm((gu * bv) @ gu.conj().T)
        le('b_nondecreasing', -np.diff(bv), 0, tj) if n > 1 else None
        # A discontinuous step at a numerically unresolved pair is not a valid
        # floating-point evaluation of the odd matrix function. Retain the raw
        # first-run output and document every such cutoff instead of repairing
        # either the eigenvalues or the mathematical statement.
        separated = np.all(abs(rho-theta) > 1e-10)
        if separated:
            equal('b_odd_symmetry', bv, -bv[::-1], tj)
            equal('paired_2G_term', sum(2 * beta(rho[gx > 0]) * gx[gx > 0] * kept[gx > 0]),
                  np.dot(bv, gx), tj)
            le('lemma_log_step', np.trace(bG @ (logR + G)).real, 0., tj)
        else:
            unresolved_cutoffs.append({'case':tj,'G_eigenvalues':gx.tolist(),
                                       'rho':rho.tolist(),'computed_b':bv.tolist()})
        equal('signed_log_terms', np.dot(bv, diaglog), np.trace(bG @ logR).real, tj)
        psd('Wtheta_ge_W', Wt - W, tj)
        psd('Wtheta_ge_Atheta', Wt - At, tj)
        m = float(phi(d(theta)))
        lhspp = np.maximum(phi(w) - m, 0).sum()
        middle1 = np.maximum(phi(np.maximum(eigvalsh(At), 0)) - m, 0).sum() + lhs - np.sum(phi(np.maximum(eigvalsh(At), 0)))
        middle2 = np.maximum(phi(np.maximum(eigvalsh(At), 0)) - m, 0).sum() + rhs - np.sum(phi(np.maximum(eigvalsh(At), 0)))
        rhspp = np.maximum(phi(w0) - m, 0).sum()
        le('positivepart_first', lhspp, middle1, tj)
        le('positivepart_second', middle1, middle2, tj)
        equal('positivepart_last_equality', middle2, rhspp, tj)
        le('positivepart_final', lhspp, rhspp, tj)
        equal('cutoff_inverse', (d(theta) + math.sqrt(d(theta) * (d(theta) + 4))) / 2, theta, tj)
    le('phi_weak_majorization', np.cumsum(phi(w)), np.cumsum(phi(w0)), tag)
    h = eigvalsh(H)[::-1]
    equal('phi_derivative_matching', phip(w0), h, tag)
    le('supporting_lines_each', h * (w - w0), phi(w) - phi(w0), tag)
    le('supporting_lines_initial', np.cumsum(h * (w - w0)), np.cumsum(phi(w) - phi(w0)), tag)
    M = herm(L @ psi @ L)
    psd('M_ge_minusW', M + W, tag)
    psd('M_le_W', W - M, tag)
    sm = svd(M, compute_uv=False)
    le('M_singular_weak_majorization', np.cumsum(sm), np.cumsum(w), tag)
    le('product_KF', kf(X), np.cumsum(h * sm), tag)
    le('weighted_summation_by_parts', np.cumsum(h * sm), np.cumsum(h * w), tag)
    for k in range(1, n + 1):
        a = sm[:k] - w[:k]
        identity = h[k-1] * a.sum() + sum((h[j] - h[j+1]) * a[:j+1].sum() for j in range(k-1))
        equal('summation_by_parts_identity', np.dot(h[:k], a), identity, tag + [k])
    le('supporting_lines_weighted', np.cumsum(h * w), np.cumsum(h * w0), tag)
    equal('HdT_equals_dD_KF', np.cumsum(h * w0), ep(D @ D @ np.linalg.inv(I + D)), tag)
    le('rational_final', kf(X), ep(D @ D @ np.linalg.inv(I + D)), tag)
    trace_checks(L @ L, fun(G, lambda z: np.maximum(abs(np.tanh(z)), .31)), tag)
    if check_derivative:
        derivative_checks(R, G, V, tag)


def derivative_checks(R, G, V, tag):
    n = len(R)
    I = np.eye(n)
    bg = fun(G, lambda x: x ** 3)
    for s in (.13, .5, .87):
        rs = expm(s * G) @ R @ expm(s * G)
        dot = G @ rs + rs @ G
        vals, u = eigh(herm(rs))
        aa, bb = vals[:, None], vals[None, :]
        coeff = np.empty((n, n))
        for i in range(n):
            for j in range(n):
                coeff[i, j] = (1 / vals[i] if abs(vals[i] - vals[j]) < 1e-10 * vals[i]
                               else np.log1p((vals[i] - vals[j]) / vals[j]) / (vals[i] - vals[j]))
        deriv = u @ (coeff * (u.conj().T @ dot @ u)) @ u.conj().T
        delta = 1e-5
        def ls(z):
            return logm(expm(z * G) @ R @ expm(z * G))
        equal('log_derivative_finite_difference', deriv, (ls(s + delta) - ls(s - delta)) / (2 * delta), tag + [s])
        # Integrate x=z/(1-z), including the Jacobian. Endpoints have measure zero.
        def integ(z):
            x = z / (1-z)
            q = np.linalg.inv(rs + x * I)
            return q @ dot @ q / (1-z) ** 2
        integval, err = quad_vec(integ, 0, 1, epsabs=1e-10, epsrel=1e-10)
        equal('log_derivative_integral', deriv, integval, tag + [s])
        def rem(z):
            x = z / (1-z)
            q = np.linalg.inv(rs + x * I)
            comm = q @ (q @ G - G @ q) - (q @ G - G @ q) @ q
            return x * comm / (1-z) ** 2
        rv, err = quad_vec(rem, 0, 1, epsabs=1e-10, epsrel=1e-10)
        equal('log_derivative_2G_remainder', deriv, 2 * G + rv, tag + [s])
        gx, gu = eigh(G)
        bv = gx ** 3
        for x in (0., .01, 1., 100.):
            q = np.linalg.inv(rs + x * I)
            comm = q @ (q @ G - G @ q) - (q @ G - G @ q) @ q
            qq = gu.conj().T @ q @ gu
            explicit = np.sum((bv[:, None] - bv[None, :]) * (gx[:, None] - gx[None, :]) * abs(qq) ** 2)
            equal('doublecomm_trace_identity', np.trace(bg @ comm).real, explicit, tag + [s, x])
            le('doublecomm_trace_sign', -explicit, 0., tag + [s, x])
        le('log_derivative_trace_bound', 2 * np.trace(bg @ G).real, np.trace(bg @ deriv).real, tag + [s])
    r1 = expm(G) @ R @ expm(G)
    equal('log_endpoint_symmetry', logm(r1), V @ logm(R) @ V, tag)
    equal('log_trace_endpoint', np.trace(bg @ (logm(r1) - logm(R))).real,
          -2 * np.trace(bg @ logm(R)).real, tag)
    le('log_integrated_bound', 2 * np.trace(bg @ G).real,
       np.trace(bg @ (logm(r1) - logm(R))).real, tag)


def pair_checks(A, B, tag, full=False):
    n = len(A)
    I = np.eye(n)
    for t in (0., 1e-8, .01, .2, .49999999, .5, .50000001, .8, .99, 1-1e-8, 1.):
        q = max(t, 1-t)
        P, Q = power(A, q), power(B, q)
        C = (P + Q) / 2
        M = (power(A, t) @ power(B, 1-t) + power(B, t) @ power(A, 1-t)) / 2
        middle = power(C, 1/q)
        le('main_first', kf(M), ep(middle), tag + [t])
        le('main_second_KF', ep(middle), ep((A+B)/2), tag + [t])
        psd('main_second_Loewner', (A+B)/2 - middle, tag + [t])
        equal('adjoint_t_swap', M.conj().T,
              (power(A, 1-t) @ power(B, t) + power(B, 1-t) @ power(A, t)) / 2, tag + [t])
        if t < .5:
            r = t / q
            equal('C_power_identity', power(C, 1+r), middle, tag + [t])
            equal('P_power_identity', (power(P, 1+r) + power(Q, 1+r))/2, (A+B)/2, tag + [t])
    P, Q = power(A, .73), power(B, .73)
    C = (P + Q) / 2
    U = np.vstack((power(P, .5), power(Q, .5))) / np.sqrt(2)
    D = U @ U.conj().T
    Z = np.diag(np.r_[np.ones(n), -np.ones(n)])
    J = np.eye(2*n)
    equal('dilation_UstarU', U.conj().T @ U, C, tag)
    block = np.zeros((2*n, 2*n), dtype=complex)
    block[:n, :n], block[n:, n:] = P, Q
    equal('dilation_Dplus', D + Z @ D @ Z, block, tag)
    off = np.zeros_like(block)
    off[:n, n:], off[n:, :n] = power(P, .5) @ power(Q, .5), power(Q, .5) @ power(P, .5)
    equal('dilation_Dminus', D - Z @ D @ Z, off, tag)
    Y = (P @ np.linalg.inv(I+P) @ Q + Q @ np.linalg.inv(I+Q) @ P) / 2
    equal('dilation_block_identity', U.conj().T @ np.linalg.inv(J+D+Z@D@Z) @ (D-Z@D@Z) @ U, Y, tag)
    # Rectangular polar factor from SVD avoids inversion on D's exact kernel.
    a, sig, bh = svd(U, full_matrices=False)
    active = sig > 1e-12 * max(1., sig[0])
    pv = (a * active) @ bh
    sqrtD = (a * sig) @ a.conj().T
    equal('partial_isometry_U', sqrtD @ pv, U, tag)
    equal('partial_isometry_VVstar', pv @ pv.conj().T, (a * active) @ a.conj().T, tag)
    X = sqrtD @ np.linalg.inv(J+D+Z@D@Z) @ (D-Z@D@Z) @ sqrtD
    equal('partial_isometry_compression', pv.conj().T @ X @ pv, Y, tag)
    equal('partial_isometry_support', pv @ (pv.conj().T @ X @ pv) @ pv.conj().T, X, tag)
    equal('partial_isometry_singular_padding', svd(X, compute_uv=False), np.r_[svd(Y, compute_uv=False), np.zeros(n)], tag)
    equal('dilation_d_spectral_padding', eigvalsh(herm(D@D@np.linalg.inv(J+D)))[::-1],
          np.r_[eigvalsh(herm(C@C@np.linalg.inv(I+C)))[::-1], np.zeros(n)], tag)
    for u in (1e-8, 1e-3, .1, 1., 10., 1e3, 1e8):
        PP, QQ = P/u, Q/u
        lhs_scaled = u * (PP @ np.linalg.inv(I+PP) @ QQ + QQ @ np.linalg.inv(I+QQ) @ PP) / 2
        lhs = (P @ np.linalg.inv(u*I+P) @ Q + Q @ np.linalg.inv(u*I+Q) @ P) / 2
        rhs = C @ C @ np.linalg.inv(u*I+C)
        equal('rational_rescaling_left', lhs_scaled, lhs, tag + [u])
        equal('rational_rescaling_right', u * (C/u) @ (C/u) @ np.linalg.inv(I+C/u), rhs, tag + [u])
        le('rational_u_KF', kf(lhs), ep(rhs), tag + [u])
        pc = (P@P@np.linalg.inv(u*I+P) + Q@Q@np.linalg.inv(u*I+Q))/2
        psd('rational_operator_convex', pc-rhs, tag + [u])
        equal('rational_split', rhs, C-u*I+u*u*np.linalg.inv(u*I+C), tag + [u])
        psd('inverse_convex', (np.linalg.inv(u*I+P)+np.linalg.inv(u*I+Q))/2 - np.linalg.inv(u*I+C), tag + [u])
        if u in (.1,1.,10.):
            Y,Zp=u*I+P,u*I+Q
            by=np.block([[Y,I],[I,np.linalg.inv(Y)]])
            bz=np.block([[Zp,I],[I,np.linalg.inv(Zp)]])
            psd('inverse_positive_block_Y',by,tag+[u])
            psd('inverse_positive_block_average',(by+bz)/2,tag+[u])
    if full:
        rational_checks(herm(D), Z, tag + ['dilation'])


def integral_checks():
    for n in (1, 2, 3):
        P = matrix(np.linspace(.15, 2., n))
        Q = matrix(np.linspace(.3, 3., n))
        I = np.eye(n)
        C = (P+Q)/2
        for r in (.15, .5, .85):
            c = math.sin(math.pi*r)/math.pi
            def mat(z):
                ap = P @ np.linalg.inv(z*I+(1-z)*P)
                bq = Q @ np.linalg.inv(z*I+(1-z)*Q)
                return (ap@Q+bq@P)/2
            # Weighted quadrature, entry by entry, handles both infinite-end tails.
            iv = np.zeros((n,n),dtype=complex)
            for i in range(n):
                for j in range(n):
                    real = quad(lambda z: mat(z)[i,j].real, 0, 1, weight='alg', wvar=(r-1,-r), epsabs=1e-10)[0]
                    imag = quad(lambda z: mat(z)[i,j].imag, 0, 1, weight='alg', wvar=(r-1,-r), epsabs=1e-10)[0]
                    iv[i,j] = c*(real+1j*imag)
            target = (power(P,r)@Q+power(Q,r)@P)/2
            equal('power_integral_crossed', iv, target, [n,r])
            for x in (.001, .2, 1., 5., 100.):
                integ = c*quad(lambda z: x/(z+x*(1-z)),0,1,weight='alg',wvar=(r-1,-r),epsabs=1e-10)[0]
                equal('power_integral_scalar', integ, x**r, [n,r,x])
            integ_kf = []
            integ_right = []
            for k in range(1,n+1):
                val = c*quad(lambda z: kf(mat(z))[k-1],0,1,weight='alg',wvar=(r-1,-r),epsabs=1e-9)[0]
                rhs = c*quad(lambda z: ep(C@C@np.linalg.inv(z*I+(1-z)*C))[k-1],0,1,weight='alg',wvar=(r-1,-r),epsabs=1e-9)[0]
                integ_kf.append(val)
                integ_right.append(rhs)
            le('integral_KF_triangle', kf(iv), integ_kf, [n,r])
            le('integral_rational_comparison', integ_kf, integ_right, [n,r])
            equal('integral_right_common_order', integ_right, ep(power(C,1+r)), [n,r])


def exterior_and_continuity_checks():
    def compound(a,k):
        inds=list(itertools.combinations(range(len(a)),k))
        return np.array([[np.linalg.det(a[np.ix_(i,j)]) for j in inds] for i in inds])
    for n in range(1,7):
        A=matrix(np.linspace(.2,1.1,n))
        B=matrix(np.linspace(.3,1.5,n))
        inputs.append({'tag':[n,'exterior_continuity'],'A':serial(A),'B':serial(B)})
        for k in range(1,n+1):
            ca,cb=compound(A,k),compound(B,k)
            equal('exterior_product_identity',compound(A@B,k),ca@cb,[n,k])
            equal('exterior_positive_power_identity',compound(power(A,1.7),k),power(ca,1.7),[n,k])
            equal('exterior_singular_norm',svd(compound(A@B,k),compute_uv=False)[0],
                  np.prod(svd(A@B,compute_uv=False)[:k]),[n,k])
        S0=power(A,.5)@power(B,.5)+power(B,.5)@power(A,.5)
        last=None
        for delta in (1e-2,1e-4,1e-6):
            St=power(A,.5-delta)@power(B,.5+delta)+power(B,.5-delta)@power(A,.5+delta)
            err=norm(St-S0)
            if last is not None:le('half_continuity_error_decreases',err,last,[n,delta])
            last=err
        # Rank-deficient positive semidefinite limits are approached with eps I.
        A0=matrix(np.r_[0.,np.linspace(.2,1.,max(0,n-1))])
        B0=matrix(np.r_[0.,np.linspace(.3,1.3,max(0,n-1))])
        inputs.append({'tag':[n,'PSD_continuity'],'A':serial(A0),'B':serial(B0)})
        for t in (.1,.5,.9):
            target=power(A0,t)@power(B0,1-t)+power(B0,t)@power(A0,1-t)
            last=None
            for eps in (1e-3,1e-6,1e-9):
                aa,bb=A0+eps*np.eye(n),B0+eps*np.eye(n)
                ss=power(aa,t)@power(bb,1-t)+power(bb,t)@power(aa,1-t)
                err=norm(ss-target)
                if last is not None:le('PSD_continuity_error_decreases',err,last,[n,t,eps])
                last=err


def main():
    for n in range(1,7):
        for kind in ('random', 'near_singular', 'repeated', 'commuting', 'near_equal', 'rank_deficient', 'zero', 'scale_separated'):
            for rep in range(2):
                a = np.exp(rng.uniform(-3,3,n))
                b = np.exp(rng.uniform(-3,3,n))
                if kind == 'near_singular':
                    a,b = np.geomspace(1e-10,3,n), np.geomspace(1e-9,5,n)
                if kind == 'repeated':
                    a,b = np.resize([.1,.1,2.],n),np.resize([.3,3.,3.],n)
                if kind == 'rank_deficient':
                    a[::2],b[1::2] = 0,0
                if kind == 'zero':
                    a[:] = 0
                if kind == 'scale_separated':
                    a,b = np.geomspace(1e-3,1e3,n),np.geomspace(1e3,1e-3,n)
                ua,ub = unitary(n),unitary(n)
                if kind == 'commuting':
                    ub=ua
                A,B = matrix(a,ua),matrix(b,ub)
                if kind == 'near_equal':
                    B = A + 1e-7*matrix(b,ub)
                tag=[n,kind,rep]
                inputs.append({'tag':tag,'A':serial(A),'B':serial(B)})
                pair_checks(A,B,tag,full=(rep==0 and kind not in ('near_singular','rank_deficient','zero')))
        # General D and arbitrary Hermitian involution, including exact kernels.
        for kind in ('random','kernel','repeated','zero'):
            vals=np.exp(rng.uniform(-7,5,n))
            if kind=='kernel': vals[::2]=0
            if kind=='repeated': vals[:]=.4
            if kind=='zero': vals[:]=0
            D=matrix(vals)
            Z=matrix(np.where(np.arange(n)%2,1.,-1.))
            tag=[n,'generalD',kind]
            inputs.append({'tag':tag,'D':serial(D),'Z':serial(Z)})
            rational_checks(D,Z,tag,check_derivative=(kind=='random' and n<=4))
        print('finished order',n,flush=True)
    integral_checks()
    exterior_and_continuity_checks()
    summary={'seed':SEED,'versions':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__},
             'runtime_seconds':time.monotonic()-start,'input_cases':len(inputs),'checks':stats,
             'unresolved_step_cutoffs':unresolved_cutoffs,
             'note':'Signed inequality violations <=0 satisfy the inequality; identities use absolute residuals. Scale=max(1,Frobenius norms).'}
    (OUT/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
    (OUT/'numerical-results.json').write_text(json.dumps(summary,indent=2)+'\n')
    for name,row in sorted(stats.items()):
        print(f"{name:42s} count={row['count']:5d} max={row['max_signed_violation']:.9e} case={row['worst_case']}")
    print('runtime_seconds',summary['runtime_seconds'])


if __name__=='__main__':
    main()
