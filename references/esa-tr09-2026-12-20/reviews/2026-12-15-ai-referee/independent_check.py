#!/usr/bin/env python3
"""Independent, literal ALS block implementation; no code from the author.

Rational runs use Fraction. Modular runs use prime-field normal equations and
are explicitly diagnostic, not numerical real-tensor recovery claims.
All inputs are displayed. No files are opened by this script.
"""

import argparse
from fractions import Fraction
from itertools import product
import json
import signal
import time


class Field:
    def __init__(self, prime):
        self.prime = prime

    def __call__(self, value):
        if not self.prime:
            return Fraction(value)
        value = Fraction(value)
        return value.numerator * pow(value.denominator, -1, self.prime) % self.prime

    def norm(self, value):
        return value % self.prime if self.prime else value

    def div(self, a, b):
        if self.prime:
            return a * pow(b, -1, self.prime) % self.prime
        return a / b


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b, field):
    bt = transpose(b)
    return [[field.norm(sum(x * y for x, y in zip(row, col))) for col in bt] for row in a]


def solve(a, b, field):
    """Gauss-Jordan solve, with rank verification, on exact field elements."""
    n = len(a)
    width = len(b[0])
    aug = [list(a[i]) + list(b[i]) for i in range(n)]
    pivots = []
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            raise ArithmeticError(f"singular normal matrix, column {j}")
        aug[j], aug[pivot] = aug[pivot], aug[j]
        scale = aug[j][j]
        pivots.append(scale)
        aug[j] = [field.div(value, scale) for value in aug[j]]
        for i in range(n):
            if i == j:
                continue
            scale = aug[i][j]
            if scale:
                aug[i] = [field.norm(x - scale * y) for x, y in zip(aug[i], aug[j])]
    return [row[n:n + width] for row in aug], pivots


def display(a):
    return [[str(v) for v in row] for row in a]


def run(args):
    start = time.monotonic()
    field = Field(args.prime if args.mode == "modular" else None)
    r, n = args.rank, args.dimension
    assert n >= r + 1 and r >= 1
    unit = lambda j: [field(int(i == j)) for i in range(n)]
    signs2 = [-1 if (args.sign_mask >> i) & 1 else 1 for i in range(r + 1)]
    signs3 = [-1 if (args.sign_mask >> (r + 1 + i)) & 1 else 1 for i in range(3)]
    fcols = [[field(s) * v for v in unit(j)] for j, s in enumerate(signs2[:r])]
    f = [field(signs2[r]) * v for v in unit(r)]
    g, h, u = [[field(s) * v for v in unit(j)] for j, s in enumerate(signs3)]

    # Fixed exact factors. The top r rows of B are I+11^T.  This is
    # deliberately different from the author's repeated-ratio witness.
    acols = [unit(j) for j in range(r)]
    bcols = [[field((int(i == j) + 1) if i < r else int(i == r and j == 0))
              for i in range(n)] for j in range(r)]
    ccols = [[field([1, j + 1, j + 2][i] if i < 3 else i + j + 1)
              for i in range(n)] for j in range(r)]
    if args.input in {"witness", "witness-v2"}:
        assert r >= 2
        bcols = [[field.norm(fcols[j][i] + (f[i] if j == 0 else 0))
                  for i in range(n)] for j in range(r)]
        ccols = [[field.norm(g[i] + field(Fraction(1, 1000)) * h[i] +
                            (2 if args.input == "witness" or j == 0 else 1) * u[i])
                  for i in range(n)] for j in range(r)]
    if r == 1:
        # n may be two, so the preceding expression uses only two entries.
        k = 1
    else:
        assert n >= 3
        k = 11 * r
    print(json.dumps({"mode": args.mode, "prime": field.prime, "r": r, "n": n,
                      "sign_mask": args.sign_mask, "max_blocks": args.max_blocks, "input": args.input,
                      "A_columns": display(acols), "B_columns": display(bcols),
                      "C_columns": display(ccols)}, sort_keys=True), flush=True)
    indices = list(product(range(n), repeat=3))
    tensor = {idx: field.norm(sum(acols[j][idx[0]] * bcols[j][idx[1]] * ccols[j][idx[2]]
                                 for j in range(r))) for idx in indices}
    zero = lambda: [field(0) for _ in range(n)]
    factors = [[zero() for _ in range(k)] for _ in range(3)]
    residual = dict(tensor)
    schedule = []
    checkpoints = set()

    if r == 1:
        factors[1][0] = [field(signs2[0]) * v for v in unit(0)]
        factors[2][0] = [field(signs3[0]) * v for v in unit(0)]
        schedule = [(mode, [0], "rank-one") for mode in range(3)]
    else:
        def kappa(b):
            a = b * Fraction(4, 5) * (1 - b / 2) / (1 + b * b) / 10
            ks = [(1 - a) / (2 * (1 + a * a)), Fraction(1, 5), Fraction(1, 2),
                  Fraction(4, 5) * (1 - b / 2) / (1 + b * b)]
            return a, ks[0] * ks[1] * ks[2] * ks[3]
        bstar = Fraction(49, 5002)
        assert kappa(Fraction(1))[1] == bstar
        slopes = [kappa(bstar)[0], kappa(Fraction(1))[0], Fraction(1, 2),
                  -bstar, Fraction(-1), Fraction(0)]
        G = list(range(r))
        U = list(range(r, 2 * r))
        V = 2 * r
        H = {a: list(range(2 * r + 1 + j * r, 2 * r + 1 + (j + 1) * r))
             for j, a in enumerate(slopes)}
        L = list(range(8 * r + 1, 11 * r))
        for group in [G, U] + list(H.values()):
            for j, slot in enumerate(group):
                factors[1][slot] = list(fcols[j])
        for slot in [V] + L:
            factors[1][slot] = list(f)
        for j, slot in enumerate(G):
            factors[2][slot] = [field.norm(g[i] + (u[i] if j == 0 else 0)) for i in range(n)]
        for slot in U + [V] + L:
            factors[2][slot] = list(u)
        for a, group in H.items():
            z = [field.norm(g[i] + field(a) * h[i]) for i in range(n)]
            for slot in group:
                factors[2][slot] = list(z)
        schedule.extend([(0, G + U + [V], "first-X"), (1, G + U, "first-Y")])
        for a in slopes:
            schedule.extend([(0, H[a], f"prepare-X-{a}"), (1, H[a], f"prepare-Y-{a}")])
        schedule.extend([(0, H[Fraction(1, 2)], "prepare-tail-X"),
                         (1, H[Fraction(-1)], "prepare-tail-Y"),
                         (0, H[Fraction(0)], "prepare-tail-X0")])
        mode = 1
        for pair in range(1, 3 * r):
            for cycle, b in enumerate([bstar, Fraction(1)]):
                lists = [[Fraction(-1), kappa(b)[0]], [Fraction(-1), Fraction(1, 2)],
                         [Fraction(-1)], [Fraction(1, 2), -b]]
                for listno, aux in enumerate(lists, 1):
                    for a in aux:
                        schedule.append((mode, H[a], f"pair-{pair}-cycle-{cycle}-list-{listno}-aux"))
                        mode = 1 - mode
                    if mode == 0:
                        extra = U + ([L[pair - 1]] if cycle == 0 and listno == 2 else [V])
                    else:
                        extra = (U[1:] + [L[pair - 1]]
                                 if cycle == 1 and listno == 2 and pair > r else U)
                    schedule.append((mode, G + extra,
                                     f"pair-{pair}-cycle-{cycle}-list-{listno}-G"))
                    mode = 1 - mode
            checkpoints.add(len(schedule))
        assert len(schedule) + 1 == 66 * r - 4
        schedule.append((2, L, "final-Z"))

    changed = 0
    completed = 0
    v2_invariant_checks = 0
    v2_capture_checks = 0
    v2_replacement_checks = 0
    try:
        for block, (mode, selected, label) in enumerate(schedule, 1):
            if args.max_blocks and block > args.max_blocks:
                break
            if args.input == "witness-v2":
                old_principal_x = list(factors[0][0])
                old_principal_y = list(factors[1][0])
                old_zeta = field.norm(sum(fcols[0][i] * (factors[1][r][i] + 2 * f[i]) for i in range(n)))
            other_modes = [m for m in range(3) if m != mode]
            fibers = list(product(range(n), repeat=2))
            design = [[field.norm(factors[other_modes[0]][s][ij[0]] *
                                  factors[other_modes[1]][s][ij[1]]) for s in selected] for ij in fibers]
            right = []
            for ij in fibers:
                row = []
                for coord in range(n):
                    idx = [None, None, None]
                    idx[mode] = coord
                    idx[other_modes[0]], idx[other_modes[1]] = ij
                    row.append(residual[tuple(idx)])
                right.append(row)
            dt = transpose(design)
            gram = multiply(dt, design, field)
            rhs = multiply(dt, right, field)
            delta, pivots = solve(gram, rhs, field)
            if not field.prime:
                assert all(pivot > 0 for pivot in pivots), "real Gram pivot must be positive"
            improvement = field.norm(sum(rhs[i][j] * delta[i][j]
                                         for i in range(len(selected)) for j in range(n)))
            assert improvement != 0, f"zero descent: {block} {label}"
            if not field.prime:
                assert improvement > 0
            for j, slot in enumerate(selected):
                factors[mode][slot] = [field.norm(x + y) for x, y in zip(factors[mode][slot], delta[j])]
            fitted_delta = multiply(design, delta, field)
            for rowno, ij in enumerate(fibers):
                for coord in range(n):
                    idx = [None, None, None]
                    idx[mode] = coord
                    idx[other_modes[0]], idx[other_modes[1]] = ij
                    residual[tuple(idx)] = field.norm(residual[tuple(idx)] - fitted_delta[rowno][coord])
            # Recompute the full fit independently to catch index or update mistakes.
            for idx in indices:
                recomputed = field.norm(tensor[idx] - sum(factors[0][j][idx[0]] * factors[1][j][idx[1]] *
                                                          factors[2][j][idx[2]] for j in range(k)))
                assert recomputed == residual[idx]
            normal_residual = multiply(dt, [[residual[tuple(coord if m == mode else ij[other_modes.index(m)]
                                                              for m in range(3))]
                                             for coord in range(n)] for ij in fibers], field)
            assert all(value == 0 for row in normal_residual for value in row)
            if r >= 2 and (block == 2 or label.endswith("-G") or block in checkpoints):
                for i, j in product(range(n), repeat=2):
                    assert field.norm(sum(residual[(i, j, kk)] * u[kk] for kk in range(n))) == 0
            if r >= 2 and block in checkpoints:
                assert factors[0][:r] == [[field.norm(sum(acols[j][i] * field(sum(ccols[j][kk] * g[kk]
                                                                         for kk in range(n))) *
                                                                field(sum(bcols[j][kk] * fcols[s][kk]
                                                                          for kk in range(n)))
                                                                for j in range(r))) for i in range(n)]
                                           for s in range(r)]
                S = [[field.norm(sum(bcols[j][i] * fcols[s][i] for i in range(n)))
                      for s in range(r)] for j in range(r)]
                # Q^T = S^{-1} B^T.
                qt, _ = solve(S, bcols, field)
                assert factors[1][:r] == qt
            completed = block
            changed += int(improvement != 0)
            if args.input in {"witness", "witness-v2"} and block == 1:
                actual = factors[0][r:2 * r]
                claimed = acols
                print(json.dumps({"witness_first_X_U_columns": display(actual),
                                  "claimed_R0_A_columns": display(claimed),
                                  "claimed_equality_holds": actual == claimed}, sort_keys=True), flush=True)
                if args.input == "witness-v2":
                    assert actual == claimed
            if args.input == "witness-v2" and block >= 2:
                xi = factors[0][r][0]
                zeta = field.norm(sum(fcols[0][i] * (factors[1][r][i] + 2 * f[i]) for i in range(n)))
                assert xi != 0 and zeta != 0
                assert factors[0][r] == [field.norm(xi * v) for v in acols[0]]
                assert factors[1][r] == [field.norm(zeta * bcols[0][i] - 2 * f[i]) for i in range(n)]
                assert factors[0][r + 1:2 * r] == acols[1:]
                assert factors[1][r + 1:2 * r] == bcols[1:]
                v2_invariant_checks += 1
                if label.endswith("-G") and "-cycle-0-list-2-" in label:
                    pair = int(label.split("-")[1])
                    slot = L[pair - 1]
                    tprime = field.norm(sum(fcols[0][i] * old_principal_y[i] for i in range(n)))
                    gamma = field.div(2 * tprime, old_zeta)
                    dx = [field.norm(x - y) for x, y in zip(factors[0][0], old_principal_x)]
                    assert gamma != 0 and any(dx)
                    assert factors[0][slot] == [field.norm(-gamma * v) for v in dx]
                    assert factors[0][slot][0] != 0
                    v2_capture_checks += 1
                if label.endswith("-G") and "-cycle-1-list-2-" in label:
                    pair = int(label.split("-")[1])
                    if pair > r:
                        slot = L[pair - 1]
                        nu = field.div(old_principal_x[0], factors[0][slot][0])
                        dy = [field.norm(x - y) for x, y in zip(factors[1][0], old_principal_y)]
                        assert nu != 0 and any(dy)
                        assert factors[1][slot] == [field.norm(f[i] - nu * dy[i]) for i in range(n)]
                        v2_replacement_checks += 1
            if block <= 2 or block in checkpoints or block == len(schedule) or block % 10 == 0:
                nonzero = sum(value != 0 for value in residual.values())
                bits = max((max(abs(v.numerator).bit_length(), v.denominator.bit_length())
                            for ff in factors for col in ff for v in col), default=0) if not field.prime else 0
                print(json.dumps({"block": block, "label": label, "selected": len(selected),
                                  "full_design_rank": len(selected), "descent_nonzero": True,
                                  "residual_nonzero_entries": nonzero, "max_fraction_bits": bits,
                                  "seconds": round(time.monotonic() - start, 3)}, sort_keys=True), flush=True)
        print(json.dumps({"completed_blocks": completed, "scheduled_blocks": len(schedule),
                          "strict_changes": changed, "exact_zero_residual": all(v == 0 for v in residual.values()),
                          "seconds": round(time.monotonic() - start, 3)}, sort_keys=True), flush=True)
        if args.input == "witness-v2":
            print(json.dumps({"v2_invariant_checks": v2_invariant_checks,
                              "v2_nonzero_capture_checks": v2_capture_checks,
                              "v2_nonzero_replacement_checks": v2_replacement_checks}, sort_keys=True), flush=True)
    except TimeoutError:
        print(json.dumps({"timeout": True, "completed_blocks": completed,
                          "seconds": round(time.monotonic() - start, 3)}, sort_keys=True), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["rational", "modular"], default="rational")
    parser.add_argument("--prime", type=int, default=1000000007)
    parser.add_argument("--input", choices=["generic", "witness", "witness-v2"], default="generic")
    parser.add_argument("--rank", type=int, default=2)
    parser.add_argument("--dimension", type=int, default=3)
    parser.add_argument("--sign-mask", type=int, default=0)
    parser.add_argument("--max-blocks", type=int, default=0)
    parser.add_argument("--seconds", type=int, default=240)
    args = parser.parse_args()
    def timed_out(signum, frame):
        raise TimeoutError("time limit")
    signal.signal(signal.SIGALRM, timed_out)
    signal.alarm(args.seconds)
    run(args)
