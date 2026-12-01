# Independent informal review of three Hernandez submissions

Review date 1 December 2026. Author Danilo Hernandez disclosed Claude
assistance. Separate Codex agents reviewed the written proofs and ran the
submitted standard-library Python scripts from the exact contributor commits.
These are informal mathematical reviews. Lean compilation and transitive axiom
checks remain author-reported for these three files.

## MI-09 in dimension two

[PR #409](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/409) at
`73b4285f8f67053970bd5b2c388b692e6e72732e`. The review checked the polar
identity, the trace certificate, the two-variable bound for a general
unitarily invariant norm, and the attainable rank-one pair. The Schatten
specialization yields the stated one-variable maximum at every finite
exponent. The cubic and the dimension-three witness were also checked.
Colbrook's sharp common constant for unitarily invariant norms is retained.
The higher-dimensional witness generalizes the scaling in Zhang's construction.
The unrestricted finite-exponent constants in dimensions at least three
remain open.

`python3 references/hernandez-mi09-2026-12-01/verify_mi09.py` passed all 26
exact checks. The written and numerical evidence has the scope described in
the [proof](../references/hernandez-mi09-2026-12-01/SOLUTION.md).

## IE-28 positive diagonal families

[PR #410](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/410) at
`d12870a7a9375870295833a03b1e6b5b3a03031e`. The chain criterion was checked
against the collocation matrix in the original statement. The review
verified the root counts, positivity and similarity for both explicit
families, the reflected affine branch, and the separated-node construction.
The last calculation uses the implicit function theorem at the limiting
tridiagonal matrix. The review checked the nonsingular Jacobian via the
zero-weight component in the irreducible symmetric-power representation.
Existence for arbitrary prescribed nodes at general stage counts remains open.

`python3 references/hernandez-ie28-2026-12-01/verify_ie28.py` passed all 375
exact checks. The finite checks sample the explicit families, and the
[written proof](../references/hernandez-ie28-2026-12-01/SOLUTION.md) supplies
the all-stage arguments.

## MF-25 asymptotic degree

[PR #411](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/411) at
`2036b9a0728877d7f070a8727f451b12911d6af4`. Two reviewers checked the
real coefficient model, the small-$`q`$ multiplication count, the exact
degree bound throughout parameter space, the limiting tangent spans, and the
inverse-function and variable-rescaling steps. The upper count applies to
the real coefficient closure. Together these establish Conjecture 2 for
all budgets asymptotically. The exact finite-budget formula in Conjecture 1
remains open. The review also checked Paterson and Stockmeyer's original
preconditioned algorithm and parameter-count antecedent.
[Written proof](../references/hernandez-mf25-2026-12-01/SOLUTION.md) ·
[Paterson and Stockmeyer, Theorems 3 and 5](https://doi.org/10.1137/0202007).

`python3 references/hernandez-mf25-2026-12-01/verify_mf25.py` passed the
ten sampled parameter pairs with exact arithmetic, including the derivative
comparisons and rank checks.

## Lean source and reproduction

The author supplied standalone `Proof.lean` files and reported successful
Lean 4.36.0 builds and standard transitive axioms. This review retained
those source files byte-for-byte. The intended dependency is
[Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)
at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, which pins
`leanprover/lean4:v4.36.0` and records its own dependencies. The catalog's
standard CI does not elaborate standalone files under `references/`.

To reproduce with Elan, start from a checkout of this repository. The
following runs Lean on scratch copies with theorem-specific axiom queries.
Record the compiler output and check that each declaration depends only on
the standard axioms.

```bash
nla_checkout=$(git rev-parse --show-toplevel)
nla_replay=$(mktemp -d)
git clone https://github.com/leanprover-community/mathlib4.git "$nla_replay/mathlib4"
cd "$nla_replay/mathlib4"
git checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake exe cache get
cp "$nla_checkout/references/hernandez-mi09-2026-12-01/Proof.lean" MI09Audit.lean
cp "$nla_checkout/references/hernandez-ie28-2026-12-01/Proof.lean" IE28Audit.lean
cp "$nla_checkout/references/hernandez-mf25-2026-12-01/Proof.lean" MF25Audit.lean
cat >> MI09Audit.lean <<'EOF'

#print axioms MI09.MI09_dimension_two
#print axioms MI09.frobenius_dimension_two
#print axioms MI09.lower_bound_three
EOF
cat >> IE28Audit.lean <<'EOF'

#print axioms IE28.affine_family
#print axioms IE28.quadratic_family
EOF
cat >> MF25Audit.lean <<'EOF'

#print axioms MF25.tendsto_d_div_sq
#print axioms MF25.computable_all_degrees
EOF
lake env lean MI09Audit.lean
lake env lean IE28Audit.lean
lake env lean MF25Audit.lean
```
