# Operator assembly source review

**Verdict: correct.** No actual gap, circular premise or unused required transfer bridge was found.

**What was read:** fourteen exact source files in [the ordered source manifest](operator-assembly-source-inputs.json),
including OperatorUniform, the block/complement/selector files, Challenge-corresponding Solution and their dependencies.
Aggregate SHA-256: `7f1c75905e128c408d97755790743ae8cbb0ab2312bcfc6176fec71f4be017b3`.
The manifest specifies the path labels, order, byte lengths and per-file hashes and preserves every frozen source file.

**Who:** GPT 6.1 Sol read the assembled source and did not write the checked Lean.

**What was checked, and how:** source-level mathematical reconstruction and statement-type comparison.
- All three public operator types match Challenge; no separability, bounded-A/spectrum, finite-rank or compact-resolvent premise.
- Existence is a separate conclusion, and the two old off-diagonal equations are imposed for every representing pair.
- The universal matrix separation C and theta are chosen before the Hilbert space and all data.
- Labelled simple approximants and N × Finset E compression net give core convergence on dom(A+V) = dom A.
- Finite covers may contain unused points and remain nonempty when one label is absent from a reducing block.
- Matrix coordinates preserve projections, zero blocks and norm bounds; unchanged complementary fibers give the ambient bound.
- The physical radius solves rho(d+rho) = norm(V)^2 and stays below d/2 for every positive gap.
- Full-old-set continuous selectors equal the finite-window projections on the finite block and every complementary fiber.
- OperatorUniform supplies both idempotence and the common norm bound to the previously conditional core-selector transfer.
- Bounded continuous calculus, strong products and scalar idempotence identify the final full-set window vector by vector.
- Intrinsic Borel uniqueness handles every representing final PVM; scaled sharpness retains all endpoint conclusions.

**What was not checked:** no reader builds, Comparator, independent kernels or axiom execution; no novelty/literature audit.
The separate local machine-check facts are in [the operator verification record](../notes/operator-checkpoint-6.json).

**Subsequent changes:** Solution's introductory comment was corrected; no theorem type or proof changed.
The final public check is bound to the current Lean/build input manifest, independently of descriptive edits.
