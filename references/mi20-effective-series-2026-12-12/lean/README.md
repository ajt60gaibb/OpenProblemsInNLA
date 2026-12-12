# MI-20 in Lean 4

[Original question](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-20/README.md#problem-statement) · [Discussion in PR 401](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/401) · [Mathematical guide](Proof.md) · [Weighted approximation](Weighted.md)

For every integer $m\ge2$ and real $1<p<2$, [Lee.solution](Lee.lean) gives an absolutely convergent series for the least coefficient in
$$
 \left\|\sum_i A_i\right\|_p\le C_p(m)\left\|\sum_i|A_i|\right\|_p
$$
over **all finite complex square matrices**. The formula below uses finite sums, each with a certified error. The sizes are far beyond practical numerical evaluation.

## Where to start

* [StatementCheck.lean](StatementCheck.lean) defines the target, rational grid and proposed formula in a single short file. The last theorem type-checks directly against the main result. It uses the original definitions of the matrix modulus and Schatten norm.
* [Lee.lean](Lee.lean) states the supremum equality on the nonzero domain, optimality against all real coefficients, absolute convergence and the error after any number of terms.
* [Lee/Unrestricted.lean](Lee/Unrestricted.lean) gives the all-orders error bound and combines all four local proofs.

## Formula

Write $R_p(A)=\|\sum_i A_i\|_p/\|\sum_i|A_i|\|_p$ and assign zero to the all-zero tuple. At index $j\ge0$, let
$$
 \varepsilon_j=2^{-j-2},\qquad
 n=\left\lceil\exp(10^{12}m^2/\varepsilon_j)\right\rceil+2,
$$
$$
 k=\left\lceil\frac{2mn^2(1+2m)}{\varepsilon_j}\right\rceil,
 \qquad D=\left\lceil\frac{6m^2n^2(k+1)}{\varepsilon_j}\right\rceil .
$$
Let $G$ consist of all $m$-tuples of $n\times n$ complex matrices with every real and imaginary coordinate independently drawn from $(a-b)/(c+1)$ for integers $0\le a,b,c\le k$. Count each distinct tuple once. Then
$$
 T_j=\left(\frac1{|G|}\sum_{A\in G}R_p(A)^D\right)^{1/D},
 \qquad C_p(m)=T_0+\sum_{j=0}^{\infty}(T_{j+1}-T_j).
$$
The series converges absolutely. Its partial sum with $j$ differences is $T_j$, and
$$
 T_j\le C_p(m)\le T_j+3\cdot 2^{-j-2}.
$$
The error includes the change of order, rounding and the power mean. At a fixed order $N\ge2$, writing $c_p(m,N)$ for the best constant at that order, [Lee.logarithmic](Lee/Unrestricted.lean) proves
$$
 0\le C_p(m)^p-c_p(m,N)^p \le \frac{10^{12}m^2}{\log N}.
$$
The faster-growing sequence of orders in $T_j$ is essential to this particular error argument. The separate [Lee.exact_series](Lee.lean) takes consecutive orders $j+1$ and has the same limit. The geometric bound above refers to $T_j$.

## Four local inputs

| Proposition | Proof | Main technique |
|---|---|---|
| ToBlock | [Lee.Fore.toBlock](Lee/ForeOrbit.lean) | Penalized minimization and a positive symmetrizer |
| FromBlock | [Lee.Cert.fromBlock](Lee/BackOrbit.lean) | Unitary orbit variation and an invariant graph |
| Bands | [Lee.Cert.bands](Lee/BandProof.lean) | Overlapping spectral projections and a trace power estimate |
| ThreeTraces | [Lee.Cert.threeTraces](Lee/Unrestricted.lean) | Simultaneous pencil approximation and spectral counts |

All four appear as arguments of intermediate implications in [FinalRate.lean](Lee/FinalRate.lean). The unrestricted result supplies proofs of each one. The pencil argument includes [weighted polynomial approximation](Lee/WtProof.lean), [Hermitian realization](Lee/HV.lean), [the common pencil](Lee/PhasePencil.lean), [Schur inertia](Lee/TailSchur.lean) and [the trace errors](Lee/TailResult.lean). The bands argument includes a proof of the [Araki–Lieb–Thirring inequality](Lee/BandALT.lean) in the required finite setting.

The answer uses the direct grid of complex tuples. [Paper.lean](Lee/Paper.lean) retains a separate conditional result about the earlier symmetric-grid formula. Neither that formula nor its hypotheses are needed for the solution.

## Reproduce the verification

With [elan](https://github.com/leanprover/elan) installed, open a terminal in the directory containing verify.sh and run

~~~sh
lake exe cache get
bash verify.sh --extended
lake env lean StatementCheck.lean
~~~

The project pins Lean 4.36.0 and Mathlib v4.36.0 at commit
~~~
fc4f59e577feb1a4956671bc04ac18aaaf8cd842
~~~
The first run downloads dependencies and needs several gigabytes of free space. The exported proof uses about 500 MiB temporarily. The submitted project excludes caches. Lake may print compatibility warnings about importing Mathlib from the older Lean module style.

The script builds the project and runs [Audit.lean](Audit.lean), checks 100 axiom lists and exports the declarations and their dependencies. Lean's kernel checks the export in a fresh environment. The extended run also passes that export to leanchecker-paranoid and lean4lean. To retain the proof export set the environment variable LEE_SAVE_EXPORT to a new file path before running the script. Only the standard axioms propext, Classical.choice and Quot.sound are expected.

## Provenance and license

[Upstream MI-20 Lean source by Marcio Diaz (Space AI)](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/a62b22e737f9f9311c5766fef4663641d2babdff/matrix-inequalities-and-norms/MI-20/lean) is included under [Apache 2.0](LICENSE). The upstream Solution.lean and NLA/MI20/Definitions.lean are unchanged. The proof scripts in NLA/MI20/Proof.lean were adjusted for Lean 4.36.0 with their statements and author credits preserved. The new development is in Lee.lean, Lee/ and StatementCheck.lean.
