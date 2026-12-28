# MF-01 — Optimal sign approximation with a multiplication budget

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Difficulty:** challenging  
**Importance:** interesting to the community  
**Rating rationale:** Challenging because multiplication complexity and uniform approximation must be optimized together; community impact comes from sign, projector, and polar computations.  
**Status:** Lean verified

**Last checked:** 2026-12-28

## Resolution — uniform matching bounds, 28 December 2026

Minrui Xu's [preprint on sign approximation](https://doi.org/10.5281/zenodo.25578438), v1, Sections 2.1–2.2, gives a finite expression $`U_m(\delta)`$ for every $`m\ge0`$ and $`0<\delta<1`$ such that

```math
0<\frac{U_m(\delta)}{2^{(2m+5)/2^{m+1}}}\le E_m(\delta)< U_m(\delta).
```

The ratio tends to one uniformly for all $`0<\delta<1`$, including gaps that vary with $`m`$. The formula substitutes the gap into a finite polynomial moment, uses coefficient arithmetic, integer powers and comparisons to select a candidate, and takes one radical. It contains no optimization over real program weights. [Monograph, second edition, p. 230](https://doi.org/10.5281/zenodo.25709230) · [Original submission #474](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/474).

Theorem 5 also gives $`E_4(1-h)\sim c_4 h^7`$ with $`0.00133669758561\le c_4\le0.00133669758562`$. Convergence of the fixed-gap growth rate $`(-\log E_m(\delta))^{1/m}`$ remains open. [Four-product Lean declarations](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/SharpFour.lean).

## Problem statement

For $`m\in\mathbb N_0`$ and $`0<\delta<1`$, put

```math
I_\delta=[-1,-\delta]\cup[\delta,1].
```

Let $`\mathcal P_m`$ consist of real polynomials computed from $`1,x`$ by
straight-line programs using at most $`m`$ nonscalar multiplications; real linear
combinations cost nothing. Define

```math
E_m(\delta)=\inf_{p\in\mathcal P_m}
\max_{x\in I_\delta}|p(x)-\mathop{\mathrm{sign}}\nolimits(x)|.
```

Determine matching asymptotic upper and lower bounds for $`E_m(\delta)`$, with
the dependence on both $`m`$ and $`\delta`$ explicit. Infima avoid assuming
attainment. The arithmetic model concerns a single polynomial identity valid for
matrices of every size.

## Lean proof and verification evidence

The proof uses Lean 4.37.1 and the pinned Mathlib revision `58f6e1ab`. The model represents every real straight-line program in the original budget, with free real linear combinations and zero-product padding. The optimal error takes the maximum over the two closed intervals for one polynomial and then the infimum over feasible polynomials. [Pinned SignBudget project](https://github.com/nuodeng33/open-math-lean-studies/tree/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget) · [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) · [Program model](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/Model.lean) · [Formal optimal error](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/Statement.lean).

The target is proved by `SignBudget.MF01.oneRoot_bounds` and `SignBudget.MF01.oneRoot_asymptotic`. `SignBudget.MF01.oneRoot_strict` gives the strict upper inequality through a rational-program witness. The [catalog audit](../../reviews/2026-12-28-xu-wang/README.md#mf-01) checked the model and the finite formula, then independently rebuilt and replayed all 102 project modules. The 28 December 2026 [replay log](../../reviews/2026-12-28-xu-wang/mf01-lean-replay.log) records 125 axiom queries and only `propext`, `Classical.choice` and `Quot.sound` for the target theorems. Reproduce from the pinned `SignBudget/Lean` directory with `lake exe cache get` and `python3 check.py`. [Bound and uniform convergence](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/OneRoot.lean#L82-L113) · [Strict upper bound](https://github.com/nuodeng33/open-math-lean-studies/blob/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a/SignBudget/Lean/SignBudget/Witness.lean#L82-L101).

## References and status evidence

### Four-product capacity, two-phase bound, and algebraic obstructions — 3 December 2026

Nima Sahraneshinsamani supplies a partial resolution and zero-float symbolic/interval verification package ([pinned repository `aab84c53`](https://github.com/snima/mf01-optimal-sign-budget/tree/aab84c537aafc713edabb1b67ca3ab1687d30202), [manuscript](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf), and [reference package](../../references/sahraneshinsamani-mf01-2026-12-03/README.md)) proving four structural results beyond small budgets:

1. **Exact four-product Hermite contact capacity ($`\mathcal{C}_4 = 60`$ over $`\mathbb{R}`$):** Measuring maximum endpoint flatness product $`\mathcal{C}_m = \max_{(a,b)\in\mathcal{H}_m} ab`$ across $`p(-1+u) = -1 + O(u^a)`$, $`p(1+u) = 1 + O(u^b)`$, Theorem 3.2 establishes $`\mathcal{C}_4 = 60`$ exactly over $`\mathbb{R}`$. Real normal-form elimination proves $`(6,11)`$, $`(8,8)`$, and $`(7,9)`$ admit no real four-product realizations, whereas the asymmetric $`(6,10)`$ block $`p_{t_-}\in\mathcal{P}_4(\mathbb{R})`$ is strictly monotone on $`[-1,1]`$ with zero overshoot.
2. **Explicit uniform two-phase bound for every $`0<\delta<1`$:** Composing $`p_{t_-}`$ with its mirror $`q(x)=-p_{t_-}(-x)`$ gives symmetric $`(60,60)`$ contact in $`8`$ multiplications via $`F(x)=q(p_{t_-}(x))\in\mathcal{P}_8(\mathbb{R})`$. Pairing analytic Chen–Chow cubic gap amplification with a $`120`$-digit interval polynomial-quotient bound on $`|u|\le 0.1`$ ($`K_{\mathrm{rig}}\le 5.332\times 10^{20}`$, contraction factor $`\theta_0\le 0.22455< 1`$, endpoint error $`\le 3.2383\times 10^{-42}`$) gives

   $`\displaystyle E_m(\delta) \le K_{\mathrm{rig}}^{-1/59}\,\theta_0^{\,60^{\lfloor (m - m_1(\delta))/8 \rfloor}} \qquad (m \ge m_1(\delta)),`$

   for explicit $`m_1(\delta) = O(\log(1/\delta))`$, raising the constructive asymptotic base uniformly to $`\gamma_{\mathrm{conv}} \ge 60^{1/8} \approx 1.66828`$ (surpassing cubic compositions $`\sqrt{2}`$, alternating degree-eight SP8 compositions $`20^{1/6}\approx 1.64755`$, and the seven-product bound $`21^{1/7}\approx 1.54486`$ on $`\delta > 0.4636`$).
3. **Recursive Peeling Tower and $`\mathcal{C}_5 \le 238`$:** For every $`m \ge 4`$, extracting the polynomial part $`S_0 = [x^{2^{m-1}}..x^1]\sqrt{P}`$ yields parameter-free invariants (Theorem 5.1, verified Jacobian rank $`5/5`$ over $`\mathbb{F}_{10^9+7}`$ at $`m=5`$) that exclude all $`12`$ sorted endpoint pairs with $`ab \ge 240`$ over both $`\mathbb{C}`$ and $`\mathbb{R}`$, including zero-gap rational elimination of $`(15,16)`$. The derivative bound $`a+b\le33`$ also excludes $`ab=239`$, since $`239`$ is prime, giving $`\mathcal C_5\le238`$.
4. **Memory Barrier Theorems (Theorem 6.1):** At both fixed points simultaneously, a one-multiplication recurrence cannot have zero Jacobian, and a stationary $`m`$-multiplication recurrence cannot have uniform one-step order greater than $`2^{m-1}`$ over all sufficiently small initial histories. Here the errors in the history may vary independently and the bound uses their maximum absolute value.

At the time of this result, the entry was **Partially resolved**. Closing $`\mathcal{C}_5 < 168`$ algebraically and establishing an unconditional $`m\to\infty`$ lower bound separating $`\gamma_{\mathrm{conv}} < 2`$ remain open. Author submission verified by [`verify_all.py`](../../references/sahraneshinsamani-mf01-2026-12-03/verify_all.py) (5/5 checks passing); AI-assisted drafting and auditing was used, with no external human peer review or Lean formalization.

### Exact minimax reduction for zero through three products

For every $`0<\delta<1`$ and $`m\in\{0,1,2,3\}`$, the budgeted infimum
equals the ordinary minimax error over odd polynomials of degree at most
$`2s_m-1`$, where $`(s_0,s_1,s_2,s_3)=(1,1,2,4)`$. In particular, the
[proof and explicit bounds](small-budgets.md) give
$`E_m(\delta)=\Theta((1-\delta)^{s_m})`$ uniformly in $`\delta`$ for
these four budgets. For $`m=0,1`$ the exact error is
$`(1-\delta)/(1+\delta)`$, and the proof gives the exact cubic formula
for $`m=2`$. The three-product equality is a consequence of the theorem
of Rubensson, Jarlebring, and Lorentzon that every real polynomial of
degree exactly eight has a three-product evaluation. Their theorem
extends Sastre's earlier construction for octics under coefficient
conditions. Applying the theorem to degree-eight perturbations of odd
septics gives the required approximation within the budget.
[Rubensson–Jarlebring–Lorentzon, §3, Theorem 1](https://arxiv.org/html/2606.24701v1#S3) ·
[Sastre, *Efficient evaluation of matrix polynomials* (2018)](https://doi.org/10.1016/j.laa.2017.11.010).

The note also gives a high-order recursive upper bound at larger
budgets. The note leaves matching bounds for an unrestricted, increasing
multiplication budget open.

### Sources

Amsel et al.,
[Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/html/2602.05394v3),
§6.3, Problem 6.3 (2026). Rubensson, Jarlebring and Lorentzon,
[Recursive expansion of the matrix step function using polynomials of degree eight](https://arxiv.org/html/2606.24701v1),
§7 (June 2026), still identifies optimal recursive expansion as open. Its
particular algorithm does not establish the unrestricted optimum above.

## Audit — 2026-09-10

Rechecked the [workshop's Problem 6.3](https://arxiv.org/html/2602.05394v3#S6.SS3) and the [degree-eight follow-up, §7](https://arxiv.org/html/2606.24701v1). Neither determines the unrestricted optimum. Searches for optimal sign approximation and recursive-expansion follow-ups found no resolution; this is a bounded literature check.
