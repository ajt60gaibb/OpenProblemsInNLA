# SP-72 — Unitary uniqueness of GLT algebras with different generators

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Generalized locally Toeplitz sequences  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Needs verification  
**Last checked:** 2026-12-30

**Rating rationale:** The same sequence of changes of basis must work for every generator and its closure. A classification would show which spectral information is independent of the chosen GLT generators.

## Problem statement

For scalar generalized locally Toeplitz (GLT) sequences, suppose a maximal star algebra has the properties GLT1, GLT2 and GLT4 through GLT9 with new generators in place of GLT3. Is it equal to $`U^*\mathcal G U`$ for a single sequence of unitary matrices $`U=(U_n)`$, where $`\mathcal G`$ is the standard GLT algebra?

## Status check

**Needs verification.** The following editorial argument is conditional. The exact hypotheses on the symbol map and maximality must be matched to the conjecture before assigning a resolution. No independent proof audit has been completed.

## Why conjugacy matters

Take the diagonal sequence $`D_n=\mathrm{diag}(j/n)_{j=1}^n`$ in $`\mathcal G`$. Conjugate by the identity at even orders and reversal at odd orders. If the conjugated sequence were also in $`\mathcal G`$, its difference from $`D_n`$ would have a singular-value law. The even law is a point mass at zero and the odd law tends to uniform measure on $`[0,1]`$. This rules out literal uniqueness in both opening questions.

## A sufficient formulation

Work on $`D=[0,1]\times[-\pi,\pi]`$ with normalized measure. Assume a unital star symbol map, the singular-value law for each symbol and the eigenvalue law for Hermitian representatives. Assume the symbol range is closed in measure. Take maximality by inclusion of compatible sequence–symbol graphs. Under these assumptions there is a short argument for conjugacy.

## Encode all symbols by one real symbol

The range is a separable closed subalgebra of $`L^0(D)`$. Take a countable dense set and list the rational level sets $`E_j`$ of its real and imaginary parts. Their indicators are in the range by bounded continuous cutoff approximation and closure. Continuous functions of real symbols follow from GLT6 applied to Hermitian lifts. Thus $`h=\sum_{j\ge1}2\,3^{-j}1_{E_j}`$ belongs to the range. Its ternary digits recover all the level sets. Every symbol is measurable with respect to $`h`$ modulo null sets and is a limit in measure of polynomials in $`h`$, by continuous approximation for the law of $`h`$ on $`[0,1]`$.

## Match one generator

Choose Hermitian lifts $`H,K`$ of $`h`$ in the given and standard algebras. Their empirical eigenvalue laws have the same limit. Matching ordered eigenbases gives $`U_n`$ with $`H_n-U_n^*K_nU_n`$ zero-distributed. Indeed, the ordered empirical quantiles converge to the same quantile at its continuity points. The same match works for every fixed polynomial, by continuity and tightness. The symbol isometry and the triangle inequality now give zero distance between every given sequence and the conjugate of a standard lift of its symbol. The standard algebra contains every zero-distributed perturbation, so its conjugate graph contains the given graph. Maximality gives equality.

## What to check

Confirm that the intended variant of GLT9 supplies the required closed range, or derive it from GLT7, the symbol isometry and completeness. This argument does not require the original Toeplitz and sampling generators. For the graph convention see Barbarino, §3.3. [arXiv 1703.10414](https://arxiv.org/abs/1703.10414)

## References

- S. Serra-Capizzano, [*Spectral theory of matrix-sequences: perspectives of the GLT analysis and beyond*](https://arxiv.org/abs/2509.19544), Research Program 7, p. 15.
- V. Loi and S. Serra-Capizzano, *Uniqueness conjectures on maximal GLT star-algebras*, §§1–2, Conjecture 1 (2026 manuscript).

Related questions include [SP-73](../../eigenvalues-and-inverse-problems/SP-73/README.md) and [SP-74](../../eigenvalues-and-inverse-problems/SP-74/README.md).

## One conjugating unitary sequence for a symbol graph

For the graph interpretation there is a way to relax the closed-range assumption in the argument above. Assume a complex star algebra of sequence–symbol pairs with the singular-value law and the Hermitian eigenvalue law. If necessary adjoin the identity pair. Indeed the squared singular values of $`A+\alpha I`$ are the eigenvalues of $`A^*A+\alpha A^*+\overline\alpha A`$ shifted by $`|\alpha|^2`$. A Hermitian sum can be handled by taking its real part. The singular-value law identifies the approximating-class distance with the symbol distance in [SP-73](../SP-73/README.md), by testing thresholds at continuity points of the limiting distribution. For the lower bound pass to a convergent subsequence of near-minimizing thresholds in $`[0,1]`$ and test just above its limit.

Extend the inverse symbol correspondence to the measure closure of its range, taking values in matrix sequences modulo the zero-distributed sequences $`Z`$. For a Cauchy family choose a subsequence with successive distances below $`2^{-j}`$. Beyond increasing size thresholds the corresponding individual distances are below $`2^{1-j}`$. Choosing the last eligible representative at each size gives a limit by summing this geometric tail. Singular-value tails remain tight by comparison with a fixed approximant. Thus products pass to the limit by the bound $`n_{ab}(XY)\le n_a(X)+n_b(Y)`$, where $`n_t`$ counts singular values above $`t`$.

In the scalar case bounded truncations and then indicator functions of level sets belong to this closed symbol algebra by polynomial approximation on expanding bounded sets and convergence in measure. Match a nested sequence of finite partitions generated by a countable dense family as in [SP-73](../SP-73/README.md). This embeds the original graph into a single conjugate of the standard graph. Equality still requires maximality among compatible graphs in a class containing the conjugate. The argument does not identify that convention with maximality of sequences alone.

**Source.** [magna2645](https://github.com/magna2645) submitted the [SP-72 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
