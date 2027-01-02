# TR-41 — Stationary independent fits to probability data

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Tensor approximation  
**Difficulty:** challenging  
**Importance:** interesting to specialist  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** The affine normalization changes the critical equations, and solutions can enter or leave the real locus as the data vary. Their counts measure ambiguity in fitting an independence model.

## Problem statement

For each format, determine which counts of real critical points occur for squared Frobenius distance from a generic strictly positive probability tensor to the real rank-one tensors whose entries sum to one. Include signed rank-one candidates on that affine slice.

## Relevance

This characterizes ambiguity in least-squares fitting under a normalization constraint.

## References and status check

Gesmundo (2023), Problem 13, following Boege, Petrović and Sturmfels (2022), Conjecture 20. [*Geometry of Tensors: Open problems and research directions*](https://arxiv.org/abs/2304.10570).

**Editorial formulation.** The source discusses uniqueness as the conjectured outcome. The generic number over $`\mathbb C`$ and counts for the unconstrained rank-one cone do not determine this count.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Three real stationary fits for positive data

The proposed construction shows that in every format with at least three nonsingleton modes there is an open set of strictly positive probability tensors with exactly three real stationary independent fits, all strictly positive. This addresses the uniqueness expectation in [Gesmundo, Problem 13](https://arxiv.org/abs/2304.10570) and [Boege, Petrović and Sturmfels, Conjecture 20](https://arxiv.org/abs/2112.10287v2).

Use factors $`(1+u_i)/n_i`$ with $`u_i`$ of mean zero and inner product given by uniform averaging. Every real rank-one tensor of sum one has this parametrization, recovered by marginalization. Up to positive scaling and an additive constant the squared distance to data $`P`$ is

```math
G(u)=\tfrac12\prod_i(1+\|u_i\|^2)
 -\mathbb E_P\prod_i(1+u_i(X_i)).
```

Choose mean-zero unit functions $`v_i`$ in the first three modes with values bounded by $`\sqrt{3/2}`$, using balanced signs and an extra zero for odd sizes before normalization. Mix equally the two product distributions with first three factors $`(1\pm\sqrt{3/5}\,v_i)/n_i`$ using a common sign and all other factors uniform. They are strictly positive. With $`t_i=\langle v_i,u_i\rangle`$, the expectation is $`1+\lambda(t_1t_2+t_2t_3+t_3t_1)`$ for $`\lambda=3/5`$. All orthogonal components vanish by stationarity. The remaining equations are

```math
t_i(1+t_j^2)(1+t_k^2)=\lambda(t_j+t_k)
```

for the three permutations of the distinguished index. Since $`(t_j+t_k)^2\le(1+t_j^2)(1+t_k^2)`$ we have $`|t_i|\le\lambda`$. Subtracting two equations yields $`(t_i-t_j)((1-t_it_j)(1+t_k^2)+\lambda)=0`$. Thus all $`t_i=t`$ with $`t=0`$ or $`t=\pm\sqrt{\sqrt{2\lambda}-1}`$. All three fits are positive. For binary modes the two constant triples have probability $`7/20`$ each and the remaining six cells $`1/20`$ each.

The Hessian on these three coordinates has eigenvalues $`1-2\lambda,1+\lambda,1+\lambda`$ at zero and $`4t^2(1+t^2),3\lambda-2t^2(1+t^2),3\lambda-2t^2(1+t^2)`$ elsewhere at the solutions. All other directions give positive diagonal entries. The implicit function theorem therefore preserves all three solutions under small perturbations. No additional solutions escape to infinity because stationarity gives

```math
u_i=\mathbb E_P\left[(n_ie_{X_i}-\mathbf1)
 \prod_{j\ne i}\frac{1+u_j(X_j)}{1+\|u_j\|^2}\right]
```

and hence $`\|u_i\|\le\sqrt{n_i-1}\prod_{j\ne i}\sqrt{n_j}`$. Compactness proves openness. This example does not determine the maximal count.

**Source.** [magna2645](https://github.com/magna2645) submitted the [TR-41 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. The argument above is adapted from that note and has not been formally verified.
