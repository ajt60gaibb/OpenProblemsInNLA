# IE-58 — Rational compression of Arnoldi without an adjoint

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Matrix functions  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Partially resolved  
**Last checked:** 2026-12-30

**Rating rationale:** For a general Arnoldi process, discarded vectors may be needed to orthogonalize the next basis vector. Preserving rational approximation quality under a strict storage and product budget would extend memory-efficient matrix-function methods.

## Problem statement

Let $`A`$ be an arbitrary complex $`n\times n`$ matrix, $`f`$ analytic on its numerical range $`W(A)`$ and $`q`$ a polynomial of degree at most $`k`$ with zeros outside that set. With $`N=k+sm\le n`$, can an exact-arithmetic algorithm using at most $`N`$ forward products, no shifted solves and $`O(n(k+m))`$ working storage approximate the full Arnoldi vector $`\|b\|_2V_Nf(V_N^*AV_N)e_1`$ with error at most $`Cs\|b\|_2\min_{\deg p< k}\|f-p/q\|_{\infty,W(A)}`$ for an absolute $`C`$? Assume no breakdown.

## Relevance

The target preserves rational exactness while making storage independent of the number of compression cycles.

## References and status check

Casulli & Simunec (2024), Algorithm 3, Prop. 4.2 and §6. [*A low-memory Lanczos method with rational Krylov compression for matrix functions*](https://arxiv.org/abs/2403.04390).

**Editorial formulation.** The paper proves a bound with $`4(s-1)`$ for Hermitian inputs. This specifies a non-Hermitian extension for the polynomial outer iteration. The short Lanczos recurrence used to release storage is unavailable for general Arnoldi.

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Memory required for exact full Arnoldi output

The rational exactness requirement already forces a stringent storage test. Choose $`k=m=1`$, $`N=1+s< n`$, $`b=e_1`$, $`f(z)=1/z`$, $`q(z)=z`$ and a strictly accretive matrix. The approximation error on the right is zero. The note proposes a lower bound of $`n(N-1)`$ retained complex words, counting the pending query, for deterministic forward-product algorithms with no entry or adjoint access and continuous state maps on an open computational branch.

Take $`K_i=\mathrm{span}\{b,\ldots,A^{i-1}b\}`$, $`K=K_N`$, assuming $`\dim K_{N+1}=N+1`$. The Arnoldi output $`x\in K`$ has nonzero residual $`r=b-Ax\perp K`$, so $`x\notin K_{N-1}`$. A perturbation $`A+tE`$ annihilating the span $`Q`$ of all queries through $`EQ=0`$ preserves the transcript. Orthogonality to $`b`$ forces $`x\in Q`$ and hence fixes $`r`$. If $`K_j\subseteq Q`$, then $`(A+tE)^{j+1}b=A^{j+1}b+tEA^jb`$. For $`j< N-1`$, orthogonality to $`r`$ forces $`A^jb\in Q`$. Thus $`Q=K`$. Similarities fixing $`K_i`$ pointwise preserve the earlier replies inductively and force the first $`i`$ queries to span $`K_i`$.

For the final query $`u`$, let $`\ell`$ on $`K`$ vanish on $`K_{N-1}`$ with $`\ell(u)=1`$ and put $`Lx=A(x-u\ell(x))`$. Varying the last reply $`y`$ by a rank-one perturbation gives

```math
Lx+\ell(x)P_Ky=b.
```

Since $`\ell(x)\ne0`$, nearby replies realize an open patch of $`K`$. Identical states for nearby inputs thus recover the same $`K`$, and $`(b-L_1x)\ell_2(x)=(b-L_2x)\ell_1(x)`$ on this patch forces equality of $`\ell`$ and $`L`$ by comparing degrees. The state therefore determines $`Ab,\ldots,A^{N-1}b`$. Similarities fixing $`b`$ vary these columns freely locally, giving the proposed word bound by invariance of domain. The obstruction depends on the oracle and continuity assumptions and the strict $`N`$-product budget.

**Source.** [magna2645](https://github.com/magna2645) submitted the [IE-58 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
