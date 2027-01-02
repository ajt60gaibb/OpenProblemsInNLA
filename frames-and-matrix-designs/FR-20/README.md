# FR-20 — When can hyperplanes attain the real projection count?

<!-- navigation -->
[All categories](../../README.md) · [Category index](../README.md) · [Read PDF](problem.pdf) · [LaTeX source](problem.tex)
<!-- /navigation -->

**Topic:** Phase retrieval  
**Difficulty:** challenging  
**Importance:** interesting to the community  
**Status:** Open  
**Last checked:** 2026-12-30

**Rating rationale:** At the measurement limit even full independence of every basis-sized subset of normals leaves quadratic ambiguities to control. A classification would determine the cost of phaseless sensing with prescribed projection ranks.

## Problem statement

Determine the dimensions $`d\ge2`$ for which $`2d-2`$ unit normals $`u_i\in\mathbb R^d`$ make $`x\mapsto(\|(I-u_iu_i^T)x\|_2^2)_i`$ injective up to sign on all of $`\mathbb R^d`$.

## Relevance

A hyperplane sensor has a prescribed spectrum, unlike the unrestricted quadratic forms of FR-11.

## References and status check

Botelho-Andrade et al. (2017), Problem 2.12 and Thm. 4.1, hyperplane specialization. [*Phase retrieval by hyperplanes*](https://arxiv.org/abs/1703.02678).

**Editorial formulation.** At least $`2d-2`$ hyperplanes are needed, with every $`d`$ normals independent at equality. Generic $`2d-1`$ suffice. The 2026 norm-retrieval results concern weaker identifiability. [arXiv 2601.01111](https://arxiv.org/abs/2601.01111)

The literature check through 30 December 2026 found no complete resolution of the stated target.

## Hyperplane phase retrieval in every even dimension above two

The note proposes a construction for every even $`d\ge4`$. Put $`n=d-1=2r+1`$, $`v_j(t)=(1,t,\ldots,t^j)^T`$ and pick $`2n`$ distinct nonzero real nodes $`t_i`$. Take normals proportional to $`G^{1/2}v_n(t_i)`$ for $`G=\mathrm{diag}(\epsilon,G_0)\succ0`$. If two signals $`x+y,x-y`$ agree in all measurements with $`x,y\ne0`$, form polynomials $`P,Q`$ with coefficient vectors $`p=G^{1/2}x`$, $`q=G^{1/2}y`$ normalized separately to unit length. Subtracting the measurements gives

```math
PQ=\tau(\epsilon+t^2g_0)+cF,\qquad
\tau=p^TG^{-1}q,\quad g_0=v_{n-1}^TG_0v_{n-1},\quad F=\prod_i(t-t_i).
```

Choose $`W=(1+4t^2)^{r-1}`$, $`P_0=(1+t^2)W`$, $`Q_0=(1+4t^2)W`$ and $`g_0=P_0Q_0`$. With $`M`$ multiplication by $`W`$ on quadratics and $`D`$ the diagonal of even coefficients of $`g_0`$, use

```math
G_0=(1-\lambda)M
\begin{pmatrix}1&0&3/2\\0&2&0\\3/2&0&4\end{pmatrix}
M^T+\lambda D.
```

Both summands before weighting represent $`g_0`$. As $`\lambda\downarrow0`$, the pairing $`p_0^TG_0^{-1}q_0`$ of the coefficient vectors tends to $`2/7`$ by inverting on the range of $`D^{-1/2}M`$. Fix $`\lambda>0`$ small enough that this pairing is below one.

Deleting constant coefficients gives $`K=(p')^TG_0^{-1}q'`$ and evaluation at zero forces $`c=-\epsilon K/F(0)`$. Along any sequence of ambiguities with $`\epsilon\downarrow0`$, $`K`$ is bounded and evaluation at a node bounds $`\tau`$. The limiting product along a convergent subsequence is a nonzero multiple of $`t^2g_0`$. Both limiting factors have odd degree $`n`$ and thus each has a simple zero at zero. Unique factorization forces them to be proportional to $`tP_0,tQ_0`$ up to exchange. Hence $`K/\tau`$ tends to the pairing below one. But a real root $`\xi`$ of $`P`$ approaching zero gives $`(K/\tau)F(\xi)/F(0)=1+\xi^2g_0(\xi)/\epsilon\ge1`$, a contradiction. The odd dimensions require a separate argument.

**Source.** [magna2645](https://github.com/magna2645) submitted the [FR-20 note](https://github.com/user-attachments/files/37080944/OpenProblemsInNLA-111-notes.pdf) in [issue #564](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/564) on 1 January 2027 and credits ChatGPT 6.3 Astra for the research draft. This summary carries no claim of formal verification.
