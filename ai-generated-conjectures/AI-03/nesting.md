# AI-03. How much can nesting cost?

[Back to AI-03](README.md)

> **AI-generated supporting arguments.** These calculations are provisional and need independent verification. The existence of a universal constant remains unresolved.

Let $`Q`$ be a real orthogonal matrix of order $`n\ge2`$. For a row permutation $`\pi`$ put

```math
B_k=Q[\pi(1{:}k),1{:}k],\qquad
M(Q)=\min_\pi\max_{1\le k\le n}\lVert B_k^{-1}\rVert_2,
```

assigning infinite cost to a singular block. The conjecture asks whether one ordering can achieve $`\lVert B_k^{-1}\rVert_2\le C\sqrt{1+k(n-k)}`$ for every $`1\le k< n`$ with an absolute $`C`$. It would imply $`M(Q)=O(n)`$. The upper bound below retains the dependence on $`k`$, while the random lower bound concerns $`M(Q)`$.

## Why the constant must be at least the square root of two

For an obstruction, choose the first and last columns of $`Q`$ to be $`(e_1+v)/\sqrt2`$ and $`(e_1-v)/\sqrt2`$, where $`v=(0,1,\ldots,1)^T/\sqrt{n-1}`$. At most one of the first and last selected rows can have index 1. Since $`\sigma_{\min}(B_{n-1})=|Q_{\pi(n),n}|`$, one of the two endpoint inverse norms must equal $`\sqrt{2(n-1)}`$.

After dividing by the endpoint scaling $`\sqrt n`$, the lower bound tends to $`\sqrt 2`$.

## A simultaneous estimate from volume sampling

By [Shah and Urschel, Lemma 3.2](https://arxiv.org/abs/2608.19189), a random permutation exists for which the set of its first $`k`$ rows has probability $`\det(Q[S,1{:}k])^2`$ at each $`k`$-element subset $`S`$. For such a block let $`T_k`$ express the remaining rows of $`Q[:,1{:}k]`$ in the selected basis. Every entry of $`T_k`$ is a signed ratio of determinants for a one-row exchange. Multiplying its square by the sampling probability cancels the denominator. Each new subset arises from at most $`k(n-k)`$ exchanges, so Cauchy–Binet gives the first relation below. Column orthonormality gives the second.

```math
\mathbb E\lVert T_k\rVert_F^2\le k(n-k),\qquad
\lVert B_k^{-1}\rVert_2^2=1+\lVert T_k\rVert_2^2.
```

Sum $`\lVert T_k\rVert_F^2/[k(n-k)]`$ over $`1\le k< n`$. Some order has sum at most $`n-1`$ and thus satisfies all the proposed inequalities with $`C=\sqrt{n-1}`$.

## An obstruction at the two ends

Let $`v=(0,1,\ldots,1)^T/\sqrt{n-1}`$. Choose $`(e_1+v)/\sqrt2`$ and $`(e_1-v)/\sqrt2`$ as the first and last columns of $`Q`$. At most one of the first and last selected rows can have index 1. Since $`\sigma_{\min}(B_{n-1})=|Q_{\pi(n),n}|`$ by orthogonality, at least one endpoint has inverse norm $`\sqrt{2(n-1)}`$. Consequently $`C\ge\sqrt{2(n-1)/n}`$ for this family, so a universal $`C`$ must be at least $`\sqrt2`$.

## A stronger obstruction for the unscaled norm

Let $`Q`$ be Haar orthogonal. Fix an ordering and write, with empty blocks allowed,

```math
B_k=\begin{pmatrix}B_{k-1}&b\\ c^T&d\end{pmatrix},\qquad
x=B_{k-1}^{-1}b,\qquad y=B_{k-1}^{-T}c,\qquad p_k=d-c^T x.
```

All blocks are invertible almost surely. Set $`r=n-k+1`$ and define

```math
X_k=\frac{\sqrt r\,p_k}{\sqrt{1+\lVert x\rVert_2^2}},\qquad
Y_k=\frac{\sqrt r\,p_k}{\sqrt{1+\lVert y\rVert_2^2}}.
```

Given the previous rows, the vector $`(-x,1,0,\ldots,0)`$ is orthogonal to them, and the next row is uniform on the remaining unit sphere. Thus $`X_k`$ has the distribution of $`\sqrt r`$ times a sphere coordinate, independently of the earlier $`X_j`$. Conditioning on columns gives the same conclusion for the $`Y`$ sequence. Independence between the sequences is unnecessary.

The even sphere moments give $`\mathbb E\exp(X_k^2/4)\le\sqrt2`$, and likewise for $`Y_k`$. A Chernoff bound and a union bound over $`n!`$ orders give

```math
\sum_{k=1}^n X_k^2\le C_0 n\log n,\qquad
\sum_{k=1}^n Y_k^2\le C_0 n\log n
```

simultaneously for all orders with probability tending to one, for a sufficiently large absolute $`C_0`$.

For the chosen order let $`M=\max_k\lVert B_k^{-1}\rVert_2`$. The rank-one difference between $`B_k^{-1}`$ and $`\mathop{\mathrm{diag}}\nolimits(B_{k-1}^{-1},0)`$ has norm

```math
\frac{\sqrt{1+\lVert x\rVert_2^2}\sqrt{1+\lVert y\rVert_2^2}}{|p_k|}\le 2M.
```

Hence $`r|p_k|\le2M|X_kY_k|`$. Multiply over $`k`$, use $`|\prod_k p_k|=1`$ and apply the arithmetic–geometric mean inequality to the two sequences of squares. This gives $`n!\le(2MC_0\log n)^n`$. Therefore $`M(Q)\ge c n/\log n`$ with probability tending to one for some $`c>0`$.

## Remaining gap

The last estimate rules out a uniform $`O(\sqrt n)`$ bound on the unscaled inverse norms. It leaves open the proposed rank-dependent bound with an absolute constant.
