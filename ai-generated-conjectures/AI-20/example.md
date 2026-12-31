# A change of eigenbasis can help on the third pivot

[Back to AI-20](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

At each step with residual $`R`$, choose coordinate $`i`$ with probability $`R_{ii}/\mathop{\mathrm{tr}}\nolimits R`$, subtract $`R_{:,i}R_{i,:}/R_{ii}`$, and remove the zero row and column. Let $`F_k(R)`$ be the mean remaining trace after $`k`$ steps. Consider the isospectral pair

```math
D=\mathop{\mathrm{diag}}\nolimits(10,30,1,1),\qquad
A=\begin{pmatrix}20&-10\\-10&20\end{pmatrix}\oplus I_2.
```

The orthogonal change is the normalized two-by-two Hadamard matrix on the first two coordinates and the identity elsewhere. The exact path sums give

| Pivots | $`F_k(D)`$ | $`F_k(A)`$ | $`F_k(A)-F_k(D)`$ |
| --- | --- | --- | --- |
| 1 | $`127/7`$ | $`127/7`$ | $`0`$ |
| 2 | $`19275/4592`$ | $`20800/4879`$ | $`125/1904`$ |
| 3 | $`1827305/1565872`$ | $`805/697`$ | $`-319625/26619824`$ |

The diagonal orientation is better after two pivots and worse after three. An arbitrary-spectrum lower bound by the diagonal case therefore fails. The [exact calculation](counterexample.py) sums all pivot paths by the recursion above using Python rational arithmetic.

To see the mechanism, condition on hitting the first block initially. The rotated matrix leaves the eigenvalues $`(15,1,1)`$ regardless of which of its first two coordinates was selected. The diagonal matrix leaves $`(30,1,1)`$ with probability $`1/4`$ and $`(10,1,1)`$ with probability $`3/4`$. The average surviving large eigenvalue is 15 in both cases. For these triples the expected trace after the next two pivots is $`1+2(x-1)/[(x+1)(x+2)]`$ when the first eigenvalue is $`x`$. This function is strictly convex on $`[10,30]`$. Its curvature favors the rotated input by enough to offset the other first-pivot possibilities.
