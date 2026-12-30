# Why the second Kaczmarz sweep has this candidate constant

[Back to AI-23](README.md)

> **AI-generated supporting argument.** This calculation is preliminary and needs independent verification.

Write $`\tau(M)=\mathop{\mathrm{tr}}\nolimits(M)/n`$, $`T=P_j\cdots P_1`$, $`P_i=I-u_i u_i^T`$, with the row normals independent and uniform on the real unit sphere. Consider

```math
a=\tau(T),\quad q=\tau(T^TT),\quad h=\tau((T^T)^2T),\quad r=\tau((T^T)^2T^2).
```

The last is the replay loss. Let the next factor be $`P=I-uu^T`$. Substituting $`PT`$ for $`T`$ in these traces gives a conditional drift per unit of scaled time $`s=j/n`$ equal to

```math
(-a,\,-q,\,-2h+aq,\,-3r+2ah+q^2-a^2q)+O(n^{-1}).
```

For example the fourth trace becomes $`\tau(T^T P T^T P T P T)`$. Expanding the three projection factors, each singleton term has conditional expectation $`-r/n`$. Two two-factor terms split the trace into lengths one and three, yielding $`ah/n`$ each to leading order. The other gives $`q^2/n`$. The triple contributes $`-a^2 q/n`$. Products of a fixed number of quadratic forms $`u^TMu`$ can be replaced in expectation by products of normalized traces up to $`O(1/n)`$ because every matrix here has operator norm at most one. This follows by centering each quadratic form, using its sphere variance bound and bounding the remaining factors.

Each increment has size $`O(1/n)`$ by the rank-one expansion. Over a fixed scaled interval the martingale fluctuations are $`O_{\mathbb P}(n^{-1/2})`$ by the maximal inequality. Euler approximation and a discrete Gronwall estimate therefore lead to the ODE obtained by keeping just the displayed drift, with initial values all one. Its solution is

```math
a(s)=q(s)=e^{-s},\qquad h(s)=(1+s)e^{-2s},\qquad r(s)=e^{-2s}+(s+s^2)e^{-3s}.
```

This explains the replay formula. It leaves the minimum over relative orders open. For a fixed permutation the loss is $`8\sqrt{m}/n`$-Lipschitz on a product of $`m`$ unit spheres in the product Euclidean metric. Indeed replacing one normal by another at distance $`d`$ changes its projection by nuclear norm at most $`2d`$, and there are two appearances in the product for the two sweeps. Trace duality gives a loss change at most $`8d/n`$. Tensorized sphere concentration and a union bound over $`m!`$ permutations then suggest a reduction to the smallest deterministic expected loss when $`m/n`$ tends to a fixed positive number.
