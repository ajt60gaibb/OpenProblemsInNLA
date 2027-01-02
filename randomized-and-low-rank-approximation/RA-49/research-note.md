# RA-49 — Sparsifying Cayley graphs without commutativity

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** For every finite group $`G`$ with symmetric generating set $`S`$, can one retain $`O(\varepsilon^{-2}\log |G|)`$ generators from $`S`$ with nonnegative symmetric weights so that the resulting undirected Cayley Laplacian approximates the original within $`1\pm\varepsilon`$ in Loewner order, for $`0<\varepsilon<1`$?

**Source.** Hsieh et al. (2025), p. 12 before §2.3. [*Sparsifying Cayley Graphs on Every Group*](https://arxiv.org/abs/2508.08078).

## Proposed solution

Yes. We extend the volume approach used for [abelian Cayley graphs](https://arxiv.org/abs/2607.08261). The key estimate uses an entropy budget of $`\log |G|`$ even when the generators do not commute.

Put $`N=|G|\ge2`$, omitting the identity and the trivial group. Use right translations $`R_s f(g)=f(gs)`$ and $`A_s=I-(R_s+R_s^\top)/2`$. Choose representatives $`s_i`$ of inverse orbits, with $`w_i`$ the total weight of the orbit. Then the Laplacian is $`\sum_i w_iA_{s_i}`$. At the end split each weight equally over its orbit.

**A width estimate.** Work with any subfamily of size $`m`$ and any positive weights. Form the cone

```math
C=\{(w_i a_B(s_i))_i:B\succeq0\},\qquad
 a_B(s)=\mathop{\mathrm{Tr}}\nolimits(BA_s).
```

It is closed. Compress $`B`$ to the range of the weighted sum, where the sum is positive definite. A bounded image then bounds the compressed trace. Let $`\xi`$ have independent fair signs and choose a maximizer $`x=x(\xi)`$ of $`\xi^\top x`$ on $`C\cap[0,1]^m`$, with witness $`B_\xi`$. We show

```math
\sum_i(\mathbb E\xi_i x_i)^2\le8e^4\log N .
```

Changing only sign $`i`$ from minus to plus cannot decrease $`x_i`$, by adding the two optimality inequalities. Also

```math
D_{t,\xi}(g,h)=\exp(-t a_{B_\xi}(g^{-1}h))
```

is a correlation matrix. In fact $`a_B(g^{-1}h)=\|R_g B^{1/2}-R_h B^{1/2}\|_F^2/2`$, so this is a Gaussian kernel. This identity uses the order of multiplication as written.

For positive semidefinite trace-one matrices use entropy $`S(P)=-\mathop{\mathrm{Tr}}\nolimits(P\log P)`$. Entrywise multiplication by a correlation matrix cannot lower it. The map is positive, unital and trace preserving, hence the output eigenvalues are obtained by a doubly stochastic matrix acting on the input eigenvalues, by taking diagonal entries of the images of eigenprojections of rank one in an output eigenbasis. We also use

```math
S((P_++P_-)/2)-\tfrac12(S(P_+)+S(P_-))
 \ge\tfrac18(\mathop{\mathrm{Tr}}\nolimits(V(P_+-P_-)))^2
```

for symmetric contractions $`V`$. Indeed along the segment with derivative $`H=P_+-P_-`$, differentiating the integral formula for the logarithm in an eigenbasis gives

```math
-S''=\sum_{ij}H_{ij}^2\int_0^\infty\frac{du}{(\lambda_i+u)(\lambda_j+u)}
 \ge\sum_{ij}\frac{2H_{ij}^2}{\lambda_i+\lambda_j}\ge(\mathop{\mathrm{Tr}}\nolimits VH)^2 .
```

Use arithmetic means in the denominator and Cauchy–Schwarz with $`\mathop{\mathrm{Tr}}\nolimits(PV^2)\le1`$. Integrate at the midpoint and use continuity for singular states.

Group the indices by $`2^j\le w_i<2^{j+1}`$ in increasing order of $`j`$. Start with the all-ones matrix divided by $`N`$. At stage $`j`$ multiply entrywise by $`\mathbb E_{\xi_{< j}}D_{2^j,\xi}`$, averaging only previously processed signs in this factor. Then average the resulting state over the current signs one at a time. The state remains of the form $`P(g,h)=p(g^{-1}h)/N`$, with $`p(s)=p(s^{-1})`$. The sum of expected entropy gains in the averaging steps is at most $`\log N`$.

For $`i`$ in this group test with $`V=(R_{s_i}+R_{s_i}^\top)/2`$, so $`\mathop{\mathrm{Tr}}\nolimits(VP)=p(s_i)`$. Just before multiplication the two values obey $`1\ge p^-\ge p^+\ge e^{-1}`$. Indeed each earlier factor at this coordinate is an average of $`\exp(-2^\ell x_i/w_i)`$, nonincreasing in sign $`i`$, bounded below by $`\exp(-2^\ell/w_i)`$, and $`\sum_{\ell< j}2^\ell\le w_i`$. Averaging other signs preserves both bounds and order. In the new factor $`2^j/w_i\in(1/2,1]`$, so the difference of the two values after multiplication is at least

```math
(2e^2)^{-1}\mathbb E_{\xi_{< j}}(x_i^+-x_i^-).
```

Averaging any earlier signs in this group preserves this inequality after taking the same averages. The midpoint estimate and Jensen therefore charge at least $`(\mathbb E\xi_i x_i)^2/(8e^4)`$ in expected entropy when sign $`i`$ is averaged. Summation proves the width estimate.

**From width to volume.** Set $`D=8e^4\log N`$. Write $`C^\circ=\{y:y^\top z\le0\ \forall z\in C\}`$. For a uniform cube point $`X`$ in any restriction to $`j`$ coordinates, using $`C_J`$ for its cone, we have

```math
\mathbb E\mathop{\mathrm{dist}}\nolimits_1(X,C_J^\circ)
 =\mathbb E\max_{z\in C_J\cap[0,1]^j}X^\top z\le\sqrt{jD}.
```

The identity follows by separating the polar from the largest disjoint open $`\ell_1`$ ball about $`X`$. For the inequality conditionally draw independent signs of means $`X_i`$, use Jensen, then apply Cauchy–Schwarz to the width estimate.

For any normal $`b`$ there is a set of volume at least $`c^j`$, with $`c>0`$ absolute, whose points $`y`$ satisfy

```math
y\in C_J^\circ+\sqrt{D/j}\,[-1,1]^j,\qquad
 \|y\|_1\le8j,\qquad |b^\top y|\le8\sqrt{jD}\|b\|_\infty.
```

For $`j\le D`$ use the cube. Otherwise at least half the cube by volume has distance at most $`4\sqrt{jD}`$ and $`|b^\top X|\le4\sqrt j\|b\|_\infty`$, by Markov and the second moment. Cover the $`\ell_1`$ ball of radius $`4\sqrt{jD}`$ by sup-norm balls of radius $`\eta=\sqrt{D/j}`$ centered in it. A maximal separated set has at most $`(9e)^j`$ points by packing cubes of side $`\eta`$ in the $`\ell_1`$ ball of radius $`4.5\sqrt{jD}`$. One center captures the differences from nearest polar points on a subset of volume at least $`2^{j-1}/(9e)^j`$. Subtract that fixed center throughout this subset.

For $`m>D`$ and arbitrary normal $`a`$, successively group the smaller half of the remaining absolute coordinates, rounding up and ending with the singleton. Group sizes $`j`$ satisfy $`\|a_J\|_\infty\le\|a\|_1/j`$ and $`\sum_J\sqrt{j/m}<4`$. Use the preceding sets with $`b=a_J`$ and concatenate $`x_J=(j/m)y_J`$. A restricted polar vector extended by zero lies in the full polar. With $`B_\infty,B_1`$ the unit balls and $`\eta_0=32\sqrt{D/m}`$, this gives

```math
x\in K=(C^\circ+\eta_0B_\infty)\cap32mB_1,\qquad
 a^\top x\le\eta_0\|a\|_1 .
```

The volume is at least $`c_1^m`$ for an absolute $`c_1>0`$, since $`\sum_J(j/m)\log(m/j)\le8`$.

**Symmetrization and iteration.** Put $`f(z)=\mathop{\mathrm{vol}}\nolimits(K\cap(2z-K))`$. Its positive superlevel sets are convex by Brunn–Minkowski. For each of the above caps $`J`$ of $`K`$, integrating $`\mathop{\mathrm{vol}}\nolimits(J\cap(2z-J))`$ over $`J`$ gives $`2^{-m}\mathop{\mathrm{vol}}\nolimits(J)^2`$ by the midpoint substitution. Thus $`\{f\ge(c_1/2)^m\}`$ meets every such cap, hence meets $`\eta_0 B_\infty`$ by separation. Take a point $`z`$ in the intersection. Since $`\pm z\in K`$, for $`x,2z-x\in K`$ we have $`\pm(x-z)/2\in K`$. Consequently $`Q=K\cap(-K)`$ has volume at least $`(c_1/4)^m`$.

The volume of $`Q\cap(t+B_\infty)`$ is maximal at zero by symmetry and Brunn–Minkowski. Its integral is $`2^m\mathop{\mathrm{vol}}\nolimits(Q)`$ and its support lies in $`33mB_1`$, of volume at most $`(66e)^m`$. Hence $`Q\cap B_\infty`$ has volume at least $`c_2^m`$. By [Reis and Rothvoss, Theorem 7](https://arxiv.org/abs/2606.28147), an absolute dilation of this symmetric body contains a cube point $`x`$ with at least half its coordinates at absolute value one. Flip all signs if necessary to have at least $`m/4`$ entries equal to minus one.

Update $`w_i`$ to $`(1+x_i)w_i`$. Both polar bounds imply relative error $`O(\sqrt{D/m})`$ simultaneously on all quadratic forms, taking $`B=uu^\top`$. Repeat while $`m>C_0D/\varepsilon^2`$. Since each update leaves at most three quarters of the support, summing errors backwards gives a geometric series bounded by $`\varepsilon/4`$ for large $`C_0`$. The multiplicative bounds compose within $`1\pm\varepsilon`$. Restoring inverse orbits costs a factor of at most two in support.
