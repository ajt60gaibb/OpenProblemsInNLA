# IE-37 — Transient growth in a butterfly of order 128

[Problem statement](README.md) · [Issue #561](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/561) · [Original collection](https://github.com/user-attachments/files/37069251/OpenProblemsInNLA-100-notes.md)

> **Proposed argument for review.** [magna2645](https://github.com/magna2645) submitted this note in version 6 of the collection on 1 January 2027. The contributor reports that ChatGPT 6.3 Astra in Persistent mode carried out the research and Pro mode helped add the final entries and prepare the files. The checks at submission were informal, without independent human review or Lean verification. The contributor makes no claim of priority.

**Question.** Build an order $`2^m`$ real orthogonal butterfly $`B`$ from leaves $`[1]`$, with each internal node $`(R(\theta)\otimes I)\mathop{\mathrm{diag}}\nolimits(B_1,B_2)`$, independent half-size children and independent uniform planar rotation angles on $`[0,2\pi)`$. In exact partial pivoting, does the largest absolute entry across the input and every intermediate Schur complement almost surely equal $`\|U\|_{\max}`$ for the final upper triangular factor?

**Source.** Gunawan, Peca-Medlin & Zhong (2026), §4.1, Conj. 2. [*Random permutations using GEPP*](https://arxiv.org/abs/2610.10481).

## Proposed solution

The answer is **no**. Already in order 128, the Schur complement after 15 eliminations can have a larger entry in absolute value than the whole final factor. The strict inequality holds on an open set of angles.

Write $`F_{c,s}(X,Y)=\left(\begin{smallmatrix}cX&sY\\-sX&cY\end{smallmatrix}\right)`$ for a node with $`c^2+s^2=1`$, $`c>0`$ and $`|s|\le c`$. Use unpivoted factors $`X=L_XU_X`$ with unit lower triangular $`L_X`$, and set $`T_X=L_X^{-1}`$. For $`B=F_{c,s}(X,Y)`$ and $`t=s/c`$, block multiplication gives

```math
L_B=\begin{pmatrix}L_X&0\\-tL_X&L_Y\end{pmatrix},\qquad
T_B=\begin{pmatrix}T_X&0\\tT_Y&T_Y\end{pmatrix},\qquad
U_B=\begin{pmatrix}cU_X&sT_XY\\0&U_Y/c\end{pmatrix}.
```

In particular all pivots are nonzero, and every entry of $`L_B,T_B`$ has magnitude at most one by induction. If $`|s|< c`$ at all nodes, every multiplier below the diagonal has magnitude strictly below one, so partial pivoting makes no swaps. We first compute at the boundary using the unpivoted formulas.

**Construction.** Abbreviate $`F_{1/\sqrt2,1/\sqrt2}`$ by $`F_+`$. Starting at $`D_0=H_0=[1]`$, form

```math
D_{j+1}=F_+(I_{2^j},D_j),\qquad
H_{j+1}=F_{4/5,-3/5}(H_j,I_{2^j}).
```

The recurrences give $`\|U_{D_j}\|_{\max}=2^{j/2}`$ and $`\|U_{H_j}\|_{\max}=5/4`$ for $`j\ge1`$. Indeed, the two upper right blocks have entries of magnitude at most one. The last row of $`T_{D_3}`$ consists of ones. Each left column of $`H_{j+1}`$ has absolute sum $`7/5`$ times the previous sum and each right column has absolute sum $`7/5`$. Its first column is positive. Thus $`\|T_{D_3}H_3\|_{\max}=(7/5)^3`$, attained at the last row and first column.

Put $`a=899/901`$, $`b=60/901`$ and define

```math
\begin{aligned}
X_0&=D_4,& Y_0&=F_{a,b}(H_3,I_8),\\
X_{j+1}&=F_+(X_j,I_{16\cdot2^j}),&
Y_{j+1}&=Y_j\oplus I_{16\cdot2^j}\quad(j=0,1).
\end{aligned}
```

Take $`B=F_+(X_2,Y_2)`$. All direct sums here are zero-angle nodes. The factor recurrences give $`\|U_{X_2}\|_{\max}=2`$ and $`\|U_{Y_2}\|_{\max}=5a/4`$. Also

```math
T_{X_0}Y_0=\begin{pmatrix}
aH_3&bI\\(a-b)T_{D_3}H_3&(a+b)T_{D_3}
\end{pmatrix},\quad
T_{X_{j+1}}Y_{j+1}=\begin{pmatrix}T_{X_j}Y_j&0\\Y_j&I\end{pmatrix}.
```

Their maximum absolute entry is $`r=(a-b)(7/5)^3`$ at position $`(16,1)`$. As $`r>5a/2>2`$, we have $`\|U_B\|_{\max}=r/\sqrt2`$.

**A transient entry.** Rows 16 and 32 have opposite first 16 entries by the construction of $`X_1`$. Their multipliers are opposite throughout the first 15 steps, so their sum is preserved. In column 65 the initial sum is $`-b(3/5)^3/\sqrt2`$, using the last entry of the first column of $`H_3`$. After step 15, row 16 is the next pivot row, and its entry there already equals $`r/\sqrt2`$. The magnitude in row 32 is therefore

```math
\frac{r+b(3/5)^3}{\sqrt2}>\|U_B\|_{\max}.
```

Continuity of the unpivoted calculation permits moving every boundary angle slightly into $`|s|< c`$. The inequality then persists in a neighborhood with unique pivots, of positive probability under the independent uniform law. Repeated direct sums with identities followed by small perturbations give the same conclusion in every larger power-of-two order. This refutes [Gunawan, Peca-Medlin and Zhong, Conjecture 2](https://arxiv.org/abs/2610.10481).
