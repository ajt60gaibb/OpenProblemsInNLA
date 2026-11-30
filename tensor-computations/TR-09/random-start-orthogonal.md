# Random-start ALS for smoothed tensors with arbitrary orthonormal frames

This proves a restricted case of [TR-09](README.md). The three base frames
may have arbitrary unknown orientations and scales, including zero. The
geometric hypothesis is closeness to scaled orthonormal frames before
smoothing.

## Result

Fix any $`q>0`$ and put $`\rho=r^{-q}`$, as in TR-09. Suppose that
$`n\ge r^{72}`$ and the three base matrices have the form

```math
\bar A=L_A(U_A+E_A),\quad \bar B=L_B(U_B+E_B),\quad \bar C=L_C(U_C+E_C),
\qquad L_A,L_B,L_C\ge0,
```

where $`U_A,U_B,U_C`$ are arbitrary $`n\times r`$ matrices with orthonormal
columns and each column of $`E_A,E_B,E_C`$ has Euclidean norm at most
$`r^{-35}`$. The algorithm receives neither these matrices nor their scales.
For all sufficiently large $`r`$, with probability at least $`1-240r^{-10}`$
over the once-drawn smoothing, it has conditional probability at least
$`1-r\exp(-r^5)`$ of returning $`r`$ terms with relative Frobenius residual
at most any given $`0<\varepsilon<1`$. Its arithmetic cost is polynomial
in $`n,r,\log(1/\varepsilon)`$. The same smoothing event works for every
accuracy. The class includes three zero base matrices. At positive scales
the perturbation radius allows nonorthogonal base factors in open
neighborhoods of each scaled frame.

## Algorithm and restart convention

Use $`r`$ slots $`(x_i,y_i,z_i)`$, with all $`x_i=0`$ initially. For each
slot draw $`r^{20}`$ independent pairs of standard Gaussian vectors in
$`\mathbb R^n`$ before seeing the tensor. Take the first pair as that slot's
initial $`y_i,z_i`$. The zero first factors and all drawn factors are
independent of the input. Write $`\ell=\lceil\log_2 r\rceil`$ and
$`\eta=10^{-10}`$.

1. Process slots in order. At each slot, hold every other slot fixed. Try its
   pregenerated pairs in order. Start each trial from the same incumbent,
   in which the active first factor is still zero. Set the active second
   and third factors to the trial pair. These are exact least-squares
   block minimizers because changing those factors leaves a zero term.
2. In this trial, take $`100\ell`$ sweeps of single-slot ALS in the order
   first mode, second mode, third mode. Take one more first-mode ALS step.
   If $`R`$ is the tensor minus the frozen prefix, and $`y,z`$ are the two
   held factors, the decrease in squared residual from the zero term is

   ```math
   \frac{\|R(y,z)\|_2^2}{\|y\|_2^2\|z\|_2^2},
   ```

   where $`R(y,z)`$ denotes contraction against $`y,z`$ in the second and
   third modes. Accept a trial if this quantity is at least
   $`(1-\eta)^2\|T\|_F^2/r`$. Discard a failed trial and resume the
   incumbent. If a required direction is zero, discard the trial.
3. From the accepted trial take $`50\ell`$ further single-slot sweeps and
   one final first-mode step, then retain that slot and proceed to the
   next. If a slot exhausts its trials, report failure and return the
   incumbent with unused slots zero. The same failure convention applies
   if any required subsequent least-squares system is singular.
4. After filling every slot, run ordinary full-mode cyclic ALS, updating
   all factors in a single mode at a time. Run $`t`$ sweeps, where $`t`$ is
   the smallest nonnegative integer with $`2^{-t}\le\varepsilon/(100r)`$.
   Return the resulting $`r`$ terms.

Every accepted trial starts with two minimizer choices of flat blocks.
Subsequent single-slot steps exactly minimize the full squared residual
over one factor vector. Freezing the other slots makes that block
subproblem the rank-one fit to $`R`$. Rejected trials only explore copies
of the incumbent. They add no terms to the model. During final refinement
each full-mode step is also an exact block minimization.

The single-slot first-factor formula is
$`x=R(y,z)/(\|y\|_2^2\|z\|_2^2)`$, with cyclic analogues. Full-mode
steps solve the ordinary Gram systems by Gaussian elimination. All norms
evaluated by the algorithm are squared. The integer bounds $`\ell,t`$ can
be computed by doubling and halving, respectively. Apart from the stated
random draws, the algorithm uses only arithmetic and comparisons. The
normalizations and square roots below are for the analysis. In particular,
the algorithm never computes a base scale or a root factor.

## Smoothing event and notation

For each mode define the proof-only normalization
$`s_A=(L_A^2+\rho^2)^{1/2}`$ and likewise $`s_B,s_C`$. Write
$`X=A/s_A`$ for the first normalized smoothed matrix. The deterministic
part of $`\mathbb E(X^{\mathsf T}X)-I`$ is

```math
\frac{L_A^2}{s_A^2}
\left(U_A^{\mathsf T}E_A+E_A^{\mathsf T}U_A+E_A^{\mathsf T}E_A\right).
```

Its Frobenius norm is at most $`2\|E_A\|_F+\|E_A\|_F^2\le\tfrac12 r^{-30}`$,
since $`\|E_A\|_F\le\sqrt r\,r^{-35}`$. Each centered entry of
$`X^{\mathsf T}X`$ has variance at most $`20/n`$. The numerator's linear
part has variance at most $`16L_A^2\rho^2/n`$ because each deterministic
column has norm at most $`2L_A`$. Its centered quadratic part has variance
at most $`2\rho^4/n`$ by the second and fourth Gaussian moments. The covariance
is zero by sign reversal of the Gaussian matrix. Divide by $`s_A^4`$ to
bound the normalized variance. Summing over the entries and applying
Markov's inequality to the squared Frobenius norm gives probability at most
$`80r^{62}/n\le80r^{-10}`$ that the random part exceeds
$`\tfrac12 r^{-30}`$. A union bound for the three modes gives a single event
of probability at least $`1-240r^{-10}`$ on which every normalized Gram
matrix is within $`\delta=r^{-30}`$ of $`I`$ in operator norm.

On this event, the polar factor $`X(X^{\mathsf T}X)^{-1/2}`$ has
orthonormal columns and spans the same subspace as $`X`$. Its operator
norm distance from $`X`$ is at most $`\delta`$, since
$`|\sqrt{1+u}-1|\le|u|`$ for the possible Gram eigenvalue deviations
$`|u|\le\delta`$. Use $`a_i,b_i,c_i`$ for the columns of these three
proof-only polar factors, and set $`\Omega=\sum_i a_i\otimes b_i\otimes c_i`$.
Write $`S=T/(s_As_Bs_C)`$ for the normalized tensor.
Multiplying the first-mode factors throughout an ALS trajectory by
$`(s_As_Bs_C)^{-1}`$ gives the corresponding trajectory for $`S`$. Each
block objective simply scales by $`(s_As_Bs_C)^{-2}`$ after the change of
variables, and the two sides of the trial acceptance test scale by the
same factor. Thus the analysis can use $`S`$ throughout.

Telescoping each term gives $`\|S-\Omega\|_F\le7r\delta`$ and hence
$`|\|S\|_F/\sqrt r-1|\le7\sqrt r\,\delta`$. Also write the actual
decomposition as $`S=\sum_i\lambda_i A_i\otimes B_i\otimes C_i`$ with unit
factors. Each unit column is within $`2\delta`$ of its polar reference,
and $`1/2\le\lambda_i\le2`$. The absolute inner products between
distinct unit columns in any one mode are at most $`5\delta\le\mu_0`$,
where $`\mu_0=r^{-20}`$. The matrices of actual unit columns have
operator norm at most two, by the resulting Gram bounds.

Let $`\nu=r\mu_0^2=r^{-39}`$ and $`\beta=1000\nu`$. After some slots have
been retained, we will match each to a distinct term of the actual
decomposition. In the gauge $`B_i^{\mathsf T}y_i=C_i^{\mathsf T}z_i=1`$,
each retained slot will satisfy

```math
\|x_i-\lambda_i A_i\|_2,\quad \|y_i-B_i\|_2,\quad \|z_i-C_i\|_2
\ \le\ \beta.
```

This holds vacuously at the start. A retained slot then differs from its
actual term by at most $`6\beta`$ in Frobenius norm, by expanding the
three-factor product. With $`J`$ the set of remaining indices and
$`\Omega_J`$ the sum of their ideal terms, the normalized residual is
$`R=\Omega_J+H`$ with
$`\|H\|_F\le 7r\delta+6r\beta\le D=20r^{-29}`$ for sufficiently large
$`r`$. Each such residual lies in the product of the actual factor spans.
This holds initially for $`S`$, and every retained factor is in its
respective span because each trial updates it by contraction with that
residual. The spans also contain the polar reference vectors.

## A successful random trial

Fix any $`i\in J`$. A good Gaussian pair $`g,h`$ has
$`|b_i^{\mathsf T}g|,|c_i^{\mathsf T}h|\ge3\sqrt{\log r}`$, while
$`|b_l^{\mathsf T}g|,|c_l^{\mathsf T}h|\le2\sqrt{\log r}`$ for all
$`l\in J\setminus\{i\}`$, and both vectors have norm at most $`r`$ after
projection to their respective actual factor spans. The two
large projections have joint probability at least
$`c r^{-9}/\log r`$ for an absolute $`c>0`$, by integrating each normal
density over an interval of length $`1/(3\sqrt{\log r})`$ starting at
$`3\sqrt{\log r}`$. The competitor projections are independent of
these two and each other within each orthonormal frame. The probability
that the competitor test passes is at least $`1-4/r`$, by a Gaussian
tail bound and a union bound. Each actual factor span has dimension $`r`$.
The probability a projected norm exceeds $`r`$ is at most
$`2^{r/2}\exp(-r^2/4)`$ by the moment generating function for the squared
norm. Subtracting both such failure probabilities shows the good-pair
probability is at least $`r^{-15}`$ for all sufficiently large $`r`$.

For a good pair, project each vector onto its actual factor span in the
analysis and divide by its scalar projection onto the target reference
vector. In these gauges the initial held vectors have norm at most $`r`$
and each competitor coordinate has absolute value at most $`2/3`$. The
residual contracts only with the projections. The raw least-squares
denominator and the division by the target coordinate only affect the
scale of the updated vector. After one sweep all active factors already
lie in their respective actual spans. Let $`\xi=2r^2D`$. If two held vectors
have norm at most $`r`$ and respective maximal competitor coordinates
$`u,v\le2/3`$, the ideal part of their contraction has target coordinate
one and competitor magnitudes at most $`uv`$. The norm of the error is
at most $`r^2D=\xi/2`$. The updated vector, divided by its target
coordinate, therefore has maximal competitor coordinate at most
$`uv+2\xi`$ and has orthogonal component of norm at most $`\xi`$ outside
the span of the remaining reference columns in its mode. Here the target
coordinate before division is at least $`1-\xi/2`$. The bounds preserve
competitor coordinates at most $`2/3`$ and newly updated vector norm at
most $`\sqrt{r+1}\le r`$. The direction update is the same one that ALS
computes because scaling its held vectors only changes the contraction
by a scalar.

If $`u_*`$ is the largest current competitor coordinate and
$`s=\max(u_*,6\xi)`$, then $`s\le2/3`$ and
$`s^2+2\xi\le(2/3)s+2\xi\le s`$. Thus within a sweep the bound $`s`$
holds throughout, and at the end all three modes obey
$`(2/3)s+2\xi`$. At the start only the two held modes are needed.
After $`100\ell`$ full sweeps all competitor magnitudes are at most
$`6\xi+r^{-10}`$, and the norm of each off-span component is at most
$`\xi`$. In the target gauge each of the final held $`y,z`$ is within
$`2r^{-8}`$ of its target reference vector, by summing the squared
competitor coordinates and using $`\xi=40r^{-27}`$.

The square root of the captured squared norm is
$`\|R(y,z)\|_2/(\|y\|_2\|z\|_2)`$. Its value is at least
$`1-(2r^{-8})^2-D`$, since the ideal target coordinate is one and
$`\|y\|_2\|z\|_2\le1+(2r^{-8})^2`$. This exceeds
$`(1-\eta)\|S\|_F/\sqrt r`$. Thus every good pair yields an accepted
trial, unless an earlier trial in the same slot already succeeded.

## Any accepted trial lands near one remaining term

Write $`u,v,w`$ for the unit directions of an accepted rank-one fit,
choosing its sign so that its fitted coefficient equals the positive
captured norm. Acceptance and $`\|H\|_F\le D`$ give
$`\langle\Omega_J,u\otimes v\otimes w\rangle\ge1-3\eta`$. In each mode
the largest absolute projection onto the remaining ideal vectors is at
least $`1-3\eta`$. For example, a bound for the first mode follows by
factoring out the largest $`|a_l^{\mathsf T}u|`$ from the absolute sum and
using $`\sum_{l\in J}|b_l^{\mathsf T}v||c_l^{\mathsf T}w|\le1`$.
The maximizing indices must agree in all modes. If the first two maxima
were at different indices, the summand at the first index would have
absolute value at most $`\sqrt{6\eta}`$. The remaining sum in absolute
value would also be at most $`\sqrt{6\eta}`$, by Cauchy–Schwarz on the
first mode's other coordinates and the second mode. This contradicts
$`1-3\eta>2\sqrt{6\eta}`$. The same argument with the third mode proves
the claim. Dividing each direction by its scalar projection onto the
common polar reference vector puts it within $`3\sqrt\eta`$ of that
vector, since $`\sqrt{(1-3\eta)^{-2}-1}\le3\sqrt\eta`$. The actual
unit factors are within $`2\delta`$ of these references. If a vector is
within $`e<1/10`$ of a unit vector $`w`$, dividing by its scalar projection
onto $`w`$ gives a distance at most $`2e/(1-e)\le3e`$ from $`w`$. Thus
the three errors in the matched actual gauges are below $`1/1000`$.

## Refinement of a slot and preservation of the fit bound

Work in the actual root gauges for the newly matched index $`i\in J`$.
If the two held errors are at most $`d\le1/1000`$, then their scalar
projections onto the corresponding factors of the matched term are one.
For another term let $`p_l=B_l^{\mathsf T}y`$ and
$`q_l=C_l^{\mathsf T}z`$. Both absolute values are at most $`\mu_0+d`$,
and the Euclidean norm of the list of remaining competitor coordinates
$`p_l`$ is at most $`\sqrt r\,\mu_0+2d`$. This last bound follows by
applying the operator norm bound of two for the unit factor matrix to
the held vector's error. The contraction of the remaining competitors
therefore has norm at most

```math
4(\sqrt r\,\mu_0+2d)(\mu_0+d)\le 14d^2+10\nu.
```

The factor four bounds the norm of the first true factor matrix after
weighting its columns. The inequality follows by expanding and using
$`12\sqrt r\,\mu_0 d\le6d^2+6r\mu_0^2`$.

A previously fitted term contributes its actual value minus the retained
approximation to the residual. In the retained slot's gauges, write the
stored factors as $`\widehat x_l=\lambda_l A_l+u_l`$,
$`\widehat y_l=B_l+v_l`$, $`\widehat z_l=C_l+w_l`$,
with all three errors bounded by $`\beta`$. The two changes to the held
overlaps are bounded by $`2\beta`$. Expanding the contracted difference
and using $`\|\widehat x_l\|_2\le3`$, its norm is at most

```math
\beta(\mu_0+d)^2+12\beta(\mu_0+d)+12\beta^2
\le13\beta(\mu_0+d)+12\beta^2.
```

For the other modes, the same calculation keeps the stored gauges
and puts the weight in one of the overlaps. In a second-mode update the
first overlap
is between the true weighted vector $`\lambda_l A_l`$ and the held
direction near $`A_i`$. Expand the difference as

```math
(\widehat y_l-B_l)(\lambda_l A_l^{\mathsf T}x)(C_l^{\mathsf T}z)
+\widehat y_l\left[(u_l^{\mathsf T}x)(C_l^{\mathsf T}z)
+(\lambda_l A_l^{\mathsf T}x)(w_l^{\mathsf T}z)
+(u_l^{\mathsf T}x)(w_l^{\mathsf T}z)\right].
```

Here $`\|\widehat y_l\|_2\le2`$. The norm is at most
$`2\beta(\mu_0+d)^2+12\beta(\mu_0+d)+8\beta^2`$, and hence at most
$`14\beta(\mu_0+d)+12\beta^2`$. This bound also covers the first and
third modes. Uniformly over the three modes, use
$`14r\beta d\le d^2+49r^2\beta^2`$,
$`14r\beta\mu_0\le7r^2\beta^2+7\nu`$, and
$`12r\beta^2\le12r^2\beta^2`$. The earlier fits then contribute at most
$`d^2+7\nu+68r^2\beta^2`$, and
$`68r^2\beta^2\le\nu`$ for sufficiently large $`r`$. Thus in every
mode the total contraction error is at most $`15d^2+18\nu`$.

The target coordinate of the new contraction is at least
$`1/2-(15d^2+18\nu)\ge1/3`$. Dividing by that coordinate puts
the new direction in the actual gauge with error at most
$`45d^2+54\nu\le d/16+54\nu`$. At the start of a sweep take
$`d=\max(d_*,256\nu)`$, where $`d_*`$ is the current largest error.
Every replacement is then at most $`d/2`$, preserving the bound $`d`$
throughout the sweep. Each sweep consequently reduces the largest error
to at most $`\max(d_*/2,128\nu)`$. After $`50\ell`$ sweeps, all three
errors are at most $`128\nu`$, since $`2^{-50\ell}\le r^{-50}\le\nu`$.

The final first-mode least-squares refit keeps $`y,z`$ in these gauges.
For $`d=128\nu`$, its denominator lies in $`[1,1+3d^2]`$ and the
contraction error is at most $`15d^2+18\nu`$. Its weighted first
factor therefore differs from $`\lambda_i A_i`$ by at most
$`21d^2+18\nu\le\beta`$. The other two factor errors are also at most
$`\beta`$. This proves the retained-slot fit bound and adds one distinct
matched index, completing the induction over slots.

All estimates apply uniformly to any fixed admissible residual obtained
on the smoothing event. Conditional on prior slots and the input, a new
slot has independent fresh trials and probability of exhausting all of
them at most $`(1-r^{-15})^{r^{20}}\le\exp(-r^5)`$. The total probability
of any failure in the first phase is at most $`r\exp(-r^5)`$.

## Final refinement to arbitrary relative accuracy

The retained-slot bound gives directional error at most $`3\beta`$ in
the actual root gauges. For the first-mode factor, divide by its scalar
projection onto $`A_i`$. The orthogonal error is at most $`\beta`$ and
the denominator is at least $`\lambda_i-\beta\ge1/3`$. The other two
factors already satisfy their gauge identities. The mutual coherence of
the actual unit columns is at most $`\mu=\mu_0`$ in all modes.

Here is a direct estimate for full-mode ALS. Suppose
$`\mu,d\le(1000r)^{-1}`$, where $`d`$ is a bound on the errors of the
two held factor matrices in their actual root gauges. For a first-mode
update, work with held columns $`y_i,z_i`$ satisfying
$`B_i^{\mathsf T}y_i=C_i^{\mathsf T}z_i=1`$. Let $`A,B,C`$ denote the
unit root matrices, let $`\Lambda=\operatorname{diag}(\lambda_i)`$, and
define

```math
K=(B^{\mathsf T}Y)\circ(C^{\mathsf T}Z),\qquad
G=(Y^{\mathsf T}Y)\circ(Z^{\mathsf T}Z),
```

where $`\circ`$ is entrywise multiplication. The update equals
$`A\Lambda K G^{-1}`$. The diagonal of $`G`$ is at least one and its
off-diagonal magnitudes are at most $`(\mu+3d)^2`$, so its smallest
eigenvalue is at least $`1/2`$. Each entry of $`K-G`$ has magnitude at most
$`8(\mu+d)d`$. On the diagonal this follows from the gauge identities.
Off the diagonal, replace one inner product at a time. Each replacement
changes its factor by at most $`2d`$, and the other factors have absolute
value at most $`\mu+d`$ or $`\mu+3d`$, respectively. Hence

```math
\|A\Lambda K G^{-1}-A\Lambda\|_2
\le 48r(\mu+d)d\le0.096d.
```

The first inequality uses $`\|G^{-1}\|_2\le2`$ and
$`\|A\Lambda\|_2\le2\sqrt{1+(r-1)\mu}\le3`$, from the unit-root Gram
bound. After dividing a new column by its true weight and
then putting it in its actual root gauge, its direction error is at most
$`0.192d/(1-0.192d)<d/2`$. Independent column rescalings of either held
matrix only induce the inverse rescaling of the corresponding updated
column in the unique least-squares solution. Thus the direction and
represented-tensor estimates in these gauges apply to the algorithm's
raw updates. The estimate also applies in each of the other modes.

Initially $`3\beta\le(1000r)^{-1}`$ and $`\mu\le(1000r)^{-1}`$.
Every complete full-mode sweep halves the upper bound on the largest
direction error. After any full-mode step starting with held error at
most $`d`$, the tensor residual is at most $`10rd`$ by expanding each
of its $`r`$ term differences in the held gauges and using the displayed
bound on the updated columns. Since $`\|S\|_F\ge\sqrt r-7r\delta\ge1`$,
the prescribed $`t`$ sweeps give the required relative error for $`S`$
and therefore for $`T`$. Every contraction and each Gram-system solve
has polynomial cost. The total number of single-slot steps is bounded by
a polynomial in $`r,\ell`$, and full-mode steps number
$`O(\log(r/\varepsilon))`$.

## Scope and related work

The rank-one stage uses residual deflation by exact ALS block steps on
individual slots. The full-width sweeps then fit the generally nonorthogonal
smoothed components to arbitrary precision. Related results analyze
alternating rank-one updates and local CP-ALS convergence, and the existing
TR-09 submission proves a local mixed-block contraction. The subclass here
keeps the Gaussian model, random initialization, output width and accuracy
requirements. Arbitrary base matrices outside the stated geometric class
remain open.
[Anandkumar–Ge–Janzamin, alternating rank-one updates](https://arxiv.org/abs/1402.5180) ·
[Hu–Iwen–Needell–Wang, local CP-ALS](https://arxiv.org/abs/2505.14037) ·
[Holden, mixed-block ALS](../../references/holden-tr09-2026-09-13/report.pdf).
