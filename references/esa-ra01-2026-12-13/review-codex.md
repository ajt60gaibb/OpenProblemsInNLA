# RA-01 · Independent mathematical review

Written on 12 December 2026 by **trace_review**, a Codex AI agent independent of the proof author.
This author-commissioned review concerns the [audited proof](reviewed/RA-01.tex).
The verdict and all eleven mathematical checks follow in the reviewer’s words, reflowed for Markdown.
The headings and source links are editorial. Local file paths and internal workflow labels are omitted.

## Verdict

> The argument establishes the full original RA-01 bound with C = 19. For every finite complex Hermitian PSD matrix A of order n &gt;= 1, every integer 1 &lt;= r &lt;= n and every 0 &lt; epsilon &lt; 1, the exact adaptive pivot law in the question gives E tr R\_k &lt;= (1 + epsilon) sum\_{j&gt;r} lambda\_j(A) at k = min(n, ceil(19r/epsilon)). No spectral or eigenvector restriction is needed. I found no required mathematical corrections. The review makes no priority claim and gives no formal verification or optimality of 19.

## Checks against the audited proof

> **[1–34](reviewed/RA-01.tex#L1-L34).** The law, zero convention, expectation and cap match README.md 88–121 and problem.tex 156–186. Rank r is understood to be integral as in the question. Heidary pp. 5–18 document the cited ingredients. I checked the derivation here directly. The unit vector R^(1/2)e\_i/sqrt(R\_ii) lies in the range of R. Projecting off it reduces rank by exactly one. Zero diagonals give zero columns. Subsequent pivots preserve deleted columns, and the product of the successive positive pivots is det A\_SS. This gives exhaustion when rank A &lt;= r and common support otherwise.

> **[36–47](reviewed/RA-01.tex#L36-L47).** For each supported S the remaining block is a positive definite Schur complement. All completion orders have positive mass. The child probabilities include their completion weights Z\_i, so the recursion averages the actual conditional means, with zeros on deleted coordinates.

> **[48–62](reviewed/RA-01.tex#L48-L62).** For d &gt;= 2 every coordinate survives at least one possible next choice, so 0 &lt; x\_j &lt; 1. The mean recursion normalizes theta. In the diagonal KL terms log(a\_i/x\_i) = log M\_ii + log Z\_i - log Z. Each off-diagonal log ratio is log M\_jj - log (M\_i)\_jj. Thus their weighted sum is exactly D. The two groups have numerator masses 1 and d-1 and denominator masses b and d-b. The scalar log bound works also for b &lt; 1.

> **[64–79](reviewed/RA-01.tex#L64-L79).** Subtracting I from C gives log Z - log det M, yielding the displayed increment with H(a)-B. The Schur complement in N\_i is M\_i plus the positive Schur complement of Gamma. Consequently B dominates the weighted negative log determinants of X\_i. Their mean matrix is I\_d. The Rayleigh quotient and Hadamard bound leave H(a)-B at most 1 + sum\_i a\_i log(x\_i/a\_i) - sum\_i a\_i x\_i &lt;= 1 + log b. Subtracting D gives 2 + 2 log b - b &lt;= log 4. At d = 1, M = [Z]. Telescoping r-1 increments proves (2), including the single-label case.

> **[81–96](reviewed/RA-01.tex#L81-L96).** For the projection Q onto ker F, tr E &gt;= tr(QE) = tr(QA) &gt;= tau by the eigenvalue variational principle. The inverse principal block formula gives U after each prefix. The untouched E contributes c in the denominator and the added precision term contributes c|J|/r in the numerator. Summing along r steps and taking conditional means gives tr(W M\_S) &lt;= r. AM–GM applies to W^(1/2) M\_S W^(1/2).

> **[98–114](reviewed/RA-01.tex#L98-L114).** With H = I + F/xi, the log determinant cost of adding E/xi is at most tr(H^(-1) E)/xi &lt;= c/xi. Sylvester's identity gives xi^r det H = det G det W, so det M\_S &lt;= e^r nu(S). Also W = K Y^\*(A + xi I)Y K. Congruence of the projection inequality by Y and xi &gt;= tau/r give C\_S &lt;= (B\_0)\_SS. Both blocks are invertible on S. Reversing order under inversion proves the second trace bound.

> **[116–145](reviewed/RA-01.tex#L116-L145).** A singular global B is allowed since each selected marginal is nonsingular. The complex Gaussian log density ratio has Q-mean tr(B\_SS^(-1) M\_S) - log det(I + B\_SS^(-1/2) M\_S B\_SS^(-1/2)) &lt;= r. The logarithms are integrable by the exponential marginals. Jensen uses dP/dQ under Q, so the KL term has negative sign. Each marginal costs at most one more in the lower bound on E\_Q log F. The product of occupation diagonals is therefore at most e^(2r) E\_P F. Only Q changes freely with S. Every P is a marginal of the same g, so the sum is bounded via e\_r of its squared entries. The coefficient bound costs 2^r. The exponential moment costs at most 2^(tr B) &lt;= 4^r by the chord bound on -log(1-x/2). No independence of coordinates of g or of different sets is assumed.

> **[147–152](reviewed/RA-01.tex#L147-L152).** The head and tail of tr B\_0 each cost at most r. Combining the inequalities costs at most exp((3 + 5 log 2)r) &lt;= exp(7r).

> **[154–163](reviewed/RA-01.tex#L154-L163).** Each positive larger principal minor occurs once per r-subset it contains. Zero minors add nothing. Each eigenvalue monomial in e\_(r+j) occurs in e\_r times e\_j of the tail, and that latter factor is at most tau^j/j!. Summation gives 2^r exp(2r). Cauchy–Schwarz under nu now bounds the actual half moment by exp(5r).

> **[164–176](reviewed/RA-01.tex#L164-L176).** The determinant lemma subtracts t tr(R^2(I+tR)^(-1))/T from the mean multiplier 1. Eigenvalue monotonicity gives tail &lt;= tau. Splitting at tau yields the 4e constant. With q = 1-1/r, conditional Jensen starting at R\_r gives a multiplier (4e)^(1+q+...+q^(r-1)) and exponent q^r &lt;= 1/2, also valid for q = 0 since P &gt;= 1. The resulting bound is &lt;= exp(8r). Paths below the threshold never reenter it. Thus the surviving expectation is &lt;= exp(8r)4^(-8r) &lt;= 1, and E tr R\_(10r) &lt;= 8 tau + tau/r &lt;= 9 tau.

> **[178–183](reviewed/RA-01.tex#L178-L183).** The trace drift uses sum of squares of the first r eigenvalues at least (T-tau)\_+^2/r. The convex subtracted function extends by zero below tau and has matching zero slopes there. Jensen and 0 &lt; u &lt;= 8 give the stated decrease. If u' &gt; 0, (u-u')/(uu') &gt;= 1/(9r). Nonpositive excess stays nonpositive. Finally 10r + ceil(9r/epsilon) &lt;= ceil(19r/epsilon), and exhaustion at n justifies truncating even when n falls inside an earlier phase.

## Source identities

The reviewer identified the files by SHA-256. The [catalog page](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/randomized-and-low-rank-approximation/RA-01/README.md) and its TeX refer to the version at revision *a80a92e7*.

| Source | SHA-256 |
|---|---|
| [Proof](reviewed/RA-01.tex) | `64281a49d46aea5b386ff70f63c1bf46e908d4ebf9d1b5b66e80e2dd60bf4412` |
| [Proof style](reviewed/style.tex) | `596aadeaee23a6bd6391ad7f18ea31b39fe822994c085c3532c701d7acc2cc48` |
| [Prior manuscript](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/a80a92e75fe1cc51c038c1cc9e572ef7860f09eb/randomized-and-low-rank-approximation/RA-01/RA-01.pdf) | `ae4d35e2dc756a22e57c726c3815f2b6b46a8480099511316fcd855644fde46a` |
| Original problem | `ada18293b87e7dc458a29cc61947b076e449faaf8f657651407c382f022bfd68` |
| Original TeX | `e9b181ea8d947759baa689ef39aafa53dd6534f8f696fd2ce983348e5e978e5a` |
| Original review | `f554ffec43530043e493dfe2395a752921c483cd8b7a02b3bece8abf0f3c049b` |
