# Reconstructed steps: exact rigidity input

Source locations refer to `paper.tex`; the added frozen certificate inputs make the finite checks reproducible.

- **R28 [E+F], 715–726.** Alternating projection words have counts $1+4+8+16+32=61$, or 29 through degree three. Expanding $A_0=a_3I+(a_1-a_3)P_1+(a_2-a_3)P_2$ gives $13D'=(-2+4s)I+(14-2s)(P_1+Q_1)+(5+3s)(P_2+Q_2)$, exactly the checker's polynomial. Multiplication by 169 gives the localizer constant $169\gamma=351$, while the identity localizer becomes 169.
- **R29 [V], 740–743.** For a coefficient vector $c$, $c^*M_jc=\tau(p^*h_jp)\ge0$. Both localizers are positive when $\|D'\|^2\le\gamma$, since $D'D'^*$ and $D'^*D'$ have the same largest eigenvalue. For positive $B,M$, the Hilbert–Schmidt identity gives $M^{1/2}B^{1/2}=0$, hence $MB=0$. This uses positivity of the matrices, not positivity of individual entries.
- **R30 [F], 727–735; `OWN_FORMAT.md:10–21`.** The exact evaluation matrix has rank nine: its first nine-column determinant is $75/32768$. The supplied $K_0$ vanishes exactly under evaluation, and its last 52 rows are $768I$, proving independence and full kernel coverage. The other kernels have free-coordinate block $4992I$; their localizers have rank one and their first three evaluation columns have rank three, giving kernel dimension 26. All three model-kernel vanishings were independently checked.
- **R31 [E+F], 732–735.** For each congruence $U^*ZU$, the integer row margin uses $|a|+2|b|\ge|a+bs|$. Positive diagonal margin implies positive definiteness by the Hermitian quadratic-form bound. If $U$ were singular, its congruence could not be positive definite; therefore $U$ is invertible and so $Z>0$. With $K_0$ injective, $K_0Z_0K_0^*$ has range exactly $\operatorname{range}K_0$.
- **R32 [E], 740–747.** Every coefficient vector in that full model kernel is killed by $M_0$, so $\tau(p^*p)=0$. Faithfulness of the ordinary finite-dimensional trace gives the actual competitor relation $p=0$. The nine basis words have degree at most two; all pairwise product relations have degree at most four, and all adjoint relations have degree at most two. Their transferred relations make the linear evaluation map multiplicative, unital and star-preserving on the entire complex matrix algebra.
- **R33 [V], 749–759.** The matrix-unit identities give orthogonal equal-rank ranges whose direct sum has dimension $3m$, so each rank is $m$. The chosen bases yield the unitary $V$. Since the homomorphism sends the model $P_i$ to the unchanged competitor $P_i$, $V$ commutes with them. Then $W=RV^*U$ also commutes with them by its action on $P_i$, so both factors are block diagonal. Every residual with norm at most the known value at $R$ is classified and has precisely that value. Thus the positive minimum is deduced, not assumed.

The supplied `rigidity_check.py` was read completely and run successfully. Its integer arithmetic and cyclic reduction
match the above algebra: $\operatorname{tr}(BM)=\sum B_{ij}M_{ji}$, adjacent equal projections collapse,
adjacent orthogonal projections give zero, cyclic rotation preserves trace, and $3\tau(P_i)=3\tau(Q_i)=1$.
The constant-group weights in its reduction are consequently correct.

My separate `reader-1-certificate-check.py` uses SymPy integer matrix products and a different cyclic reducer.
It recomputes all three congruence margins, all Gram matrices, all 109 zero trace groups and the full model kernels.
The strict margins are $116473600585422790351371072000$, $1287793287847172936666217600$,
and $1286028833066255336632560000$, respectively. The stored distinguished numerator has normalized model trace exactly
$96844800>0$; the distinguished polynomial is annihilated by the first model localizer.
I altered separately one Gram-coefficient entry, one kernel entry and the distinguished coefficient.
All three were rejected mathematically without checking a hash. The unaltered artifact passes.

The claimed generation independence, numerical discovery history, generator pin, license and prior-history assertions
were not audited. None is needed to establish the exact certificate identity or the mathematical rigidity deduction.
