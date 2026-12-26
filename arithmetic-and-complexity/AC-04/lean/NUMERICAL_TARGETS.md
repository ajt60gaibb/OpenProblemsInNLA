# AC-04 theorem boundary

Work over `ℂ` in a three-factor tensor product with each factor the vector
space `Fin 3 → ℂ`. For each factor, `Pi.single i 1` is its standard basis
vector at coordinate `i`. The tensor is the sum of the six pure tensors at
`(0,1,1)`, `(1,0,1)`, `(1,1,0)`, `(0,2,2)`, `(2,0,2)`, and `(2,2,0)`.
The exact rank is the minimum length of a sum of pure tensors with complex
coefficients in the three indicated factors. At power `n` take `n` copies
and group each of the three corresponding factors before taking rank.

The canonical question is whether the resulting rank roots tend to three.
The verification target gives the negative answer in terms of the literal
sequence limit. The proof also gives a strict bound on the asymptotic rank.

The three-factor zero padding used in the proof is a linear map. It sends
the six-term tensor to the easy Coppersmith–Winograd tensor at parameter two,
with its final coordinate unused. Restriction monotonicity transfers a
lower bound for the padded tensor to the original tensor.

The proof adapts Ahle's formalization of equal-type extraction and
Schönhage's asymptotic sum inequality to retain the source's actual
asymptotic rank. The resulting rate inequality is
`(27/4) * q^ω ≤ rank∞(easyCW_q)^3`. The separate bridge converts Ahle's
finite square rank witnesses to the pinned OpenAI coefficient model,
including the output-index swap. Its verified exponent lower bound
forces Ahle's exponent to exceed two. At `q=2` the rate inequality
therefore gives `rank∞(cw₂)>3`. The final theorem uses the submultiplicative
rank-root limit and excludes convergence to three.
