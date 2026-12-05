# Independent statement and source review

Two independent OpenAI Codex AI agents reviewed the statement and
mathematical proof. Their reviews cover source correspondence. Mechanical
results are reported separately.

## Tensor reviewer

The original tensor lives in three copies of `Fin 3 → ℂ` and the displayed
six terms use the actual standard basis. Zero padding maps the original
tensor to the easy tensor and restriction monotonicity transfers its
lower bound back. The finite rank conversion uses the correct output
index swap between the two matrix multiplication formulations. The
proof derives positivity of all ranks and applies the submultiplicative
rank-root theorem to the original sequence, obtaining convergence to
an actual real limit above three.

## Spectral reviewer

The rate bound applies the equal-type extraction with the actual source
asymptotic rank in Schönhage's inequality and retains the subexponential
loss argument. The rank comparison needs only one direction. If Ahle's
exponent were at most two, its eventual rank bound with exponent `17/8`
would violate the pinned `9/4` lower bound. Both Challenge endpoints have
the exact original tensor and grouped-power sequence, with no extra
hypotheses. The audit also rebuilt the Ahle source lock by applying the
retained three-file compatibility patch to the pristine pinned tarball
and matched every resulting Lean source byte for byte.

## Reviewed inputs

Canonical statement at `0dfc6f3a`. The following SHA-256 digests bind the exact published source.

- `NUMERICAL_TARGETS.md` `e0c653a81e6788ec551bdcf129434ad8019c5f3bd83d579c2adae0c491f52724`.
- `AC04Target.lean` `76ae30864560cf8fe42961f7aabc2c628d60237414e4694586810738f59ce5f7`.
- `Challenge.lean` `0f0c1459be4c51d2726ed8365d3dd6da3b2d162c7846c002c73591cb60a87494`.
- `AC04Rate.lean` `9f0ca3fc38e4cc656c9900a4b09ba5101c6fc7aab03c181b27fcd92cf6adeb0d`.
- `AC04CrossExponent.lean` `da89814d51942a23d45d38930693d453df28726ca11106a57b1a931c04abb5d3`.
- `Solution.lean` `97ba0a298cedf2e0413b6a2eb91f19e619536a5204489a1bf174f883f99d879e`.
- `ac04-source-lock.json` `e2f9a757b3834b86abce574cf45fda277f30862496de9e6930abf4ccf9845603`.
- `ahle-lean-434-port.patch` `2c349faa32b97f48e39562af8f72f8bc2143e2c14ccfc979d1a373a3e522e704`.
