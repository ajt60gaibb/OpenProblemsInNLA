# AI-generated conjectures

[Repository home](../README.md) · [Literature catalog](../CATALOG.md)

**ChatGPT generated these 31 conjectures in numerical linear algebra.**
We asked whether AI could pose precise questions that numerical analysts would care about.
For each proposal, you can read the mathematical statement, why an answer would matter,
what evidence supports it and where a proof or counterexample might begin.

These proposals are separate from the literature catalog and its counts.
Targeted searches can miss an earlier formulation or a solution. **Novelty and open status
remain unverified.** The cited papers provide background. Treat numerical tests and supporting arguments as preliminary.
The most speculative predictions are [AI-08](AI-08/README.md), [AI-16](AI-16/README.md),
[AI-17](AI-17/README.md) and [AI-30](AI-30/README.md).
Unless stated otherwise, use exact arithmetic and natural logarithms.

## Three places to start

- **[A pivot schedule](AI-07/README.md)**. A Jacobi rotation can refill an entry you just zeroed. Can visiting every pair once still beat random sampling with replacement?
- **[A one-bit basis](AI-10/README.md)**. Keep only the signs of an orthogonal matrix. How much of its conditioning survives?
- **[A greedy experiment](AI-25/README.md)**. Can a fixed number of extra simulations make up for every earlier choice of sample site?

If you know an earlier statement or have a proof, counterexample or correction,
[open an issue](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/new) with the
`AI-` identifier and the relevant argument or reference.

## Krylov methods, control and low-rank approximation

| Conjecture | Why it matters | Files |
| --- | --- | --- |
| [AI-01 — Which unitary matrix slows GMRES the most?](AI-01/README.md) | Identify the worst average GMRES residual even when the condition number is one. | [PDF](AI-01/problem.pdf) · [TeX](AI-01/problem.tex) |
| [AI-02 — How large can a Lyapunov determinant be?](AI-02/README.md) | Place actuators by sorting the decay rates and cycling through the inputs. | [PDF](AI-02/problem.pdf) · [TeX](AI-02/problem.tex) |
| [AI-03 — Can one ordering reveal every rank?](AI-03/README.md) | Keep every chosen column when a tighter tolerance forces the rank to grow. | [PDF](AI-03/problem.pdf) · [TeX](AI-03/problem.tex) |
| [AI-04 — How much is a complex Gaussian column worth?](AI-04/README.md) | Compare real and complex sketches for a load specified before the random draw. | [PDF](AI-04/problem.pdf) · [TeX](AI-04/problem.tex) |
| [AI-05 — Do CG iterates form a disk?](AI-05/README.md) | Predict how much of a grid solution is lost by truncating it in space. | [PDF](AI-05/problem.pdf) · [TeX](AI-05/problem.tex) |
| [AI-06 — What does greedy QR gain on random data?](AI-06/README.md) | Measure how much a larger selected volume actually helps compression. | [PDF](AI-06/problem.pdf) · [TeX](AI-06/problem.tex) |

## Factorization, pivoting and precision

| Conjecture | Why it matters | Files |
| --- | --- | --- |
| [AI-07 — Does shuffling a Jacobi sweep beat resampling?](AI-07/README.md) | Choose between two pivot schedules with the same number of rotations. | [PDF](AI-07/problem.pdf) · [TeX](AI-07/problem.tex) |
| [AI-08 — How much does a second pivot candidate buy?](AI-08/README.md) | Reduce communication in LU by comparing a handful of rows. | [PDF](AI-08/problem.pdf) · [TeX](AI-08/problem.tex) |
| [AI-09 — Can two randomized FFTs replace a dense rotation before LU?](AI-09/README.md) | Control all leading blocks with fast preprocessing before elimination. | [PDF](AI-09/problem.pdf) · [TeX](AI-09/problem.tex) |
| [AI-10 — Can one bit preserve a well-conditioned basis?](AI-10/README.md) | Store an entire basis using a single bit per entry. | [PDF](AI-10/problem.pdf) · [TeX](AI-10/problem.tex) |
| [AI-11 — Can rounding preserve both mass and the operator norm?](AI-11/README.md) | Round a transport matrix without disturbing its stationary distribution. | [PDF](AI-11/problem.pdf) · [TeX](AI-11/problem.tex) |
| [AI-12 — When does refinement recover one weak singular direction?](AI-12/README.md) | Predict the failure probability of refinement with a quantized matrix. | [PDF](AI-12/problem.pdf) · [TeX](AI-12/problem.tex) |

## Iterative methods, eigenvalues and sparse systems

| Conjecture | Why it matters | Files |
| --- | --- | --- |
| [AI-13 — How far can Rayleigh quotient iteration miss its target?](AI-13/README.md) | Estimate the risk of converging to a distant eigenvalue after a shifted solve. | [PDF](AI-13/problem.pdf) · [TeX](AI-13/problem.tex) |
| [AI-14 — Does a diffusion predict GMRES at the spectral edge?](AI-14/README.md) | Forecast the number of matrix-vector products needed near a spectral transition. | [PDF](AI-14/problem.pdf) · [TeX](AI-14/problem.tex) |
| [AI-15 — Which components predict the error in CG?](AI-15/README.md) | Identify which random components matter to the energy error. | [PDF](AI-15/problem.pdf) · [TeX](AI-15/problem.tex) |
| [AI-16 — Can a dense matrix predict Lanczos error on a sparse graph?](AI-16/README.md) | Calibrate a stopping rule for Lanczos on a large sparse graph. | [PDF](AI-16/problem.pdf) · [TeX](AI-16/problem.tex) |
| [AI-17 — How much can a coarse space save on a grid?](AI-17/README.md) | Quantify the tradeoff between local communication and global correction. | [PDF](AI-17/problem.pdf) · [TeX](AI-17/problem.tex) |
| [AI-18 — Is there a universal storage cost per scale for sparse Cholesky?](AI-18/README.md) | Estimate the memory cost of the best elimination ordering on a rectangle. | [PDF](AI-18/problem.pdf) · [TeX](AI-18/problem.tex) |

## Randomized algorithms and data

| Conjecture | Why it matters | Files |
| --- | --- | --- |
| [AI-19 — Which matrix is hardest for Hutch++?](AI-19/README.md) | Allocate a fixed budget between finding a subspace and estimating the remaining trace. | [PDF](AI-19/problem.pdf) · [TeX](AI-19/problem.tex) |
| [AI-20 — How much can eigenvectors help pivoted Cholesky?](AI-20/README.md) | Find how much a change of eigenbasis can improve a column sampling method. | [PDF](AI-20/problem.pdf) · [TeX](AI-20/problem.tex) |
| [AI-21 — How should three least-squares sketches share randomness?](AI-21/README.md) | Coordinate three workers so their regression errors cancel. | [PDF](AI-21/problem.pdf) · [TeX](AI-21/problem.tex) |
| [AI-22 — How much can three signed entries shrink a vector?](AI-22/README.md) | Predict the conditioning of a sparse sketch on a coordinate subspace. | [PDF](AI-22/problem.pdf) · [TeX](AI-22/problem.tex) |
| [AI-23 — Should Kaczmarz repeat the first sweep?](AI-23/README.md) | Decide whether a second pass through disk data is worth reordering. | [PDF](AI-23/problem.pdf) · [TeX](AI-23/problem.tex) |
| [AI-24 — Does one poorly observed row control matrix completion?](AI-24/README.md) | Estimate local sensitivity from the least observed row or column. | [PDF](AI-24/problem.pdf) · [TeX](AI-24/problem.tex) |

## Kernels, matrix functions and model reduction

| Conjecture | Why it matters | Files |
| --- | --- | --- |
| [AI-25 — How many extra points does greedy interpolation need?](AI-25/README.md) | Price the constraint that previously sampled sites cannot move. | [PDF](AI-25/problem.pdf) · [TeX](AI-25/problem.tex) |
| [AI-26 — What is the price of keeping diffusion positive?](AI-26/README.md) | Preserve nonnegativity while reusing one shifted factorization. | [PDF](AI-26/problem.pdf) · [TeX](AI-26/problem.tex) |
| [AI-27 — How large is one basis for all diffusion times?](AI-27/README.md) | Budget storage for an entire heat trajectory. | [PDF](AI-27/problem.pdf) · [TeX](AI-27/problem.tex) |
| [AI-28 — How many directions change after one local defect?](AI-28/README.md) | Estimate the rank of a matrix function update caused by a single impurity. | [PDF](AI-28/problem.pdf) · [TeX](AI-28/problem.tex) |
| [AI-29 — Can rough coefficients change a separator rank?](AI-29/README.md) | Predict compression across a separator in a heterogeneous medium. | [PDF](AI-29/problem.pdf) · [TeX](AI-29/problem.tex) |
| [AI-30 — What does a separable heat solver give up?](AI-30/README.md) | Quantify the price of requiring positive exponential sums in a separable solver. | [PDF](AI-30/problem.pdf) · [TeX](AI-30/problem.tex) |
| [AI-31 — How far can the poles travel in model reduction?](AI-31/README.md) | Test whether a global bound forces convergence of an iterative reduction method. | [PDF](AI-31/problem.pdf) · [TeX](AI-31/problem.tex) |
