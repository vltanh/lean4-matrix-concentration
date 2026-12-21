# Shorter proofs

Arguments shorter than those of the sources, or that avoid a step of them. The library follows the
sources unless the status says "in the library".

Status:

- "in the library": the library uses the argument;
- "Lean at `<commit>`": the library at that commit proves the result in this way.

Full references are in [REFERENCES.md](REFERENCES.md).

| # | Result | Shorter proof | Status |
| --- | --- | --- | --- |
| 1 | the infimum over `θ` in Bernstein's bound for the expectation (Tropp, after (6.6.7)) | the parameter `θ = s / (1 + s L/3)`, below | in the library, `bernstein_integral` |
| 2 | the logarithm is operator monotone and operator concave (Tropp, Propositions 8.4.4 and 8.4.8) | Mathlib's `CFC.log_le_log` and `CFC.concaveOn_log`, below | Lean at `2afcbeb` |
| 3 | the tail bound for one random matrix (Tropp, Proposition 3.2.1) | Markov's inequality for the variable `tr e^(θY)` instead of `e^(θ λ_max(Y))`: the event `λ_max(Y) ≥ t` is contained in `tr e^(θY) ≥ e^(θt)` for `θ > 0`, and `λ_min(Y) ≤ t` for `θ < 0`, so one lemma gives both tails | in the library, `measureReal_le_of_exp_le_trace_exp` |
| 4 | the light couples for the graph without some vertices (Chin, Rao and Vu, proof of Lemma 3.3) | a net closed under replacing coordinates by zero, below | in the library, `measureReal_lightSum_gt_le` |

Item 1. After the bounds for the cumulant generating function, one needs the infimum over
`0 < θ < 3/L` of `(log d)/θ + (θ/2) v / (1 − θL/3)`. Tropp recommends a computer algebra system for
it. With `θ = s / (1 + s L/3)`, where `s` runs over the positive numbers, `1/θ = 1/s + L/3` and
`θ / (1 − θL/3) = s`, so the quantity is `(log d)/s + s v/2 + (L/3) log d`. The infimum over `s` of the
first two terms is `√(2 v log d)`, which gives (6.6.2), with the optimal `s = √(2 log d / v)`.

Item 2. Tropp proves both facts by the integral representation of the logarithm: monotonicity from
that of `−(A + u I)⁻¹`, concavity from the operator convexity of the inverse, by Schur complements.
Mathlib has both in a unital C⋆-algebra, by the limit of `(x^p − 1)/p` as `p → 0` and the operator
monotonicity and concavity of the powers `x^p` with `0 ≤ p ≤ 1`. With them, the
modules [`Lieb/Inverse.lean`](../MatrixConcentration/Lieb/Inverse.lean) and [`Lieb/LogIntegral.lean`](../MatrixConcentration/Lieb/LogIntegral.lean) and most of [`Lieb/Logarithm.lean`](../MatrixConcentration/Lieb/Logarithm.lean)
are not needed.

Item 4. Chin, Rao and Vu bound the light couples for one set `S` of vertices, with a net of the
sphere, and take a union over the `2ⁿ` sets. The points `z / (4√n)` of the unit ball, with integer
coordinates `z`, form a `1/4`-net of the ball with at most `(33e)ⁿ` points, and replacing
coordinates of such a point by zero gives another one ([`EuclideanSpace.ite_mem_gridNet`](../MatrixConcentration/ForMathlib/FeigeOfekGridNet.lean#L67)). The
bilinear form of the restriction of a matrix to `S` at `x` and `y` is the form of the matrix at the
restrictions of `x` and `y`, so the bound for all pairs of points of the net holds for all sets `S`.
