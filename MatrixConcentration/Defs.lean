module

public import Mathlib

/-!
# Definitions

* `lambdaMax A`, `lambdaMin A`: the largest and the smallest eigenvalue of a Hermitian matrix, as
  the supremum and the infimum of its real spectrum;
* `relativeEntropy A H`: the relative entropy of two positive definite matrices,
  `D(A; H) = tr (A (log A - log H) - (A - H))`;
* `expect μ X`: the expectation of a random matrix, taken entry by entry;
* `restrict S M`: the matrix `M` with the rows and the columns outside `S` replaced by zero.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open MeasureTheory Matrix

-- BEGIN SHARED DEFINITIONS: eigenvalues

/-- The largest eigenvalue of a matrix with real spectrum: the supremum of its real spectrum. It is
`0` when the spectrum is empty, which happens for a Hermitian matrix only in dimension `0`. -/
noncomputable def lambdaMax {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  sSup (spectrum ℝ A)

/-- The smallest eigenvalue of a matrix with real spectrum: the infimum of its real spectrum. It is
`0` when the spectrum is empty, which happens for a Hermitian matrix only in dimension `0`. -/
noncomputable def lambdaMin {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  sInf (spectrum ℝ A)

-- END SHARED DEFINITIONS: eigenvalues

/-- The relative entropy of positive definite matrices, `D(A; H) = tr (A (log A - log H) - (A - H))`
(Tropp 2015, Definition 8.1.2). The trace is real. -/
noncomputable def relativeEntropy {n : Type*} [Fintype n] [DecidableEq n] (A H : Matrix n n ℂ) :
    ℝ :=
  (trace (A * (cfc Real.log A - cfc Real.log H) - (A - H))).re

-- BEGIN SHARED DEFINITIONS: expectation

/-- The expectation of a random matrix, entry by entry. -/
noncomputable def expect {Ω 𝕜 m n : Type*} [RCLike 𝕜] [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j => ∫ ω, X ω i j ∂μ

-- END SHARED DEFINITIONS: expectation

-- BEGIN SHARED DEFINITIONS: restriction

open Classical in
/-- The matrix `M` with the rows and the columns outside `S` replaced by zero. -/
noncomputable def restrict {𝕜 n : Type*} [Zero 𝕜] (S : Finset n) (M : Matrix n n 𝕜) :
    Matrix n n 𝕜 :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then M i j else 0

-- END SHARED DEFINITIONS: restriction

end MatrixConcentration
