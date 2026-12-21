module

public import MatrixConcentration.Lieb.RelativeEntropy

/-! # Lieb's concavity theorem for the trace exponential -/

@[expose] public section

namespace MatrixConcentration

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lieb's theorem** (Lieb 1973, Theorem 6; Tropp 2015, Theorem 8.1.1): for a fixed Hermitian
matrix `H`, the map `A ↦ tr exp (H + log A)` is concave on the positive definite matrices. -/
theorem lieb {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      (fun A => (trace (cfc Real.exp (H + cfc Real.log A))).re) := by
  sorry

end MatrixConcentration
