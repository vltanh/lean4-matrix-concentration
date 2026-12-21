module

public import MatrixConcentration.Defs

/-! # The matrix relative entropy -/

@[expose] public section

namespace MatrixConcentration

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The matrix relative entropy is nonnegative** (Tropp 2015, Proposition 8.1.3; Klein's
inequality). -/
theorem relativeEntropy_nonneg {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) :
    0 ≤ relativeEntropy A H := by
  sorry

/-- **The matrix relative entropy is jointly convex** (Tropp 2015, Theorem 8.1.4; Lindblad). -/
theorem convexOn_relativeEntropy :
    ConvexOn ℝ {P : Matrix n n ℂ × Matrix n n ℂ | P.1.PosDef ∧ P.2.PosDef}
      (fun P => relativeEntropy P.1 P.2) := by
  sorry

end MatrixConcentration
