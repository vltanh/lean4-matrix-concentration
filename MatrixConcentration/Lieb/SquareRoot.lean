module

public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus

/-!
# The square root of a positive definite matrix

The square root `A^{1/2}` of a positive definite matrix `A` is Hermitian and invertible, and
`A^{-1/2} H A^{-1/2}` is positive definite for a positive definite matrix `H`.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The square root of a matrix is Hermitian. -/
lemma isHermitian_sqrt (A : Matrix n n ℂ) : (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

/-- The square root of a positive definite matrix is invertible. -/
lemma isUnit_det_sqrt {A : Matrix n n ℂ} (hA : A.PosDef) : IsUnit (CFC.sqrt A).det :=
  (isUnit_iff_isUnit_det _).1 hA.isStrictlyPositive.isUnit_cfcSqrt

/-- The square root of a positive definite matrix squares to the matrix. -/
lemma sqrt_mul_sqrt {A : Matrix n n ℂ} (hA : A.PosDef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

/-- The conjugate `A^{-1/2} H A^{-1/2}` of a positive definite matrix `H` is positive definite. -/
lemma posDef_sqrt_inv_conj {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) :
    ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).PosDef := by
  have hunit : IsUnit (CFC.sqrt A)⁻¹ :=
    (isUnit_nonsing_inv_iff).2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_sqrt hA))
  have hherm : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ := (isHermitian_sqrt A).inv
  have h := hH.conjTranspose_mul_mul_same (B := (CFC.sqrt A)⁻¹)
    (mulVec_injective_of_isUnit hunit)
  rwa [hherm] at h

end MatrixConcentration
