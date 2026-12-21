module

public import MatrixConcentration.Lieb.OperatorJensen

/-!
# The matrix perspective transformation

For positive definite matrices `A` and `H`, the matrix perspective of a function `f` on the positive
real line is `Ψ_f(A; H) = A^{1/2} f(A^{-1/2} H A^{-1/2}) A^{1/2}`. If `f` is operator convex, then
the perspective is jointly convex in the semidefinite order.

## Main statements

* `matrixPerspective`: the definition (Tropp 2015, Definition 8.6.1).
* `matrixPerspective_eq_of_commute`: `Ψ_f(A; H) = A f(H A⁻¹)` for commuting `A` and `H`
  (Tropp 2015, equation (8.6.1)).
* `OperatorConvexOn.matrixPerspective_le`: the perspective of an operator convex function is
  operator convex (Tropp 2015, Theorem 8.6.2; Effros, Ebadian, Nikoufar and Eshaghi Gordji).
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **matrix perspective** `Ψ_f(A; H) = A^{1/2} f(A^{-1/2} H A^{-1/2}) A^{1/2}` of a function
`f` at the positive definite matrices `A` and `H` (Tropp 2015, Definition 8.6.1). -/
noncomputable def matrixPerspective (f : ℝ → ℝ) (A H : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt A * cfc f ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹) * CFC.sqrt A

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

/-- The spectrum of a positive definite matrix is contained in the positive real line. -/
lemma spectrum_subset_Ioi {A : Matrix n n ℂ} (hA : A.PosDef) : spectrum ℝ A ⊆ Ioi 0 :=
  fun _ hx => hA.pos_of_mem_spectrum hx

/-- For commuting positive definite matrices `A` and `H`, the matrix perspective is
`Ψ_f(A; H) = A f(H A⁻¹)` (Tropp 2015, equation (8.6.1)). -/
theorem matrixPerspective_eq_of_commute (f : ℝ → ℝ) {A H : Matrix n n ℂ} (hA : A.PosDef)
    (h : Commute A H) : matrixPerspective f A H = A * cfc f (H * A⁻¹) := by
  have hdet := isUnit_det_sqrt hA
  have hSH : Commute (CFC.sqrt A) H := by
    rw [CFC.sqrt_eq_cfc]
    exact h.cfc_nnreal _
  have hSiH : Commute (CFC.sqrt A)⁻¹ H := by
    rw [Commute, SemiconjBy]
    calc (CFC.sqrt A)⁻¹ * H = (CFC.sqrt A)⁻¹ * (H * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * H) * (CFC.sqrt A)⁻¹ := by rw [hSH.eq]
      _ = H * (CFC.sqrt A)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hinv : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
    rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hA]
  have harg : (CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹ = H * A⁻¹ := by
    rw [hSiH.eq, Matrix.mul_assoc, hinv]
  have hSA : Commute (CFC.sqrt A) A := by
    nth_rw 2 [← sqrt_mul_sqrt hA]
    exact (Commute.refl _).mul_right (Commute.refl _)
  have hSAi : Commute (CFC.sqrt A) A⁻¹ := by
    rw [← hinv]
    have hSi : Commute (CFC.sqrt A) (CFC.sqrt A)⁻¹ := by
      rw [Commute, SemiconjBy, mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet]
    exact hSi.mul_right hSi
  have hcomm : Commute (cfc f (H * A⁻¹)) (CFC.sqrt A) :=
    ((hSH.mul_right hSAi).symm).cfc_real f
  rw [matrixPerspective, harg, Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, sqrt_mul_sqrt hA]

/-- **The matrix perspective is operator convex** (Tropp 2015, Theorem 8.6.2): if `f` is operator
convex on the positive real line, then for positive definite matrices `A₁, A₂, H₁, H₂` and
`τ ∈ [0, 1]`,
`Ψ_f(τ A₁ + (1 - τ) A₂; τ H₁ + (1 - τ) H₂) ≤ τ Ψ_f(A₁; H₁) + (1 - τ) Ψ_f(A₂; H₂)`. -/
theorem OperatorConvexOn.matrixPerspective_le {f : ℝ → ℝ} (hf : OperatorConvexOn (Ioi 0) f)
    {A₁ A₂ H₁ H₂ : Matrix n n ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hH₁ : H₁.PosDef)
    (hH₂ : H₂.PosDef) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    matrixPerspective f (τ • A₁ + (1 - τ) • A₂) (τ • H₁ + (1 - τ) • H₂) ≤
      τ • matrixPerspective f A₁ H₁ + (1 - τ) • matrixPerspective f A₂ H₂ := by
  have hA : (τ • A₁ + (1 - τ) • A₂).PosDef :=
    convex_setOf_posDef hA₁ hA₂ h0 (sub_nonneg.2 h1) (add_sub_cancel τ 1)
  set A := τ • A₁ + (1 - τ) • A₂ with hAdef
  set S := CFC.sqrt A with hS
  set S₁ := CFC.sqrt A₁ with hS₁
  set S₂ := CFC.sqrt A₂ with hS₂
  have hSH : Sᴴ = S := isHermitian_sqrt A
  have hSiH : (S⁻¹)ᴴ = S⁻¹ := (isHermitian_sqrt A).inv
  have hS₁H : S₁ᴴ = S₁ := isHermitian_sqrt A₁
  have hS₂H : S₂ᴴ = S₂ := isHermitian_sqrt A₂
  have hdet : IsUnit S.det := isUnit_det_sqrt hA
  have hdet₁ : IsUnit S₁.det := isUnit_det_sqrt hA₁
  have hdet₂ : IsUnit S₂.det := isUnit_det_sqrt hA₂
  have h1' : 0 ≤ 1 - τ := sub_nonneg.2 h1
  -- The matrix interpolation parameters.
  set K₁ := √τ • (S₁ * S⁻¹) with hK₁
  set K₂ := √(1 - τ) • (S₂ * S⁻¹) with hK₂
  -- The compression of a matrix `X` by an interpolation parameter.
  have hconj : ∀ {t : ℝ} (_ : 0 ≤ t) {R : Matrix n n ℂ} (_ : Rᴴ = R) (X : Matrix n n ℂ),
      (√t • (R * S⁻¹))ᴴ * X * (√t • (R * S⁻¹)) = t • (S⁻¹ * (R * X * R) * S⁻¹) := by
    intro t ht R hR X
    rw [conjTranspose_smul, conjTranspose_mul, hR, hSiH, star_trivial, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt ht]
    simp only [Matrix.mul_assoc]
  have hK : K₁ᴴ * K₁ + K₂ᴴ * K₂ = 1 := by
    have e₁ := hconj h0 hS₁H 1
    have e₂ := hconj h1' hS₂H 1
    rw [Matrix.mul_one, Matrix.mul_one] at e₁ e₂
    have hAS : S⁻¹ * A * S⁻¹ = 1 := by
      rw [← sqrt_mul_sqrt hA, ← hS, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul,
        mul_nonsing_inv _ hdet]
    rw [hK₁, hK₂, e₁, e₂, sqrt_mul_sqrt hA₁, sqrt_mul_sqrt hA₂, ← hAS, hAdef, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have hcancel : ∀ {R : Matrix n n ℂ} (_ : IsUnit R.det) (X : Matrix n n ℂ),
      R * (R⁻¹ * X * R⁻¹) * R = X := by
    intro R hR X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hR, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hR, Matrix.mul_one]
  have harg : S⁻¹ * (τ • H₁ + (1 - τ) • H₂) * S⁻¹ =
      K₁ᴴ * (S₁⁻¹ * H₁ * S₁⁻¹) * K₁ + K₂ᴴ * (S₂⁻¹ * H₂ * S₂⁻¹) * K₂ := by
    rw [hK₁, hK₂, hconj h0 hS₁H, hconj h1' hS₂H, hcancel hdet₁, hcancel hdet₂, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  have hP₁ := posDef_sqrt_inv_conj hA₁ hH₁
  have hP₂ := posDef_sqrt_inv_conj hA₂ hH₂
  have hJ := hf.jensen hP₁.1 hP₂.1 (spectrum_subset_Ioi hP₁) (spectrum_subset_Ioi hP₂) hK
  rw [← hS₁, ← hS₂, ← harg, Matrix.le_iff] at hJ
  have hJ' := hJ.conjTranspose_mul_mul_same S
  have hcancel' : ∀ X : Matrix n n ℂ, S * (S⁻¹ * X * S⁻¹) * S = X := hcancel hdet
  rw [Matrix.le_iff]
  convert hJ' using 1
  rw [hSH, Matrix.mul_sub, Matrix.sub_mul, hK₁, hK₂, hconj h0 hS₁H, hconj h1' hS₂H, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    hcancel', hcancel']
  rfl

end MatrixConcentration
