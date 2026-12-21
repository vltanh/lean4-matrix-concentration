module

public import MatrixConcentration.ForMathlib.LiebSemidefiniteOrder
public import MatrixConcentration.Lieb.OperatorConvex
public import MatrixConcentration.Lieb.SquareRoot

/-!
# The inverse is operator convex, and the negative inverse is operator monotone

For every `u ≥ 0`, the function `a ↦ -(a + u)⁻¹` is operator monotone and the function
`a ↦ (a + u)⁻¹` is operator convex on the positive real line. The monotonicity follows from two
conjugations by the square root of `H + u I`, and the convexity from the characterization of the
positive semidefinite block matrices by Schur complements.

## Main statements

* `neg_inv_add_smul_one_le`, `operatorMonotoneOn_neg_inv`: Tropp 2015, Proposition 8.4.3, for
  matrices and as a statement on the function.
* `schur_complement`: Tropp 2015, Fact 8.4.7.
* `inv_operator_convex`, `operatorConvexOn_inv`: Tropp 2015, Proposition 8.4.6, for matrices and as
  a statement on the function.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Monotonicity -/

/-- **The inverse reverses the semidefinite order** on the positive definite matrices: if `A ≤ H`,
then `H^{-1/2} A H^{-1/2} ≤ I`, so its inverse `H^{1/2} A⁻¹ H^{1/2}` is at least `I`, and
`H⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_le {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) (h : A ≤ H) :
    H⁻¹ ≤ A⁻¹ := by
  set S := CFC.sqrt H with hS
  have hdet : IsUnit S.det := isUnit_det_sqrt hH
  have hSi : (S⁻¹)ᴴ = S⁻¹ := (isHermitian_sqrt H).inv
  have hSS : S⁻¹ * S⁻¹ = H⁻¹ := by rw [← Matrix.mul_inv_rev, sqrt_mul_sqrt hH]
  -- the conjugation of `A ≤ H` by `H^{-1/2}`
  have h1 : S⁻¹ * A * S⁻¹ ≤ 1 := by
    have h2 := conjTranspose_mul_mul_mono h S⁻¹
    rwa [hSi, ← sqrt_mul_sqrt hH, ← hS, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet,
      Matrix.one_mul, mul_nonsing_inv _ hdet] at h2
  have h3 : 1 ≤ S * A⁻¹ * S := by
    have h4 := (posDef_sqrt_inv_conj hH hA).one_le_inv h1
    rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hdet,
      ← Matrix.mul_assoc] at h4
  -- the conjugation of `I ≤ H^{1/2} A⁻¹ H^{1/2}` by `H^{-1/2}`
  have h5 := conjTranspose_mul_mul_mono h3 S⁻¹
  rwa [hSi, Matrix.mul_one, hSS, Matrix.mul_assoc S A⁻¹ S, ← Matrix.mul_assoc S⁻¹ S,
    nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdet,
    Matrix.mul_one] at h5

/-- **The negative inverse is operator monotone** (Tropp 2015, Proposition 8.4.3): for positive
definite matrices `A ≤ H` and `u ≥ 0`, `-(A + u I)⁻¹ ≤ -(H + u I)⁻¹`. -/
theorem neg_inv_add_smul_one_le {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) (h : A ≤ H)
    {u : ℝ} (hu : 0 ≤ u) :
    -(A + u • (1 : Matrix n n ℂ))⁻¹ ≤ -(H + u • (1 : Matrix n n ℂ))⁻¹ :=
  neg_le_neg (inv_le_inv_of_le (hA.add_smul_one hu) (hH.add_smul_one hu) (add_le_add_left h _))

/-- The function `a ↦ -(a + u)⁻¹` is operator monotone on the positive real line for every `u ≥ 0`
(Tropp 2015, Proposition 8.4.3). -/
theorem operatorMonotoneOn_neg_inv {u : ℝ} (hu : 0 ≤ u) :
    OperatorMonotoneOn (Ioi 0) fun a => -(a + u)⁻¹ := by
  intro d A H hA hH hAI hHI h
  have hA' := posDef_of_spectrum_subset hA hAI
  have hH' := posDef_of_spectrum_subset hH hHI
  rw [cfc_neg, cfc_neg, ← hA'.inv_add_smul_one hu, ← hH'.inv_add_smul_one hu]
  exact neg_inv_add_smul_one_le hA' hH' h hu

/-! ### Convexity -/

/-- **Schur complements** (Tropp 2015, Fact 8.4.7): for a positive definite matrix `T`, the block
matrix `[T, B; Bᴴ, M]` is positive semidefinite if and only if `Bᴴ T⁻¹ B ≤ M`. The conjugation by
the invertible matrix `[1, -T⁻¹ B; 0, 1]` turns the block matrix into the block diagonal matrix of
`T` and `M - Bᴴ T⁻¹ B`. -/
theorem schur_complement {T : Matrix m m ℂ} (hT : T.PosDef) (B : Matrix m n ℂ)
    (M : Matrix n n ℂ) : 0 ≤ fromBlocks T B Bᴴ M ↔ Bᴴ * T⁻¹ * B ≤ M := by
  have hdet : IsUnit T.det := (isUnit_iff_isUnit_det T).1 hT.isUnit
  have hTi : (T⁻¹)ᴴ = T⁻¹ := hT.inv.1
  have hU : IsUnit (fromBlocks 1 (-(T⁻¹ * B)) 0 1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) :=
    isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, isUnit_one⟩
  -- block Gaussian elimination
  have helim : star (fromBlocks 1 (-(T⁻¹ * B)) 0 1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) *
      fromBlocks T B Bᴴ M * fromBlocks 1 (-(T⁻¹ * B)) 0 1 =
        fromBlocks T 0 0 (M - Bᴴ * T⁻¹ * B) := by
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg, conjTranspose_mul, hTi,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc, nonsing_inv_mul _ hdet, ← Matrix.mul_assoc T T⁻¹ B,
      mul_nonsing_inv _ hdet, neg_add_cancel, Matrix.zero_mul, neg_zero, zero_add]
    congr 1
    abel
  rw [nonneg_iff_posSemidef, ← hU.posSemidef_star_left_conjugate_iff, helim,
    posSemidef_fromBlocks_diagonal_iff, Matrix.le_iff]
  exact and_iff_right hT.posSemidef

/-- **The inverse is operator convex** (Tropp 2015, Proposition 8.4.6): for positive definite
matrices `A` and `H`, `u ≥ 0` and `τ ∈ [0, 1]`,
`(τ A + (1 - τ) H + u I)⁻¹ ≤ τ (A + u I)⁻¹ + (1 - τ) (H + u I)⁻¹`. The block matrices
`[T, 1; 1, T⁻¹]` of `T = A + u I` and of `T = H + u I` are positive semidefinite, and so is their
average, whose Schur complement is the assertion. -/
theorem inv_operator_convex {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) {u : ℝ}
    (hu : 0 ≤ u) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (τ • A + (1 - τ) • H + u • (1 : Matrix n n ℂ))⁻¹ ≤
      τ • (A + u • (1 : Matrix n n ℂ))⁻¹ + (1 - τ) • (H + u • (1 : Matrix n n ℂ))⁻¹ := by
  have hblock : ∀ {T : Matrix n n ℂ}, T.PosDef → 0 ≤ fromBlocks T 1 1ᴴ T⁻¹ := fun {T} hT =>
    (schur_complement hT 1 T⁻¹).2 (by simp)
  have hcomb : (τ • A + (1 - τ) • H + u • (1 : Matrix n n ℂ)).PosDef :=
    (convex_setOf_posDef hA hH h0 (sub_nonneg.2 h1) (add_sub_cancel τ 1)).add_smul_one hu
  have hone : ∀ X : Matrix n n ℂ, τ • X + (1 - τ) • X = X := fun X => by
    rw [← add_smul, add_sub_cancel, one_smul]
  have h : 0 ≤ τ • fromBlocks (A + u • (1 : Matrix n n ℂ)) 1 1ᴴ (A + u • (1 : Matrix n n ℂ))⁻¹ +
      (1 - τ) • fromBlocks (H + u • (1 : Matrix n n ℂ)) 1 1ᴴ (H + u • (1 : Matrix n n ℂ))⁻¹ :=
    (((hblock (hA.add_smul_one hu)).posSemidef.smul h0).add
      ((hblock (hH.add_smul_one hu)).posSemidef.smul (sub_nonneg.2 h1))).nonneg
  have htop : τ • (A + u • (1 : Matrix n n ℂ)) + (1 - τ) • (H + u • (1 : Matrix n n ℂ)) =
      τ • A + (1 - τ) • H + u • (1 : Matrix n n ℂ) := by
    nth_rw 3 [← hone (u • (1 : Matrix n n ℂ))]
    rw [smul_add, smul_add]
    abel
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, htop, hone, hone] at h
  simpa using (schur_complement hcomb 1 _).1 h

/-- The function `a ↦ (a + u)⁻¹` is operator convex on the positive real line for every `u ≥ 0`
(Tropp 2015, Proposition 8.4.6). -/
theorem operatorConvexOn_inv {u : ℝ} (hu : 0 ≤ u) :
    OperatorConvexOn (Ioi 0) fun a => (a + u)⁻¹ := by
  intro d A H hA hH hAI hHI τ h0 h1
  have hA' := posDef_of_spectrum_subset hA hAI
  have hH' := posDef_of_spectrum_subset hH hHI
  rw [← hA'.inv_add_smul_one hu, ← hH'.inv_add_smul_one hu, ← (convex_setOf_posDef hA' hH' h0
    (sub_nonneg.2 h1) (add_sub_cancel τ 1)).inv_add_smul_one hu]
  exact inv_operator_convex hA' hH' hu h0 h1

end MatrixConcentration
