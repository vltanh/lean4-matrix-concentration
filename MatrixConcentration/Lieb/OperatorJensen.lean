module

public import MatrixConcentration.Lieb.OperatorConvex
public import MatrixConcentration.ForMathlib.LiebUnitaryCompletion

/-!
# The operator Jensen inequality

An operator convex function satisfies `f(K₁ᴴ A₁ K₁ + K₂ᴴ A₂ K₂) ≤ K₁ᴴ f(A₁) K₁ + K₂ᴴ f(A₂) K₂` for
every decomposition of the identity `K₁ᴴ K₁ + K₂ᴴ K₂ = 1` (Tropp 2015, Theorem 8.5.2; Hansen and
Pedersen 2003). The matrix convex combination is the `(1, 1)` block of a unitary conjugate of the
block diagonal matrix of `A₁` and `A₂`, and the restriction to the diagonal blocks is an average of
two unitary conjugations.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
* F. Hansen and G. K. Pedersen, *Jensen's operator inequality*, Bulletin of the London Mathematical
  Society 35 (2003), 553-564.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder

variable {m₁ m₂ m n p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

omit [DecidableEq m₁] [DecidableEq m₂] [Fintype n] [DecidableEq n] in
/-- A matrix convex combination as the compression of a block diagonal matrix. -/
lemma conjTranspose_fromRows_mul_fromBlocks_mul (K₁ : Matrix m₁ n ℂ) (K₂ : Matrix m₂ n ℂ)
    (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ) :
    (fromRows K₁ K₂)ᴴ * fromBlocks A₁ 0 0 A₂ * fromRows K₁ K₂ =
      K₁ᴴ * A₁ * K₁ + K₂ᴴ * A₂ * K₂ := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add]

/-- The unitary matrix `diag(1, -1)` in block form. -/
def signBlock (n p : Type*) [DecidableEq n] [DecidableEq p] : Matrix (n ⊕ p) (n ⊕ p) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The matrix `diag(1, -1)` is unitary. -/
lemma signBlock_mul_conjTranspose : signBlock n p * (signBlock n p)ᴴ = 1 := by
  simp [signBlock, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- The matrix `diag(1, -1)` is unitary. -/
lemma conjTranspose_mul_signBlock : (signBlock n p)ᴴ * signBlock n p = 1 := by
  simp [signBlock, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- The restriction of a block matrix to its diagonal blocks is the average of the matrix and its
conjugate by `diag(1, -1)` (Tropp 2015, equation (8.5.6)). -/
lemma average_conj_signBlock (T : Matrix (n ⊕ p) (n ⊕ p) ℂ) :
    (1 / 2 : ℝ) • T + (1 - 1 / 2 : ℝ) • ((signBlock n p)ᴴ * T * signBlock n p) =
      fromBlocks T.toBlocks₁₁ 0 0 T.toBlocks₂₂ := by
  have h : (signBlock n p)ᴴ * T * signBlock n p =
      fromBlocks T.toBlocks₁₁ (-T.toBlocks₁₂) (-T.toBlocks₂₁) T.toBlocks₂₂ := by
    nth_rw 1 [← fromBlocks_toBlocks T]
    simp [signBlock, fromBlocks_conjTranspose, fromBlocks_multiply]
  rw [h]
  nth_rw 1 [← fromBlocks_toBlocks T]
  rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← add_smul, ← add_smul]
  norm_num

/-- The spectrum of a unitary conjugate of a matrix, possibly between two index types, is contained
in the spectrum of the matrix. -/
lemma spectrum_conjTranspose_mul_mul_subset (A : Matrix m m ℂ)
    {U : Matrix m n ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    spectrum ℝ (Uᴴ * A * U) ⊆ spectrum ℝ A :=
  AlgHom.spectrum_apply_subset (AlgHom.ofLinearMap
    { toFun := fun X => Uᴴ * X * U
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (by simp [hU'])
    (fun X Y => by
      have h : Uᴴ * (X * Y) * U = Uᴴ * X * (U * Uᴴ) * Y * U := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ X Y]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc] using h) :
    Matrix m m ℂ →ₐ[ℝ] Matrix n n ℂ) A

/-- The spectrum of a block diagonal matrix is contained in every set that contains the spectra of
the two blocks. -/
lemma spectrum_fromBlocks_diagonal_subset {I : Set ℝ} {A₁ : Matrix m₁ m₁ ℂ}
    {A₂ : Matrix m₂ m₂ ℂ} (h₁ : spectrum ℝ A₁ ⊆ I) (h₂ : spectrum ℝ A₂ ⊆ I) :
    spectrum ℝ (fromBlocks A₁ 0 0 A₂) ⊆ I := by
  intro x hx
  by_contra hxI
  refine hx ?_
  have hu₁ : IsUnit (algebraMap ℝ (Matrix m₁ m₁ ℂ) x - A₁) := by
    by_contra h
    exact hxI (h₁ h)
  have hu₂ : IsUnit (algebraMap ℝ (Matrix m₂ m₂ ℂ) x - A₂) := by
    by_contra h
    exact hxI (h₂ h)
  have h : algebraMap ℝ (Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ) x - fromBlocks A₁ 0 0 A₂ =
      fromBlocks (algebraMap ℝ (Matrix m₁ m₁ ℂ) x - A₁) 0 0
        (algebraMap ℝ (Matrix m₂ m₂ ℂ) x - A₂) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero, add_zero]
  rw [spectrum.mem_resolventSet_iff, h]
  exact isUnit_fromBlocks_zero₂₁.2 ⟨hu₁, hu₂⟩

/-- An operator convex function satisfies `f(T₁₁) ≤ f(T)₁₁` for the `(1, 1)` block of a Hermitian
block matrix `T` with spectrum in `I`: the second idea of the proof of the operator Jensen
inequality (Tropp 2015, Theorem 8.5.2). -/
theorem OperatorConvexOn.cfc_toBlocks₁₁_le {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn I f)
    {T : Matrix (n ⊕ p) (n ⊕ p) ℂ} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I) :
    cfc f T.toBlocks₁₁ ≤ (cfc f T).toBlocks₁₁ := by
  have hU := signBlock_mul_conjTranspose (n := n) (p := p)
  have hU' := conjTranspose_mul_signBlock (n := n) (p := p)
  have h := hf.le hT (isHermitian_conjTranspose_mul_mul (signBlock n p) hT) hTI
    ((spectrum_conjTranspose_mul_mul_subset T hU hU').trans hTI) (τ := 1 / 2) (by norm_num)
    (by norm_num)
  have h₁₁ : T.toBlocks₁₁.IsHermitian := hT.submatrix Sum.inl
  have h₂₂ : T.toBlocks₂₂.IsHermitian := hT.submatrix Sum.inr
  rw [average_conj_signBlock, cfc_conjTranspose_mul_mul hT hU hU', average_conj_signBlock,
    cfc_fromBlocks_diagonal h₁₁ h₂₂, Matrix.le_iff] at h
  rw [Matrix.le_iff]
  exact h.submatrix Sum.inl

/-- **Operator Jensen inequality** (Tropp 2015, Theorem 8.5.2): if `f` is operator convex on `I`,
`A₁` and `A₂` are Hermitian with spectrum in `I`, and `K₁ᴴ K₁ + K₂ᴴ K₂ = 1`, then
`f(K₁ᴴ A₁ K₁ + K₂ᴴ A₂ K₂) ≤ K₁ᴴ f(A₁) K₁ + K₂ᴴ f(A₂) K₂` in the semidefinite order. -/
theorem OperatorConvexOn.jensen {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn I f)
    {A₁ : Matrix m₁ m₁ ℂ} {A₂ : Matrix m₂ m₂ ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hA₁I : spectrum ℝ A₁ ⊆ I) (hA₂I : spectrum ℝ A₂ ⊆ I) {K₁ : Matrix m₁ n ℂ}
    {K₂ : Matrix m₂ n ℂ} (hK : K₁ᴴ * K₁ + K₂ᴴ * K₂ = 1) :
    cfc f (K₁ᴴ * A₁ * K₁ + K₂ᴴ * A₂ * K₂) ≤ K₁ᴴ * cfc f A₁ * K₁ + K₂ᴴ * cfc f A₂ * K₂ := by
  have hKK : (fromRows K₁ K₂)ᴴ * fromRows K₁ K₂ = 1 := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hK]
  obtain ⟨r, L, hQ', hQ⟩ := exists_unitary_fromCols hKK
  set K := fromRows K₁ K₂ with hKdef
  have hA : (fromBlocks A₁ 0 0 A₂).IsHermitian := hA₁.fromBlocks (by simp) hA₂
  have hAI : spectrum ℝ (fromBlocks A₁ 0 0 A₂) ⊆ I :=
    spectrum_fromBlocks_diagonal_subset hA₁I hA₂I
  have hblock : ∀ X : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ,
      ((fromCols K L)ᴴ * X * fromCols K L).toBlocks₁₁ = Kᴴ * X * K := fun X => by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
      toBlocks_fromBlocks₁₁]
  have h := hf.cfc_toBlocks₁₁_le (isHermitian_conjTranspose_mul_mul (fromCols K L) hA)
    ((spectrum_conjTranspose_mul_mul_subset _ hQ hQ').trans hAI)
  rw [cfc_conjTranspose_mul_mul hA hQ hQ', hblock, hblock, cfc_fromBlocks_diagonal hA₁ hA₂,
    conjTranspose_fromRows_mul_fromBlocks_mul, conjTranspose_fromRows_mul_fromBlocks_mul] at h
  exact h

end MatrixConcentration
