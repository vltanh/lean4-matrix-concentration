module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-!
# The functional calculus of Hermitian matrices under algebraic operations

The spectrum of a matrix is finite, so the functional calculus of a Hermitian matrix is a
polynomial in the matrix, and one polynomial serves for two matrices. This gives the behaviour of
`cfc f` under intertwining, unitary conjugation, transposition, block diagonal matrices, reindexing
and Kronecker products with the identity.

## Main statements

* `Matrix.cfc_mul_eq_mul_cfc`: if `A * X = X * B` then `cfc f A * X = X * cfc f B`.
* `Matrix.cfc_conjTranspose_mul_mul`: `cfc f (Uᴴ * A * U) = Uᴴ * cfc f A * U` for unitary `U`.
* `Matrix.IsHermitian.cfc_eq_sum_smul`: `cfc f A = ∑ k, f (λ k) • u k * (u k)ᴴ` for the eigenvalues
  `λ` and an orthonormal basis `u` of eigenvectors of `A`.
* `Matrix.PosDef.inv_eq_cfc`: the inverse of a positive definite matrix as a function of the matrix.
* `Matrix.cfc_fromBlocks_diagonal`: `cfc f` acts on a block diagonal matrix block by block.
* `Matrix.cfc_transpose`: `cfc f Aᵀ = (cfc f A)ᵀ`.
* `Matrix.PosDef.cfc_log_kronecker`: `log (A ⊗ H) = log A ⊗ 1 + 1 ⊗ log H` for positive definite
  matrices `A` and `H`.
* `Matrix.trace_cfc_mul_cfc`: the trace of `f(A) g(H)` in terms of the eigenvalues and the squared
  inner products of the eigenvectors.
-/

@[expose] public section

namespace Matrix

open Polynomial
open scoped ComplexOrder Kronecker

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Every function is continuous on the real spectrum of a matrix, which is finite. -/
lemma continuousOn_spectrum_real (A : Matrix n n 𝕜) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- The functional calculus of two Hermitian matrices is given by one real polynomial. -/
lemma exists_polynomial_cfc_eq {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f : ℝ → ℝ) :
    ∃ p : ℝ[X], cfc f A = aeval A p ∧ cfc f B = aeval B p := by
  have hfin : Finite (spectrum ℝ A ∪ spectrum ℝ B : Set ℝ) :=
    (A.finite_real_spectrum.union B.finite_real_spectrum).to_subtype
  obtain ⟨p, hp⟩ := (Polynomial.exists_eval_eq_iff
    (fun x : (spectrum ℝ A ∪ spectrum ℝ B : Set ℝ) => (x : ℝ)) (fun x => f x)).2
    (fun i j hij => by simp only [hij])
  refine ⟨p, ?_, ?_⟩
  · rw [← cfc_polynomial p A hA.isSelfAdjoint]
    exact cfc_congr fun x hx => (hp ⟨x, .inl hx⟩).symm
  · rw [← cfc_polynomial p B hB.isSelfAdjoint]
    exact cfc_congr fun x hx => (hp ⟨x, .inr hx⟩).symm

/-- Polynomials preserve intertwining relations. -/
lemma aeval_mul_eq_mul_aeval {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} {X : Matrix m n 𝕜}
    (h : A * X = X * B) (p : ℝ[X]) : aeval A p * X = X * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial k a =>
    have hk : A ^ k * X = X * B ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hk]

/-- The functional calculus preserves intertwining relations between Hermitian matrices. -/
theorem cfc_mul_eq_mul_cfc {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {X : Matrix m n 𝕜} (h : A * X = X * B) (f : ℝ → ℝ) :
    cfc f A * X = X * cfc f B := by
  obtain ⟨p, h₁, h₂⟩ := exists_polynomial_cfc_eq hA hB f
  rw [h₁, h₂, aeval_mul_eq_mul_aeval h]

/-- The functional calculus commutes with the conjugation by an `m × n` matrix `U` with
`U * Uᴴ = 1` and `Uᴴ * U = 1`, that is, by a unitary matrix, possibly between two index types. -/
theorem cfc_conjTranspose_mul_mul {A : Matrix m m 𝕜} (hA : A.IsHermitian) {U : Matrix m n 𝕜}
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (f : ℝ → ℝ) :
    cfc f (Uᴴ * A * U) = Uᴴ * cfc f A * U := by
  have h : A * U = U * (Uᴴ * A * U) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.mul_assoc Uᴴ (cfc f A) U, cfc_mul_eq_mul_cfc hA
    (isHermitian_conjTranspose_mul_mul U hA) h f, ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- The functional calculus acts on a block diagonal matrix block by block. -/
theorem cfc_fromBlocks_diagonal {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 D) = fromBlocks (cfc f A) 0 0 (cfc f D) := by
  have hAD : (fromBlocks A 0 0 D).IsHermitian := hA.fromBlocks (by simp) hD
  have h₁ := cfc_mul_eq_mul_cfc hAD hA (X := fromRows 1 0)
    (by simp [fromBlocks_mul_fromRows, fromRows_mul]) f
  have h₂ := cfc_mul_eq_mul_cfc hAD hD (X := fromRows 0 1)
    (by simp [fromBlocks_mul_fromRows, fromRows_mul]) f
  rw [← fromBlocks_toBlocks (cfc f (fromBlocks A 0 0 D)), fromBlocks_mul_fromRows, fromRows_mul,
    fromRows_ext_iff] at h₁ h₂
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
    Matrix.zero_mul] at h₁ h₂
  rw [← fromBlocks_toBlocks (cfc f (fromBlocks A 0 0 D)), h₁.1, h₁.2, h₂.1, h₂.2]

/-- Polynomials commute with the transposition. -/
lemma transpose_aeval (A : Matrix n n 𝕜) (p : ℝ[X]) :
    (aeval A p)ᵀ = aeval Aᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, transpose_add, hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      transpose_smul, transpose_pow]

/-- The functional calculus commutes with the transposition. -/
theorem cfc_transpose {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f Aᵀ = (cfc f A)ᵀ := by
  obtain ⟨p, h₁, h₂⟩ := exists_polynomial_cfc_eq hA hA.transpose f
  rw [h₁, h₂, transpose_aeval]

/-- The functional calculus commutes with reindexing. -/
theorem cfc_submatrix_equiv {A : Matrix n n 𝕜} (hA : A.IsHermitian) (e : m ≃ n) (f : ℝ → ℝ) :
    cfc f (A.submatrix e e) = (cfc f A).submatrix e e := by
  obtain ⟨p, h₁, h₂⟩ := exists_polynomial_cfc_eq hA (hA.submatrix e) f
  rw [h₁, h₂]
  exact aeval_algHom_apply (reindexAlgEquiv ℝ 𝕜 e.symm).toAlgHom A p

omit [Fintype n] [DecidableEq n] in
/-- The positive definite matrices form a convex set. -/
theorem convex_setOf_posDef : Convex ℝ {A : Matrix n n 𝕜 | A.PosDef} :=
  convex_iff_forall_pos.2 fun _ hA _ hB _ _ ha hb _ =>
    PosDef.add (PosDef.smul hA ha) (PosDef.smul hB hb)

/-- The functional calculus of a Hermitian matrix is Hermitian. -/
lemma isHermitian_cfc (f : ℝ → ℝ) (A : Matrix n n 𝕜) : (cfc f A).IsHermitian :=
  cfc_predicate f A

/-- The functional calculus of a Hermitian matrix is positive definite if the function is positive
on the spectrum. -/
lemma posDef_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ x ∈ spectrum ℝ A, 0 < f x) : (cfc f A).PosDef := by
  open scoped MatrixOrder in
  rw [← isStrictlyPositive_iff_posDef]
  exact (cfc_isStrictlyPositive_iff f A (continuousOn_spectrum_real A f) hA.isSelfAdjoint).2 hf

/-- The exponential of a Hermitian matrix is positive definite. -/
lemma posDef_cfc_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) : (cfc Real.exp A).PosDef :=
  posDef_cfc hA fun x _ => Real.exp_pos x

/-- The real spectrum of a positive definite matrix is positive. -/
lemma PosDef.pos_of_mem_spectrum {A : Matrix n n 𝕜} (hA : A.PosDef) {x : ℝ}
    (hx : x ∈ spectrum ℝ A) : 0 < x := by
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_pos i

/-- The logarithm of the exponential of a Hermitian matrix. -/
lemma cfc_log_cfc_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.log (cfc Real.exp A) = A := by
  rw [← cfc_comp Real.log Real.exp A hA.isSelfAdjoint
    ((A.finite_real_spectrum.image _).continuousOn _) (continuousOn_spectrum_real A _)]
  simpa [Function.comp_def] using cfc_id' ℝ A hA.isSelfAdjoint

/-- The exponential of the logarithm of a positive definite matrix. -/
lemma PosDef.cfc_exp_cfc_log {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.exp (cfc Real.log A) = A := by
  rw [← cfc_comp Real.exp Real.log A hA.1.isSelfAdjoint
    ((A.finite_real_spectrum.image _).continuousOn _) (continuousOn_spectrum_real A _)]
  conv_rhs => rw [← cfc_id' ℝ A hA.1.isSelfAdjoint]
  exact cfc_congr fun x hx => Real.exp_log (hA.pos_of_mem_spectrum hx)

/-- The inverse of a positive definite matrix as a function of the matrix. -/
lemma PosDef.inv_eq_cfc {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A⁻¹ = cfc (fun x : ℝ => x⁻¹) A := by
  have hcont := continuousOn_spectrum_real A
  refine inv_eq_right_inv ?_
  nth_rw 1 [← cfc_id' ℝ A hA.1.isSelfAdjoint]
  rw [← cfc_mul (fun x : ℝ => x) (fun x : ℝ => x⁻¹) A (hcont _) (hcont _),
    ← cfc_one ℝ A hA.1.isSelfAdjoint]
  exact cfc_congr fun x hx => mul_inv_cancel₀ (hA.pos_of_mem_spectrum hx).ne'

omit [Fintype n] in
/-- The matrix `A + u I` is positive definite for a positive definite matrix `A` and `u ≥ 0`. -/
lemma PosDef.add_smul_one {A : Matrix n n 𝕜} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (A + u • (1 : Matrix n n 𝕜)).PosDef :=
  hA.add_posSemidef (PosSemidef.one.smul hu)

/-- The matrix `(A + u I)⁻¹` as a function of the positive definite matrix `A`, for `u ≥ 0`. -/
lemma PosDef.inv_add_smul_one {A : Matrix n n 𝕜} (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (A + u • (1 : Matrix n n 𝕜))⁻¹ = cfc (fun a : ℝ => (a + u)⁻¹) A := by
  have hcont := continuousOn_spectrum_real A
  have h : A + u • (1 : Matrix n n 𝕜) = cfc (fun a : ℝ => a + u) A := by
    rw [cfc_add_const u (fun a => a) A (hcont _) hA.1.isSelfAdjoint,
      cfc_id' ℝ A hA.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  refine inv_eq_right_inv ?_
  rw [h, ← cfc_mul _ _ A (hcont _) (hcont _), ← cfc_one ℝ A hA.1.isSelfAdjoint]
  exact cfc_congr fun a ha => mul_inv_cancel₀
    (add_pos_of_pos_of_nonneg (hA.pos_of_mem_spectrum ha) hu).ne'

/-- The logarithm of the inverse of a positive definite matrix. -/
lemma PosDef.cfc_log_inv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.log A⁻¹ = -cfc Real.log A := by
  have hcont := continuousOn_spectrum_real A
  rw [hA.inv_eq_cfc, ← cfc_comp' Real.log (fun x : ℝ => x⁻¹) A
    ((A.finite_real_spectrum.image _).continuousOn _) (hcont _) hA.1.isSelfAdjoint,
    ← cfc_neg Real.log A]
  exact cfc_congr fun x _ => Real.log_inv x

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The Kronecker product of two Hermitian matrices is Hermitian. -/
lemma IsHermitian.kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- The functional calculus of a Kronecker product with the identity on the right. -/
theorem cfc_kronecker_one {A : Matrix m m 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (A ⊗ₖ (1 : Matrix n n 𝕜)) = cfc f A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hA1 : (A ⊗ₖ (1 : Matrix n n 𝕜)).IsHermitian := hA.kronecker isHermitian_one
  obtain ⟨p, h₁, h₂⟩ := exists_polynomial_cfc_eq hA hA1 f
  rw [h₁, h₂]
  clear h₁ h₂
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_kronecker, hp, hq]
  | monomial k a =>
    have hk : (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, Matrix.one_mul, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_kronecker, hk]

/-- The functional calculus of a Kronecker product with the identity on the left. -/
theorem cfc_one_kronecker {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f ((1 : Matrix m m 𝕜) ⊗ₖ A) = (1 : Matrix m m 𝕜) ⊗ₖ cfc f A := by
  have hA1 : ((1 : Matrix m m 𝕜) ⊗ₖ A).IsHermitian := isHermitian_one.kronecker hA
  obtain ⟨p, h₁, h₂⟩ := exists_polynomial_cfc_eq hA hA1 f
  rw [h₁, h₂]
  clear h₁ h₂
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, kronecker_add, hp, hq]
  | monomial k a =>
    have hk : ((1 : Matrix m m 𝕜) ⊗ₖ A) ^ k = (1 : Matrix m m 𝕜) ⊗ₖ (A ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, Matrix.one_mul, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      kronecker_smul, hk]

/-- The exponential of the functional calculus is the exponential of the matrix algebra. -/
lemma cfc_exp_eq_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  open scoped Matrix.Norms.Operator in
  exact @CFC.real_exp_eq_normedSpace_exp (Matrix n n 𝕜) _ _ _
    IsHermitian.instContinuousFunctionalCalculus A hA.isSelfAdjoint

/-- The exponential of a sum of two commuting Hermitian matrices. -/
lemma cfc_exp_add_of_commute {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : Commute A B) : cfc Real.exp (A + B) = cfc Real.exp A * cfc Real.exp B := by
  rw [cfc_exp_eq_exp hA, cfc_exp_eq_exp hB, cfc_exp_eq_exp (hA.add hB), exp_add_of_commute A B h]

/-- The exponential turns the Kronecker sum of two Hermitian matrices into a Kronecker product. -/
theorem cfc_exp_kronecker_add {M : Matrix m m 𝕜} {T : Matrix n n 𝕜} (hM : M.IsHermitian)
    (hT : T.IsHermitian) :
    cfc Real.exp (M ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ T) =
      cfc Real.exp M ⊗ₖ cfc Real.exp T := by
  have hM1 : (M ⊗ₖ (1 : Matrix n n 𝕜)).IsHermitian := hM.kronecker isHermitian_one
  have hT1 : ((1 : Matrix m m 𝕜) ⊗ₖ T).IsHermitian := isHermitian_one.kronecker hT
  have hcomm : Commute (M ⊗ₖ (1 : Matrix n n 𝕜)) ((1 : Matrix m m 𝕜) ⊗ₖ T) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [cfc_exp_add_of_commute hM1 hT1 hcomm, cfc_kronecker_one hM, cfc_one_kronecker hT,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **The logarithm of a Kronecker product** of two positive definite matrices is
`log A ⊗ 1 + 1 ⊗ log H`. -/
theorem PosDef.cfc_log_kronecker {A : Matrix m m 𝕜} {H : Matrix n n 𝕜} (hA : A.PosDef)
    (hH : H.PosDef) :
    cfc Real.log (A ⊗ₖ H) =
      cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log H := by
  have hM := isHermitian_cfc Real.log A
  have hT := isHermitian_cfc Real.log H
  have h := cfc_exp_kronecker_add hM hT
  rw [hA.cfc_exp_cfc_log, hH.cfc_exp_cfc_log] at h
  rw [← h, cfc_log_cfc_exp ((hM.kronecker isHermitian_one).add (isHermitian_one.kronecker hT))]

/-- The functional calculus of a Hermitian matrix in terms of its eigenvalues `λ` and an orthonormal
basis `u` of eigenvectors: `f(A) = ∑ k, f(λ k) u k (u k)ᴴ`. -/
theorem IsHermitian.cfc_eq_sum_smul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ k, f (hA.eigenvalues k) •
      vecMulVec (hA.eigenvectorBasis k) (star (hA.eigenvectorBasis k).ofLp) := by
  ext i j
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, star_apply, IsHermitian.eigenvectorUnitary_apply,
    IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, vecMulVec_apply,
    RCLike.real_smul_eq_coe_mul, Pi.star_apply, Function.comp_apply, Function.comp_apply]
  ring

/-- The trace of the product `f(A) g(H)` for two Hermitian matrices, in terms of their eigenvalues
`λ`, `μ` and eigenvectors `u`, `v`: it is `∑ j, ∑ k, f(λ j) g(μ k) |⟪u j, v k⟫|²`. -/
theorem trace_cfc_mul_cfc {A H : Matrix n n 𝕜} (hA : A.IsHermitian) (hH : H.IsHermitian)
    (f g : ℝ → ℝ) :
    trace (cfc f A * cfc g H) = ((∑ j, ∑ k, f (hA.eigenvalues j) * g (hH.eigenvalues k) *
      ‖inner 𝕜 (hA.eigenvectorBasis j) (hH.eigenvectorBasis k)‖ ^ 2 : ℝ) : 𝕜) := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set V : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜) with hV
  have hW : ∀ j k, (Uᴴ * V) j k = inner 𝕜 (hA.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
    intro j k
    simp only [U, V, Matrix.mul_apply, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hW' : ∀ j k, (Vᴴ * U) k j =
      star (inner 𝕜 (hA.eigenvectorBasis j) (hH.eigenvectorBasis k)) := by
    intro j k
    rw [← hW, ← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  have h : cfc f A * cfc g H = U * (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) * (Uᴴ * V) *
      diagonal (RCLike.ofReal ∘ g ∘ hH.eigenvalues) * Vᴴ) := by
    rw [hA.cfc_eq, hH.cfc_eq, IsHermitian.cfc, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Unitary.conjStarAlgAut_apply]
    simp only [U, V, Matrix.mul_assoc, star_eq_conjTranspose]
  rw [h, trace_mul_comm, Matrix.mul_assoc _ Vᴴ U, trace]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, diagonal_mul, hW, hW', Function.comp_apply, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, ← RCLike.mul_conj, RCLike.star_def]
  ring

end Matrix
