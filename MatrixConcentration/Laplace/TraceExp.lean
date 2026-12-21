module

public import MatrixConcentration.Lieb.Theorem
public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus
public import MatrixConcentration.Laplace.LambdaMax
public import MatrixConcentration.ForMathlib.LaplaceMatrixIntegral

/-!
# The trace exponential and expectations of random Hermitian matrices

* the trace exponential of a Hermitian matrix is positive and monotone, and it agrees with the
  continuous function `A ↦ tr (NormedSpace.exp A)`;
* the expectation of a random matrix is its Bochner integral for the operator norm, it preserves
  the semidefinite order, and the expectation of a random positive definite matrix is positive
  definite;
* `integral_trace_exp_add_le`: `E tr exp (H + X) ≤ tr exp (H + log E exp X)`.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {A B H : Matrix n n ℂ}

/-! ### The trace exponential -/

/-- The logarithm is operator monotone (Tropp 2015, (2.1.18), recalled there from Section 8.4.4;
this is `CFC.log_le_log` in Mathlib). -/
theorem cfc_log_le_cfc_log (hA : A.PosDef) (h : A ≤ B) : cfc Real.log A ≤ cfc Real.log B :=
  CFC.log_le_log h hA.isStrictlyPositive

/-- The trace exponential of a Hermitian matrix is the trace of its exponential series. -/
theorem trace_exp_eq (hA : A.IsHermitian) :
    (trace (cfc Real.exp A)).re = (trace (NormedSpace.exp A)).re := by
  rw [CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]

/-- The trace of the exponential series is continuous. -/
theorem continuous_trace_normedSpace_exp :
    Continuous fun A : Matrix n n ℂ => (trace (NormedSpace.exp A)).re := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have : Continuous fun A : Matrix n n ℂ => NormedSpace.exp A := NormedSpace.exp_continuous
  exact Complex.continuous_re.comp this.matrix_trace

/-- The trace exponential of a Hermitian matrix is nonnegative. -/
theorem trace_exp_nonneg (hA : A.IsHermitian) : 0 ≤ (trace (cfc Real.exp A)).re := by
  rw [← RCLike.re_eq_complex_re, hA.re_trace_cfc_eq_sum]
  exact Finset.sum_nonneg fun i _ => (Real.exp_pos _).le

/-- The trace exponential of a Hermitian matrix of positive dimension is positive. -/
theorem trace_exp_pos [Nonempty n] (hA : A.IsHermitian) : 0 < (trace (cfc Real.exp A)).re := by
  rw [← RCLike.re_eq_complex_re, hA.re_trace_cfc_eq_sum]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The trace exponential is monotone for the semidefinite order (Tropp 2015, (2.1.16) and
Example 8.3.4). -/
theorem trace_exp_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) :
    (trace (cfc Real.exp A)).re ≤ (trace (cfc Real.exp B)).re :=
  hA.re_trace_cfc_le_re_trace_cfc hB h Real.exp_monotone

/-- A real multiple of the identity matrix is Hermitian. -/
theorem isHermitian_algebraMap (c : ℝ) : (algebraMap ℝ (Matrix n n ℂ) c).IsHermitian :=
  IsSelfAdjoint.algebraMap _ (.all c)

/-- `tr exp (c I + A) = exp c tr exp A`. -/
theorem trace_exp_algebraMap_add (hA : A.IsHermitian) (c : ℝ) :
    (trace (cfc Real.exp (algebraMap ℝ _ c + A))).re =
      Real.exp c * (trace (cfc Real.exp A)).re := by
  have h : algebraMap ℝ _ c + A = cfc (fun x => c + x) A := by
    rw [cfc_const_add c (fun x => x) A (by fun_prop) hA.isSelfAdjoint,
      cfc_id' ℝ A hA.isSelfAdjoint]
  rw [h, ← cfc_comp' Real.exp (fun x => c + x) A (by fun_prop) (by fun_prop) hA.isSelfAdjoint,
    ← RCLike.re_eq_complex_re, hA.re_trace_cfc_eq_sum,
    hA.re_trace_cfc_eq_sum, Finset.mul_sum]
  simp [Real.exp_add]

/-- `tr exp (H + A) ≤ exp ‖H‖ tr exp A`. -/
theorem trace_exp_add_le (hH : H.IsHermitian) (hA : A.IsHermitian) :
    (trace (cfc Real.exp (H + A))).re ≤ Real.exp ‖H‖ * (trace (cfc Real.exp A)).re := by
  rw [← trace_exp_algebraMap_add hA]
  exact trace_exp_mono (hH.add hA) ((isHermitian_algebraMap _).add hA)
    (add_le_add_left (IsSelfAdjoint.le_algebraMap_norm_self H hH.isSelfAdjoint) A)

/-! ### Expectations of random matrices -/

variable [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → Matrix n n ℂ}

/-- The entrywise expectation of a random matrix is its Bochner integral. -/
theorem expect_eq_integral (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) :
    expect μ X = ∫ ω, X ω ∂μ := by
  ext i j
  rw [integral_apply_entry (integrable_iff_forall_entry.2 hX)]
  rfl

/-- The expectation preserves the semidefinite order. -/
theorem expect_mono (hX : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) (h : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    expect μ X ≤ expect μ Y := by
  rw [expect_eq_integral hX, expect_eq_integral hY]
  exact integral_mono_ae (integrable_iff_forall_entry.2 hX) (integrable_iff_forall_entry.2 hY) h

/-- The expectation of a random positive semidefinite matrix is positive semidefinite. -/
theorem expect_nonneg (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) (h : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    0 ≤ expect μ X := by
  rw [expect_eq_integral hX]
  exact integral_nonneg_of_ae h

/-- The expectation of a random positive definite matrix is positive definite. -/
theorem posDef_expect [IsProbabilityMeasure μ] (hX : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (h : ∀ ω, (X ω).PosDef) : (expect μ X).PosDef := by
  have h0 : (expect μ X).PosSemidef :=
    (expect_nonneg hX (.of_forall fun ω => (h ω).posSemidef.nonneg)).posSemidef
  refine .of_dotProduct_mulVec_pos h0.1 fun x hx => lt_of_le_of_ne
    (h0.dotProduct_mulVec_nonneg x) fun h1 => ?_
  have h2 : star x ⬝ᵥ (expect μ X *ᵥ x) = ∫ ω, star x ⬝ᵥ (X ω *ᵥ x) ∂μ := by
    simp only [dotProduct, mulVec, expect, of_apply]
    rw [integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
      (hX i j).mul_const _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hX i j).mul_const _]
    simp only [integral_mul_const]
  have h3 : Integrable (fun ω => star x ⬝ᵥ (X ω *ᵥ x)) μ := by
    simp only [dotProduct, mulVec]
    exact integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
      (hX i j).mul_const _).const_mul _
  have h4 : 0 < ∫ ω, (star x ⬝ᵥ (X ω *ᵥ x)).re ∂μ := by
    have hpos : ∀ ω, 0 < (star x ⬝ᵥ (X ω *ᵥ x)).re := fun ω =>
      (Complex.lt_def.1 ((h ω).dotProduct_mulVec_pos hx)).1
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) h3.re]
    have : (Function.support fun ω => (star x ⬝ᵥ (X ω *ᵥ x)).re) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (hpos ω).ne'
    simp [this]
  have h5 : ∫ ω, (star x ⬝ᵥ (X ω *ᵥ x)).re ∂μ = (∫ ω, star x ⬝ᵥ (X ω *ᵥ x) ∂μ).re :=
    integral_re h3
  rw [h5, ← h2, ← h1] at h4
  simp at h4

end MatrixConcentration
