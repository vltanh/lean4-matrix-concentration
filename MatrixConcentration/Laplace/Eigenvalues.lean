module

public import MatrixConcentration.Laplace.Cgf

/-!
# The matrix Laplace transform method for one random matrix

Propositions 3.2.1 and 3.2.2 of Tropp 2015: for a random Hermitian matrix `Y` and `θ > 0`,
`P(λ_max(Y) ≥ t) ≤ exp (-θ t) E tr exp (θ Y)` and `E λ_max(Y) ≤ θ⁻¹ log E tr exp (θ Y)`.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
  {Y : Ω → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
/-- A real multiple of a Hermitian matrix is Hermitian. -/
theorem isHermitian_smul (θ : ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian) : (θ • A).IsHermitian :=
  IsSelfAdjoint.smul (.all θ) hA

/-- **Tail bound for the largest eigenvalue** (Tropp 2015, Proposition 3.2.1), for each `θ > 0`. -/
theorem measureReal_le_lambdaMax_le [IsFiniteMeasure μ] [Nonempty n]
    (hherm : ∀ ω, (Y ω).IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (Y ω)} ≤
      Real.exp (-(θ * t)) * ∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ := by
  have hsub : {ω | t ≤ lambdaMax (Y ω)} ⊆
      {ω | Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re} := fun ω hω =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hθ.le)).trans
      (exp_mul_lambdaMax_le (hherm ω) θ)
  have hM := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => trace_exp_nonneg (isHermitian_smul θ (hherm ω))) hint (Real.exp (θ * t))
  calc μ.real {ω | t ≤ lambdaMax (Y ω)}
      ≤ μ.real {ω | Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re} :=
        measureReal_mono hsub
    _ = Real.exp (-(θ * t)) * (Real.exp (θ * t) *
          μ.real {ω | Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re}) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le

/-- The largest eigenvalue of an integrable random Hermitian matrix is integrable. -/
theorem integrable_lambdaMax [Nonempty n] (hmeas : Measurable Y) (hherm : ∀ ω, (Y ω).IsHermitian)
    (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) : Integrable (fun ω => lambdaMax (Y ω)) μ :=
  (integrable_iff_forall_entry.2 hY).norm.mono'
    (measurable_lambdaMax hmeas hherm).aestronglyMeasurable
    (.of_forall fun ω => abs_lambdaMax_le_norm (hherm ω))

/-- **Bound for the expectation of the largest eigenvalue** (Tropp 2015, Proposition 3.2.2), for
each `θ > 0`. -/
theorem integral_lambdaMax_le [IsProbabilityMeasure μ] [Nonempty n] (hmeas : Measurable Y)
    (hherm : ∀ ω, (Y ω).IsHermitian) (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) {θ : ℝ}
    (hθ : 0 < θ) (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) :
    ∫ ω, lambdaMax (Y ω) ∂μ ≤ θ⁻¹ * Real.log (∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ) := by
  have hl : Integrable (fun ω => θ * lambdaMax (Y ω)) μ :=
    (integrable_lambdaMax hmeas hherm hY).const_mul θ
  have hle : ∀ ω, Real.exp (θ * lambdaMax (Y ω)) ≤ (trace (cfc Real.exp (θ • Y ω))).re := fun ω =>
    exp_mul_lambdaMax_le (hherm ω) θ
  have hexp : Integrable (fun ω => Real.exp (θ * lambdaMax (Y ω))) μ :=
    hint.mono' (Real.measurable_exp.comp
      ((measurable_lambdaMax hmeas hherm).const_mul θ)).aestronglyMeasurable
      (.of_forall fun ω => by simpa [abs_of_pos (Real.exp_pos _)] using hle ω)
  -- Jensen's inequality for the exponential
  have hJ : Real.exp (∫ ω, θ * lambdaMax (Y ω) ∂μ) ≤ ∫ ω, Real.exp (θ * lambdaMax (Y ω)) ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp) hl hexp
  have h := hJ.trans (integral_mono hexp hint hle)
  rw [integral_const_mul] at h
  rw [inv_mul_eq_div, le_div_iff₀' hθ, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)]
  exact h

end MatrixConcentration
