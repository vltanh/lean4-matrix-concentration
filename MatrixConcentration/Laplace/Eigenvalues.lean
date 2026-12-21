module

public import MatrixConcentration.Laplace.Cgf

/-!
# The matrix Laplace transform method for one random matrix

Propositions 3.2.1 and 3.2.2 of Tropp 2015, for a random Hermitian matrix `Y`:

* `measureReal_le_lambdaMax_le`: `P(λ_max(Y) ≥ t) ≤ exp (-θ t) E tr exp (θ Y)` for `θ > 0`;
* `measureReal_lambdaMin_le_le`: `P(λ_min(Y) ≤ t) ≤ exp (-θ t) E tr exp (θ Y)` for `θ < 0`;
* `integral_lambdaMax_le`: `E λ_max(Y) ≤ θ⁻¹ log E tr exp (θ Y)` for `θ > 0`;
* `le_integral_lambdaMin`: `θ⁻¹ log E tr exp (θ Y) ≤ E λ_min(Y)` for `θ < 0`.

Tropp states them with the infimum or the supremum over `θ`; the bound for each `θ` is the same
assertion. The two tail bounds are Markov's inequality for `exp (θ λ)`, and the two bounds for the
expectation are Jensen's inequality for the exponential, where `λ` is the extreme eigenvalue and
`exp (θ λ) ≤ tr exp (θ Y)`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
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

/-- **Markov's inequality** in the form used by the matrix Laplace transform method: an event on
which `tr exp (θ Y) ≥ exp (θ t)` has probability at most `exp (-θ t) E tr exp (θ Y)`. -/
theorem measureReal_le_of_exp_le_trace_exp [IsFiniteMeasure μ] (hherm : ∀ ω, (Y ω).IsHermitian)
    {θ t : ℝ} (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) {s : Set Ω}
    (hs : ∀ ω ∈ s, Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re) :
    μ.real s ≤ Real.exp (-(θ * t)) * ∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ := by
  have hM := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => trace_exp_nonneg (isHermitian_smul θ (hherm ω))) hint (Real.exp (θ * t))
  calc μ.real s
      ≤ μ.real {ω | Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re} :=
        measureReal_mono hs
    _ = Real.exp (-(θ * t)) * (Real.exp (θ * t) *
          μ.real {ω | Real.exp (θ * t) ≤ (trace (cfc Real.exp (θ • Y ω))).re}) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le

/-- **Tail bound for the largest eigenvalue** (Tropp 2015, Proposition 3.2.1, (3.2.1)): if `Y` is a
random Hermitian matrix, `θ > 0` and `tr exp (θ Y)` is integrable, then
`P(λ_max(Y) ≥ t) ≤ exp (-θ t) E tr exp (θ Y)` for every real `t`. -/
theorem measureReal_le_lambdaMax_le [IsFiniteMeasure μ] [Nonempty n]
    (hherm : ∀ ω, (Y ω).IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (Y ω)} ≤
      Real.exp (-(θ * t)) * ∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ :=
  measureReal_le_of_exp_le_trace_exp hherm hint fun ω hω =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hθ.le)).trans
      (exp_mul_lambdaMax_le (hherm ω) θ)

/-- **Tail bound for the smallest eigenvalue** (Tropp 2015, Proposition 3.2.1, (3.2.2)): if `Y` is a
random Hermitian matrix, `θ < 0` and `tr exp (θ Y)` is integrable, then
`P(λ_min(Y) ≤ t) ≤ exp (-θ t) E tr exp (θ Y)` for every real `t`. -/
theorem measureReal_lambdaMin_le_le [IsFiniteMeasure μ] [Nonempty n]
    (hherm : ∀ ω, (Y ω).IsHermitian) {θ : ℝ} (hθ : θ < 0)
    (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) (t : ℝ) :
    μ.real {ω | lambdaMin (Y ω) ≤ t} ≤
      Real.exp (-(θ * t)) * ∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ :=
  measureReal_le_of_exp_le_trace_exp hherm hint fun ω hω =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hω hθ.le)).trans
      (exp_mul_lambdaMin_le (hherm ω) θ)

/-- The largest eigenvalue of an integrable random Hermitian matrix is integrable. -/
theorem integrable_lambdaMax [Nonempty n] (hmeas : Measurable Y) (hherm : ∀ ω, (Y ω).IsHermitian)
    (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) : Integrable (fun ω => lambdaMax (Y ω)) μ :=
  (integrable_iff_forall_entry.2 hY).norm.mono'
    (measurable_lambdaMax hmeas hherm).aestronglyMeasurable
    (.of_forall fun ω => abs_lambdaMax_le_norm (hherm ω))

/-- The smallest eigenvalue of an integrable random Hermitian matrix is integrable. -/
theorem integrable_lambdaMin [Nonempty n] (hmeas : Measurable Y) (hherm : ∀ ω, (Y ω).IsHermitian)
    (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) : Integrable (fun ω => lambdaMin (Y ω)) μ :=
  (integrable_iff_forall_entry.2 hY).norm.mono'
    (measurable_lambdaMin hmeas hherm).aestronglyMeasurable
    (.of_forall fun ω => abs_lambdaMin_le_norm (hherm ω))

/-- **Jensen's inequality** in the form used by the matrix Laplace transform method: if a random
variable `Λ` satisfies `exp (θ Λ) ≤ tr exp (θ Y)`, then `θ E Λ ≤ log E tr exp (θ Y)`. It is applied
to the exponential, and Tropp applies it to the logarithm. -/
theorem mul_integral_le_log_integral_trace_exp [IsProbabilityMeasure μ] {Λ : Ω → ℝ}
    (hΛ : Integrable Λ μ) {θ : ℝ}
    (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ)
    (hle : ∀ ω, Real.exp (θ * Λ ω) ≤ (trace (cfc Real.exp (θ • Y ω))).re) :
    θ * ∫ ω, Λ ω ∂μ ≤ Real.log (∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ) := by
  have hl : Integrable (fun ω => θ * Λ ω) μ := hΛ.const_mul θ
  have hexp : Integrable (fun ω => Real.exp (θ * Λ ω)) μ :=
    hint.mono' (Real.continuous_exp.comp_aestronglyMeasurable hl.aestronglyMeasurable)
      (.of_forall fun ω => by simpa [abs_of_pos (Real.exp_pos _)] using hle ω)
  have hJ : Real.exp (∫ ω, θ * Λ ω ∂μ) ≤ ∫ ω, Real.exp (θ * Λ ω) ∂μ :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (by simp) hl hexp
  have h := hJ.trans (integral_mono hexp hint hle)
  rw [integral_const_mul] at h
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).2 h

/-- **Bound for the expectation of the largest eigenvalue** (Tropp 2015, Proposition 3.2.2,
(3.2.4)): if `Y` is an integrable random Hermitian matrix, `θ > 0` and `tr exp (θ Y)` is integrable,
then `E λ_max(Y) ≤ θ⁻¹ log E tr exp (θ Y)`. -/
theorem integral_lambdaMax_le [IsProbabilityMeasure μ] [Nonempty n] (hmeas : Measurable Y)
    (hherm : ∀ ω, (Y ω).IsHermitian) (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) {θ : ℝ}
    (hθ : 0 < θ) (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) :
    ∫ ω, lambdaMax (Y ω) ∂μ ≤ θ⁻¹ * Real.log (∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ) :=
  (le_inv_mul_iff₀ hθ).2 <| mul_integral_le_log_integral_trace_exp
    (integrable_lambdaMax hmeas hherm hY) hint fun ω => exp_mul_lambdaMax_le (hherm ω) θ

/-- **Bound for the expectation of the smallest eigenvalue** (Tropp 2015, Proposition 3.2.2,
(3.2.5)): if `Y` is an integrable random Hermitian matrix, `θ < 0` and `tr exp (θ Y)` is integrable,
then `θ⁻¹ log E tr exp (θ Y) ≤ E λ_min(Y)`. -/
theorem le_integral_lambdaMin [IsProbabilityMeasure μ] [Nonempty n] (hmeas : Measurable Y)
    (hherm : ∀ ω, (Y ω).IsHermitian) (hY : ∀ i j, Integrable (fun ω => Y ω i j) μ) {θ : ℝ}
    (hθ : θ < 0) (hint : Integrable (fun ω => (trace (cfc Real.exp (θ • Y ω))).re) μ) :
    θ⁻¹ * Real.log (∫ ω, (trace (cfc Real.exp (θ • Y ω))).re ∂μ) ≤ ∫ ω, lambdaMin (Y ω) ∂μ := by
  have h := mul_integral_le_log_integral_trace_exp
    (integrable_lambdaMin hmeas hherm hY) hint fun ω => exp_mul_lambdaMin_le (hherm ω) θ
  simpa [hθ.ne] using mul_le_mul_of_nonpos_left h (inv_nonpos.2 hθ.le)

end MatrixConcentration
