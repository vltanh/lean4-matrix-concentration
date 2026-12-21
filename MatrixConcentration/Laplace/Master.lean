module

public import MatrixConcentration.Laplace.Subadditivity

/-! # The matrix Laplace transform method -/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype n]
  [DecidableEq n]

/-- **Subadditivity of the matrix cumulant generating function** (Tropp 2015, Lemma 3.5.1): for
independent random Hermitian matrices `X k` whose exponentials are integrable,
`E tr exp (∑ X k) ≤ tr exp (∑ log E exp (X k))`. -/
theorem integral_trace_exp_sum_le {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (X k ω) i j) μ) :
    ∫ ω, (trace (cfc Real.exp (∑ k, X k ω))).re ∂μ ≤
      (trace (cfc Real.exp (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (X k ω))))).re := by
  have hS : ∀ ω, (∑ k, X k ω).IsHermitian := fun ω => isHermitian_sum _ fun k => hherm k ω
  have h := lintegral_trace_exp_add_sum_le hmeas hindep hherm hint (H := 0) isHermitian_zero
  simp only [zero_add] at h
  rwa [← ofReal_integral_eq_lintegral_ofReal (integrable_trace_exp_sum hmeas hindep hherm hint)
    (.of_forall fun ω => trace_exp_nonneg (hS ω)), ENNReal.ofReal_le_ofReal_iff
    (trace_exp_nonneg (isHermitian_sum _ fun k => isHermitian_cfc _ _))] at h

/-- **Master bound for the tail of the largest eigenvalue of a sum of independent random matrices**
(Tropp 2015, Theorem 3.6.1), for each `θ > 0`. -/
theorem measureReal_le_lambdaMax_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  have hm : ∀ k, Measurable fun ω => θ • X k ω := fun k => measurable_const_smul_matrix θ (hmeas k)
  have hi : iIndepFun (fun k ω => θ • X k ω) μ :=
    hindep.comp (fun _ A => θ • A) fun _ => measurable_const_smul_matrix θ measurable_id
  have hh : ∀ k ω, (θ • X k ω).IsHermitian := fun k ω => isHermitian_smul θ (hherm k ω)
  have hI := integrable_trace_exp_sum hm hi hh hint
  have h := integral_trace_exp_sum_le hm hi hh hint
  simp only [← Finset.smul_sum] at hI h
  exact (measureReal_le_lambdaMax_le (fun ω => isHermitian_sum _ fun k => hherm k ω) hθ hI t).trans
    (mul_le_mul_of_nonneg_left h (exp_pos _).le)

/-- **Master bound for the expectation of the largest eigenvalue of a sum of independent random
matrices** (Tropp 2015, Theorem 3.6.1), for each `θ > 0`. -/
theorem integral_lambdaMax_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  have hm : ∀ k, Measurable fun ω => θ • X k ω := fun k => measurable_const_smul_matrix θ (hmeas k)
  have hi : iIndepFun (fun k ω => θ • X k ω) μ :=
    hindep.comp (fun _ A => θ • A) fun _ => measurable_const_smul_matrix θ measurable_id
  have hS : ∀ ω, (∑ k, X k ω).IsHermitian := fun ω => isHermitian_sum _ fun k => hherm k ω
  have hh : ∀ k ω, (θ • X k ω).IsHermitian := fun k ω => isHermitian_smul θ (hherm k ω)
  have hI := integrable_trace_exp_sum hm hi hh hint
  have h := integral_trace_exp_sum_le hm hi hh hint
  simp only [← Finset.smul_sum] at hI h
  have hpos : 0 < ∫ ω, (trace (cfc Real.exp (θ • ∑ k, X k ω))).re ∂μ := by
    rw [integral_pos_iff_support_of_nonneg
      (fun ω => trace_exp_nonneg (isHermitian_smul θ (hS ω))) hI]
    have : (Function.support fun ω => (trace (cfc Real.exp (θ • ∑ k, X k ω))).re) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (trace_exp_pos (isHermitian_smul θ (hS ω))).ne'
    simp [this]
  refine (integral_lambdaMax_le (measurable_matrix_sum hmeas) hS
    (fun i j => ?_) hθ hI).trans
    (mul_le_mul_of_nonneg_left (log_le_log hpos h) (inv_nonneg.2 hθ.le))
  simp only [Matrix.sum_apply]
  exact integrable_finsetSum _ fun k _ => hX k i j

end MatrixConcentration
