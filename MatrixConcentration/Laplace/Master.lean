module

public import MatrixConcentration.Lieb.Theorem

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
  sorry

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
  sorry

/-- **Master bound for the expectation of the largest eigenvalue of a sum of independent random
matrices** (Tropp 2015, Theorem 3.6.1), for each `θ > 0`. -/
theorem integral_lambdaMax_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  sorry

end MatrixConcentration
