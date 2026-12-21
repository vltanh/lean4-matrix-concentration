module

public import MatrixConcentration.Laplace.Subadditivity

/-!
# The matrix Laplace transform method for a sum of independent random matrices

The matrices `X k` are independent, random and Hermitian.

* `integral_trace_exp_sum_le` and `integral_trace_exp_smul_sum_le`: the subadditivity of the matrix
  cumulant generating function, Lemma 3.5.1 of Tropp 2015;
* `measureReal_le_lambdaMax_sum_le`, `measureReal_lambdaMin_sum_le_le`, `integral_lambdaMax_sum_le`
  and `le_integral_lambdaMin_sum`: the master bounds for the tails and the expectations of the
  largest and the smallest eigenvalue of `∑ X k`, Theorem 3.6.1 of Tropp 2015. Tropp states them
  with the infimum over `θ > 0` or the infimum or supremum over `θ < 0`; the bound for each `θ` is
  the same assertion.

The proof is that of Tropp: the subadditivity is substituted into the bounds for one random matrix,
Propositions 3.2.1 and 3.2.2.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype n]
  [DecidableEq n]

/-- **Subadditivity of the matrix cumulant generating function** (Tropp 2015, Lemma 3.5.1 at
`θ = 1`): for independent random Hermitian matrices `X k` whose exponentials are integrable,
`E tr exp (∑ X k) ≤ tr exp (∑ log E exp (X k))`. Tropp's parameter `θ` is absorbed into the
matrices; `integral_trace_exp_smul_sum_le` has it. -/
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

/-- For independent random Hermitian matrices `X k` such that the matrices `exp (θ X k)` are
integrable, `tr exp (θ ∑ X k)` is integrable. -/
theorem integrable_trace_exp_smul_sum {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    Integrable (fun ω => (trace (cfc Real.exp (θ • ∑ k, X k ω))).re) μ := by
  have h := integrable_trace_exp_sum (fun k => measurable_const_smul_matrix θ (hmeas k))
    (hindep.comp (fun _ A => θ • A) fun _ => measurable_const_smul_matrix θ measurable_id)
    (fun k ω => isHermitian_smul θ (hherm k ω)) hint
  simpa only [← Finset.smul_sum] using h

/-- **Subadditivity of the matrix cumulant generating function** (Tropp 2015, Lemma 3.5.1, (3.5.1)):
for independent random Hermitian matrices `X k` and a real `θ` such that the matrices `exp (θ X k)`
are integrable, `E tr exp (∑ θ X k) ≤ tr exp (∑ log E exp (θ X k))`. -/
theorem integral_trace_exp_smul_sum_le {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, (trace (cfc Real.exp (θ • ∑ k, X k ω))).re ∂μ ≤
      (trace (cfc Real.exp
        (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  have h := integral_trace_exp_sum_le (fun k => measurable_const_smul_matrix θ (hmeas k))
    (hindep.comp (fun _ A => θ • A) fun _ => measurable_const_smul_matrix θ measurable_id)
    (fun k ω => isHermitian_smul θ (hherm k ω)) hint
  simpa only [← Finset.smul_sum] using h

/-- The expectation of the trace exponential of a random Hermitian matrix is positive. -/
theorem integral_trace_exp_pos [Nonempty n] {Y : Ω → Matrix n n ℂ}
    (hherm : ∀ ω, (Y ω).IsHermitian)
    (hint : Integrable (fun ω => (trace (cfc Real.exp (Y ω))).re) μ) :
    0 < ∫ ω, (trace (cfc Real.exp (Y ω))).re ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => trace_exp_nonneg (hherm ω)) hint]
  have : (Function.support fun ω => (trace (cfc Real.exp (Y ω))).re) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (trace_exp_pos (hherm ω)).ne'
  simp [this]

/-- **Master bound for the tail of the largest eigenvalue of a sum of independent random matrices**
(Tropp 2015, Theorem 3.6.1, (3.6.3)): if `θ > 0` and the matrices `exp (θ X k)` are integrable, then
`P(λ_max(∑ X k) ≥ t) ≤ exp (-θ t) tr exp (∑ log E exp (θ X k))` for every real `t`. -/
theorem measureReal_le_lambdaMax_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  (measureReal_le_lambdaMax_le (fun ω => isHermitian_sum _ fun k => hherm k ω) hθ
    (integrable_trace_exp_smul_sum hmeas hindep hherm hint) t).trans
    (mul_le_mul_of_nonneg_left (integral_trace_exp_smul_sum_le hmeas hindep hherm hint)
      (exp_pos _).le)

/-- **Master bound for the tail of the smallest eigenvalue of a sum of independent random matrices**
(Tropp 2015, Theorem 3.6.1, (3.6.4)): if `θ < 0` and the matrices `exp (θ X k)` are integrable, then
`P(λ_min(∑ X k) ≤ t) ≤ exp (-θ t) tr exp (∑ log E exp (θ X k))` for every real `t`. -/
theorem measureReal_lambdaMin_sum_le_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | lambdaMin (∑ k, X k ω) ≤ t} ≤
      exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  (measureReal_lambdaMin_le_le (fun ω => isHermitian_sum _ fun k => hherm k ω) hθ
    (integrable_trace_exp_smul_sum hmeas hindep hherm hint) t).trans
    (mul_le_mul_of_nonneg_left (integral_trace_exp_smul_sum_le hmeas hindep hherm hint)
      (exp_pos _).le)

omit [IsProbabilityMeasure μ] [Fintype n] [DecidableEq n] in
/-- The entries of a finite sum of integrable random matrices are integrable. -/
theorem integrable_sum_entry {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) (i j : n) :
    Integrable (fun ω => (∑ k, X k ω) i j) μ := by
  simp only [Matrix.sum_apply]
  exact integrable_finsetSum _ fun k _ => hX k i j

/-- The logarithm of the subadditivity of the matrix cumulant generating function. -/
theorem log_integral_trace_exp_smul_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    log (∫ ω, (trace (cfc Real.exp (θ • ∑ k, X k ω))).re ∂μ) ≤
      log (trace (cfc Real.exp
        (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  log_le_log (integral_trace_exp_pos
      (fun ω => isHermitian_smul θ (isHermitian_sum _ fun k => hherm k ω))
      (integrable_trace_exp_smul_sum hmeas hindep hherm hint))
    (integral_trace_exp_smul_sum_le hmeas hindep hherm hint)

/-- **Master bound for the expectation of the largest eigenvalue of a sum of independent random
matrices** (Tropp 2015, Theorem 3.6.1, (3.6.1)): if the matrices `X k` are integrable, `θ > 0` and
the matrices `exp (θ X k)` are integrable, then
`E λ_max(∑ X k) ≤ θ⁻¹ log tr exp (∑ log E exp (θ X k))`. -/
theorem integral_lambdaMax_sum_le [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  (integral_lambdaMax_le (measurable_matrix_sum hmeas)
    (fun ω => isHermitian_sum _ fun k => hherm k ω) (integrable_sum_entry hX) hθ
    (integrable_trace_exp_smul_sum hmeas hindep hherm hint)).trans
    (mul_le_mul_of_nonneg_left (log_integral_trace_exp_smul_sum_le hmeas hindep hherm hint)
      (inv_nonneg.2 hθ.le))

/-- **Master bound for the expectation of the smallest eigenvalue of a sum of independent random
matrices** (Tropp 2015, Theorem 3.6.1, (3.6.2)): if the matrices `X k` are integrable, `θ < 0` and
the matrices `exp (θ X k)` are integrable, then
`θ⁻¹ log tr exp (∑ log E exp (θ X k)) ≤ E λ_min(∑ X k)`. -/
theorem le_integral_lambdaMin_sum [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    θ⁻¹ * log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re ≤
      ∫ ω, lambdaMin (∑ k, X k ω) ∂μ :=
  (mul_le_mul_of_nonpos_left (log_integral_trace_exp_smul_sum_le hmeas hindep hherm hint)
    (inv_nonpos.2 hθ.le)).trans
    (le_integral_lambdaMin (measurable_matrix_sum hmeas)
      (fun ω => isHermitian_sum _ fun k => hherm k ω) (integrable_sum_entry hX) hθ
      (integrable_trace_exp_smul_sum hmeas hindep hherm hint))

end MatrixConcentration
