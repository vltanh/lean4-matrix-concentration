module

public import MatrixConcentration.Bernstein.Cgf

/-!
# The matrix Bernstein bounds before the choice of the parameter

For independent random Hermitian matrices `X k` with mean zero, `λ_max(X k) ≤ L` and an integrable
square, and for `θ > 0` with `θ L < 3`, the master bounds and the bound for the cumulant generating
function give `P(λ_max(∑ X k) ≥ t) ≤ d exp (-θ t + g(θ) v)` and
`E λ_max(∑ X k) ≤ (log d + g(θ) v) / θ`, where `g(θ) = (θ²/2) / (1 - θ L / 3)` and
`v = ‖∑ E (X k)²‖` (the proof of Theorem 6.6.1 of Tropp 2015). The elementary inequality
`le_sqrt_of_forall_le_div_add` serves for the choice of `θ` in the bound for the expectation.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the exponential is at most the dimension times the largest eigenvalue of the
exponential. -/
theorem trace_exp_le_card_mul {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (trace (cfc Real.exp A)).re ≤ Fintype.card n * exp (lambdaMax A) := by
  rw [← RCLike.re_eq_complex_re, hA.re_trace_cfc_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ (exp (lambdaMax A)) fun i _ => exp_le_exp.2
    (le_lambdaMax_of_mem_spectrum (hA.eigenvalues_mem_spectrum_real i))).trans_eq ?_
  simp

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {X : Fin N → Ω → Matrix n n ℂ} {L θ : ℝ}

/-- Let `X k` be random Hermitian matrices of dimension `d` such that the entries of `X k` and of
`(X k)²` are integrable, `E X k = 0` and `λ_max(X k) ≤ L` almost surely. If `θ > 0` and `θ L < 3`,
then `tr exp (∑ log E exp (θ X k)) ≤ d exp (g(θ) v)`, where `g(θ) = (θ²/2) / (1 - θ L / 3)` and
`v = ‖∑ E (X k)²‖`. -/
theorem trace_exp_sum_cgf_le [Nonempty n]
    (hmeas : ∀ k, Measurable (X k)) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) (hθ : 0 < θ)
    (hθL : θ * L < 3) :
    (trace (cfc Real.exp
      (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re ≤
      Fintype.card n *
        exp (θ ^ 2 / 2 / (1 - θ * L / 3) * ‖∑ k, expect μ fun ω => X k ω * X k ω‖) := by
  set g := θ ^ 2 / 2 / (1 - θ * L / 3) with hg
  set V := ∑ k, expect μ fun ω => X k ω * X k ω with hV
  have hg0 : 0 ≤ g := div_nonneg (by positivity) (by linarith)
  have hVh : (g • V).IsHermitian :=
    isHermitian_smul g (isHermitian_sum _ fun k => isHermitian_expect_mul_self (hherm k) (hint2 k))
  have h1 : ∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω)) ≤ g • V := by
    rw [hV, Finset.smul_sum]
    exact Finset.sum_le_sum fun k _ => cfc_log_expect_cfc_exp_smul_le (hmeas k) (hherm k) (hint k)
      (hint2 k) (hmean k) (hL k) hθ hθL
  have h2 : lambdaMax (g • V) ≤ g * ‖V‖ := by
    refine (le_abs_self _).trans ((abs_lambdaMax_le_norm hVh).trans_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hg0]
  calc _ ≤ (trace (cfc Real.exp (g • V))).re :=
        trace_exp_mono (isHermitian_sum _ fun k => isHermitian_cfc _ _) hVh h1
    _ ≤ Fintype.card n * exp (lambdaMax (g • V)) := trace_exp_le_card_mul hVh
    _ ≤ Fintype.card n * exp (g * ‖V‖) := by gcongr

/-- **The matrix Bernstein tail bound for a parameter `θ`**: let `X k` be independent random
Hermitian matrices of dimension `d` such that the entries of `X k` and of `(X k)²` are integrable,
`E X k = 0` and `λ_max(X k) ≤ L` almost surely. If `θ > 0` and `θ L < 3`, then
`P(λ_max(∑ X k) ≥ t) ≤ d exp (-θ t + g(θ) v)` for every real `t`, where
`g(θ) = (θ²/2) / (1 - θ L / 3)` and `v = ‖∑ E (X k)²‖`. -/
theorem measureReal_le_lambdaMax_sum_le_card_mul [Nonempty n]
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) (hθ : 0 < θ)
    (hθL : θ * L < 3) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n * exp (-(θ * t) +
        θ ^ 2 / 2 / (1 - θ * L / 3) * ‖∑ k, expect μ fun ω => X k ω * X k ω‖) := by
  refine (measureReal_le_lambdaMax_sum_le hmeas hindep hherm hθ
    (fun k => integrable_cfc_exp_smul (hmeas k) (hherm k) (hL k) hθ) t).trans ?_
  refine (mul_le_mul_of_nonneg_left (trace_exp_sum_cgf_le hmeas hherm hint hint2 hmean hL hθ hθL)
    (exp_pos _).le).trans_eq ?_
  rw [exp_add]
  ring

/-- **The matrix Bernstein bound for the expectation, for a parameter `θ`**: let `X k` be
independent random Hermitian matrices of dimension `d` such that the entries of `X k` and of
`(X k)²` are integrable, `E X k = 0` and `λ_max(X k) ≤ L` almost surely. If `θ > 0` and `θ L < 3`,
then `E λ_max(∑ X k) ≤ θ⁻¹ (log d + g(θ) v)`, where `g(θ) = (θ²/2) / (1 - θ L / 3)` and
`v = ‖∑ E (X k)²‖`. -/
theorem integral_lambdaMax_sum_le_log_card [Nonempty n]
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) (hθ : 0 < θ)
    (hθL : θ * L < 3) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * (log (Fintype.card n) +
        θ ^ 2 / 2 / (1 - θ * L / 3) * ‖∑ k, expect μ fun ω => X k ω * X k ω‖) := by
  refine (integral_lambdaMax_sum_le hmeas hindep hherm hint hθ
    (fun k => integrable_cfc_exp_smul (hmeas k) (hherm k) (hL k) hθ)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ.le)
  refine (log_le_log (trace_exp_pos (isHermitian_sum _ fun k => isHermitian_cfc _ _))
    (trace_exp_sum_cgf_le hmeas hherm hint hint2 hmean hL hθ hθL)).trans_eq ?_
  rw [log_mul (by simp) (exp_pos _).ne', log_exp]

/-- For `a, v ≥ 0`, a real `x` with `x ≤ a / s + s v / 2` for every `s > 0` satisfies
`x ≤ √(2 v a)`: take `s = √(2 a / v)` if `a` and `v` are positive, and let `s` tend to `0` or to
infinity otherwise. -/
theorem le_sqrt_of_forall_le_div_add {x a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : ∀ s : ℝ, 0 < s → x ≤ a / s + s * v / 2) : x ≤ √(2 * v * a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [mul_zero, sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (h (2 * ε / (v + 1)) (by positivity)).trans ?_
    have : v / (v + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc 0 / (2 * ε / (v + 1)) + 2 * ε / (v + 1) * v / 2 = ε * (v / (v + 1)) := by ring
      _ ≤ 0 + ε := by nlinarith
  rcases hv.eq_or_lt with rfl | hv
  · simp only [mul_zero, zero_mul, sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (h (a / ε) (by positivity)).trans_eq ?_
    field_simp
    ring
  · have hs : 0 < √(2 * v * a) := sqrt_pos.2 (by positivity)
    have hsq : √(2 * v * a) ^ 2 = 2 * v * a := sq_sqrt (by positivity)
    generalize √(2 * v * a) = S at hs hsq ⊢
    refine (h (S / v) (by positivity)).trans_eq ?_
    field_simp
    linear_combination (-1 : ℝ) * hsq

end MatrixConcentration
