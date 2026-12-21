module

public import MatrixConcentration.Laplace.Master

/-! # The matrix Bernstein inequality for Hermitian matrices -/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype n]
  [DecidableEq n]

/-- **The matrix Bernstein inequality, tail bound** (Tropp 2015, Theorem 6.6.1; Tropp 2012,
Theorem 1.4): for independent random Hermitian matrices `X k` with mean zero and `λ_max (X k) ≤ L`
almost surely, `P(λ_max (∑ X k) ≥ t) ≤ d exp (-(t²/2) / (v + L t/3))`, where `d` is the dimension
and `v = ‖∑ E (X k)²‖`. -/
theorem bernstein_tail [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ}
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n *
        exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) := by
  sorry

/-- **The matrix Bernstein inequality, bound for the expectation** (Tropp 2015, Theorem 6.6.1). -/
theorem bernstein_integral [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      √(2 * ‖∑ k, expect μ fun ω => X k ω * X k ω‖ * log (Fintype.card n)) +
        L / 3 * log (Fintype.card n) := by
  sorry

/-- **The matrix Bernstein inequality, tail bound**, for random real symmetric matrices. -/
theorem bernstein_tail_real [Nonempty n] {N : ℕ} {X : Fin N → Ω → Matrix n n ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ}
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n *
        exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) := by
  sorry

end MatrixConcentration
