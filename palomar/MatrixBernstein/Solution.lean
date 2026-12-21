module

public import MatrixConcentration

/-!
# Solution: Lieb's concavity theorem and the matrix Bernstein inequality

The statements of `palomar/MatrixBernstein/Challenge.lean`, word for word, proved from the library.
-/

@[expose] public section

namespace MatrixBernsteinChallenge

open MatrixConcentration Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### Checks of the definitions -/

section Definitions

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `lambdaMax A` is the greatest of the eigenvalues of a Hermitian matrix `A`. -/
theorem isGreatest_lambdaMax [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsGreatest (Set.range hA.eigenvalues) (lambdaMax A) := by
  rw [← hA.spectrum_real_eq_range_eigenvalues]
  exact ⟨lambdaMax_mem_spectrum hA, fun _ hx => le_lambdaMax_of_mem_spectrum hx⟩

/-- `lambdaMin A` is the least of the eigenvalues of a Hermitian matrix `A`. -/
theorem isLeast_lambdaMin [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsLeast (Set.range hA.eigenvalues) (lambdaMin A) := by
  rw [← hA.spectrum_real_eq_range_eigenvalues]
  exact ⟨lambdaMin_mem_spectrum hA, fun _ hx => lambdaMin_le_of_mem_spectrum hx⟩

/-- The exponential of the functional calculus is the exponential of the matrix algebra. -/
theorem cfc_exp_eq_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A :=
  Matrix.cfc_exp_eq_exp hA

/-- The logarithm of a positive definite matrix `A` is a Hermitian matrix with exponential `A`. -/
theorem exp_cfc_log {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (cfc Real.log A).IsHermitian ∧ NormedSpace.exp (cfc Real.log A) = A :=
  ⟨isHermitian_cfc Real.log A,
    (Matrix.cfc_exp_eq_exp (isHermitian_cfc Real.log A)).symm.trans hA.cfc_exp_cfc_log⟩

/-- The entrywise expectation of a random matrix with integrable entries is its Bochner integral. -/
theorem expect_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix n n ℂ}
    (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) : expect μ X = ∫ ω, X ω ∂μ :=
  MatrixConcentration.expect_eq_integral hX

end Definitions

/-! ### Lieb's theorem -/

/-- **Lieb's theorem** ([T, Theorem 8.1.1]): for a fixed Hermitian matrix `H`, the map
`A ↦ tr exp (H + log A)` is concave on the positive definite matrices. -/
theorem lieb {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      (fun A => (trace (cfc Real.exp (H + cfc Real.log A))).re) :=
  MatrixConcentration.lieb hH

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype n]
  [DecidableEq n] [Nonempty n] {N : ℕ}

/-! ### The master bounds -/

/-- Tail of the largest eigenvalue ([T, (3.6.3)]): for `θ > 0` and every real `t`,
`P(λ_max(∑ X k) ≥ t) ≤ e^(-θ t) tr exp (∑ log E e^(θ X k))`. -/
theorem master_tail_max {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Real.exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  measureReal_le_lambdaMax_sum_le hmeas hindep hherm hθ hint t

/-- Tail of the smallest eigenvalue ([T, (3.6.4)]): for `θ < 0` and every real `t`,
`P(λ_min(∑ X k) ≤ t) ≤ e^(-θ t) tr exp (∑ log E e^(θ X k))`. -/
theorem master_tail_min {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | lambdaMin (∑ k, X k ω) ≤ t} ≤
      Real.exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  measureReal_lambdaMin_sum_le_le hmeas hindep hherm hθ hint t

/-- Expectation of the largest eigenvalue ([T, (3.6.1)]): for `θ > 0`,
`E λ_max(∑ X k) ≤ θ⁻¹ log tr exp (∑ log E e^(θ X k))`. -/
theorem master_integral_max {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * Real.log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re :=
  integral_lambdaMax_sum_le hmeas hindep hherm hX hθ hint

/-- Expectation of the smallest eigenvalue ([T, (3.6.2)]): for `θ < 0`,
`θ⁻¹ log tr exp (∑ log E e^(θ X k)) ≤ E λ_min(∑ X k)`. -/
theorem master_integral_min {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    θ⁻¹ * Real.log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re ≤
      ∫ ω, lambdaMin (∑ k, X k ω) ∂μ :=
  le_integral_lambdaMin_sum hmeas hindep hherm hX hθ hint

/-! ### The matrix Bernstein inequality -/

/-- **The matrix Bernstein inequality, tail bound** ([T, (6.6.3)]): for independent random Hermitian
matrices `X k` of dimension `d` with `E X k = 0` and `λ_max(X k) ≤ L` almost surely, and for
`t ≥ 0`, `P(λ_max(∑ X k) ≥ t) ≤ d exp (-(t²/2) / (v + L t/3))` with `v = ‖∑ E (X k)²‖`. -/
theorem bernstein_tail {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ}
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n *
        Real.exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) :=
  MatrixConcentration.bernstein_tail hmeas hindep hherm hint hint2 hmean hL ht

/-- **The matrix Bernstein inequality, bound for the expectation** ([T, (6.6.2)]): under the same
hypotheses, `E λ_max(∑ X k) ≤ √(2 v log d) + (L/3) log d`. For `N ≥ 1` matrices the hypotheses imply
`L ≥ 0`; for the empty sum this is assumed. -/
theorem bernstein_integral {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ} (hL0 : N = 0 → 0 ≤ L)
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      √(2 * ‖∑ k, expect μ fun ω => X k ω * X k ω‖ * Real.log (Fintype.card n)) +
        L / 3 * Real.log (Fintype.card n) :=
  MatrixConcentration.bernstein_integral hmeas hindep hherm hint hint2 hmean hL0 hL

/-- **The matrix Bernstein inequality, tail bound, for real symmetric matrices.** -/
theorem bernstein_tail_real {X : Fin N → Ω → Matrix n n ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ}
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n *
        Real.exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) :=
  MatrixConcentration.bernstein_tail_real hmeas hindep hherm hint hint2 hmean hL ht

end MatrixBernsteinChallenge
