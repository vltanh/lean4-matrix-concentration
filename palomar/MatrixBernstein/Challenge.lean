module

public import Mathlib

/-!
# Challenge: Lieb's concavity theorem and the matrix Bernstein inequality

Lieb's theorem on the trace exponential, the master bounds of the matrix Laplace transform method,
and the matrix Bernstein inequality, after

* [T] J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571 (the numbers are those of the arXiv version).

## Conventions

* Matrices are square, with rows and columns indexed by a finite type `n`, and `d = |n|` is their
  dimension. `Matrix.IsHermitian` and `Matrix.PosDef` are Mathlib's.
* `cfc f A` is Mathlib's continuous functional calculus: for a Hermitian matrix `A` the function `f`
  is applied to the eigenvalues. `cfc_exp_eq_exp` and `exp_cfc_log` say that `cfc Real.exp A` is the
  exponential `e^A` of the matrix algebra, and that `cfc Real.log A`, for a positive definite `A`,
  is the Hermitian matrix whose exponential is `A`.
* `(trace M).re` is the real part of the trace; the traces below are real.
* `lambdaMax A` and `lambdaMin A` are the largest and the smallest eigenvalue of a Hermitian matrix
  (`isGreatest_lambdaMax`, `isLeast_lambdaMin`).
* `expect μ X` is the expectation of a random matrix, entry by entry; for integrable entries it is
  the Bochner integral (`expect_eq_integral`).
* `‖M‖` is the spectral norm, the operator norm for the Euclidean norm (Mathlib's scope
  `Matrix.Norms.L2Operator`).
* `μ.real E` is the probability of `E` as a real number, `iIndepFun X μ` says that the random
  matrices `X k` are independent, and `∀ᵐ ω ∂μ` is "almost surely".

## Statements

* `lieb` ([T, Theorem 8.1.1]): for a Hermitian `H`, the map `A ↦ tr exp (H + log A)` is concave on
  the positive definite matrices.
* `master_tail_max`, `master_tail_min`, `master_integral_max`, `master_integral_min`
  ([T, Theorem 3.6.1]): bounds for the tails and the expectations of the largest and the smallest
  eigenvalue of `∑ X k`, for independent random Hermitian matrices `X k`, by
  `tr exp (∑ log E exp (θ X k))`. [T] states them with the infimum or the supremum over `θ > 0` or
  `θ < 0`; here they hold for each `θ`.
* `bernstein_tail`, `bernstein_integral` ([T, Theorem 6.6.1]): for independent random Hermitian
  matrices `X k` with mean zero and `λ_max (X k) ≤ L`, and `v = ‖∑ E (X k)²‖`,
  `P(λ_max(∑ X k) ≥ t) ≤ d exp (-(t²/2) / (v + L t/3))` and
  `E λ_max(∑ X k) ≤ √(2 v log d) + (L/3) log d`.
* `bernstein_tail_real`: the tail bound for real symmetric matrices.

[T] assumes throughout that the random matrices are regular enough for the expectations to exist.
Here the integrability is a hypothesis: of the entries of `exp (θ X k)` in the master bounds, and of
the entries of `X k` and `(X k)²` in the Bernstein inequality, where `X k` is bounded only above.

The definitions are copied word for word from `MatrixConcentration/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in
`palomar/MatrixBernstein/Solution.lean`.
-/

@[expose] public section

namespace MatrixConcentration

open MeasureTheory Matrix

-- BEGIN SHARED DEFINITIONS: eigenvalues

/-- The largest eigenvalue of a matrix with real spectrum: the supremum of its real spectrum. It is
`0` when the spectrum is empty, which happens for a Hermitian matrix only in dimension `0`. -/
noncomputable def lambdaMax {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  sSup (spectrum ℝ A)

/-- The smallest eigenvalue of a matrix with real spectrum: the infimum of its real spectrum. It is
`0` when the spectrum is empty, which happens for a Hermitian matrix only in dimension `0`. -/
noncomputable def lambdaMin {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : ℝ :=
  sInf (spectrum ℝ A)

-- END SHARED DEFINITIONS: eigenvalues

-- BEGIN SHARED DEFINITIONS: expectation

/-- The expectation of a random matrix, entry by entry. -/
noncomputable def expect {Ω 𝕜 m n : Type*} [RCLike 𝕜] [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j => ∫ ω, X ω i j ∂μ

-- END SHARED DEFINITIONS: expectation

end MatrixConcentration

namespace MatrixBernsteinChallenge

open MatrixConcentration Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### Checks of the definitions -/

section Definitions

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `lambdaMax A` is the greatest of the eigenvalues of a Hermitian matrix `A`. -/
theorem isGreatest_lambdaMax [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsGreatest (Set.range hA.eigenvalues) (lambdaMax A) := by
  sorry

/-- `lambdaMin A` is the least of the eigenvalues of a Hermitian matrix `A`. -/
theorem isLeast_lambdaMin [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    IsLeast (Set.range hA.eigenvalues) (lambdaMin A) := by
  sorry

/-- The exponential of the functional calculus is the exponential of the matrix algebra. -/
theorem cfc_exp_eq_exp {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  sorry

/-- The logarithm of a positive definite matrix `A` is a Hermitian matrix with exponential `A`. -/
theorem exp_cfc_log {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (cfc Real.log A).IsHermitian ∧ NormedSpace.exp (cfc Real.log A) = A := by
  sorry

/-- The entrywise expectation of a random matrix with integrable entries is its Bochner integral. -/
theorem expect_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix n n ℂ}
    (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) : expect μ X = ∫ ω, X ω ∂μ := by
  sorry

end Definitions

/-! ### Lieb's theorem -/

/-- **Lieb's theorem** ([T, Theorem 8.1.1]): for a fixed Hermitian matrix `H`, the map
`A ↦ tr exp (H + log A)` is concave on the positive definite matrices. -/
theorem lieb {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      (fun A => (trace (cfc Real.exp (H + cfc Real.log A))).re) := by
  sorry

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
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  sorry

/-- Tail of the smallest eigenvalue ([T, (3.6.4)]): for `θ < 0` and every real `t`,
`P(λ_min(∑ X k) ≤ t) ≤ e^(-θ t) tr exp (∑ log E e^(θ X k))`. -/
theorem master_tail_min {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) (t : ℝ) :
    μ.real {ω | lambdaMin (∑ k, X k ω) ≤ t} ≤
      Real.exp (-(θ * t)) *
        (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  sorry

/-- Expectation of the largest eigenvalue ([T, (3.6.1)]): for `θ > 0`,
`E λ_max(∑ X k) ≤ θ⁻¹ log tr exp (∑ log E e^(θ X k))`. -/
theorem master_integral_max {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : 0 < θ)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    ∫ ω, lambdaMax (∑ k, X k ω) ∂μ ≤
      θ⁻¹ * Real.log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re := by
  sorry

/-- Expectation of the smallest eigenvalue ([T, (3.6.2)]): for `θ < 0`,
`θ⁻¹ log tr exp (∑ log E e^(θ X k)) ≤ E λ_min(∑ X k)`. -/
theorem master_integral_min {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hX : ∀ k i j, Integrable (fun ω => X k ω i j) μ) {θ : ℝ} (hθ : θ < 0)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (θ • X k ω) i j) μ) :
    θ⁻¹ * Real.log (trace (cfc Real.exp
          (∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X k ω))))).re ≤
      ∫ ω, lambdaMin (∑ k, X k ω) ∂μ := by
  sorry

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
        Real.exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) := by
  sorry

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
        L / 3 * Real.log (Fintype.card n) := by
  sorry

/-- **The matrix Bernstein inequality, tail bound, for real symmetric matrices.** -/
theorem bernstein_tail_real {X : Fin N → Ω → Matrix n n ℝ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => X k ω i j) μ)
    (hint2 : ∀ k i j, Integrable (fun ω => (X k ω * X k ω) i j) μ)
    (hmean : ∀ k, expect μ (X k) = 0) {L : ℝ}
    (hL : ∀ k, ∀ᵐ ω ∂μ, lambdaMax (X k ω) ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n *
        Real.exp (-(t ^ 2 / 2) / (‖∑ k, expect μ fun ω => X k ω * X k ω‖ + L * t / 3)) := by
  sorry

end MatrixBernsteinChallenge
