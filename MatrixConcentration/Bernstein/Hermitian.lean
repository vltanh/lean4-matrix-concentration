module

public import MatrixConcentration.Bernstein.Bounds
public import MatrixConcentration.Bernstein.OfReal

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
  have hd : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  set v := ‖∑ k, expect μ fun ω => X k ω * X k ω‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  -- the bound is trivial when the exponent is nonnegative
  have htriv : 0 ≤ -(t ^ 2 / 2) / (v + L * t / 3) → μ.real {ω | t ≤ lambdaMax (∑ k, X k ω)} ≤
      Fintype.card n * exp (-(t ^ 2 / 2) / (v + L * t / 3)) := fun h =>
    measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hd (one_le_exp h))
  rcases ht.eq_or_lt with rfl | ht
  · exact htriv (by simp)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- the empty sum
    rcases le_or_gt 0 L with hL0 | hL0
    · have h0 : lambdaMax (0 : Matrix n n ℂ) = 0 := by simp [lambdaMax]
      have : {ω : Ω | t ≤ lambdaMax (∑ k, X k ω)} = ∅ := by
        ext ω
        simp [h0, ht]
      rw [this]
      simp only [measureReal_empty]
      positivity
    · refine htriv (div_nonneg_of_nonpos (by nlinarith) ?_)
      simp only [hv, Finset.univ_eq_empty, Finset.sum_empty, norm_zero, zero_add]
      nlinarith
  have hL0 : 0 ≤ L := nonneg_of_expect_eq_zero (hherm ⟨0, hN⟩) (hint _) (hmean _) (hL _)
  have key := fun θ (hθ : 0 < θ) (hθL : θ * L < 3) =>
    measureReal_le_lambdaMax_sum_le_card_mul hmeas hindep hherm hint hint2 hmean hL hθ hθL t
  rw [← hv] at key
  rcases hv0.eq_or_lt with hv1 | hv1
  · rcases hL0.eq_or_lt with rfl | hL1
    · exact htriv (by simp [← hv1])
    · -- `v = 0`: the parameter `3 / (2 L)`
      refine (key (3 / (2 * L)) (by positivity) (by field_simp; norm_num)).trans_eq ?_
      rw [← hv1]
      congr 2
      field_simp
      ring
  · -- the parameter `t / (v + L t / 3)`
    have hD : 0 < v + L * t / 3 := by positivity
    have h1 : 1 - t / (v + L * t / 3) * L / 3 = v / (v + L * t / 3) := by
      field_simp
      ring
    refine (key (t / (v + L * t / 3)) (by positivity) ?_).trans_eq ?_
    · have : 0 < 1 - t / (v + L * t / 3) * L / 3 := h1 ▸ div_pos hv1 hD
      linarith
    · rw [h1]
      congr 2
      field_simp
      ring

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
  have hd : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  set v := ‖∑ k, expect μ fun ω => X k ω * X k ω‖ with hv
  rw [← sub_le_iff_le_add]
  refine le_sqrt_of_forall_le_div_add (log_nonneg hd) (norm_nonneg _) fun s hs => ?_
  -- the parameter `θ = s / (1 + s L / 3)`, for which `θ / (1 - θ L / 3) = s`
  have hD : 0 < 1 + s * L / 3 := by positivity
  have h1 : 1 - s / (1 + s * L / 3) * L / 3 = 1 / (1 + s * L / 3) := by
    field_simp
    ring
  have hθL : s / (1 + s * L / 3) * L < 3 := by
    have : 0 < 1 - s / (1 + s * L / 3) * L / 3 := h1 ▸ div_pos one_pos hD
    linarith
  rw [sub_le_iff_le_add]
  refine (integral_lambdaMax_sum_le_log_card hmeas hindep hherm hint hint2 hmean hL
    (div_pos hs hD) hθL).trans_eq ?_
  rw [h1, ← hv]
  field_simp
  ring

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
  have hm : ∀ k, Measurable fun ω => toComplex (X k ω) := fun k =>
    measurable_toComplex.comp (hmeas k)
  have hsq : ∀ k, (expect μ fun ω => toComplex (X k ω) * toComplex (X k ω)) =
      toComplex (expect μ fun ω => X k ω * X k ω) := fun k => by
    simp only [toComplex_expect, toComplex_mul]
  have hE : ∀ k, IsSelfAdjoint (expect μ fun ω => X k ω * X k ω) := fun k => by
    ext i j
    simp only [star_apply, star_trivial, expect, of_apply]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have := (isHermitian_conjTranspose_mul_self (X k ω)).apply i j
    rwa [(hherm k ω).eq, star_trivial] at this
  have hV : (∑ k, expect μ fun ω => X k ω * X k ω).IsHermitian :=
    isSelfAdjoint_sum _ fun k _ => hE k
  have h := bernstein_tail hm
    (hindep.comp (fun _ => toComplex) fun _ => measurable_toComplex)
    (fun k ω => isHermitian_toComplex (hherm k ω)) (fun k i j => (hint k i j).ofReal)
    (fun k i j => by
      simp only [← toComplex_mul]
      exact (hint2 k i j).ofReal)
    (fun k => by
      rw [← toComplex_expect, hmean k]
      ext i j
      simp)
    (L := L) (fun k => by simpa only [lambdaMax_toComplex] using hL k) ht
  simpa only [hsq, ← toComplex_sum, lambdaMax_toComplex, norm_toComplex hV] using h

end MatrixConcentration
