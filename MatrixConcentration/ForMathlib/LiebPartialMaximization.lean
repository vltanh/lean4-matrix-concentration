module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Partial maximization of a concave function

The supremum of a jointly concave function over its first variable is a concave function of the
second variable (Tropp 2015, Fact 8.1.5).

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

open Set

/-- **Partial maximization**: if `f` is concave on `s ×ˢ t` and `g y` is the supremum of `f (x, y)`
over `x ∈ s` for every `y ∈ t`, then `g` is concave on `t` (Tropp 2015, Fact 8.1.5). -/
theorem ConcaveOn.of_isLUB_prod {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [Module ℝ E]
    [Module ℝ F] {s : Set E} {t : Set F} {f : E × F → ℝ} {g : F → ℝ}
    (hf : ConcaveOn ℝ (s ×ˢ t) f) (hs : s.Nonempty)
    (hg : ∀ y ∈ t, IsLUB ((fun x => f (x, y)) '' s) (g y)) : ConcaveOn ℝ t g := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hmem : ∀ {y₁ y₂ : F}, y₁ ∈ t → y₂ ∈ t → ∀ {x₁ x₂ : E}, x₁ ∈ s → x₂ ∈ s → ∀ {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → a • x₁ + b • x₂ ∈ s ∧ a • y₁ + b • y₂ ∈ t :=
    fun hy₁ hy₂ _ _ hx₁ hx₂ _ _ ha hb hab =>
      hf.1 (Set.mk_mem_prod hx₁ hy₁) (Set.mk_mem_prod hx₂ hy₂) ha hb hab
  refine ⟨fun y₁ hy₁ y₂ hy₂ a b ha hb hab => (hmem hy₁ hy₂ hx₀ hx₀ ha hb hab).2,
    fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h₁, -⟩ := (hg y₁ hy₁).exists_between (sub_lt_self (g y₁) hε)
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h₂, -⟩ := (hg y₂ hy₂).exists_between (sub_lt_self (g y₂) hε)
  have hm := hmem hy₁ hy₂ hx₁ hx₂ ha hb hab
  have h₃ : a • f (x₁, y₁) + b • f (x₂, y₂) ≤ f (a • x₁ + b • x₂, a • y₁ + b • y₂) :=
    hf.2 (Set.mk_mem_prod hx₁ hy₁) (Set.mk_mem_prod hx₂ hy₂) ha hb hab
  have h₄ : f (a • x₁ + b • x₂, a • y₁ + b • y₂) ≤ g (a • y₁ + b • y₂) :=
    (hg _ hm.2).1 ⟨_, hm.1, rfl⟩
  simp only [smul_eq_mul] at h₃ ⊢
  have h₅ := mul_le_mul_of_nonneg_left h₁.le ha
  have h₆ := mul_le_mul_of_nonneg_left h₂.le hb
  have h₇ : a * (g y₁ - ε) + b * (g y₂ - ε) = a * g y₁ + b * g y₂ - ε := by
    linear_combination (-ε) * hab
  linarith
