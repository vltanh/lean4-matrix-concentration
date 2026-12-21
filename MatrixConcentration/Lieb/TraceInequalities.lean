module

public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus
public import Mathlib.Analysis.Convex.Deriv

/-!
# Elementary trace inequalities

A linear inequality between products of functions of two real variables transfers to the traces of
the corresponding products of functions of two Hermitian matrices, because such a trace is a
nonnegative combination of the values of the scalar expression at pairs of eigenvalues. Applied to
the tangent lines of a convex function, this is Klein's inequality.

## Main statements

* `generalized_klein`: Tropp 2015, Proposition 8.3.5.
* `klein`: Klein's inequality `tr f(A) ≥ tr (f(H) + f'(H) (A - H))` for a convex function `f`
  with derivative `f'` (Tropp 2015, Section 8.3.5).

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Generalized Klein inequality** (Tropp 2015, Proposition 8.3.5): if
`∑ i, f i a * g i h ≥ 0` for all `a, h ∈ I`, then `∑ i, tr (f i (A) * g i (H)) ≥ 0` for all
Hermitian matrices `A` and `H` with spectrum in `I`. -/
theorem generalized_klein {ι : Type*} (s : Finset ι) {I : Set ℝ} {f g : ι → ℝ → ℝ}
    (hfg : ∀ a ∈ I, ∀ h ∈ I, 0 ≤ ∑ i ∈ s, f i a * g i h) {A H : Matrix n n ℂ}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    (hHI : spectrum ℝ H ⊆ I) :
    0 ≤ (∑ i ∈ s, trace (cfc (f i) A * cfc (g i) H)).re := by
  have key : (∑ i ∈ s, trace (cfc (f i) A * cfc (g i) H)).re =
      ∑ j, ∑ k, (∑ i ∈ s, f i (hA.eigenvalues j) * g i (hH.eigenvalues k)) *
        ‖inner ℂ (hA.eigenvectorBasis j) (hH.eigenvectorBasis k)‖ ^ 2 := by
    simp only [trace_cfc_mul_cfc hA hH, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [key]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hfg _ (hAI (hA.eigenvalues_mem_spectrum_real j)) _
      (hHI (hH.eigenvalues_mem_spectrum_real k))) (sq_nonneg _)

/-- A convex function lies above its tangent lines. -/
lemma tangent_le_of_convexOn {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) {a h f' : ℝ}
    (ha : a ∈ I) (hh : h ∈ I) (hf' : HasDerivAt f f' h) : f h + f' * (a - h) ≤ f a := by
  rcases lt_trichotomy a h with hlt | rfl | hlt
  · have h1 := hf.slope_le_of_hasDerivAt ha hh hlt hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at h1
    linarith
  · simp
  · have h1 := hf.le_slope_of_hasDerivAt hh ha hlt hf'
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at h1
    linarith

/-- **Klein's inequality** (Tropp 2015, Section 8.3.5): for a convex function `f` on `I` with
derivative `f'` and Hermitian matrices `A` and `H` with spectrum in `I`,
`tr f(A) ≥ tr (f(H) + f'(H) (A - H))`. -/
theorem klein {I : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    (hf' : ∀ x ∈ I, HasDerivAt f (f' x) x) {A H : Matrix n n ℂ} (hA : A.IsHermitian)
    (hH : H.IsHermitian) (hAI : spectrum ℝ A ⊆ I) (hHI : spectrum ℝ H ⊆ I) :
    (trace (cfc f H + cfc f' H * (A - H))).re ≤ (trace (cfc f A)).re := by
  have hcont := continuousOn_spectrum_real H
  have h := generalized_klein (Finset.univ : Finset (Fin 4)) (I := I)
    (f := ![f, fun _ => 1, fun x => x, fun _ => 1])
    (g := ![fun _ => 1, fun x => -f x, fun x => -f' x, fun x => f' x * x])
    (fun a ha b hb => by
      have := tangent_le_of_convexOn hf ha hb (hf' b hb)
      simp only [Fin.sum_univ_four, cons_val]
      linarith) hA hH hAI hHI
  simp only [Fin.sum_univ_four, cons_val] at h
  rw [cfc_const_one ℝ A hA.isSelfAdjoint, cfc_const_one ℝ H hH.isSelfAdjoint,
    cfc_id' ℝ A hA.isSelfAdjoint, cfc_neg, cfc_neg, cfc_mul f' (fun x => x) H (hcont _) (hcont _),
    cfc_id' ℝ H hH.isSelfAdjoint] at h
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, trace_neg, Complex.add_re,
    Complex.neg_re, trace_mul_comm A] at h
  simp only [Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  linarith

end MatrixConcentration
