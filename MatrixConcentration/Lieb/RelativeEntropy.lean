module

public import MatrixConcentration.Defs
public import MatrixConcentration.Lieb.TraceInequalities
public import MatrixConcentration.Lieb.Kronecker

/-!
# The matrix relative entropy

The matrix relative entropy `D(A; H) = tr (A (log A - log H) - (A - H))` of two positive definite
matrices is nonnegative, by Klein's inequality for `a ↦ a log a - a`, and jointly convex, because it
is the image of an operator convex matrix perspective under an order preserving linear functional.
The nonnegativity is equivalent to a variational formula for the trace.

## Main statements

* `relativeEntropy_nonneg`: Tropp 2015, Proposition 8.1.3.
* `convexOn_relativeEntropy`: Tropp 2015, Theorem 8.1.4 (Lindblad 1973).
* `isGreatest_trace_mul_log`: the variational formula for the trace, Tropp 2015, Lemma 8.1.6.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
* G. Lindblad, *Entropy, information and quantum measurements*, Communications in Mathematical
  Physics 33 (1973), 305-322.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The function `a ↦ a log a - a` is convex on the positive real line. -/
lemma convexOn_mul_log_sub_id :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x * Real.log x - x :=
  (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).sub
    (concaveOn_id (convex_Ioi 0))

/-- The derivative of `a ↦ a log a - a` is the logarithm. -/
lemma hasDerivAt_mul_log_sub_id {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log x) x := by
  have h := (Real.hasDerivAt_mul_log hx).fun_sub (hasDerivAt_id' x)
  rwa [add_sub_cancel_right] at h

/-- The function `a ↦ a log a - a` of a Hermitian matrix. -/
lemma cfc_mul_log_sub_id {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x - x) A = A * cfc Real.log A - A := by
  have hcont := continuousOn_spectrum_real A
  rw [cfc_sub (fun x : ℝ => x * Real.log x) (fun x => x) A (hcont _) (hcont _),
    cfc_mul (fun x : ℝ => x) Real.log A (hcont _) (hcont _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- **The matrix relative entropy is nonnegative** (Tropp 2015, Proposition 8.1.3; Klein's
inequality). -/
theorem relativeEntropy_nonneg {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) :
    0 ≤ relativeEntropy A H := by
  have h := klein convexOn_mul_log_sub_id
    (fun x hx => hasDerivAt_mul_log_sub_id (ne_of_gt hx)) hA.1 hH.1 (spectrum_subset_Ioi hA)
    (spectrum_subset_Ioi hH)
  rw [cfc_mul_log_sub_id hA.1, cfc_mul_log_sub_id hH.1] at h
  rw [relativeEntropy]
  simp only [Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re,
    trace_mul_comm (cfc Real.log H)] at h ⊢
  linarith

/-- **The matrix relative entropy is jointly convex** (Tropp 2015, Theorem 8.1.4; Lindblad 1973).
The proof is the one of Tropp 2015, Section 8.8, with `Hᵀ` in the place of `H` in the matrix
perspective (`relativeEntropy_eq_kroneckerForm`). -/
theorem convexOn_relativeEntropy :
    ConvexOn ℝ {P : Matrix n n ℂ × Matrix n n ℂ | P.1.PosDef ∧ P.2.PosDef}
      (fun P => relativeEntropy P.1 P.2) := by
  have hconv : Convex ℝ {P : Matrix n n ℂ × Matrix n n ℂ | P.1.PosDef ∧ P.2.PosDef} :=
    convex_setOf_posDef.prod convex_setOf_posDef
  refine ⟨hconv, ?_⟩
  rintro ⟨A₁, H₁⟩ ⟨hA₁ : A₁.PosDef, hH₁ : H₁.PosDef⟩ ⟨A₂, H₂⟩
    ⟨hA₂ : A₂.PosDef, hH₂ : H₂.PosDef⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hA : (a • A₁ + (1 - a) • A₂).PosDef := convex_setOf_posDef hA₁ hA₂ ha hb hab
  have hH : (a • H₁ + (1 - a) • H₂).PosDef := convex_setOf_posDef hH₁ hH₂ ha hb hab
  open scoped Kronecker MatrixOrder in
  have h := kroneckerForm_mono (operatorConvexOn_sub_one_sub_log.matrixPerspective_le
    (hA₁.kronecker (PosDef.one (n := n))) (hA₂.kronecker (PosDef.one (n := n)))
    ((PosDef.one (n := n)).kronecker hH₁.transpose)
    ((PosDef.one (n := n)).kronecker hH₂.transpose) ha (by linarith : a ≤ 1))
  rw [← smul_kronecker, ← smul_kronecker, ← add_kronecker, ← kronecker_smul, ← kronecker_smul,
    ← kronecker_add, ← transpose_smul, ← transpose_smul, ← transpose_add,
    ← relativeEntropy_eq_kroneckerForm hA hH, map_add, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, Complex.add_re, Complex.smul_re, Complex.smul_re,
    ← relativeEntropy_eq_kroneckerForm hA₁ hH₁, ← relativeEntropy_eq_kroneckerForm hA₂ hH₂] at h
  exact h

/-- **Variational formula for the trace** (Tropp 2015, Lemma 8.1.6): for a positive definite matrix
`M`, the trace of `M` is the maximum of `tr (T log M - T log T + T)` over the positive definite
matrices `T`, attained at `T = M`. -/
theorem isGreatest_trace_mul_log {M : Matrix n n ℂ} (hM : M.PosDef) :
    IsGreatest ((fun T : Matrix n n ℂ =>
        (trace (T * cfc Real.log M - T * cfc Real.log T + T)).re) '' {T | T.PosDef})
      (trace M).re := by
  refine ⟨⟨M, hM, by simp⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have h := relativeEntropy_nonneg hT hM
  rw [relativeEntropy] at h
  simp only [Matrix.mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re] at h ⊢
  linarith

end MatrixConcentration
