module

public import MatrixConcentration.Lieb.Inverse
public import MatrixConcentration.Lieb.LogIntegral

/-!
# The logarithm is operator monotone and operator concave

The integral representation `log A = ∫_0^∞ ((1 + u)⁻¹ I - (A + u I)⁻¹) du` transfers to the
logarithm the monotonicity and the convexity properties of the inverse, because the integral
preserves the semidefinite order.

## Main statements

* `cfc_log_le_cfc_log`, `operatorMonotoneOn_log`: the logarithm is operator monotone (Tropp 2015,
  Proposition 8.4.4), for matrices and as a statement on the function.
* `log_operator_concave`, `operatorConvexOn_neg_log`: the logarithm is operator concave (Tropp 2015,
  Proposition 8.4.8), for matrices and as a statement on the function.
* `operatorConvexOn_sub_one_sub_log`: `a ↦ a - 1 - log a` is operator convex on `(0, ∞)`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}

/-- **The logarithm is operator monotone** (Tropp 2015, Proposition 8.4.4, announced there as
(2.1.18)): `log A ≤ log B` for positive definite matrices `A ≤ B`. In the integral representation of
the logarithm, the integrand `(1 + u)⁻¹ I - (A + u I)⁻¹` is at most `(1 + u)⁻¹ I - (B + u I)⁻¹`. -/
theorem cfc_log_le_cfc_log (hA : A.PosDef) (h : A ≤ B) : cfc Real.log A ≤ cfc Real.log B := by
  have hB : B.PosDef := by
    have h1 := hA.add_posSemidef (Matrix.le_iff.1 h)
    rwa [add_sub_cancel] at h1
  rw [cfc_log_eq_integral hA, cfc_log_eq_integral hB]
  refine setIntegral_mono_on (integrableOn_smul_one_sub_inv hA) (integrableOn_smul_one_sub_inv hB)
    measurableSet_Ioi fun u hu => ?_
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right (neg_inv_add_smul_one_le hA hB h (le_of_lt hu)) _

/-- The logarithm is operator monotone on the positive real line (Tropp 2015,
Proposition 8.4.4). -/
theorem operatorMonotoneOn_log : OperatorMonotoneOn (Ioi 0) Real.log :=
  fun _ _ _ hA _ hAI _ h => cfc_log_le_cfc_log (posDef_of_spectrum_subset hA hAI) h

/-- **The logarithm is operator concave** (Tropp 2015, Proposition 8.4.8): for positive definite
matrices `A` and `H` and `τ ∈ [0, 1]`, `τ log A + (1 - τ) log H ≤ log (τ A + (1 - τ) H)`. In the
integral representation of the logarithm, the inequality between the integrands is the operator
convexity of the inverse. -/
theorem log_operator_concave {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    τ • cfc Real.log A + (1 - τ) • cfc Real.log H ≤ cfc Real.log (τ • A + (1 - τ) • H) := by
  have hcomb : (τ • A + (1 - τ) • H).PosDef :=
    convex_setOf_posDef hA hH h0 (sub_nonneg.2 h1) (add_sub_cancel τ 1)
  have hiA := (integrableOn_smul_one_sub_inv hA).fun_smul τ
  have hiH := (integrableOn_smul_one_sub_inv hH).fun_smul (1 - τ)
  rw [cfc_log_eq_integral hA, cfc_log_eq_integral hH, cfc_log_eq_integral hcomb, ← integral_smul,
    ← integral_smul, ← integral_add hiA hiH]
  refine setIntegral_mono_on (hiA.add hiH) (integrableOn_smul_one_sub_inv hcomb)
    measurableSet_Ioi fun u hu => ?_
  have h := inv_operator_convex hA hH (le_of_lt hu) h0 h1
  calc τ • ((1 + u)⁻¹ • (1 : Matrix n n ℂ) - (A + u • (1 : Matrix n n ℂ))⁻¹) +
        (1 - τ) • ((1 + u)⁻¹ • (1 : Matrix n n ℂ) - (H + u • (1 : Matrix n n ℂ))⁻¹)
      = (1 + u)⁻¹ • (1 : Matrix n n ℂ) - (τ • (A + u • (1 : Matrix n n ℂ))⁻¹ +
          (1 - τ) • (H + u • (1 : Matrix n n ℂ))⁻¹) := by module
    _ ≤ (1 + u)⁻¹ • (1 : Matrix n n ℂ) - (τ • A + (1 - τ) • H + u • (1 : Matrix n n ℂ))⁻¹ :=
        sub_le_sub_left h _

/-- The negative logarithm is operator convex on the positive real line, that is, the logarithm is
operator concave (Tropp 2015, Proposition 8.4.8 and Definition 8.4.5). -/
theorem operatorConvexOn_neg_log : OperatorConvexOn (Ioi 0) fun a => -Real.log a := by
  intro d A H hA hH hAI hHI τ h0 h1
  have h := neg_le_neg (log_operator_concave (posDef_of_spectrum_subset hA hAI)
    (posDef_of_spectrum_subset hH hHI) h0 h1)
  rw [cfc_neg, cfc_neg, cfc_neg]
  refine h.trans_eq ?_
  module

/-- The function `a ↦ a - 1 - log a` of a Hermitian matrix. -/
lemma cfc_sub_one_sub_log {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun a : ℝ => a - 1 - Real.log a) A = A - 1 - cfc Real.log A := by
  have hcont := continuousOn_spectrum_real A
  rw [cfc_sub (fun a : ℝ => a - 1) Real.log A (hcont _) (hcont _),
    cfc_sub (fun a : ℝ => a) (fun _ => 1) A (hcont _) (hcont _), cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const_one ℝ A hA.isSelfAdjoint]

/-- The function `a ↦ a - 1 - log a` is operator convex on the positive real line: it is the sum of
an affine function and of the negative logarithm (Tropp 2015, Section 8.8). -/
theorem operatorConvexOn_sub_one_sub_log :
    OperatorConvexOn (Ioi 0) fun a => a - 1 - Real.log a := by
  intro d A H hA hH hAI hHI τ h0 h1
  have hcomb : (τ • A + (1 - τ) • H).IsHermitian :=
    (hA.smul (.all τ)).add (hH.smul (.all (1 - τ)))
  rw [cfc_sub_one_sub_log hA, cfc_sub_one_sub_log hH, cfc_sub_one_sub_log hcomb]
  have h := log_operator_concave (posDef_of_spectrum_subset hA hAI)
    (posDef_of_spectrum_subset hH hHI) h0 h1
  have hone : (1 : Matrix (Fin d) (Fin d) ℂ) = τ • 1 + (1 - τ) • 1 := by
    rw [← add_smul, add_sub_cancel, one_smul]
  calc τ • A + (1 - τ) • H - 1 - cfc Real.log (τ • A + (1 - τ) • H)
      ≤ τ • A + (1 - τ) • H - 1 - (τ • cfc Real.log A + (1 - τ) • cfc Real.log H) :=
        sub_le_sub_left h _
    _ = τ • (A - 1 - cfc Real.log A) + (1 - τ) • (H - 1 - cfc Real.log H) := by
        nth_rw 1 [hone]
        module

end MatrixConcentration
