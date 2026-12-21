module

public import MatrixConcentration.Lieb.RelativeEntropy
public import MatrixConcentration.ForMathlib.LiebPartialMaximization

/-!
# Lieb's concavity theorem for the trace exponential

The trace exponential `tr exp (H + log A)` is the maximum over positive definite `T` of
`tr (T H) + tr A - D(T; A)`, which is jointly concave in `(T, A)` because the matrix relative
entropy is jointly convex. Partial maximization preserves concavity.

## References

* E. H. Lieb, *Convex trace functions and the Wigner-Yanase-Dyson conjecture*, Advances in
  Mathematics 11 (1973), 267-288.
* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace exponential as a maximum (Tropp 2015, equation (8.1.2)): for a Hermitian matrix `H`,
`tr exp (H + log A)` is the maximum of `tr (T H) + tr A - D(T; A)` over the positive definite
matrices `T`. The matrix `A` is positive definite in the source; the identity uses only that
`log A` is Hermitian. -/
theorem isGreatest_trace_exp_add_log {H : Matrix n n ℂ} (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    IsGreatest ((fun T : Matrix n n ℂ =>
        (trace (T * H)).re + (trace A).re - relativeEntropy T A) '' {T | T.PosDef})
      (trace (cfc Real.exp (H + cfc Real.log A))).re := by
  have hM : (H + cfc Real.log A).IsHermitian := hH.add (isHermitian_cfc Real.log A)
  have h := isGreatest_trace_mul_log (posDef_cfc_exp hM)
  rw [cfc_log_cfc_exp hM] at h
  convert h using 3 with T
  rw [relativeEntropy]
  simp only [Matrix.mul_sub, Matrix.mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  ring

/-- **Lieb's theorem** (Lieb 1973, Theorem 6; Tropp 2015, Theorem 8.1.1): for a fixed Hermitian
matrix `H`, the map `A ↦ tr exp (H + log A)` is concave on the positive definite matrices. -/
theorem lieb {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n ℂ | A.PosDef}
      (fun A => (trace (cfc Real.exp (H + cfc Real.log A))).re) := by
  have hbracket : ConcaveOn ℝ ({T : Matrix n n ℂ | T.PosDef} ×ˢ {A : Matrix n n ℂ | A.PosDef})
      (fun P => (trace (P.1 * H)).re + (trace P.2).re - relativeEntropy P.1 P.2) := by
    refine ConcaveOn.sub ⟨convex_setOf_posDef.prod convex_setOf_posDef, ?_⟩ convexOn_relativeEntropy
    rintro ⟨T₁, A₁⟩ - ⟨T₂, A₂⟩ - a b - - -
    simp only [Prod.smul_mk, Prod.mk_add_mk, Matrix.add_mul, Matrix.smul_mul, trace_add,
      trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
    exact le_of_eq (by ring)
  exact hbracket.of_isLUB_prod ⟨1, PosDef.one⟩
    fun A _ => (isGreatest_trace_exp_add_log hH A).isLUB

end MatrixConcentration
