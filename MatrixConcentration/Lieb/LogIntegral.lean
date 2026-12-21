module

public import MatrixConcentration.ForMathlib.LaplaceMatrixIntegral
public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus

/-!
# An integral representation of the logarithm

The logarithm of a positive number and the logarithm of a positive definite matrix are integrals of
inverses (Tropp 2015, Proposition 8.4.1):
`log a = ∫_0^∞ (1/(1 + u) - 1/(a + u)) du` and
`log A = ∫_0^∞ ((1 + u)⁻¹ I - (A + u I)⁻¹) du`.
The scalar formula follows from the antiderivative `log (1 + u) - log (a + u)`, which tends to `0`
at infinity. The matrix formula is the scalar formula at each eigenvalue of `A`.

## Main statements

* `log_eq_integral`, `cfc_log_eq_integral`: the two formulas.
* `integrableOn_one_div_sub_one_div`, `integrableOn_smul_one_sub_inv`: the integrands are
  integrable.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory Set Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### The logarithm of a positive number -/

/-- An antiderivative of `1/(1 + u) - 1/(a + u)`. -/
lemma hasDerivAt_log_one_add_sub_log_add {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    HasDerivAt (fun u => Real.log (1 + u) - Real.log (a + u)) (1 / (1 + u) - 1 / (a + u)) u :=
  (((hasDerivAt_id' u).const_add 1).log (by positivity)).sub
    (((hasDerivAt_id' u).const_add a).log (by positivity))

/-- `log ((1 + u) / (a + u))` tends to `0` as `u` tends to infinity. -/
lemma tendsto_log_one_add_sub_log_add (a : ℝ) :
    Tendsto (fun u => Real.log (1 + u) - Real.log (a + u)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (1 - a) / (a + u)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ a tendsto_id).const_div_atTop _
  have h2 : Tendsto (fun u : ℝ => Real.log (1 + (1 - a) / (a + u))) atTop (𝓝 0) := by
    simpa using (h1.const_add 1).log (by norm_num)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with u hu
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
  have hua : 0 < a + u := by linarith [(le_max_right 0 (-a)).trans_lt hu]
  rw [← Real.log_div (by positivity) hua.ne']
  congr 1
  field_simp
  ring

/-- The function `1/(1 + u) - 1/(a + u)`, which has a constant sign, is integrable on `(0, ∞)`. -/
lemma integrableOn_one_div_sub_one_div {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => 1 / (1 + u) - 1 / (a + u)) (Ioi 0) := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun u => Real.log (1 + u) - Real.log (a + u))
      (1 / (1 + u) - 1 / (a + u)) u := fun u hu => hasDerivAt_log_one_add_sub_log_add ha hu
  rcases le_total 1 a with h | h
  · refine integrableOn_Ioi_deriv_of_nonneg' hd (fun u (hu : 0 < u) => ?_)
      (tendsto_log_one_add_sub_log_add a)
    exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith))
  · refine integrableOn_Ioi_deriv_of_nonpos' hd (fun u (hu : 0 < u) => ?_)
      (tendsto_log_one_add_sub_log_add a)
    exact sub_nonpos.2 (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- **Integral representation of the logarithm** of a positive number (Tropp 2015,
Proposition 8.4.1): `log a = ∫_0^∞ (1/(1 + u) - 1/(a + u)) du`. -/
theorem log_eq_integral {a : ℝ} (ha : 0 < a) :
    Real.log a = ∫ u in Ioi (0 : ℝ), (1 / (1 + u) - 1 / (a + u)) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => hasDerivAt_log_one_add_sub_log_add ha hu) (integrableOn_one_div_sub_one_div ha)
    (tendsto_log_one_add_sub_log_add a)]
  simp

/-! ### The logarithm of a positive definite matrix -/

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The matrix `(1 + u)⁻¹ I - (A + u I)⁻¹` in terms of the eigenvalues and of an orthonormal basis
of eigenvectors of `A`. -/
lemma smul_one_sub_inv_eq (hA : A.PosDef) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u)⁻¹ • (1 : Matrix n n ℂ) - (A + u • (1 : Matrix n n ℂ))⁻¹ =
      ∑ k, (1 / (1 + u) - 1 / (hA.1.eigenvalues k + u)) • vecMulVec (hA.1.eigenvectorBasis k)
        (star (hA.1.eigenvectorBasis k).ofLp) := by
  have hcont := continuousOn_spectrum_real A
  rw [← hA.1.cfc_eq_sum_smul fun a => 1 / (1 + u) - 1 / (a + u), hA.inv_add_smul_one hu]
  simp only [one_div]
  rw [cfc_sub (fun _ : ℝ => (1 + u)⁻¹) (fun a => (a + u)⁻¹) A (hcont _) (hcont _),
    cfc_const _ A hA.1.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- The function `u ↦ (1 + u)⁻¹ I - (A + u I)⁻¹` is integrable on `(0, ∞)`. -/
theorem integrableOn_smul_one_sub_inv (hA : A.PosDef) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ • (1 : Matrix n n ℂ) - (A + u • (1 : Matrix n n ℂ))⁻¹)
      (Ioi 0) := by
  refine (integrable_finsetSum Finset.univ fun k _ => (integrableOn_one_div_sub_one_div
    (hA.eigenvalues_pos k)).smul_const (vecMulVec (hA.1.eigenvectorBasis k)
      (star (hA.1.eigenvectorBasis k).ofLp))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (smul_one_sub_inv_eq hA (le_of_lt hu)).symm

/-- **Integral representation of the logarithm** of a positive definite matrix (Tropp 2015,
Proposition 8.4.1): `log A = ∫_0^∞ ((1 + u)⁻¹ I - (A + u I)⁻¹) du`. -/
theorem cfc_log_eq_integral (hA : A.PosDef) :
    cfc Real.log A =
      ∫ u in Ioi (0 : ℝ), ((1 + u)⁻¹ • (1 : Matrix n n ℂ) - (A + u • (1 : Matrix n n ℂ))⁻¹) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => smul_one_sub_inv_eq hA (le_of_lt hu),
    integral_finsetSum _ fun k _ => (integrableOn_one_div_sub_one_div
      (hA.eigenvalues_pos k)).smul_const _, hA.1.cfc_eq_sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_const, ← log_eq_integral (hA.eigenvalues_pos k)]

end MatrixConcentration
