module

public import MatrixConcentration.Laplace.TraceExp

/-!
# One step of the subadditivity of the matrix cumulant generating function

`integral_trace_exp_add_le` is Corollary 3.4.2 of Tropp 2015: for a fixed Hermitian matrix `H` and a
random Hermitian matrix `X`, `E tr exp (H + X) ≤ tr exp (H + log E exp X)`. It is Jensen's
inequality for the concave function `A ↦ tr exp (H + log A)` of Lieb's theorem at the random matrix
`exp X`. Mathlib's form of Jensen's inequality takes a concave function that is continuous on a
closed convex set, while the cone of positive definite matrices is open. The inequality is therefore
applied to `ε I + exp X` on the closed convex set `{A | ε I ≤ A}`; the left side is increasing in
`ε`, and the right side is continuous at `ε = 0`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {A B H : Matrix n n ℂ}

/-- The function `A ↦ tr exp (H + log A)` is continuous on the positive definite matrices. -/
theorem continuousOn_trace_exp_add_log (hH : H.IsHermitian) :
    ContinuousOn (fun A : Matrix n n ℂ => (trace (cfc Real.exp (H + cfc Real.log A))).re)
      {A | A.PosDef} := by
  have h1 : ContinuousOn (fun A : Matrix n n ℂ => cfc Real.log A) {A | A.PosDef} :=
    CFC.continuousOn_log.mono fun A hA => ⟨hA.isHermitian.isSelfAdjoint, hA.isUnit⟩
  refine (continuous_trace_normedSpace_exp.comp_continuousOn
    (continuousOn_const (c := H).add h1)).congr fun A _ => ?_
  exact trace_exp_eq (hH.add (isHermitian_cfc _ _))

/-- The function `A ↦ tr exp (H + log A)` is increasing on the positive definite matrices. -/
theorem trace_exp_add_log_mono (hH : H.IsHermitian) (hA : A.PosDef) (h : A ≤ B) :
    (trace (cfc Real.exp (H + cfc Real.log A))).re ≤
      (trace (cfc Real.exp (H + cfc Real.log B))).re :=
  trace_exp_mono (hH.add (isHermitian_cfc _ _)) (hH.add (isHermitian_cfc _ _))
    (add_le_add_right (cfc_log_le_cfc_log hA h) H)

/-- `tr exp (H + log A) ≤ exp ‖H‖ tr A` for a positive definite matrix `A`. -/
theorem norm_trace_exp_add_log_le (hH : H.IsHermitian) (hA : A.PosDef) :
    ‖(trace (cfc Real.exp (H + cfc Real.log A))).re‖ ≤ Real.exp ‖H‖ * (trace A).re := by
  have h := trace_exp_add_le hH (isHermitian_cfc Real.log A)
  rw [hA.cfc_exp_cfc_log] at h
  rwa [Real.norm_of_nonneg (trace_exp_nonneg (hH.add (isHermitian_cfc _ _)))]

/-- If `ε I ≤ A` with `ε > 0`, then `A` is positive definite. -/
theorem posDef_of_algebraMap_le {ε : ℝ} (hε : 0 < ε) (h : algebraMap ℝ _ ε ≤ A) : A.PosDef := by
  rw [← isStrictlyPositive_iff_posDef]
  refine IsStrictlyPositive.of_le ?_ h
  exact ((Ne.isUnit hε.ne').map (algebraMap ℝ (Matrix n n ℂ))).isStrictlyPositive
    (algebraMap_nonneg _ hε.le)

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix n n ℂ}

/-- The exponential of a random Hermitian matrix is a random matrix. -/
theorem measurable_cfc_exp (hX : Measurable X) (hherm : ∀ ω, (X ω).IsHermitian) :
    Measurable fun ω => cfc Real.exp (X ω) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have h : (fun ω => cfc Real.exp (X ω)) = fun ω => NormedSpace.exp (X ω) :=
    funext fun ω => CFC.real_exp_eq_normedSpace_exp (hherm ω).isSelfAdjoint
  rw [h]
  exact NormedSpace.exp_continuous.measurable.comp hX

/-- The trace exponential of a random Hermitian matrix is a random variable. -/
theorem measurable_trace_exp (hX : Measurable X) (hherm : ∀ ω, (X ω).IsHermitian) :
    Measurable fun ω => (trace (cfc Real.exp (X ω))).re := by
  simp_rw [fun ω => trace_exp_eq (hherm ω)]
  exact continuous_trace_normedSpace_exp.measurable.comp hX

omit [DecidableEq n] in
/-- The trace of an integrable random matrix is integrable. -/
theorem integrable_re_trace (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) :
    Integrable (fun ω => (trace (X ω)).re) μ := by
  simp only [trace, diag]
  exact (integrable_finsetSum _ fun i _ => hX i i).re

/-- If the exponential of a random Hermitian matrix `X` is integrable, then so is
`tr exp (H + X)`. -/
theorem integrable_trace_exp_add (hH : H.IsHermitian) (hX : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian)
    (hint : ∀ i j, Integrable (fun ω => cfc Real.exp (X ω) i j) μ) :
    Integrable (fun ω => (trace (cfc Real.exp (H + X ω))).re) μ := by
  refine ((integrable_re_trace hint).const_mul (Real.exp ‖H‖)).mono'
    (measurable_trace_exp (hX.const_add H) fun ω => hH.add (hherm ω)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (trace_exp_nonneg (hH.add (hherm ω)))]
  exact trace_exp_add_le hH (hherm ω)

/-- **Tropp 2015, Corollary 3.4.2**: for a fixed Hermitian matrix `H` and a random Hermitian matrix
`X` whose exponential is integrable, `E tr exp (H + X) ≤ tr exp (H + log E exp X)`. -/
theorem integral_trace_exp_add_le [IsProbabilityMeasure μ] (hH : H.IsHermitian) (hX : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian)
    (hint : ∀ i j, Integrable (fun ω => cfc Real.exp (X ω) i j) μ) :
    ∫ ω, (trace (cfc Real.exp (H + X ω))).re ∂μ ≤
      (trace (cfc Real.exp (H + cfc Real.log (expect μ fun ω => cfc Real.exp (X ω))))).re := by
  set M := expect μ fun ω => cfc Real.exp (X ω) with hM
  have hMpos : M.PosDef := posDef_expect hint fun ω => posDef_cfc_exp (hherm ω)
  let g : Matrix n n ℂ → ℝ := fun A => (trace (cfc Real.exp (H + cfc Real.log A))).re
  have hYint : Integrable (fun ω => cfc Real.exp (X ω)) μ := integrable_iff_forall_entry.2 hint
  -- Jensen's inequality for `ε I + exp X`
  have key : ∀ ε : ℝ, 0 < ε →
      ∫ ω, (trace (cfc Real.exp (H + X ω))).re ∂μ ≤ g (algebraMap ℝ _ ε + M) := by
    intro ε hε
    let Z : Ω → Matrix n n ℂ := fun ω => algebraMap ℝ _ ε + cfc Real.exp (X ω)
    have hZmem : ∀ ω, Z ω ∈ Set.Ici (algebraMap ℝ (Matrix n n ℂ) ε) := fun ω =>
      le_add_of_nonneg_right (posDef_cfc_exp (hherm ω)).posSemidef.nonneg
    have hsub : Set.Ici (algebraMap ℝ (Matrix n n ℂ) ε) ⊆ {A | A.PosDef} := fun A hA =>
      posDef_of_algebraMap_le hε hA
    have hgc : ContinuousOn g (Set.Ici (algebraMap ℝ (Matrix n n ℂ) ε)) :=
      (continuousOn_trace_exp_add_log hH).mono hsub
    have hZint : Integrable Z μ := (integrable_const _).add hYint
    have hZmeas : Measurable Z := (measurable_cfc_exp hX hherm).const_add _
    have hgZmeas : Measurable fun ω => g (Z ω) :=
      hgc.measurable_comp hZmeas hZmem
    have hgZ : Integrable (fun ω => g (Z ω)) μ := by
      have h1 : Integrable (fun ω => Real.exp ‖H‖ * (trace (Z ω)).re) μ :=
        (integrable_re_trace (integrable_iff_forall_entry.1 hZint)).const_mul _
      have h2 : ∀ ω, ‖g (Z ω)‖ ≤ Real.exp ‖H‖ * (trace (Z ω)).re := fun ω =>
        norm_trace_exp_add_log_le hH (hsub (hZmem ω))
      exact h1.mono' hgZmeas.aestronglyMeasurable (.of_forall h2)
    have hJ := ((lieb hH).subset hsub (convex_Ici _)).le_map_integral hgc isClosed_Ici
      (.of_forall hZmem) hZint hgZ
    have hEZ : ∫ ω, Z ω ∂μ = algebraMap ℝ _ ε + M := by
      rw [integral_add (integrable_const _) hYint, integral_const, probReal_univ, one_smul,
        hM, expect_eq_integral hint]
    rw [hEZ] at hJ
    refine (integral_mono (integrable_trace_exp_add hH hX hherm hint) hgZ fun ω => ?_).trans hJ
    have h3 := trace_exp_add_log_mono hH (posDef_cfc_exp (hherm ω))
      (le_add_of_nonneg_left (algebraMap_nonneg (Matrix n n ℂ) hε.le) :
        cfc Real.exp (X ω) ≤ Z ω)
    rwa [cfc_log_cfc_exp (hherm ω)] at h3
  -- the limit `ε → 0`
  have hlim : Tendsto (fun ε : ℝ => g (algebraMap ℝ _ ε + M)) (𝓝[>] 0) (𝓝 (g M)) := by
    have h1 : Tendsto (fun ε : ℝ => algebraMap ℝ (Matrix n n ℂ) ε + M) (𝓝[>] 0)
        (𝓝[{A | A.PosDef}] M) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous fun ε : ℝ => algebraMap ℝ (Matrix n n ℂ) ε + M :=
          (continuous_algebraMap ℝ _).add continuous_const
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact posDef_of_algebraMap_le hε (le_add_of_nonneg_right hMpos.posSemidef.nonneg)
    exact (continuousOn_trace_exp_add_log hH M hMpos).tendsto.comp h1
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

end MatrixConcentration
