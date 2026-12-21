module

public import MatrixConcentration.Laplace.Eigenvalues
public import MatrixConcentration.ForMathlib.LaplaceIndependence

/-!
# Subadditivity of the matrix cumulant generating function, with a fixed Hermitian term

`lintegral_trace_exp_add_sum_le`: for a fixed Hermitian matrix `H` and independent random Hermitian
matrices `X k`, `E tr exp (H + ∑ X k) ≤ tr exp (H + ∑ log E exp (X k))`. The proof integrates over
one matrix at a time, starting with the last one, and applies `integral_trace_exp_add_le` to it with
the other terms held fixed. The expectation is a Lebesgue integral of a nonnegative function, so
that the integrability of `tr exp (H + ∑ X k)` is a consequence of that of the matrices
`exp (X k)`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [Fintype n] [DecidableEq n] in
/-- A sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ}
    (hA : ∀ k, (A k).IsHermitian) : (∑ k ∈ s, A k).IsHermitian :=
  isSelfAdjoint_sum s fun k _ => hA k

omit [Fintype n] [DecidableEq n] in
/-- A real multiple of a random matrix is a random matrix. -/
theorem measurable_const_smul_matrix (θ : ℝ) {Y : Ω → Matrix n n ℂ} (hY : Measurable Y) :
    Measurable fun ω => θ • Y ω :=
  .of_eval_matrix _ fun _ _ => hY.eval_matrix.const_smul θ

omit [Fintype n] [DecidableEq n] in
/-- A finite sum of random matrices is a random matrix. -/
theorem measurable_matrix_sum {ι : Type*} [Fintype ι] {Y : ι → Ω → Matrix n n ℂ}
    (hY : ∀ k, Measurable (Y k)) : Measurable fun ω => ∑ k, Y k ω :=
  .of_eval_matrix _ fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun k _ => (hY k).eval_matrix

/-- **Tropp 2015, Lemma 3.5.1**, with a fixed Hermitian matrix `H` added to the sum. -/
theorem lintegral_trace_exp_add_sum_le {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (X k ω) i j) μ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    ∫⁻ ω, ENNReal.ofReal (trace (cfc Real.exp (H + ∑ k, X k ω))).re ∂μ ≤
      ENNReal.ofReal (trace (cfc Real.exp
        (H + ∑ k, cfc Real.log (expect μ fun ω => cfc Real.exp (X k ω))))).re := by
  induction N generalizing H with
  | zero => simp
  | succ N ih =>
    set Ξ : Fin (N + 1) → Matrix n n ℂ :=
      fun k => cfc Real.log (expect μ fun ω => cfc Real.exp (X k ω)) with hΞ
    let S : Ω → Matrix n n ℂ := fun ω => ∑ k : Fin N, X k.castSucc ω
    let Y : Ω → Matrix n n ℂ := X (Fin.last N)
    have hSm : Measurable S := measurable_matrix_sum fun k => hmeas _
    have hSh : ∀ ω, (S ω).IsHermitian := fun ω => isHermitian_sum _ fun k => hherm _ ω
    have hSY : IndepFun S Y μ := by
      have h := hindep.indepFun_finsetSum_of_notMem hmeas
        (s := Finset.univ.map Fin.castSuccEmb) (i := Fin.last N) (by simp [Fin.castSucc_ne_last])
      convert h using 1
      funext ω
      simp [S]
    let F : Matrix n n ℂ × Matrix n n ℂ → ENNReal :=
      fun p => ENNReal.ofReal (trace (NormedSpace.exp (H + p.1 + p.2))).re
    have hF : Measurable F := ENNReal.measurable_ofReal.comp
      (continuous_trace_normedSpace_exp.measurable.comp
        ((measurable_fst.const_add H).add measurable_snd))
    have hFeq : ∀ ω ω', F (S ω, Y ω') =
        ENNReal.ofReal (trace (cfc Real.exp (H + S ω + Y ω'))).re := fun ω ω' => by
      simp only [F]
      rw [trace_exp_eq ((hH.add (hSh ω)).add (hherm _ ω'))]
    calc ∫⁻ ω, ENNReal.ofReal (trace (cfc Real.exp (H + ∑ k, X k ω))).re ∂μ
        = ∫⁻ ω, F (S ω, Y ω) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [hFeq, Fin.sum_univ_castSucc, ← add_assoc]
      _ = ∫⁻ ω, ∫⁻ ω', F (S ω, Y ω') ∂μ ∂μ := hSY.lintegral_comp_prodMk hSm (hmeas _) hF
      _ ≤ ∫⁻ ω, ENNReal.ofReal (trace (cfc Real.exp (H + S ω + Ξ (Fin.last N)))).re ∂μ := by
          refine lintegral_mono fun ω => ?_
          simp only [hFeq]
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_trace_exp_add (hH.add (hSh ω)) (hmeas _) (hherm _) (hint _))
            (.of_forall fun ω' => trace_exp_nonneg ((hH.add (hSh ω)).add (hherm _ ω')))]
          exact ENNReal.ofReal_le_ofReal
            (integral_trace_exp_add_le (hH.add (hSh ω)) (hmeas _) (hherm _) (hint _))
      _ = ∫⁻ ω, ENNReal.ofReal
            (trace (cfc Real.exp (H + Ξ (Fin.last N) + ∑ k : Fin N, X k.castSucc ω))).re ∂μ := by
          simp only [S, add_right_comm H]
      _ ≤ ENNReal.ofReal
            (trace (cfc Real.exp (H + Ξ (Fin.last N) + ∑ k : Fin N, Ξ k.castSucc))).re :=
          ih (fun k => hmeas _) (hindep.precomp (Fin.castSucc_injective N)) (fun k => hherm _)
            (fun k => hint _) (hH.add (isHermitian_cfc _ _))
      _ = ENNReal.ofReal (trace (cfc Real.exp (H + ∑ k, Ξ k))).re := by
          rw [Fin.sum_univ_castSucc, add_assoc, add_comm (Ξ (Fin.last N))]

/-- For independent random Hermitian matrices whose exponentials are integrable, the trace
exponential of the sum is integrable. -/
theorem integrable_trace_exp_sum {N : ℕ} {X : Fin N → Ω → Matrix n n ℂ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ) (hherm : ∀ k ω, (X k ω).IsHermitian)
    (hint : ∀ k i j, Integrable (fun ω => cfc Real.exp (X k ω) i j) μ) :
    Integrable (fun ω => (trace (cfc Real.exp (∑ k, X k ω))).re) μ := by
  have hm : Measurable fun ω => (trace (cfc Real.exp (∑ k, X k ω))).re :=
    measurable_trace_exp (measurable_matrix_sum hmeas)
      fun ω => isHermitian_sum _ fun k => hherm k ω
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (.of_forall fun ω => trace_exp_nonneg (isHermitian_sum _ fun k => hherm k ω))).1 ?_
  have h := lintegral_trace_exp_add_sum_le hmeas hindep hherm hint (H := 0) isHermitian_zero
  simp only [zero_add] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

end MatrixConcentration
