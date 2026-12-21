module

public import Mathlib

/-!
# Eigenvalues and the semidefinite order, and the monotonicity of trace functions

* `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues`: if `⟪S x, x⟫ ≤ ⟪T x, x⟫` for every `x`, then
  each eigenvalue of `S`, in decreasing order, is at most the corresponding eigenvalue of `T`;
* `Matrix.IsHermitian.eigenvalues₀_le_eigenvalues₀`: the same for Hermitian matrices `A ≤ B`;
* `Matrix.IsHermitian.re_trace_cfc_le_re_trace_cfc`: the trace function of a function that is
  monotone on a set `I` is monotone for the semidefinite order, on the matrices with spectrum in
  `I`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

open Module RCLike

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {d : ℕ}

/-- The quadratic form of a symmetric operator in its basis of eigenvectors. -/
theorem re_inner_apply_self_eq_sum {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (hd : finrank 𝕜 E = d)
    (x : E) :
    re (inner 𝕜 (T x) x) =
      ∑ i, hT.eigenvalues hd i * ‖inner 𝕜 (hT.eigenvectorBasis hd i) x‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hd).sum_inner_mul_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT x, hT.apply_eigenvectorBasis, inner_smul_right, mul_assoc, re_ofReal_mul,
    inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm, sq]

/-- If the quadratic form of `S` is at most the quadratic form of `T`, then each eigenvalue of `S`,
in decreasing order, is at most the corresponding eigenvalue of `T`. The proof is the one of the
Courant-Fischer theorem: the span of the first `i + 1` eigenvectors of `S` meets the span of the
eigenvectors of `T` of index at least `i`. -/
theorem eigenvalues_le_eigenvalues {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hd : finrank 𝕜 E = d) (h : ∀ x, re (inner 𝕜 (S x) x) ≤ re (inner 𝕜 (T x) x)) (i : Fin d) :
    hS.eigenvalues hd i ≤ hT.eigenvalues hd i := by
  classical
  set b := hS.eigenvectorBasis hd with hb
  set c := hT.eigenvectorBasis hd with hc
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun j : {j : Fin d // j ≤ i} => b j)
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun j : {j : Fin d // i ≤ j} => c j)
  have hU : finrank 𝕜 U = i + 1 := by
    refine (finrank_span_eq_card
      (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)).trans ?_
    rw [Fintype.card_subtype, ← Fin.card_Iic i]
    congr 1
    ext j
    simp
  have hV : finrank 𝕜 V = d - i := by
    refine (finrank_span_eq_card
      (c.orthonormal.linearIndependent.comp _ Subtype.val_injective)).trans ?_
    rw [Fintype.card_subtype, ← Fin.card_Ici i]
    congr 1
    ext j
    simp
  have hUV : ¬ Disjoint U V := fun hdis => by
    have := Submodule.finrank_add_finrank_le_of_disjoint hdis
    omega
  obtain ⟨x, hxU, hxV, hx⟩ : ∃ x ∈ U, x ∈ V ∧ x ≠ 0 := by
    rw [Submodule.disjoint_def] at hUV
    push Not at hUV
    exact hUV
  have hbx : ∀ j, i < j → inner 𝕜 (b j) x = 0 := fun j hj => by
    refine Submodule.span_induction (p := fun y _ => inner 𝕜 (b j) y = 0) ?_ (by simp)
      (fun y z _ _ hy hz => by simp [inner_add_right, hy, hz])
      (fun a y _ hy => by simp [inner_smul_right, hy]) hxU
    rintro _ ⟨k, rfl⟩
    exact b.orthonormal.2 (ne_of_gt (k.2.trans_lt hj))
  have hcx : ∀ j, j < i → inner 𝕜 (c j) x = 0 := fun j hj => by
    refine Submodule.span_induction (p := fun y _ => inner 𝕜 (c j) y = 0) ?_ (by simp)
      (fun y z _ _ hy hz => by simp [inner_add_right, hy, hz])
      (fun a y _ hy => by simp [inner_smul_right, hy]) hxV
    rintro _ ⟨k, rfl⟩
    exact c.orthonormal.2 (ne_of_lt (hj.trans_le k.2))
  have h1 : hS.eigenvalues hd i * ‖x‖ ^ 2 ≤ re (inner 𝕜 (S x) x) := by
    rw [hS.re_inner_apply_self_eq_sum hd, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt j i with hj | hj
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hd hj) (by positivity)
    · simp [← hb, hbx j hj]
  have h2 : re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hd i * ‖x‖ ^ 2 := by
    rw [hT.re_inner_apply_self_eq_sum hd, ← c.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_or_gt i j with hj | hj
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hd hj) (by positivity)
    · simp [← hc, hcx j hj]
  exact le_of_mul_le_mul_right (h1.trans ((h x).trans h2)) (by positivity)

end LinearMap.IsSymmetric

namespace Matrix.IsHermitian

open scoped MatrixOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- For Hermitian matrices `A ≤ B`, each eigenvalue of `A`, in decreasing order, is at most the
corresponding eigenvalue of `B` (Tropp 2015, Fact 8.3.2). -/
theorem eigenvalues₀_le_eigenvalues₀ (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  refine LinearMap.IsSymmetric.eigenvalues_le_eigenvalues _ _ _ (fun x => ?_) i
  have h1 := (le_iff.1 h).re_dotProduct_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h1
  rw [← inner_re_symm, ← inner_re_symm (𝕜 := 𝕜) x]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h1

/-- For Hermitian matrices `A ≤ B`, each eigenvalue of `A` is at most the corresponding eigenvalue
of `B`. -/
theorem eigenvalues_le_eigenvalues (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) (i : n) :
    hA.eigenvalues i ≤ hB.eigenvalues i :=
  hA.eigenvalues₀_le_eigenvalues₀ hB h _

/-- The trace of a function of a Hermitian matrix is the sum of the values of the function at the
eigenvalues (Tropp 2015, Definition 8.3.1). -/
theorem trace_cfc_eq_sum (hA : A.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f A) = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [trace_diagonal]

/-- The real part of the trace of a function of a Hermitian matrix is the sum of the values of the
function at the eigenvalues. -/
theorem re_trace_cfc_eq_sum (hA : A.IsHermitian) (f : ℝ → ℝ) :
    re (trace (cfc f A)) = ∑ i, f (hA.eigenvalues i) := by
  simp [hA.trace_cfc_eq_sum f]

/-- **Monotone trace functions** (Tropp 2015, Proposition 8.3.3): if `f` is increasing on `I`, and
`A ≤ B` are Hermitian matrices with spectrum in `I`, then `tr f(A) ≤ tr f(B)`. -/
theorem re_trace_cfc_le_re_trace_cfc (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B)
    {I : Set ℝ} (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) {f : ℝ → ℝ}
    (hf : MonotoneOn f I) : re (trace (cfc f A)) ≤ re (trace (cfc f B)) := by
  rw [hA.re_trace_cfc_eq_sum, hB.re_trace_cfc_eq_sum]
  exact Finset.sum_le_sum fun i _ => hf (hAI (hA.eigenvalues_mem_spectrum_real i))
    (hBI (hB.eigenvalues_mem_spectrum_real i)) (hA.eigenvalues_le_eigenvalues hB h i)

end Matrix.IsHermitian
