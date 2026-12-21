module

public import MatrixConcentration.Defs
public import MatrixConcentration.ForMathlib.LaplaceTraceFunction

/-!
# The largest and the smallest eigenvalue

The largest eigenvalue of a Hermitian matrix as the least `c` with `A ≤ c I`, its comparison with
the operator norm, its continuity, and the bound `exp (θ λ_max(A)) ≤ tr exp (θ A)`. The smallest
eigenvalue inherits these properties by the relation `λ_min(A) = -λ_max(-A)`.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- Every eigenvalue is at most the largest one. -/
theorem le_lambdaMax_of_mem_spectrum {x : ℝ} (hx : x ∈ spectrum ℝ A) : x ≤ lambdaMax A :=
  le_csSup A.finite_real_spectrum.bddAbove hx

/-- The largest eigenvalue of a Hermitian matrix is an eigenvalue. -/
theorem lambdaMax_mem_spectrum [Nonempty n] (hA : A.IsHermitian) :
    lambdaMax A ∈ spectrum ℝ A :=
  (hA.spectrum_real_eq_range_eigenvalues ▸ Set.range_nonempty _ :
    (spectrum ℝ A).Nonempty).csSup_mem A.finite_real_spectrum

/-- `λ_max(A) ≤ c` if and only if `A ≤ c I`. -/
theorem lambdaMax_le_iff [Nonempty n] (hA : A.IsHermitian) {c : ℝ} :
    lambdaMax A ≤ c ↔ A ≤ algebraMap ℝ (Matrix n n 𝕜) c := by
  rw [le_algebraMap_iff_spectrum_le (ha := hA.isSelfAdjoint)]
  exact ⟨fun h x hx => (le_lambdaMax_of_mem_spectrum hx).trans h,
    fun h => h _ (lambdaMax_mem_spectrum hA)⟩

/-- The largest eigenvalue is at most the operator norm, in absolute value. -/
theorem abs_lambdaMax_le_norm [Nonempty n] (hA : A.IsHermitian) : |lambdaMax A| ≤ ‖A‖ := by
  have h : algebraMap ℝ 𝕜 (lambdaMax A) ∈ spectrum 𝕜 A :=
    (spectrum.algebraMap_mem_iff 𝕜).2 (lambdaMax_mem_spectrum hA)
  simpa using spectrum.norm_le_norm_of_mem h

/-- `λ_max(A) ≤ λ_max(B) + ‖A - B‖`. -/
theorem lambdaMax_le_add_norm_sub [Nonempty n] (hA : A.IsHermitian) (hB : B.IsHermitian) :
    lambdaMax A ≤ lambdaMax B + ‖A - B‖ := by
  rw [lambdaMax_le_iff hA, map_add]
  have h1 := (lambdaMax_le_iff hB).1 le_rfl
  have h2 : A - B ≤ algebraMap ℝ _ ‖A - B‖ :=
    (lambdaMax_le_iff (hA.sub hB)).1 ((le_abs_self _).trans (abs_lambdaMax_le_norm (hA.sub hB)))
  simpa using add_le_add h1 h2

/-- The largest eigenvalue is a `1`-Lipschitz function of a Hermitian matrix, for the operator
norm. -/
theorem abs_lambdaMax_sub_lambdaMax_le [Nonempty n] (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |lambdaMax A - lambdaMax B| ≤ ‖A - B‖ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [lambdaMax_le_add_norm_sub hA hB]
  · linarith [lambdaMax_le_add_norm_sub hB hA, norm_sub_rev A B]

/-- The largest eigenvalue of a random Hermitian matrix is a random variable. -/
theorem measurable_lambdaMax [Nonempty n] {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Matrix n n 𝕜}
    (hY : Measurable Y) (hherm : ∀ ω, (Y ω).IsHermitian) :
    Measurable fun ω => lambdaMax (Y ω) := by
  have hc : Continuous fun A : {A : Matrix n n 𝕜 // A.IsHermitian} => lambdaMax A.1 :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun A B => by
      simpa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm] using
        abs_lambdaMax_sub_lambdaMax_le A.2 B.2).continuous
  exact hc.measurable.comp (hY.subtype_mk (h := hherm))

/-- `exp (θ λ_max(A)) ≤ tr exp (θ A)` (Tropp 2015, (3.2.3)): the left side is an eigenvalue of
`exp (θ A)`, a matrix with positive eigenvalues, and the trace is the sum of the eigenvalues. -/
theorem exp_mul_lambdaMax_le [Nonempty n] (hA : A.IsHermitian) (θ : ℝ) :
    Real.exp (θ * lambdaMax A) ≤ RCLike.re (trace (cfc Real.exp (θ • A))) := by
  rw [← cfc_comp_smul θ Real.exp A (by fun_prop) hA.isSelfAdjoint, hA.re_trace_cfc_eq_sum]
  obtain ⟨i, hi⟩ : lambdaMax A ∈ Set.range hA.eigenvalues :=
    hA.spectrum_real_eq_range_eigenvalues ▸ lambdaMax_mem_spectrum hA
  rw [← hi, ← smul_eq_mul]
  exact Finset.single_le_sum (f := fun i => Real.exp (θ • hA.eigenvalues i))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)

/-! ### The smallest eigenvalue -/

/-- `λ_min(-A) = -λ_max(A)` (Tropp 2015, (2.1.5)). -/
theorem lambdaMin_neg (A : Matrix n n 𝕜) : lambdaMin (-A) = -lambdaMax A := by
  rw [lambdaMin, lambdaMax, ← spectrum.neg_eq, Real.sInf_neg]

/-- `λ_max(-A) = -λ_min(A)` (Tropp 2015, (2.1.5)). -/
theorem lambdaMax_neg (A : Matrix n n 𝕜) : lambdaMax (-A) = -lambdaMin A := by
  rw [← neg_neg A, lambdaMin_neg, neg_neg, neg_neg]

/-- Every eigenvalue is at least the smallest one. -/
theorem lambdaMin_le_of_mem_spectrum {x : ℝ} (hx : x ∈ spectrum ℝ A) : lambdaMin A ≤ x :=
  csInf_le A.finite_real_spectrum.bddBelow hx

/-- The smallest eigenvalue of a Hermitian matrix is an eigenvalue. -/
theorem lambdaMin_mem_spectrum [Nonempty n] (hA : A.IsHermitian) :
    lambdaMin A ∈ spectrum ℝ A :=
  (hA.spectrum_real_eq_range_eigenvalues ▸ Set.range_nonempty _ :
    (spectrum ℝ A).Nonempty).csInf_mem A.finite_real_spectrum

/-- `c ≤ λ_min(A)` if and only if `c I ≤ A`. -/
theorem le_lambdaMin_iff [Nonempty n] (hA : A.IsHermitian) {c : ℝ} :
    c ≤ lambdaMin A ↔ algebraMap ℝ (Matrix n n 𝕜) c ≤ A := by
  rw [algebraMap_le_iff_le_spectrum (ha := hA.isSelfAdjoint)]
  exact ⟨fun h x hx => h.trans (lambdaMin_le_of_mem_spectrum hx),
    fun h => h _ (lambdaMin_mem_spectrum hA)⟩

/-- `|λ_min(A)| ≤ ‖A‖` for a Hermitian matrix `A`. -/
theorem abs_lambdaMin_le_norm [Nonempty n] (hA : A.IsHermitian) : |lambdaMin A| ≤ ‖A‖ := by
  simpa [lambdaMax_neg] using abs_lambdaMax_le_norm hA.neg

/-- The smallest eigenvalue of a random Hermitian matrix is a random variable. -/
theorem measurable_lambdaMin [Nonempty n] {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Matrix n n 𝕜}
    (hY : Measurable Y) (hherm : ∀ ω, (Y ω).IsHermitian) :
    Measurable fun ω => lambdaMin (Y ω) := by
  have hm : Measurable fun ω => -Y ω :=
    .of_eval_matrix _ fun _ _ => hY.eval_matrix.neg
  have h : (fun ω => lambdaMin (Y ω)) = fun ω => -lambdaMax (-Y ω) :=
    funext fun ω => by rw [lambdaMax_neg, neg_neg]
  exact h ▸ (measurable_lambdaMax hm fun ω => (hherm ω).neg).neg

/-- `exp (θ λ_min(A)) ≤ tr exp (θ A)`: for `θ < 0`, the left side is `exp (λ_max(θ A))` by the
relation between the smallest and the largest eigenvalue (Tropp 2015, (2.1.5) and (3.2.3)). -/
theorem exp_mul_lambdaMin_le [Nonempty n] (hA : A.IsHermitian) (θ : ℝ) :
    Real.exp (θ * lambdaMin A) ≤ RCLike.re (trace (cfc Real.exp (θ • A))) := by
  have h := exp_mul_lambdaMax_le hA.neg (-θ)
  rwa [lambdaMax_neg, neg_mul_neg, neg_smul_neg] at h

end MatrixConcentration
