module

public import MatrixConcentration.Defs
public import MatrixConcentration.ForMathlib.LaplaceTraceFunction

/-!
# The largest eigenvalue

The largest eigenvalue of a Hermitian matrix as the least `c` with `A ≤ c I`, its comparison with
the operator norm, its continuity, and the bound `exp (θ λ_max(A)) ≤ tr exp (θ A)`.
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

end MatrixConcentration
