module

public import MatrixConcentration.Laplace.Master
public import MatrixConcentration.ForMathlib.LaplaceExpRemainder

/-!
# Bounds for the matrix moment and cumulant generating functions of a bounded random matrix

Lemma 6.6.2 of Tropp 2015: a random Hermitian matrix `X` with mean zero and `λ_max(X) ≤ L` satisfies
`E exp (θ X) ≤ exp (g(θ) E X²)` and `log E exp (θ X) ≤ g(θ) E X²`, where
`g(θ) = (θ²/2) / (1 - θ L / 3)`, for `θ > 0` with `θ L < 3`. The integrability of `X²` is a
hypothesis: `X` is bounded only above, so it does not follow from the other ones. Tropp assumes in
Section 2.2.1 that the random variables are regular enough for the expectations that he takes.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {L θ : ℝ}

/-- The expansion of the exponential of a Hermitian matrix, with a remainder term in which the
matrix appears on both sides (Tropp 2015, (6.6.5)). -/
theorem cfc_exp_smul_eq (hA : A.IsHermitian) (θ : ℝ) :
    cfc Real.exp (θ • A) =
      1 + θ • A + A * cfc (fun x => θ ^ 2 * expRemainder (θ * x)) A * A := by
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ A) := fun f =>
    A.finite_real_spectrum.continuousOn f
  have hA' : IsSelfAdjoint A := hA.isSelfAdjoint
  have h1 : (fun x : ℝ => Real.exp (θ • x)) =
      fun x => (1 + θ * x) + x * (θ ^ 2 * expRemainder (θ * x)) * x := by
    funext x
    rw [smul_eq_mul, exp_eq_add_expRemainder]
    ring
  rw [← cfc_comp_smul θ Real.exp A (by fun_prop) hA', h1, cfc_add A _ _ (hc _) (hc _),
    cfc_const_add 1 _ A (hc _) hA', cfc_const_mul_id θ A hA', map_one,
    cfc_mul (fun x => x * (θ ^ 2 * expRemainder (θ * x))) (fun x => x) A (hc _) (hc _),
    cfc_mul (fun x => x) _ A (hc _) (hc _), cfc_id' ℝ A hA']

/-- If `λ_max(A) ≤ L`, then `exp (θ A) ≤ I + θ A + (θ²/2) / (1 - θ L / 3) A²`. -/
theorem cfc_exp_smul_le [Nonempty n] (hA : A.IsHermitian) (hL : lambdaMax A ≤ L) (hL0 : 0 ≤ L)
    (hθ : 0 < θ) (hθL : θ * L < 3) :
    cfc Real.exp (θ • A) ≤ 1 + θ • A + (θ ^ 2 / 2 / (1 - θ * L / 3)) • (A * A) := by
  have hA' : IsSelfAdjoint A := hA.isSelfAdjoint
  have hf : cfc (fun x => θ ^ 2 * expRemainder (θ * x)) A ≤
      algebraMap ℝ _ (θ ^ 2 * expRemainder (θ * L)) := by
    refine cfc_le_algebraMap _ _ A (fun x hx => ?_) (A.finite_real_spectrum.continuousOn _) hA'
    exact mul_le_mul_of_nonneg_left (monotone_expRemainder (mul_le_mul_of_nonneg_left
      ((le_lambdaMax_of_mem_spectrum hx).trans hL) hθ.le)) (sq_nonneg θ)
  have hg : θ ^ 2 * expRemainder (θ * L) ≤ θ ^ 2 / 2 / (1 - θ * L / 3) := by
    calc θ ^ 2 * expRemainder (θ * L) ≤ θ ^ 2 * (1 / 2 / (1 - θ * L / 3)) :=
          mul_le_mul_of_nonneg_left (expRemainder_le (by positivity) hθL) (sq_nonneg θ)
      _ = θ ^ 2 / 2 / (1 - θ * L / 3) := by ring
  rw [cfc_exp_smul_eq hA]
  refine add_le_add_right ?_ _
  calc A * cfc (fun x => θ ^ 2 * expRemainder (θ * x)) A * A
      ≤ A * algebraMap ℝ _ (θ ^ 2 * expRemainder (θ * L)) * A := by
        simpa [hA'.star_eq] using star_left_conjugate_le_conjugate hf A
    _ = (θ ^ 2 * expRemainder (θ * L)) • (A * A) := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
    _ ≤ (θ ^ 2 / 2 / (1 - θ * L / 3)) • (A * A) :=
        smul_le_smul_of_nonneg_right hg (by simpa [hA'.star_eq] using star_mul_self_nonneg A)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Matrix n n ℂ}

omit [IsProbabilityMeasure μ] in
/-- The expectation of the square of a random Hermitian matrix is Hermitian. -/
theorem isHermitian_expect_mul_self (hherm : ∀ ω, (X ω).IsHermitian)
    (hint2 : ∀ i j, Integrable (fun ω => (X ω * X ω) i j) μ) :
    (expect μ fun ω => X ω * X ω).IsHermitian :=
  IsSelfAdjoint.of_nonneg (expect_nonneg hint2 (.of_forall fun ω => by
    simpa [(hherm ω).isSelfAdjoint.star_eq] using star_mul_self_nonneg (X ω)))

/-- A random Hermitian matrix that is bounded above has an integrable exponential:
`0 ≤ exp (θ X) ≤ exp (θ L) I`. -/
theorem integrable_cfc_exp_smul [Nonempty n] (hmeas : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian) (hL : ∀ᵐ ω ∂μ, lambdaMax (X ω) ≤ L) (hθ : 0 < θ) (i j : n) :
    Integrable (fun ω => cfc Real.exp (θ • X ω) i j) μ := by
  refine integrable_iff_forall_entry.1 (Integrable.of_bound (C := Real.exp (θ * L))
    (measurable_cfc_exp (measurable_const_smul_matrix θ hmeas)
      fun ω => isHermitian_smul θ (hherm ω)).aestronglyMeasurable ?_) i j
  filter_upwards [hL] with ω hω
  have h0 : 0 ≤ cfc Real.exp (θ • X ω) := cfc_nonneg fun x _ => (Real.exp_pos x).le
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos _).le h0,
    ← cfc_comp_smul θ Real.exp (X ω) (by fun_prop) (hherm ω).isSelfAdjoint]
  refine cfc_le_algebraMap _ _ _ (fun x hx => Real.exp_le_exp.2 ?_) (by fun_prop)
    (hherm ω).isSelfAdjoint
  exact mul_le_mul_of_nonneg_left ((le_lambdaMax_of_mem_spectrum hx).trans hω) hθ.le

/-- A random Hermitian matrix of positive dimension with mean zero and `λ_max(X) ≤ L` almost surely
has `0 ≤ L`: the expectation of `L I - X` is `L I`. -/
theorem nonneg_of_expect_eq_zero [Nonempty n] (hherm : ∀ ω, (X ω).IsHermitian)
    (hint : ∀ i j, Integrable (fun ω => X ω i j) μ) (hmean : expect μ X = 0)
    (hL : ∀ᵐ ω ∂μ, lambdaMax (X ω) ≤ L) : 0 ≤ L := by
  have h : expect μ X ≤ expect μ fun _ => algebraMap ℝ (Matrix n n ℂ) L :=
    expect_mono hint (fun i j => integrable_const _) (by
      filter_upwards [hL] with ω hω using (lambdaMax_le_iff (hherm ω)).1 hω)
  have h2 : (expect μ fun _ => algebraMap ℝ (Matrix n n ℂ) L) = algebraMap ℝ _ L := by
    ext i j
    simp [expect]
  rw [hmean, h2, ← lambdaMax_le_iff isHermitian_zero] at h
  have h0 : (0 : ℝ) ∈ spectrum ℝ (0 : Matrix n n ℂ) := by simp
  exact (le_lambdaMax_of_mem_spectrum h0).trans h

/-- If `X` is a random Hermitian matrix such that the entries of `X` and of `X²` are integrable,
`E X = 0` and `λ_max(X) ≤ L` almost surely, and if `θ > 0` and `θ L < 3`, then
`E exp (θ X) ≤ I + g(θ) E X²` with `g(θ) = (θ²/2) / (1 - θ L / 3)`. -/
theorem expect_cfc_exp_smul_le_one_add [Nonempty n] (hmeas : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian) (hint : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hint2 : ∀ i j, Integrable (fun ω => (X ω * X ω) i j) μ) (hmean : expect μ X = 0)
    (hL : ∀ᵐ ω ∂μ, lambdaMax (X ω) ≤ L) (hθ : 0 < θ) (hθL : θ * L < 3) :
    (expect μ fun ω => cfc Real.exp (θ • X ω)) ≤
      1 + (θ ^ 2 / 2 / (1 - θ * L / 3)) • expect μ fun ω => X ω * X ω := by
  have hL0 := nonneg_of_expect_eq_zero hherm hint hmean hL
  set g := θ ^ 2 / 2 / (1 - θ * L / 3)
  have hi1 : ∀ i j, Integrable (fun ω => (1 + θ • X ω + g • (X ω * X ω)) i j) μ := fun i j =>
    ((integrable_const _).add ((hint i j).smul θ)).add ((hint2 i j).smul g)
  refine (expect_mono (integrable_cfc_exp_smul hmeas hherm hL hθ) hi1 (by
    filter_upwards [hL] with ω hω using cfc_exp_smul_le (hherm ω) hω hL0 hθ hθL)).trans_eq ?_
  ext i j
  have hm : ∫ ω, X ω i j ∂μ = 0 := congrFun (congrFun hmean i) j
  have h1 : Integrable (fun ω => (1 : Matrix n n ℂ) i j + θ • X ω i j) μ :=
    (integrable_const _).add ((hint i j).smul θ)
  have h2 : Integrable (fun ω => θ • X ω i j) μ := (hint i j).smul θ
  have h3 : Integrable (fun ω => g • (X ω * X ω) i j) μ := (hint2 i j).smul g
  simp only [expect, of_apply, Matrix.add_apply, Matrix.smul_apply]
  rw [integral_add h1 h3, integral_add (integrable_const _) h2, integral_smul, integral_smul, hm]
  simp

/-- **Matrix Bernstein, bound for the moment generating function** (Tropp 2015, Lemma 6.6.2): if `X`
is a random Hermitian matrix such that the entries of `X` and of `X²` are integrable, `E X = 0` and
`λ_max(X) ≤ L` almost surely, and if `θ > 0` and `θ L < 3`, then `E exp (θ X) ≤ exp (g(θ) E X²)`
with `g(θ) = (θ²/2) / (1 - θ L / 3)`. -/
theorem expect_cfc_exp_smul_le [Nonempty n] (hmeas : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian) (hint : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hint2 : ∀ i j, Integrable (fun ω => (X ω * X ω) i j) μ) (hmean : expect μ X = 0)
    (hL : ∀ᵐ ω ∂μ, lambdaMax (X ω) ≤ L) (hθ : 0 < θ) (hθL : θ * L < 3) :
    (expect μ fun ω => cfc Real.exp (θ • X ω)) ≤
      cfc Real.exp ((θ ^ 2 / 2 / (1 - θ * L / 3)) • expect μ fun ω => X ω * X ω) := by
  refine (expect_cfc_exp_smul_le_one_add hmeas hherm hint hint2 hmean hL hθ hθL).trans ?_
  set B := (θ ^ 2 / 2 / (1 - θ * L / 3)) • expect μ fun ω => X ω * X ω with hB
  have hB' : IsSelfAdjoint B := isHermitian_smul _ (isHermitian_expect_mul_self hherm hint2)
  calc 1 + B = cfc (fun x : ℝ => 1 + x) B := by
        rw [cfc_const_add 1 (fun x => x) B (by fun_prop) hB', cfc_id' ℝ B hB', map_one]
    _ ≤ cfc Real.exp B :=
        cfc_mono (fun x _ => by linarith [Real.add_one_le_exp x]) (by fun_prop) (by fun_prop)

/-- **Matrix Bernstein, bound for the cumulant generating function** (Tropp 2015, Lemma 6.6.2): if
`X` is a random Hermitian matrix such that the entries of `X` and of `X²` are integrable, `E X = 0`
and `λ_max(X) ≤ L` almost surely, and if `θ > 0` and `θ L < 3`, then
`log E exp (θ X) ≤ g(θ) E X²` with `g(θ) = (θ²/2) / (1 - θ L / 3)`. -/
theorem cfc_log_expect_cfc_exp_smul_le [Nonempty n] (hmeas : Measurable X)
    (hherm : ∀ ω, (X ω).IsHermitian) (hint : ∀ i j, Integrable (fun ω => X ω i j) μ)
    (hint2 : ∀ i j, Integrable (fun ω => (X ω * X ω) i j) μ) (hmean : expect μ X = 0)
    (hL : ∀ᵐ ω ∂μ, lambdaMax (X ω) ≤ L) (hθ : 0 < θ) (hθL : θ * L < 3) :
    cfc Real.log (expect μ fun ω => cfc Real.exp (θ • X ω)) ≤
      (θ ^ 2 / 2 / (1 - θ * L / 3)) • expect μ fun ω => X ω * X ω := by
  have h := cfc_log_le_cfc_log (posDef_expect (integrable_cfc_exp_smul hmeas hherm hL hθ)
    fun ω => posDef_cfc_exp (isHermitian_smul θ (hherm ω)))
    (expect_cfc_exp_smul_le hmeas hherm hint hint2 hmean hL hθ hθL)
  rwa [cfc_log_cfc_exp (isHermitian_smul _ (isHermitian_expect_mul_self hherm hint2))] at h

end MatrixConcentration
