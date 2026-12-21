module

public import MatrixConcentration.Laplace.LambdaMax

/-!
# Real symmetric matrices as complex Hermitian matrices

The entrywise embedding of the real symmetric matrices into the complex Hermitian matrices preserves
the real spectrum, hence the largest eigenvalue and the operator norm, and it commutes with
products, sums and expectations.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : Type*}

/-- The complex matrix with the entries of a real matrix. -/
noncomputable def toComplex (A : Matrix n n ℝ) : Matrix n n ℂ :=
  A.map Complex.ofRealHom

@[simp]
theorem toComplex_apply (A : Matrix n n ℝ) (i j : n) : toComplex A i j = (A i j : ℂ) := rfl

/-- The embedding of a real symmetric matrix is Hermitian. -/
theorem isHermitian_toComplex {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (toComplex A).IsHermitian := by
  ext i j
  simpa using hA.apply i j

/-- The embedding commutes with finite sums. -/
theorem toComplex_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℝ) :
    toComplex (∑ k ∈ s, A k) = ∑ k ∈ s, toComplex (A k) := by
  ext i j
  simp [Matrix.sum_apply]

/-- The embedding commutes with products. -/
theorem toComplex_mul [Fintype n] (A B : Matrix n n ℝ) :
    toComplex (A * B) = toComplex A * toComplex B :=
  Matrix.map_mul

/-- The embedding commutes with expectations. -/
theorem toComplex_expect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix n n ℝ) : toComplex (expect μ X) = expect μ fun ω => toComplex (X ω) := by
  ext i j
  simp [expect, integral_complex_ofReal]

/-- The embedding is measurable. -/
theorem measurable_toComplex : Measurable (toComplex : Matrix n n ℝ → Matrix n n ℂ) :=
  .of_eval_matrix _ fun _ _ => Complex.measurable_ofReal.comp Matrix.measurable_apply

variable [Fintype n] [DecidableEq n]

/-- The embedding preserves the real spectrum: `det (x I - A)` is the same for both matrices. -/
theorem spectrum_toComplex (A : Matrix n n ℝ) : spectrum ℝ (toComplex A) = spectrum ℝ A := by
  ext x
  have h : algebraMap ℝ (Matrix n n ℂ) x - toComplex A =
      Complex.ofRealHom.mapMatrix (algebraMap ℝ (Matrix n n ℝ) x - A) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  rw [spectrum.mem_iff, spectrum.mem_iff, h, Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  simp

/-- The embedding preserves the largest eigenvalue. -/
theorem lambdaMax_toComplex (A : Matrix n n ℝ) : lambdaMax (toComplex A) = lambdaMax A := by
  rw [lambdaMax, lambdaMax, spectrum_toComplex]

/-- The embedding of a symmetric matrix preserves the operator norm, which is the largest absolute
value of an eigenvalue. -/
theorem norm_toComplex [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ‖toComplex A‖ = ‖A‖ := by
  have h1 := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) (toComplex A)
    (isHermitian_toComplex hA).isSelfAdjoint
  have h2 := IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) A
    hA.isSelfAdjoint
  rw [spectrum_toComplex] at h1
  exact h1.unique h2

end MatrixConcentration
