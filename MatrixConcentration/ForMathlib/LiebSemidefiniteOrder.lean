module

public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus

/-!
# The semidefinite order under conjugation, inversion and block decomposition

## Main statements

* `Matrix.conjTranspose_mul_mul_mono`: if `A ≤ B`, then `Kᴴ * A * K ≤ Kᴴ * B * K` for every matrix
  `K`.
* `Matrix.PosDef.one_le_inv`: if `A` is positive definite and `A ≤ 1`, then `1 ≤ A⁻¹`.
* `Matrix.posSemidef_fromBlocks_diagonal_iff`: a block diagonal matrix is positive semidefinite if
  and only if its two blocks are.
-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder MatrixOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

omit [Fintype n] in
/-- The conjugation by a matrix, possibly rectangular, preserves the semidefinite order. -/
theorem conjTranspose_mul_mul_mono {A B : Matrix m m 𝕜} (h : A ≤ B) (K : Matrix m n 𝕜) :
    Kᴴ * A * K ≤ Kᴴ * B * K := by
  rw [le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (le_iff.1 h).conjTranspose_mul_mul_same K

/-- If the eigenvalues of a positive definite matrix are at most `1`, then the eigenvalues of its
inverse are at least `1`. -/
theorem PosDef.one_le_inv [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosDef) (h : A ≤ 1) :
    1 ≤ A⁻¹ := by
  rw [← map_one (algebraMap ℝ (Matrix n n 𝕜)),
    le_algebraMap_iff_spectrum_le (ha := hA.1.isSelfAdjoint)] at h
  rw [hA.inv_eq_cfc, ← map_one (algebraMap ℝ (Matrix n n 𝕜))]
  exact algebraMap_le_cfc _ _ A
    (fun a ha => (one_le_inv₀ (hA.pos_of_mem_spectrum ha)).2 (h a ha))
    (continuousOn_spectrum_real A _) hA.1.isSelfAdjoint

/-- A block diagonal matrix is positive semidefinite if and only if its two blocks are. -/
theorem posSemidef_fromBlocks_diagonal_iff [DecidableEq m] [DecidableEq n] {A : Matrix m m 𝕜}
    {D : Matrix n n 𝕜} : (fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  refine ⟨fun h => ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩, fun h => ?_⟩
  have hsum : fromBlocks A 0 0 D =
      (fromCols (1 : Matrix m m 𝕜) (0 : Matrix m n 𝕜))ᴴ * A * fromCols 1 0 +
        (fromCols (0 : Matrix n m 𝕜) (1 : Matrix n n 𝕜))ᴴ * D * fromCols 0 1 := by
    ext (i | i) (j | j) <;>
      simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
  rw [hsum]
  exact (h.1.conjTranspose_mul_mul_same _).add (h.2.conjTranspose_mul_mul_same _)

end Matrix
