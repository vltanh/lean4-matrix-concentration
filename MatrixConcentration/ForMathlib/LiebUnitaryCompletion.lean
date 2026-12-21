module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Completion of orthonormal columns to a unitary matrix

A matrix `K` with orthonormal columns, `Kᴴ * K = 1`, can be completed by further columns `L` to a
matrix `Q = [K L]` with `Qᴴ * Q = 1` and `Q * Qᴴ = 1`.
-/

@[expose] public section

namespace Matrix

/-- Orthonormal columns can be completed to a unitary matrix: if `Kᴴ * K = 1`, then there are
columns `L` such that `fromCols K L` is unitary. -/
theorem exists_unitary_fromCols {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {K : Matrix m n 𝕜} (hK : Kᴴ * K = 1) :
    ∃ (r : ℕ) (L : Matrix m (Fin r) 𝕜),
      (fromCols K L)ᴴ * fromCols K L = 1 ∧ fromCols K L * (fromCols K L)ᴴ = 1 := by
  let v : n → EuclideanSpace 𝕜 m := fun j => WithLp.toLp 2 (fun i => K i j)
  have hinner : ∀ x y : EuclideanSpace 𝕜 m, inner 𝕜 x y = ∑ i, star (x i) * y i := fun x y => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun hK i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hinner, ← h]
    rfl
  have hcard : Fintype.card n ≤ Fintype.card m := by
    simpa using hv.linearIndependent.fintype_card_le_finrank
  let r := Fintype.card m - Fintype.card n
  let w : n ⊕ Fin r → EuclideanSpace 𝕜 m := Sum.elim v 0
  have hw : Orthonormal 𝕜 ((Set.range Sum.inl).domRestrict w) := by
    have h : (Set.range (Sum.inl : n → n ⊕ Fin r)).domRestrict w =
        v ∘ (Equiv.ofInjective Sum.inl Sum.inl_injective).symm := by
      ext ⟨_, j, rfl⟩ i
      simp [w]
    rw [h]
    exact hv.comp _ (Equiv.injective _)
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, r]; omega)
  have hQ : ∀ i c, fromCols K (of fun i k => b (Sum.inr k) i) i c = b c i := by
    rintro i (j | k)
    · rw [fromCols_apply_inl, hb _ ⟨j, rfl⟩]
      rfl
    · rfl
  have hQQ : (fromCols K (of fun i k => b (Sum.inr k) i))ᴴ *
      fromCols K (of fun i k => b (Sum.inr k) i) = 1 := by
    ext c d
    rw [Matrix.mul_apply, Matrix.one_apply, ← b.inner_eq_ite c d, hinner]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_apply, hQ, hQ]
  refine ⟨r, of fun i k => b (Sum.inr k) i, hQQ, ?_⟩
  refine (mul_eq_one_comm_of_card_eq _ _ _ ?_).1 hQQ
  simp only [Fintype.card_sum, Fintype.card_fin, r]
  omega

end Matrix
