module

public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus

/-!
# Operator monotone and operator convex functions

A function `f` on an interval `I` is operator monotone when `A ≤ H` implies `f(A) ≤ f(H)`, and
operator convex when `f(τ A + (1 - τ) H) ≤ τ f(A) + (1 - τ) f(H)` for all `τ ∈ [0, 1]`, in the
semidefinite order, for all Hermitian matrices `A` and `H` of every size with spectrum in `I`.

## Main statements

* `OperatorMonotoneOn`: the definition (Tropp 2015, Definition 8.4.2).
* `OperatorConvexOn`: the definition (Tropp 2015, Definition 8.4.5).
* `OperatorConvexOn.le`: the inequality for matrices indexed by any finite type.

## References

* J. A. Tropp, *An Introduction to Matrix Concentration Inequalities*, Foundations and Trends in
  Machine Learning 8 (2015), 1-230, arXiv:1501.01571. The results have the numbers of arXiv.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder

/-- `f` is **operator monotone** on the interval `I` (Tropp 2015, Definition 8.4.2): `A ≤ H`
implies `f(A) ≤ f(H)` in the semidefinite order for all Hermitian matrices `A` and `H` of the same
size with spectrum in `I`. -/
def OperatorMonotoneOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A H : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → H.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ H ⊆ I → A ≤ H → cfc f A ≤ cfc f H

/-- `f` is **operator convex** on the interval `I` (Tropp 2015, Definition 8.4.5): the inequality
`f(τ A + (1 - τ) H) ≤ τ f(A) + (1 - τ) f(H)` holds in the semidefinite order for all Hermitian
matrices `A` and `H` of the same size with spectrum in `I` and all `τ ∈ [0, 1]`. -/
def OperatorConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A H : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → H.IsHermitian →
    spectrum ℝ A ⊆ I → spectrum ℝ H ⊆ I → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      cfc f (τ • A + (1 - τ) • H) ≤ τ • cfc f A + (1 - τ) • cfc f H

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectrum of a matrix is invariant under reindexing. -/
lemma spectrum_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n ℂ)
    (e : m ≃ n) : spectrum ℝ (A.submatrix e e) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (reindexAlgEquiv ℝ ℂ e.symm) A

/-- The inequality of an operator convex function holds for matrices indexed by any finite type. -/
theorem OperatorConvexOn.le {I : Set ℝ} {f : ℝ → ℝ} (hf : OperatorConvexOn I f)
    {A H : Matrix n n ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    (hHI : spectrum ℝ H ⊆ I) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    cfc f (τ • A + (1 - τ) • H) ≤ τ • cfc f A + (1 - τ) • cfc f H := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hcomb : (τ • A + (1 - τ) • H).IsHermitian :=
    (hA.smul (.all τ)).add (hH.smul (.all (1 - τ)))
  have h := hf _ (A.submatrix e e) (H.submatrix e e) (hA.submatrix e) (hH.submatrix e)
    ((spectrum_submatrix_equiv A e).trans_subset hAI)
    ((spectrum_submatrix_equiv H e).trans_subset hHI) τ h0 h1
  rw [cfc_submatrix_equiv hA, cfc_submatrix_equiv hH] at h
  have hc : τ • A.submatrix e e + (1 - τ) • H.submatrix e e =
      (τ • A + (1 - τ) • H).submatrix e e := rfl
  rw [hc, cfc_submatrix_equiv hcomb, Matrix.le_iff] at h
  rw [Matrix.le_iff]
  exact (posSemidef_submatrix_equiv e).1 h

/-- The spectrum of a positive definite matrix is contained in the positive real line. -/
lemma spectrum_subset_Ioi {A : Matrix n n ℂ} (hA : A.PosDef) : spectrum ℝ A ⊆ Ioi 0 :=
  fun _ hx => hA.pos_of_mem_spectrum hx

/-- A Hermitian matrix with positive spectrum is positive definite. -/
lemma posDef_of_spectrum_subset {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ Ioi 0) : A.PosDef :=
  hA.posDef_iff_eigenvalues_pos.2 fun i => hAI (hA.eigenvalues_mem_spectrum_real i)

end MatrixConcentration
