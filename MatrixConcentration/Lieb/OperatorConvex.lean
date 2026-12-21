module

public import MatrixConcentration.ForMathlib.LiebFunctionalCalculus

/-!
# Operator convex functions

A function `f` on an interval `I` is operator convex when
`f(τ A + (1 - τ) H) ≤ τ f(A) + (1 - τ) f(H)` in the semidefinite order for all Hermitian matrices
`A` and `H` of every size with spectrum in `I` and all `τ ∈ [0, 1]`.

## Main statements

* `OperatorConvexOn`: the definition (Tropp 2015, Definition 8.4.5).
* `OperatorConvexOn.le`: the inequality for matrices indexed by any finite type.
* `log_operator_concave`: the logarithm is operator concave (Tropp 2015, Proposition 8.4.8).
* `operatorConvexOn_sub_one_sub_log`: `a ↦ a - 1 - log a` is operator convex on `(0, ∞)`.
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder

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

/-- **The logarithm is operator concave** (Tropp 2015, Proposition 8.4.8): for positive definite
matrices `A` and `H` and `τ ∈ [0, 1]`, `τ log A + (1 - τ) log H ≤ log (τ A + (1 - τ) H)`. This is
the case of matrices of `CFC.concaveOn_log`, the operator concavity of the logarithm in a unital
C⋆-algebra. -/
theorem log_operator_concave {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    τ • cfc Real.log A + (1 - τ) • cfc Real.log H ≤ cfc Real.log (τ • A + (1 - τ) • H) := by
  open scoped Matrix.Norms.L2Operator in
  exact (CFC.concaveOn_log (A := Matrix n n ℂ)).2 hA.isStrictlyPositive hH.isStrictlyPositive h0
    (sub_nonneg.2 h1) (add_sub_cancel τ 1)

/-- A Hermitian matrix with positive spectrum is positive definite. -/
lemma posDef_of_spectrum_subset {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ Ioi 0) : A.PosDef :=
  hA.posDef_iff_eigenvalues_pos.2 fun i => hAI (hA.eigenvalues_mem_spectrum_real i)

/-- The function `a ↦ a - 1 - log a` of a positive definite matrix. -/
lemma cfc_sub_one_sub_log {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun a : ℝ => a - 1 - Real.log a) A = A - 1 - cfc Real.log A := by
  have hcont := continuousOn_spectrum_real A
  rw [cfc_sub (fun a : ℝ => a - 1) Real.log A (hcont _) (hcont _),
    cfc_sub (fun a : ℝ => a) (fun _ => 1) A (hcont _) (hcont _), cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const_one ℝ A hA.isSelfAdjoint]

/-- The function `a ↦ a - 1 - log a` is operator convex on the positive real line: it is the sum of
an affine function and of the negative logarithm (Tropp 2015, Section 8.8). -/
theorem operatorConvexOn_sub_one_sub_log :
    OperatorConvexOn (Ioi 0) fun a => a - 1 - Real.log a := by
  intro d A H hA hH hAI hHI τ h0 h1
  have hcomb : (τ • A + (1 - τ) • H).IsHermitian :=
    (hA.smul (.all τ)).add (hH.smul (.all (1 - τ)))
  rw [cfc_sub_one_sub_log hA, cfc_sub_one_sub_log hH, cfc_sub_one_sub_log hcomb]
  have h := log_operator_concave (posDef_of_spectrum_subset hA hAI)
    (posDef_of_spectrum_subset hH hHI) h0 h1
  have hone : (1 : Matrix (Fin d) (Fin d) ℂ) = τ • 1 + (1 - τ) • 1 := by
    rw [← add_smul, add_sub_cancel, one_smul]
  calc τ • A + (1 - τ) • H - 1 - cfc Real.log (τ • A + (1 - τ) • H)
      ≤ τ • A + (1 - τ) • H - 1 - (τ • cfc Real.log A + (1 - τ) • cfc Real.log H) :=
        sub_le_sub_left h _
    _ = τ • (A - 1 - cfc Real.log A) + (1 - τ) • (H - 1 - cfc Real.log H) := by
        nth_rw 1 [hone]
        module

end MatrixConcentration
