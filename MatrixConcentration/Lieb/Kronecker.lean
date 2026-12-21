module

public import MatrixConcentration.Lieb.Perspective
public import MatrixConcentration.Defs
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The matrix relative entropy as a matrix perspective

For positive definite matrices `A` and `H`, the matrices `A ⊗ 1` and `1 ⊗ Hᵀ` commute, and their
matrix perspective for the function `f(a) = a - 1 - log a` is
`(A log A) ⊗ 1 - A ⊗ (log H)ᵀ - (A ⊗ 1 - 1 ⊗ Hᵀ)`. The linear functional
`φ(M) = ιᴴ M ι` with `ι = vec 1` preserves the semidefinite order and satisfies
`φ(A ⊗ B) = tr (A Bᵀ)`, so it sends this perspective to the relative entropy `D(A; H)`.

The transpose of `H` is needed for complex matrices, because
`ιᴴ (A ⊗ B) ι = ∑ i, ∑ j, A i j * B i j` is `tr (A Bᵀ)`, which differs in general from `tr (A B)`
when `B` is Hermitian and not symmetric.

## Main statements

* `kroneckerForm`: the linear functional `φ` (Tropp 2015, Section 8.7.6).
* `kroneckerForm_kronecker`: `φ(A ⊗ B) = tr (A Bᵀ)` (Tropp 2015, equation (8.7.4)).
* `kroneckerForm_mono`: `φ` preserves the semidefinite order (Tropp 2015, equation (8.7.5)).
* `relativeEntropy_eq_kroneckerForm`: `D(A; H) = φ(Ψ_f(A ⊗ 1; 1 ⊗ Hᵀ))` (Tropp 2015, equation
  (8.8.1)).
-/

@[expose] public section

namespace MatrixConcentration

open Matrix Set
open scoped ComplexOrder MatrixOrder Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear functional `φ(M) = ιᴴ M ι` with `ι = vec 1` on the matrices indexed by `n × n`
(Tropp 2015, Section 8.7.6). -/
noncomputable def kroneckerForm (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix (n × n) (n × n) ℂ →ₗ[ℂ] ℂ where
  toFun M := star (vec (1 : Matrix n n ℂ)) ⬝ᵥ (M *ᵥ vec (1 : Matrix n n ℂ))
  map_add' M N := by rw [add_mulVec, dotProduct_add]
  map_smul' c M := by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply]

/-- The functional `φ` extracts a trace from a Kronecker product: `φ(A ⊗ B) = tr (A Bᵀ)`
(Tropp 2015, equation (8.7.4), where the matrices are real symmetric or the second factor is
transposed). -/
theorem kroneckerForm_kronecker (A B : Matrix n n ℂ) :
    kroneckerForm n (A ⊗ₖ B) = trace (A * Bᵀ) := by
  change star (vec (1 : Matrix n n ℂ)) ⬝ᵥ ((A ⊗ₖ B) *ᵥ vec (1 : Matrix n n ℂ)) = _
  rw [kronecker_mulVec_vec, star_vec_dotProduct_vec, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, ← trace_transpose, transpose_mul, transpose_transpose]

/-- The functional `φ` preserves the semidefinite order (Tropp 2015, equation (8.7.5)). -/
theorem kroneckerForm_mono {M N : Matrix (n × n) (n × n) ℂ} (h : M ≤ N) :
    (kroneckerForm n M).re ≤ (kroneckerForm n N).re := by
  have h' : 0 ≤ kroneckerForm n (N - M) :=
    (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg (vec (1 : Matrix n n ℂ))
  rw [map_sub] at h'
  have h'' := (Complex.le_def.1 h').1
  rw [Complex.sub_re, Complex.zero_re] at h''
  linarith

/-- The matrix perspective of `f(a) = a - 1 - log a` at the commuting matrices `A ⊗ 1` and `1 ⊗ B`
is `(A log A) ⊗ 1 - A ⊗ log B - (A ⊗ 1 - 1 ⊗ B)` (Tropp 2015, Section 8.8). -/
theorem matrixPerspective_kronecker {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    matrixPerspective (fun a => a - 1 - Real.log a) (A ⊗ₖ (1 : Matrix n n ℂ))
        ((1 : Matrix n n ℂ) ⊗ₖ B) =
      (A * cfc Real.log A) ⊗ₖ (1 : Matrix n n ℂ) - A ⊗ₖ cfc Real.log B -
        (A ⊗ₖ (1 : Matrix n n ℂ) - (1 : Matrix n n ℂ) ⊗ₖ B) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hcomm : Commute (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have harg : ((1 : Matrix n n ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ))⁻¹ = A⁻¹ ⊗ₖ B := by
    rw [inv_kronecker, inv_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hneg : (-(A * cfc Real.log A)) ⊗ₖ (1 : Matrix n n ℂ) =
      -((A * cfc Real.log A) ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← neg_one_smul ℂ, smul_kronecker, neg_one_smul]
  rw [matrixPerspective_eq_of_commute _ (hA.kronecker PosDef.one) hcomm, harg,
    cfc_sub_one_sub_log (hA.inv.kronecker hB).1, hA.inv.cfc_log_kronecker hB, hA.cfc_log_inv,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.one_mul, hneg]
  abel

/-- The matrix relative entropy is the image of a matrix perspective under the functional `φ`:
`D(A; H) = φ(Ψ_f(A ⊗ 1; 1 ⊗ Hᵀ))` with `f(a) = a - 1 - log a` (Tropp 2015, equation (8.8.1)). -/
theorem relativeEntropy_eq_kroneckerForm {A H : Matrix n n ℂ} (hA : A.PosDef) (hH : H.PosDef) :
    relativeEntropy A H = (kroneckerForm n (matrixPerspective (fun a => a - 1 - Real.log a)
      (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ Hᵀ))).re := by
  rw [matrixPerspective_kronecker hA hH.transpose, cfc_transpose hH.1, map_sub, map_sub, map_sub,
    kroneckerForm_kronecker, kroneckerForm_kronecker, kroneckerForm_kronecker,
    kroneckerForm_kronecker, transpose_one, transpose_transpose, transpose_transpose,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, relativeEntropy, Matrix.mul_sub, trace_sub,
    trace_sub, trace_sub]

end MatrixConcentration
