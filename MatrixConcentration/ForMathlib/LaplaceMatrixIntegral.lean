module

public import Mathlib

/-!
# Integrals of matrix-valued functions

The Bochner integral of a function with values in complex matrices, for the operator norm, is taken
entry by entry.

`ContinuousOn.measurable_comp`: a function that is continuous on a set, composed with a measurable
function with values in this set, is measurable.
-/

@[expose] public section

open MeasureTheory

/-- A function that is continuous on a set, composed with a measurable function with values in this
set, is measurable. -/
theorem ContinuousOn.measurable_comp {α E F : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {f : E → F} {s : Set E} (hf : ContinuousOn f s) {g : α → E} (hg : Measurable g)
    (hgs : ∀ a, g a ∈ s) : Measurable fun a => f (g a) :=
  (continuousOn_iff_continuous_domRestrict.1 hf).measurable.comp (hg.subtype_mk (h := hgs))

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {α n : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype n]
/-- The entry `(i, j)` of a matrix, as a continuous linear form. -/
noncomputable def entryCLM (i j : n) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)

@[simp]
theorem entryCLM_apply (i j : n) (A : Matrix n n ℂ) : entryCLM i j A = A i j := rfl

variable [DecidableEq n] {X : α → Matrix n n ℂ}

/-- A function with values in matrices is integrable if and only if its entries are. -/
theorem integrable_iff_forall_entry :
    Integrable X μ ↔ ∀ i j, Integrable (fun a => X a i j) μ := by
  refine ⟨fun h i j => (entryCLM i j).integrable_comp h, fun h => ?_⟩
  have hX : X = fun a => ∑ i, ∑ j, X a i j • Matrix.single i j (1 : ℂ) := by
    funext a
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X a)]
    simp [Matrix.smul_single]
  rw [hX]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (h i j).smul_const _

/-- The entries of the integral are the integrals of the entries. -/
theorem integral_apply_entry (hX : Integrable X μ) (i j : n) :
    (∫ a, X a ∂μ) i j = ∫ a, X a i j ∂μ :=
  ((entryCLM i j).integral_comp_comm hX).symm

end Matrix
