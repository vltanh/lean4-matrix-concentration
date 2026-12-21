module

public import Mathlib

/-!
# Iterated integration over two independent random variables

`ProbabilityTheory.IndepFun.lintegral_comp_prodMk`: for independent random variables `S` and `Y`,
`E F(S, Y)` is the expectation over `S` of the expectation over an independent copy of `Y`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace α]
  [MeasurableSpace β]

/-- For independent `S` and `Y`, the integral of `F (S, Y)` is an iterated integral, first over a
copy of `Y` with `S` fixed, then over `S`. -/
theorem IndepFun.lintegral_comp_prodMk [IsFiniteMeasure μ] {S : Ω → α} {Y : Ω → β}
    (h : IndepFun S Y μ) (hS : Measurable S) (hY : Measurable Y) {F : α × β → ENNReal}
    (hF : Measurable F) :
    ∫⁻ ω, F (S ω, Y ω) ∂μ = ∫⁻ ω, ∫⁻ ω', F (S ω, Y ω') ∂μ ∂μ := by
  rw [← lintegral_map hF (hS.prodMk hY),
    (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hY.aemeasurable).1 h,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hS]
  refine lintegral_congr fun ω => ?_
  exact lintegral_map (hF.comp measurable_prodMk_left) hY

end ProbabilityTheory
