module

public import MatrixConcentration.Defs

/-! # The spectral norm of the adjacency matrix of a sparse random graph -/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix.Norms.L2Operator

/-- **Feige and Ofek's theorem**, for a random graph with independent edges of any probabilities at
most `d / n`: for every `r > 0` and `K > 0` there is a constant `C` such that, with probability at
least `1 - n ^ (-r)`, every set `S` of vertices whose degrees inside `S` are at most `K d` satisfies
`‖(A - E A)_S‖ ≤ C √d`. Here `A` is the adjacency matrix: symmetric, with entries `0` and `1`, zero
on the diagonal, and with independent entries above it. -/
theorem feigeOfek {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d : ℝ), 2 ≤ n → 1 ≤ d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Matrix (Fin n) (Fin n) ℝ), Measurable A → (∀ ω, (A ω).IsSymm) →
        (∀ ω i, A ω i i = 0) → (∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) →
        iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => A ω e.1.1 e.1.2) μ →
        (∀ i j, μ.real {ω | A ω i j = 1} ≤ d / n) →
        1 - (n : ℝ) ^ (-r) ≤ μ.real {ω | ∀ S : Finset (Fin n),
          (∀ i ∈ S, ∑ j ∈ S, A ω i j ≤ K * d) →
            ‖restrict S (A ω - expect μ A)‖ ≤ C * √d} := by
  sorry

end MatrixConcentration
