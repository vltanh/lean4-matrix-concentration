module

public import MatrixConcentration

/-!
# Solution: the spectral norm of a sparse random graph

The statements of `palomar/SparseRandomGraphs/Challenge.lean`, word for word, proved from the
library.
-/

@[expose] public section

namespace SparseRandomGraphsChallenge

open MatrixConcentration Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-! ### Checks of the definitions -/

/-- The expectation of a random matrix with entries `0` and `1` is the matrix of the probabilities
that the entries are `1`. -/
theorem expect_eq_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    (h01 : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) (i j : Fin n) :
    expect μ A i j = μ.real {ω | A ω i j = 1} := by
  have h1 : (fun ω => A ω i j) = Set.indicator {ω | A ω i j = 1} 1 := by
    ext ω
    rcases h01 ω i j with h | h <;> simp [Set.indicator, h]
  have h2 : Measurable fun ω => A ω i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  rw [expect, Matrix.of_apply, h1, integral_indicator_one (s := {ω | A ω i j = 1})
    (h2 (measurableSet_singleton 1))]

/-- `restrict S M = D M D`, where `D` is the diagonal matrix with entries `1` on `S` and `0` outside
`S`. -/
theorem restrict_eq_mul {n : ℕ} (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    restrict S M = diagonal (fun i => if i ∈ S then 1 else 0) * M *
      diagonal (fun i => if i ∈ S then 1 else 0) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [restrict, hi, hj]

/-! ### The spectral norm -/

/-- **Feige and Ofek's theorem**, for a random graph with independent edges of any probabilities at
most `d / n`: for every `r > 0` and `K > 0` there is a constant `C` such that, for every `n ≥ 2` and
`d > 0`, with probability at least `1 - n^(-r)`, every set `S` of vertices whose degrees inside `S`
are at most `K d` satisfies `‖(A - E A)_S‖ ≤ C √d`. -/
theorem feigeOfek {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d : ℝ), 2 ≤ n → 0 < d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Matrix (Fin n) (Fin n) ℝ), Measurable A → (∀ ω, (A ω).IsSymm) →
        (∀ ω i, A ω i i = 0) → (∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) →
        iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => A ω e.1.1 e.1.2) μ →
        (∀ i j, μ.real {ω | A ω i j = 1} ≤ d / n) →
        1 - (n : ℝ) ^ (-r) ≤ μ.real {ω | ∀ S : Finset (Fin n),
          (∀ i ∈ S, ∑ j ∈ S, A ω i j ≤ K * d) →
            ‖restrict S (A ω - expect μ A)‖ ≤ C * √d} :=
  MatrixConcentration.feigeOfek hr hK

/-- **The trimmed graph** ([CRV, Lemma 3.3]): for every `r > 0` and `K > 0` there is a constant `C`
such that, for every `n ≥ 2` and `d > 0`, with probability at least `1 - n^(-r)`, the matrix
`A - E A` without the rows and the columns of the vertices of degree more than `K d` has spectral
norm at most `C √d`. -/
theorem feigeOfek_trimmed {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (d : ℝ), 2 ≤ n → 0 < d →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → Matrix (Fin n) (Fin n) ℝ), Measurable A → (∀ ω, (A ω).IsSymm) →
        (∀ ω i, A ω i i = 0) → (∀ ω i j, A ω i j = 0 ∨ A ω i j = 1) →
        iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => A ω e.1.1 e.1.2) μ →
        (∀ i j, μ.real {ω | A ω i j = 1} ≤ d / n) →
        1 - (n : ℝ) ^ (-r) ≤ μ.real {ω |
          ‖restrict (Finset.univ.filter fun i => ∑ j, A ω i j ≤ K * d) (A ω - expect μ A)‖ ≤
            C * √d} := by
  obtain ⟨C, hC, h⟩ := MatrixConcentration.feigeOfek hr hK
  refine ⟨C, hC, fun n d hn hd Ω _ μ _ A hA hsymm hdiag h01 hindep hp =>
    (h n d hn hd μ A hA hsymm hdiag h01 hindep hp).trans
      (measureReal_mono fun ω hω => hω _ fun i hi => ?_)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_).trans
    (Finset.mem_filter.1 hi).2
  rcases h01 ω i j with h | h <;> simp [h]

end SparseRandomGraphsChallenge
