module

public import Mathlib

/-!
# Challenge: the spectral norm of a sparse random graph

The bound of Feige and Ofek for the spectral norm of the centred adjacency matrix of a sparse random
graph, restricted to vertices of bounded degree, after

* [CRV] P. Chin, A. Rao, V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021 (the numbers are
  those of version 2): Lemma 3.3. [CRV] follow U. Feige and E. Ofek, *Spectral techniques applied to
  sparse random graphs*, Random Structures & Algorithms 27 (2005), 251-275.

## Conventions

* A random graph on the vertices `Fin n` is given by its adjacency matrix `A ω`: symmetric, with
  entries `0` and `1` and zero diagonal. The entries above the diagonal, indexed by the pairs
  `(i, j)` with `i < j`, are independent. Each edge is present with probability at most `d / n`; the
  probabilities may differ from edge to edge.
* `expect μ A` is the expectation, entry by entry: the matrix of the edge probabilities
  (`expect_eq_prob`).
* `restrict S M` is the matrix `M` with the rows and the columns outside `S` replaced by zero, the
  product `D M D` with the diagonal matrix `D` of the indicator of `S` (`restrict_eq_mul`).
* `‖M‖` is the spectral norm, the operator norm for the Euclidean norm (Mathlib's scope
  `Matrix.Norms.L2Operator`).
* `μ.real E` is the probability of `E` as a real number.

## Statements

* `feigeOfek`: for every `r > 0` and `K > 0` there is a constant `C` such that, for all `n ≥ 2` and
  `d > 0`, with probability at least `1 - n^(-r)`, every set `S` of vertices whose degrees inside
  `S` are at most `K d` satisfies `‖(A - E A)_S‖ ≤ C √d`.
* `feigeOfek_trimmed`: the same for the set `S` of the vertices of degree at most `K d`. This is
  [CRV, Lemma 3.3], where `d = σ² n`, `K = 20` and the probability is `1 - o(1)`.

The definitions are copied word for word from `MatrixConcentration/Defs.lean` (kept in sync by
`scripts/sync_challenge_defs.py`); the theorems are proved in
`palomar/SparseRandomGraphs/Solution.lean`.
-/

@[expose] public section

namespace MatrixConcentration

open MeasureTheory Matrix

-- BEGIN SHARED DEFINITIONS: expectation

/-- The expectation of a random matrix, entry by entry. -/
noncomputable def expect {Ω 𝕜 m n : Type*} [RCLike 𝕜] [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j => ∫ ω, X ω i j ∂μ

-- END SHARED DEFINITIONS: expectation

-- BEGIN SHARED DEFINITIONS: restriction

open Classical in
/-- The matrix `M` with the rows and the columns outside `S` replaced by zero. -/
noncomputable def restrict {𝕜 n : Type*} [Zero 𝕜] (S : Finset n) (M : Matrix n n 𝕜) :
    Matrix n n 𝕜 :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then M i j else 0

-- END SHARED DEFINITIONS: restriction

end MatrixConcentration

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
  sorry

/-- `restrict S M = D M D`, where `D` is the diagonal matrix with entries `1` on `S` and `0` outside
`S`. -/
theorem restrict_eq_mul {n : ℕ} (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    restrict S M = diagonal (fun i => if i ∈ S then 1 else 0) * M *
      diagonal (fun i => if i ∈ S then 1 else 0) := by
  sorry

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
            ‖restrict S (A ω - expect μ A)‖ ≤ C * √d} := by
  sorry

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
  sorry

end SparseRandomGraphsChallenge
