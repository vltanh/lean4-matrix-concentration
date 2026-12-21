module

public import MatrixConcentration.Defs
public import MatrixConcentration.ForMathlib.FeigeOfekBernoulli

/-!
# The spectral norm of a sparse random graph: definitions

The spectrum of a sparse random graph is bounded through the bilinear form `xᵀ A y` on a net of the
unit ball, split into *light* couples `(u, v)`, with `|xᵤ y_v| ≤ √d / n`, and *heavy* couples, the
others. The light couples are bounded by an inequality of Bernstein type and a union bound over the
net; the heavy couples by two properties of the graph: bounded degrees, and the *discrepancy
property* for the edge counts `e(S, T)`. The argument is that of Chin, Rao and Vu 2015, Appendices
A.1 and D, where the edges have arbitrary probabilities at most `d / n`; they follow Friedman, Kahn
and Szemerédi 1989 and Feige and Ofek 2005. The net is another one: it consists of grid points and
is closed under replacing coordinates by zero, which replaces their union bound over the sets of
vertices (see `MatrixConcentration.FeigeOfek.Light`).

* `IsSparseRandomGraph μ A q`: the random matrix `A` is the adjacency matrix of a random graph with
  independent edges, each of probability at most `q`;
* `edgeCount A S T`: the number `e(S, T)` of edges between two sets of vertices;
* `Discrepancy A d c₂ c₃`: the discrepancy property for sets with at most `n / e` elements;
* `lightSum`, `heavySum`: the light and the heavy couples of a bilinear form.

## References

* P. Chin, A. Rao and V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021.
* U. Feige and E. Ofek, *Spectral techniques applied to sparse random graphs*, Random Structures &
  Algorithms 27 (2005), 251-275.
* J. Friedman, J. Kahn and E. Szemerédi, *On the second eigenvalue of random regular graphs*, STOC
  1989, 587-598.

Adapted from `External/FeigeOfek/Defs.lean` and `External/FeigeOfek/Light.lean` of
lean4-power-of-few (https://github.com/vltanh/lean4-power-of-few, commit
9a6a8eda312226a3d573a1419fb8006423b86e6a, Apache-2.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace MatrixConcentration

namespace FeigeOfek

variable {n : ℕ}

/-! ### Couples of vertices -/

/-- The unordered pairs of distinct vertices, as the couples `(u, v)` with `u < v`. -/
abbrev UpperPair (n : ℕ) : Type := {e : Fin n × Fin n // e.1 < e.2}

/-- A double sum with no diagonal terms, over the unordered pairs of distinct vertices. -/
theorem sum_sum_eq_sum_upperPair (f : Fin n → Fin n → ℝ) (hf : ∀ u, f u u = 0) :
    ∑ u, ∑ v, f u v = ∑ e : UpperPair n, (f e.1.1 e.1.2 + f e.1.2 e.1.1) := by
  have h1 : ∑ e : UpperPair n, f e.1.1 e.1.2 = ∑ u, ∑ v, if u < v then f u v else 0 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun e => by simp) fun e : Fin n × Fin n => f e.1 e.2).symm
  have h2 : ∑ e : UpperPair n, f e.1.2 e.1.1 = ∑ u, ∑ v, if v < u then f u v else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun e => by simp) fun e : Fin n × Fin n => f e.2 e.1).symm
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, h.not_gt]
  · simp [hf]
  · simp [h, h.not_gt]

/-! ### The random graph -/

/-- The union bound over the elements of a finite set. -/
theorem measureReal_exists_mem_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real {ω | ∃ i ∈ s, ω ∈ E i} ≤ ∑ i ∈ s, μ.real (E i) := by
  have h : {ω | ∃ i ∈ s, ω ∈ E i} = ⋃ i ∈ s, E i := by
    ext ω
    simp
  rw [h]
  exact measureReal_biUnion_finset_le _ _

/-- The random matrix `A` is the adjacency matrix of a random graph on `Fin n` whose edges are
independent, each present with probability at most `q`. -/
structure IsSparseRandomGraph {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (q : ℝ) : Prop where
  measurable : Measurable A
  isAdjMatrix : ∀ ω, (A ω).IsAdjMatrix
  indep : iIndepFun (fun (e : UpperPair n) ω => A ω e.1.1 e.1.2) μ
  prob_le : ∀ i j, μ.real {ω | A ω i j = 1} ≤ q

namespace IsSparseRandomGraph

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {q : ℝ}

theorem measurable_apply (h : IsSparseRandomGraph μ A q) (i j : Fin n) :
    Measurable fun ω => A ω i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h.measurable)

/-- The mean of an entry is the probability of the edge. -/
theorem expect_apply (h : IsSparseRandomGraph μ A q) (i j : Fin n) :
    expect μ A i j = μ.real {ω | A ω i j = 1} := by
  have h1 : (fun ω => A ω i j) = Set.indicator {ω | A ω i j = 1} 1 := by
    ext ω
    rcases (h.isAdjMatrix ω).zero_or_one i j with h | h <;> simp [Set.indicator, h]
  rw [expect, Matrix.of_apply, h1, integral_indicator_one (s := {ω | A ω i j = 1})
    (h.measurable_apply i j (measurableSet_singleton 1))]

theorem expect_nonneg (h : IsSparseRandomGraph μ A q) (i j : Fin n) : 0 ≤ expect μ A i j :=
  h.expect_apply i j ▸ measureReal_nonneg

theorem expect_le (h : IsSparseRandomGraph μ A q) (i j : Fin n) : expect μ A i j ≤ q :=
  h.expect_apply i j ▸ h.prob_le i j

theorem expect_comm (h : IsSparseRandomGraph μ A q) (i j : Fin n) :
    expect μ A i j = expect μ A j i := by
  rw [h.expect_apply, h.expect_apply]
  simp only [fun ω => (h.isAdjMatrix ω).symm.apply i j]

theorem expect_diag (h : IsSparseRandomGraph μ A q) (i : Fin n) : expect μ A i i = 0 := by
  simp [expect, fun ω => (h.isAdjMatrix ω).apply_diag i]

/-- The entries above the diagonal are independent Bernoulli variables. -/
theorem isBernoulliFamily (h : IsSparseRandomGraph μ A q) :
    IsBernoulliFamily μ (fun e : UpperPair n => expect μ A e.1.1 e.1.2)
      (fun e ω => A ω e.1.1 e.1.2) where
  measurable _ := h.measurable_apply _ _
  indep := h.indep
  zero_or_one _ ω := (h.isAdjMatrix ω).zero_or_one _ _
  prob_one _ := (h.expect_apply _ _).symm

end IsSparseRandomGraph

/-! ### Edge counts, discrepancy, light and heavy couples -/

/-- `e(S, T)`: the number of couples `(u, v) ∈ S × T` joined by an edge, for an adjacency matrix `A`
(an edge with both ends in `S ∩ T` counts twice). -/
def edgeCount (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, A u v

/-- The discrepancy property with constants `c₂, c₃` and expected degree `d`: for all sets `S, T`
of vertices with `m = max(|S|, |T|) ≤ n / e`, and with `μ(S, T) = |S| |T| d / n`, either
`e(S, T) ≤ c₂ μ(S, T)` or `e(S, T) log(e(S, T) / μ(S, T)) ≤ c₃ m log(n / m)` (Chin, Rao and Vu
2015, (1.1) and (1.2), where the second alternative has `|T|` in place of `m`). For larger sets the
first alternative follows from bounded degrees. -/
def Discrepancy (A : Matrix (Fin n) (Fin n) ℝ) (d c₂ c₃ : ℝ) : Prop :=
  ∀ S T : Finset (Fin n), Real.exp 1 * max (S.card : ℝ) T.card ≤ n →
    edgeCount A S T ≤ c₂ * (S.card * T.card * d / n) ∨
      edgeCount A S T * Real.log (edgeCount A S T / (S.card * T.card * d / n)) ≤
        c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card)

/-- The light couples of `xᵀ M y`: those with `|xᵤ y_v| ≤ √d / n`. -/
def lightSum (M : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, if |x u * y v| ≤ √d / n then x u * M u v * y v else 0

/-- The heavy couples of `∑ |xᵤ| A_{uv} |y_v|`: those with `|xᵤ y_v| > √d / n`. -/
def heavySum (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, if √d / n < |x u * y v| then |x u| * A u v * |y v| else 0

/-! ### Edge counts of an adjacency matrix -/

section EdgeCount

variable {A : Matrix (Fin n) (Fin n) ℝ}

theorem apply_nonneg (hA : A.IsAdjMatrix) (u v : Fin n) : 0 ≤ A u v := by
  rcases hA.zero_or_one u v with h | h <;> simp [h]

theorem edgeCount_nonneg (hA : A.IsAdjMatrix) (S T : Finset (Fin n)) : 0 ≤ edgeCount A S T :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => apply_nonneg hA u v

theorem edgeCount_comm (hA : A.IsAdjMatrix) (S T : Finset (Fin n)) :
    edgeCount A S T = edgeCount A T S :=
  Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hA.symm.apply v u

/-- `e(S, T)` is a natural number. -/
theorem exists_edgeCount_eq_natCast (hA : A.IsAdjMatrix) (S T : Finset (Fin n)) :
    ∃ N : ℕ, edgeCount A S T = N := by
  refine ⟨∑ u ∈ S, ∑ v ∈ T, if A u v = 1 then 1 else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rcases hA.zero_or_one u v with h | h <;> simp [h]

/-- Bounded degrees inside `U`: `e(S, T) ≤ D |S|` for `S, T ⊆ U`. -/
theorem edgeCount_le_mul_card (hA : A.IsAdjMatrix) {U S T : Finset (Fin n)} {D : ℝ}
    (hdeg : ∀ u ∈ U, ∑ v ∈ U, A u v ≤ D) (hS : S ⊆ U) (hT : T ⊆ U) :
    edgeCount A S T ≤ D * S.card := by
  calc edgeCount A S T ≤ ∑ u ∈ S, ∑ v ∈ U, A u v :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hT
          fun v _ _ => apply_nonneg hA u v
    _ ≤ ∑ _u ∈ S, D := Finset.sum_le_sum fun u hu => hdeg u (hS hu)
    _ = D * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end EdgeCount

end FeigeOfek

end MatrixConcentration
