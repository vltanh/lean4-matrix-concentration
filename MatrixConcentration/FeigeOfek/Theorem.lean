module

public import MatrixConcentration.FeigeOfek.Discrepancy
public import MatrixConcentration.FeigeOfek.Heavy
public import MatrixConcentration.FeigeOfek.Light

/-!
# The spectral norm of the adjacency matrix of a sparse random graph

`feigeOfek`: the centred adjacency matrix of a random graph on `n` vertices with independent edges
of probabilities at most `d / n`, restricted to any set `S` of vertices of bounded degrees, has
spectral norm at most `C √d`, for all such sets at once, with probability at least `1 − n^(−r)`.
This is the theorem of Feige and Ofek 2005 in the form of Lemma 3.3 of Chin, Rao and Vu 2015. The
proof:

* the spectral norm of a matrix is at most twice the largest value of its bilinear form on the net
  of the unit ball (`Matrix.l2_opNorm_le_of_gridNet`). The bilinear form of the restriction to `S`
  at `x, y` is the form of `A − E A` at the vectors `x_S, y_S` with the coordinates outside `S`
  replaced by zero, which are points of the net (`EuclideanSpace.ite_mem_gridNet`);
* the light couples of `x_Sᵀ (A − E A) y_S` contribute at most `(2r + 23) √d` for all points of the
  net at once, except with probability `2 e^(−(r + 2) n)` (`measureReal_lightSum_gt_le`);
* the heavy couples contribute at most those of `A`, bounded by a multiple of `√d` when the graph
  has the discrepancy property (`heavySum_le`), and those of `E A`, bounded by `√d`
  (`heavySum_mean_le`); the discrepancy property fails with probability at most `n^(−(r + 1))`
  (`measureReal_not_discrepancy_le`).

The two events do not depend on `S`. Chin, Rao and Vu take a `1/2`-net of the unit sphere with at
most `5ⁿ` points, for which `x_S` need not be a point of the net, and bound the light couples by a
union over the at most `2ⁿ` sets `S`; the net of grid points, closed under replacing coordinates by
zero, makes that union unnecessary.

## References

* P. Chin, A. Rao and V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021.
* U. Feige and E. Ofek, *Spectral techniques applied to sparse random graphs*, Random Structures &
  Algorithms 27 (2005), 251-275.

Adapted from `External/FeigeOfek/FeigeOfek.lean` and `External/FeigeOfek/Light.lean` of
lean4-power-of-few (https://github.com/vltanh/lean4-power-of-few, commit
9a6a8eda312226a3d573a1419fb8006423b86e6a, Apache-2.0).
-/

@[expose] public section

namespace MatrixConcentration

open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped Matrix.Norms.L2Operator

namespace FeigeOfek

variable {n : ℕ}

/-- The bilinear form of the restriction of `M` to `S` at `x, y` is the form of `M` at the vectors
with the coordinates outside `S` replaced by zero. -/
private lemma sum_restrict_eq (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    ∑ u, ∑ v, x u * restrict S M u v * y v =
      ∑ u, ∑ v, (if u ∈ S then x u else 0) * M u v * (if v ∈ S then y v else 0) := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [restrict, hu, hv]

/-- `|xᵀ (A − P) y|` is at most the light part of `xᵀ (A − P) y` in absolute value, plus the heavy
couples of `A` and those of `P`, for `A` and `P` with nonnegative entries. -/
private lemma abs_sum_sub_le {A P : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hP : ∀ u v, 0 ≤ P u v) (d : ℝ) (x y : Fin n → ℝ) :
    |∑ u, ∑ v, x u * (A - P) u v * y v| ≤
      |lightSum (A - P) d x y| + (heavySum A d x y + heavySum P d x y) := by
  have h1 : ∑ u, ∑ v, x u * (A - P) u v * y v = lightSum (A - P) d x y +
      ∑ u, ∑ v, if √d / n < |x u * y v| then x u * (A - P) u v * y v else 0 := by
    unfold lightSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : |x u * y v| ≤ √d / n
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  have h2 : |∑ u, ∑ v, if √d / n < |x u * y v| then x u * (A - P) u v * y v else 0| ≤
      heavySum A d x y + heavySum P d x y := by
    unfold heavySum
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    split_ifs
    · have h3 : |(A - P) u v| ≤ A u v + P u v := by
        rw [Matrix.sub_apply, abs_le]
        constructor <;> linarith [hA u v, hP u v]
      calc |x u * (A - P) u v * y v| = |x u| * |(A - P) u v| * |y v| := by rw [abs_mul, abs_mul]
        _ ≤ |x u| * (A u v + P u v) * |y v| := by gcongr
        _ = |x u| * A u v * |y v| + |x u| * P u v * |y v| := by ring
    · simp
  rw [h1]
  exact (abs_add_le _ _).trans (by gcongr)

/-- The deterministic part: on the event that the light sums are at most `L √d` on the net and that
the discrepancy property holds, `‖(A − P)_S‖ ≤ 2 (L + 2 (24 + 8 K + 16 c₂ + 64 c₃) + 1) √d` for
every set `S` whose degrees inside `S` are at most `K d`. -/
private lemma norm_restrict_sub_le {A P : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix)
    {d K L c₂ c₃ : ℝ} (hn : 0 < n) (hd : 0 < d) (hP0 : ∀ u v, 0 ≤ P u v)
    (hP : ∀ u v, P u v ≤ d / n) (hK : 0 ≤ K) (hc₂ : rexp 1 ≤ c₂) (hKc₂ : rexp 1 * K ≤ c₂)
    (hc₃ : 0 ≤ c₃) (hdisc : Discrepancy A d c₂ c₃)
    (hlight : ∀ x ∈ EuclideanSpace.gridNet n, ∀ y ∈ EuclideanSpace.gridNet n,
      |lightSum (A - P) d x y| ≤ L * √d)
    {S : Finset (Fin n)} (hdeg : ∀ i ∈ S, ∑ j ∈ S, A i j ≤ K * d) :
    ‖restrict S (A - P)‖ ≤ 2 * (L + 2 * (24 + 8 * K + 16 * c₂ + 64 * c₃) + 1) * √d := by
  rw [mul_assoc]
  refine Matrix.l2_opNorm_le_of_gridNet _ fun x hx y hy => ?_
  rw [sum_restrict_eq]
  have hxS := EuclideanSpace.ite_mem_gridNet hx S
  have hyS := EuclideanSpace.ite_mem_gridNet hy S
  have hx1 := EuclideanSpace.sum_sq_le_one_of_mem_gridNet hxS
  have hy1 := EuclideanSpace.sum_sq_le_one_of_mem_gridNet hyS
  have h1 := abs_sum_sub_le (apply_nonneg hA) hP0 d (fun u => if u ∈ S then x u else 0)
    (fun v => if v ∈ S then y v else 0)
  have h2 := hlight _ hxS _ hyS
  have h3 := heavySum_le hA hn hd hK hc₂ hKc₂ hc₃ hdisc hdeg
    (fun u hu => ite_eq_right hu) (fun v hv => ite_eq_right hv) hx1 hy1
  have h4 := heavySum_mean_le hn hd hP hx1 hy1
  linarith

/-- The failure probability: `2 e^(−(r + 2) n) + n^(−(r + 1)) ≤ n^(−r)` for `n ≥ 2` and `r > 0`. -/
private lemma tail_le {r : ℝ} (hr : 0 < r) (hn : 2 ≤ n) :
    2 * rexp (-((r + 2) * n)) + (n : ℝ) ^ (-(r + 1)) ≤ (n : ℝ) ^ (-r) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 < (n : ℝ) ^ (-r) := Real.rpow_pos_of_pos hn0 _
  -- `n^(−(r + 1)) = n^(−r) / n ≤ n^(−r) / 2`
  have h1 : (n : ℝ) ^ (-(r + 1)) ≤ (n : ℝ) ^ (-r) / 2 := by
    rw [neg_add, Real.rpow_add hn0, Real.rpow_neg_one, ← div_eq_mul_inv]
    gcongr
  -- `e^(−r n) ≤ n^(−r)`, as `log n ≤ n`
  have h2 : rexp (-(r * n)) ≤ (n : ℝ) ^ (-r) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    nlinarith [Real.log_le_self hn0.le]
  -- `e^(−2n) ≤ 1/4`
  have h3 : rexp (-(2 * n)) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ rexp (2 * n) := by linarith [Real.add_one_le_exp (2 * (n : ℝ))]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h5 : rexp (-((r + 2) * n)) = rexp (-(r * n)) * rexp (-(2 * n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h6 : rexp (-((r + 2) * n)) ≤ (n : ℝ) ^ (-r) * (1 / 4) := by
    rw [h5]
    gcongr
  linarith

end FeigeOfek

open FeigeOfek

/-- **Feige and Ofek's theorem**, for a random graph with independent edges of any probabilities at
most `d / n` (Chin, Rao and Vu 2015, Lemma 3.3): for every `r > 0` and `K > 0` there is a constant
`C` such that, for every `n ≥ 2` and `d > 0`, with probability at least `1 - n ^ (-r)`, every set
`S` of vertices whose degrees inside `S` are at most `K d` satisfies `‖(A - E A)_S‖ ≤ C √d`. Here
`A` is the adjacency matrix: symmetric, with entries `0` and `1`, zero on the diagonal, and with
independent entries above it. Lemma 3.3 has `d = σ² n`, `K = 20` and the vertices of degree at most
`20 σ² n` for `S`. -/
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
  -- the constants of the discrepancy property
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = max (4 * rexp 1 ^ 2) (rexp 1 * K) := ⟨_, rfl⟩
  have h4c₂ : 4 * rexp 1 ^ 2 ≤ c₂ := hc₂ ▸ le_max_left _ _
  have hKc₂ : rexp 1 * K ≤ c₂ := hc₂ ▸ le_max_right _ _
  have hec₂ : rexp 1 ≤ c₂ := by
    have h1 : 1 ≤ rexp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hc₂0 : 0 < c₂ := (Real.exp_pos 1).trans_le hec₂
  refine ⟨2 * (2 * (r + 2) + 19 + 2 * (24 + 8 * K + 16 * c₂ + 64 * (4 * (r + 9))) + 1),
    by positivity, ?_⟩
  intro n d hn hd0 Ω _ μ _ A hmeas hsymm hdiag h01 hindep hprob
  have hA : IsSparseRandomGraph μ A (d / n) :=
    ⟨hmeas, fun ω => ⟨h01 ω, hsymm ω, hdiag ω⟩, hindep, hprob⟩
  have hlight := measureReal_lightSum_gt_le (by omega) hd0 (r + 2) hA
  have hdisc := measureReal_not_discrepancy_le hn hd0 hr h4c₂ hA
  obtain ⟨G, hG⟩ : ∃ G : Set Ω, G = {ω | ∀ S : Finset (Fin n), (∀ i ∈ S, ∑ j ∈ S, A ω i j ≤ K * d) →
      ‖restrict S (A ω - expect μ A)‖ ≤
        2 * (2 * (r + 2) + 19 + 2 * (24 + 8 * K + 16 * c₂ + 64 * (4 * (r + 9))) + 1) * √d} :=
    ⟨_, rfl⟩
  rw [← hG]
  -- outside `G`, a light sum is large or the discrepancy property fails
  have hsub : Set.univ ⊆ G ∪ ({ω | ∃ x ∈ EuclideanSpace.gridNet n,
      ∃ y ∈ EuclideanSpace.gridNet n,
        (2 * (r + 2) + 19) * √d < |lightSum (A ω - expect μ A) d x y|} ∪
      {ω | ¬ Discrepancy (A ω) d c₂ (4 * (r + 9))}) := by
    intro ω _
    by_contra hω
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      not_not] at hω
    obtain ⟨hωG, hωl, hωd⟩ := hω
    refine hωG ?_
    rw [hG]
    exact fun S hS => norm_restrict_sub_le (hA.isAdjMatrix ω) (by omega) hd0 hA.expect_nonneg
      hA.expect_le hK.le hec₂ hKc₂ (by positivity) hωd hωl hS
  have h1 : (1 : ℝ) ≤ μ.real G + (2 * rexp (-((r + 2) * n)) + (n : ℝ) ^ (-(r + 1))) := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by
          gcongr
          exact (measureReal_union_le _ _).trans (add_le_add hlight hdisc)
  linarith [tail_le hr hn]

end MatrixConcentration
