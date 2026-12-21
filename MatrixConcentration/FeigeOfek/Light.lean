module

public import MatrixConcentration.FeigeOfek.Defs
public import MatrixConcentration.ForMathlib.FeigeOfekGridNet

/-!
# The light couples of a sparse random graph

Let `A` be the adjacency matrix of a random graph on `n` vertices with independent edges of
probabilities `p_{uv} ≤ d / n`. For `x, y` in the unit ball, the light part of `xᵀ (A − E A) y` (the
couples with `|xᵤ y_v| ≤ √d / n`) is a weighted sum `∑_{u < v} a_{uv} (A_{uv} − p_{uv})` of
independent centred variables, with `a_{uv} = xᵤ y_v [(u, v) light] + x_v yᵤ [(v, u) light]`, so
`|a_{uv}| ≤ 2√d / n` and `∑ a_{uv}² ≤ 2`. The tail bound of Bernstein type
`IsBernoulliFamily.measureReal_le_sum_mul_sub_le`, with `θ = n / (2√d)`, gives
`P(|light| > (2b + 19) √d) ≤ 2 e^(−(b + 9) n)`, and the net of the unit ball has at most
`(33 e)ⁿ ≤ e^(4.5 n)` points, so a union bound over the pairs of points of the net gives
`measureReal_lightSum_gt_le`.

The bound for one pair `x, y` is that of the proof of Lemma A.1 of Chin, Rao and Vu 2015. The net
consists of points of a grid and is closed under replacing coordinates by zero
(`EuclideanSpace.gridNet`, `EuclideanSpace.ite_mem_gridNet`), so the union bound over its pairs
serves the restrictions of the matrix to all sets of vertices at once. Chin, Rao and Vu take a
`1/2`-net of the unit sphere with at most `5ⁿ` points and, in the proof of Lemma 3.3, a further
union bound over the at most `2ⁿ` sets of vertices. The probability `1 − exp(−3n)` that they state
for the net counts its points and not the pairs `x, y`; with `5^(2n)` pairs their estimate gives
`1 − 2 exp(−1.4 n)`, and `1 − 2 exp(−0.7 n)` after the union over the sets.

## References

* P. Chin, A. Rao and V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021.

Adapted from `External/FeigeOfek/Light.lean` of lean4-power-of-few
(https://github.com/vltanh/lean4-power-of-few, commit 9a6a8eda312226a3d573a1419fb8006423b86e6a,
Apache-2.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory EuclideanSpace

noncomputable section

namespace MatrixConcentration.FeigeOfek

variable {n : ℕ}

/-! ### The weights of the light couples -/

/-- The light weight of the couple `(u, v)`: `xᵤ y_v` if `|xᵤ y_v| ≤ r`, and `0` otherwise. -/
private def coupleWeight (r : ℝ) (x y : Fin n → ℝ) (u v : Fin n) : ℝ :=
  if |x u * y v| ≤ r then x u * y v else 0

/-- The weight of the unordered pair `{u, v}`: the sum of the weights of `(u, v)` and `(v, u)`. -/
private def pairWeight (r : ℝ) (x y : Fin n → ℝ) (e : UpperPair n) : ℝ :=
  coupleWeight r x y e.1.1 e.1.2 + coupleWeight r x y e.1.2 e.1.1

private lemma abs_coupleWeight_le {r : ℝ} (hr : 0 ≤ r) (x y : Fin n → ℝ) (u v : Fin n) :
    |coupleWeight r x y u v| ≤ r := by
  unfold coupleWeight
  split_ifs with h
  · exact h
  · simpa using hr

/-- `|a_{uv}| ≤ 2r`. -/
private lemma abs_pairWeight_le {r : ℝ} (hr : 0 ≤ r) (x y : Fin n → ℝ) (e : UpperPair n) :
    |pairWeight r x y e| ≤ 2 * r := by
  have h1 := abs_coupleWeight_le hr x y e.1.1 e.1.2
  have h2 := abs_coupleWeight_le hr x y e.1.2 e.1.1
  have h3 := abs_add_le (coupleWeight r x y e.1.1 e.1.2) (coupleWeight r x y e.1.2 e.1.1)
  unfold pairWeight
  linarith

/-- `∑ a_{uv}² ≤ 2 ∑_{u ≠ v} xᵤ² y_v² ≤ 2` for `x, y` in the unit ball. -/
private lemma sum_sq_pairWeight_le (r : ℝ) {x y : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ 1)
    (hy : ∑ i, y i ^ 2 ≤ 1) : ∑ e : UpperPair n, pairWeight r x y e ^ 2 ≤ 2 := by
  have h0 : ∀ u v, coupleWeight r x y u v ^ 2 ≤ x u ^ 2 * y v ^ 2 := by
    intro u v
    unfold coupleWeight
    split_ifs
    · rw [mul_pow]
    · rw [zero_pow two_ne_zero]
      positivity
  have h1 : ∑ e : UpperPair n, pairWeight r x y e ^ 2 ≤
      ∑ e : UpperPair n, 2 * (x e.1.1 ^ 2 * y e.1.2 ^ 2 + x e.1.2 ^ 2 * y e.1.1 ^ 2) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have h2 := h0 e.1.1 e.1.2
    have h3 := h0 e.1.2 e.1.1
    unfold pairWeight
    nlinarith [sq_nonneg (coupleWeight r x y e.1.1 e.1.2 - coupleWeight r x y e.1.2 e.1.1)]
  have h2 : ∑ e : UpperPair n, (x e.1.1 ^ 2 * y e.1.2 ^ 2 + x e.1.2 ^ 2 * y e.1.1 ^ 2) ≤
      ∑ u, ∑ v, x u ^ 2 * y v ^ 2 := by
    have h3 := sum_sum_eq_sum_upperPair
      (fun u v => if u = v then 0 else x u ^ 2 * y v ^ 2) (fun u => by simp)
    have h4 : ∑ e : UpperPair n, (x e.1.1 ^ 2 * y e.1.2 ^ 2 + x e.1.2 ^ 2 * y e.1.1 ^ 2) =
        ∑ e : UpperPair n, ((if e.1.1 = e.1.2 then 0 else x e.1.1 ^ 2 * y e.1.2 ^ 2) +
          if e.1.2 = e.1.1 then 0 else x e.1.2 ^ 2 * y e.1.1 ^ 2) :=
      Finset.sum_congr rfl fun e _ => by rw [ite_eq_right e.2.ne, ite_eq_right e.2.ne']
    rw [h4, ← h3]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  have h5 : ∑ u, ∑ v, x u ^ 2 * y v ^ 2 = (∑ u, x u ^ 2) * ∑ v, y v ^ 2 :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have hy0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have h6 : (∑ u, x u ^ 2) * ∑ v, y v ^ 2 ≤ 1 := by nlinarith
  rw [← Finset.mul_sum] at h1
  linarith

/-- The light part of `xᵀ M y`, for a symmetric matrix `M` with zero diagonal, is
`∑_{u < v} a_{uv} M_{uv}`. -/
private lemma lightSum_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ u v, M u v = M v u)
    (hM0 : ∀ u, M u u = 0) (d : ℝ) (x y : Fin n → ℝ) :
    lightSum M d x y = ∑ e : UpperPair n, pairWeight (√d / n) x y e * M e.1.1 e.1.2 := by
  have h : lightSum M d x y = ∑ u, ∑ v, coupleWeight (√d / n) x y u v * M u v := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold coupleWeight
    split_ifs <;> ring
  rw [h, sum_sum_eq_sum_upperPair _ fun u => by rw [hM0, mul_zero]]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hM e.1.2 e.1.1, pairWeight]
  ring

/-! ### One pair of points -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Matrix (Fin n) (Fin n) ℝ}

/-- For `x, y` in the unit ball, `P(|light| > (2b + 19) √d) ≤ 2 e^(−(b + 9) n)`. -/
private lemma measureReal_abs_lightSum_gt_le {d : ℝ} (hn : 1 ≤ n) (hd : 0 < d) (b : ℝ)
    (hA : IsSparseRandomGraph μ A (d / n)) {x y : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ 1)
    (hy : ∑ i, y i ^ 2 ≤ 1) :
    μ.real {ω | (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|} ≤
      2 * Real.exp (-((b + 9) * n)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsd : 0 < √d := Real.sqrt_pos.mpr hd
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd.le
  have hr0 : 0 ≤ √d / n := by positivity
  -- the weights and `θ = n / (2√d)`
  set a : UpperPair n → ℝ := pairWeight (√d / n) x y with ha
  set θ : ℝ := n / (2 * √d) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθa : ∀ e ∈ (Finset.univ : Finset (UpperPair n)), θ * |a e| ≤ 1 := by
    intro e _
    calc θ * |a e| ≤ θ * (2 * (√d / n)) :=
          mul_le_mul_of_nonneg_left (abs_pairWeight_le hr0 x y e) hθ0
      _ = 1 := by
        rw [hθ]
        field_simp
  have hθa' : ∀ e ∈ (Finset.univ : Finset (UpperPair n)), θ * |(fun e => -a e) e| ≤ 1 := by
    intro e he
    simpa only [abs_neg] using hθa e he
  have hS : ∑ e, a e ^ 2 ≤ 2 := sum_sq_pairWeight_le _ hx hy
  have hS' : ∑ e, (fun e => -a e) e ^ 2 ≤ 2 := by simpa only [neg_sq] using hS
  have hdθ : d / n * θ ^ 2 = n / 4 := by
    rw [hθ, div_pow, mul_pow, hsq]
    field_simp
    ring
  have hθt : θ * ((2 * b + 19) * √d) = (2 * b + 19) * n / 2 := by
    rw [hθ]
    field_simp
  have hX := hA.isBernoulliFamily
  have hq : ∀ e ∈ (Finset.univ : Finset (UpperPair n)), expect μ A e.1.1 e.1.2 ≤ d / n :=
    fun e _ => hA.expect_le _ _
  have h1 := hX.measureReal_le_sum_mul_sub_le Finset.univ a hq hθ0 hθa ((2 * b + 19) * √d)
  have h2 := hX.measureReal_le_sum_mul_sub_le Finset.univ (fun e => -a e) hq hθ0 hθa'
    ((2 * b + 19) * √d)
  have he1 : d / n * θ ^ 2 * ∑ e, a e ^ 2 - θ * ((2 * b + 19) * √d) ≤ -((b + 9) * n) := by
    rw [hdθ, hθt]
    nlinarith
  have he2 : d / n * θ ^ 2 * ∑ e, (fun e => -a e) e ^ 2 - θ * ((2 * b + 19) * √d) ≤
      -((b + 9) * n) := by
    rw [hdθ, hθt]
    nlinarith
  have hlight : ∀ ω, lightSum (A ω - expect μ A) d x y =
      ∑ e, a e * (A ω e.1.1 e.1.2 - expect μ A e.1.1 e.1.2) := by
    intro ω
    refine lightSum_eq (fun u v => ?_) (fun u => ?_) d x y
    · rw [Matrix.sub_apply, Matrix.sub_apply, (hA.isAdjMatrix ω).symm.apply v u,
        hA.expect_comm u v]
    · rw [Matrix.sub_apply, (hA.isAdjMatrix ω).apply_diag, hA.expect_diag, sub_zero]
  calc μ.real {ω | (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|}
      ≤ μ.real ({ω | (2 * b + 19) * √d ≤
            ∑ e, a e * (A ω e.1.1 e.1.2 - expect μ A e.1.1 e.1.2)} ∪
          {ω | (2 * b + 19) * √d ≤
            ∑ e, (fun e => -a e) e * (A ω e.1.1 e.1.2 - expect μ A e.1.1 e.1.2)}) := by
        refine measureReal_mono fun ω hω => ?_
        rw [Set.mem_ofPred_eq, hlight] at hω
        rcases lt_abs.mp hω with h | h
        · exact Or.inl h.le
        · right
          simp only [Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib]
          exact h.le
    _ ≤ Real.exp (-((b + 9) * n)) + Real.exp (-((b + 9) * n)) :=
        (measureReal_union_le _ _).trans (add_le_add (h1.trans (Real.exp_le_exp.mpr he1))
          (h2.trans (Real.exp_le_exp.mpr he2)))
    _ = 2 * Real.exp (-((b + 9) * n)) := by ring

/-! ### The union bound over the net -/

/-- `1089 ≤ e⁷` (`e⁷ ≈ 1096.6`). -/
private lemma le_exp_seven : (1089 : ℝ) ≤ Real.exp 7 := by
  have h := Real.exp_one_gt_d9
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h7]
  calc (1089 : ℝ) ≤ 2.7182818283 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := by gcongr

/-- `(33 e)^(2n) ≤ e^(9n)`. -/
private lemma net_card_sq_le (n : ℕ) :
    (33 * Real.exp 1) ^ n * (33 * Real.exp 1) ^ n ≤ Real.exp (9 * n) := by
  have h1 : (33 * Real.exp 1) ^ 2 ≤ Real.exp 9 := by
    have h9 : Real.exp 9 = Real.exp 7 * Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    rw [h9, mul_pow]
    have h7 := le_exp_seven
    have h0 : 0 ≤ Real.exp 1 ^ 2 := by positivity
    nlinarith
  calc (33 * Real.exp 1) ^ n * (33 * Real.exp 1) ^ n = ((33 * Real.exp 1) ^ 2) ^ n := by
        rw [← mul_pow, ← sq]
    _ ≤ Real.exp 9 ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp (9 * n) := by rw [← Real.exp_natCast_mul, mul_comm]

/-- **The light couples** (Chin, Rao and Vu 2015, the proof of Lemma A.1, for the net
`EuclideanSpace.gridNet`). In a random graph with independent edges of probabilities at most
`d / n`, with probability at least `1 − 2 e^(−b n)` every pair `x, y` of points of the net satisfies
`|∑_{light} xᵤ (A − E A)_{uv} y_v| ≤ (2b + 19) √d`. -/
theorem measureReal_lightSum_gt_le {d : ℝ} (hn : 1 ≤ n) (hd : 0 < d) (b : ℝ)
    (hA : IsSparseRandomGraph μ A (d / n)) :
    μ.real {ω | ∃ x ∈ gridNet n, ∃ y ∈ gridNet n,
      (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|} ≤ 2 * Real.exp (-(b * n)) := by
  have hcard := card_gridNet_le n
  calc μ.real {ω | ∃ x ∈ gridNet n, ∃ y ∈ gridNet n,
        (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|}
      ≤ ∑ x ∈ gridNet n, μ.real {ω | ∃ y ∈ gridNet n,
          (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|} :=
        measureReal_exists_mem_le (gridNet n) fun x => {ω | ∃ y ∈ gridNet n,
          (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|}
    _ ≤ ∑ x ∈ gridNet n, ∑ y ∈ gridNet n,
          μ.real {ω | (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|} :=
        Finset.sum_le_sum fun x _ => measureReal_exists_mem_le (gridNet n) fun y =>
          {ω | (2 * b + 19) * √d < |lightSum (A ω - expect μ A) d x y|}
    _ ≤ ∑ x ∈ gridNet n, ∑ y ∈ gridNet n, 2 * Real.exp (-((b + 9) * n)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          measureReal_abs_lightSum_gt_le hn hd b hA (sum_sq_le_one_of_mem_gridNet hx)
            (sum_sq_le_one_of_mem_gridNet hy)
    _ = (gridNet n).card * (gridNet n).card * (2 * Real.exp (-((b + 9) * n))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (33 * Real.exp 1) ^ n * (33 * Real.exp 1) ^ n * (2 * Real.exp (-((b + 9) * n))) := by
        gcongr
    _ ≤ Real.exp (9 * n) * (2 * Real.exp (-((b + 9) * n))) := by
        gcongr
        exact net_card_sq_le n
    _ = 2 * Real.exp (-(b * n)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

end MatrixConcentration.FeigeOfek
