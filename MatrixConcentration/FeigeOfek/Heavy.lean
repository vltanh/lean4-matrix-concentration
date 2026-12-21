module

public import MatrixConcentration.FeigeOfek.Defs
public import MatrixConcentration.FeigeOfek.SixCases

/-!
# The heavy couples of a sparse random graph

Let `A` be an adjacency matrix with the discrepancy property, and `U` a set of vertices whose
degrees inside `U` are at most `c₁ d`. For all `x, y` in the unit ball supported in `U`, the heavy
couples (`|xᵤ y_v| > √d / n`) contribute `∑ |xᵤ| A_{uv} |y_v| ≤ 2 (24 + 8 c₁ + 16 c₂ + 64 c₃) √d`
(Chin, Rao and Vu 2015, Lemma A.2 and, for the restriction to `U`, the proof of Lemma 3.3; they
describe the proof of Lemma A.2 as essentially that of Feige and Ofek 2005). The proof groups the
coordinates into dyadic blocks `S_i = {u : xᵤ ≠ 0, 2^(i−1) < √n |xᵤ| ≤ 2^i}` (the integer `i` is
`Int.clog 2 (√n |xᵤ|)`) and `T_j` for `y`, bounds the heavy couples by
`∑_{2^(i+j) > √d} e(S_i, T_j) 2^(i+j) / n`, and applies the six cases (`sum_blocks_le`). The blocks
are subsets of `U`, so bounded degrees inside `U` bound `e(S_i, T_j)` by `c₁ d min(|S_i|, |T_j|)`,
and give the first alternative of the discrepancy property when `max(|S_i|, |T_j|) > n / e`.

## References

* P. Chin, A. Rao and V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021.
* U. Feige and E. Ofek, *Spectral techniques applied to sparse random graphs*, Random Structures &
  Algorithms 27 (2005), 251-275.

Adapted from `External/FeigeOfek/Heavy.lean` of lean4-power-of-few
(https://github.com/vltanh/lean4-power-of-few, commit 9a6a8eda312226a3d573a1419fb8006423b86e6a,
Apache-2.0).
-/

@[expose] public section

noncomputable section

namespace MatrixConcentration.FeigeOfek

/-! ### Dyadic blocks of a vector -/

/-- The dyadic index `i = ⌈log₂ (√n |xᵤ|)⌉` of the coordinate `u` of `x`, so that
`2^(i−1) < √n |xᵤ| ≤ 2^i` when `xᵤ ≠ 0`. -/
private def dyadicIndex {n : ℕ} (x : Fin n → ℝ) (u : Fin n) : ℤ :=
  Int.clog 2 (√n * |x u|)

/-- The support `{u : xᵤ ≠ 0}` of `x`. -/
private def support {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun u => x u ≠ 0

/-- The dyadic block `S_i = {u : xᵤ ≠ 0, 2^(i−1) < √n |xᵤ| ≤ 2^i}` of `x`. -/
private def dyadicBlock {n : ℕ} (x : Fin n → ℝ) (i : ℤ) : Finset (Fin n) :=
  (support x).filter fun u => dyadicIndex x u = i

/-- The indices of the nonempty dyadic blocks of `x`. -/
private def blockIndices {n : ℕ} (x : Fin n → ℝ) : Finset ℤ :=
  (support x).image (dyadicIndex x)

private lemma mem_support {n : ℕ} {x : Fin n → ℝ} {u : Fin n} :
    u ∈ support x ↔ x u ≠ 0 := by
  simp [support]

private lemma mem_dyadicBlock {n : ℕ} {x : Fin n → ℝ} {i : ℤ} {u : Fin n} :
    u ∈ dyadicBlock x i ↔ x u ≠ 0 ∧ dyadicIndex x u = i := by
  simp [dyadicBlock, mem_support]

/-- The upper end of a block: `√n |xᵤ| ≤ 2^i`. -/
private lemma le_zpow_dyadicIndex {n : ℕ} (x : Fin n → ℝ) (u : Fin n) :
    √n * |x u| ≤ (2 : ℝ) ^ dyadicIndex x u := by
  have h := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) (√n * |x u|)
  rw [Nat.cast_ofNat] at h
  exact h

/-- The lower end of a block: `2^(i−1) < √n |xᵤ|`, that is `2^i < 2 √n |xᵤ|`. -/
private lemma zpow_dyadicIndex_lt {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {u : Fin n}
    (hu : x u ≠ 0) : (2 : ℝ) ^ dyadicIndex x u < 2 * (√n * |x u|) := by
  have hr : 0 < √n * |x u| :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hn)) (abs_pos.2 hu)
  have h := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (by norm_num) hr
  rw [Nat.cast_ofNat, zpow_sub_one₀ two_ne_zero] at h
  change (2 : ℝ) ^ Int.clog 2 (√n * |x u|) < 2 * (√n * |x u|)
  linarith

/-- Summing over the blocks is summing over the support. -/
private lemma sum_dyadicBlock {n : ℕ} (x : Fin n → ℝ) (f : Fin n → ℝ) :
    ∑ i ∈ blockIndices x, ∑ u ∈ dyadicBlock x i, f u = ∑ u ∈ support x, f u :=
  Finset.sum_fiberwise_of_maps_to (fun _ hu => Finset.mem_image_of_mem _ hu) f

/-- Regrouping a double sum over the supports of `x` and `y` by pairs of blocks. -/
private lemma sum_support_eq {n : ℕ} (x y : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :
    ∑ u ∈ support x, ∑ v ∈ support y, f u v =
      ∑ i ∈ blockIndices x, ∑ j ∈ blockIndices y,
        ∑ u ∈ dyadicBlock x i, ∑ v ∈ dyadicBlock y j, f u v := by
  rw [← sum_dyadicBlock x]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ u ∈ dyadicBlock x i, ∑ v ∈ support y, f u v
      = ∑ u ∈ dyadicBlock x i, ∑ j ∈ blockIndices y, ∑ v ∈ dyadicBlock y j, f u v :=
        Finset.sum_congr rfl fun u _ => (sum_dyadicBlock y (f u)).symm
    _ = ∑ j ∈ blockIndices y, ∑ u ∈ dyadicBlock x i, ∑ v ∈ dyadicBlock y j, f u v :=
        Finset.sum_comm

/-- The blocks of `I` are nonempty, and have at most `n` elements. -/
private lemma card_dyadicBlock {n : ℕ} (x : Fin n → ℝ) {i : ℤ} (hi : i ∈ blockIndices x) :
    1 ≤ ((dyadicBlock x i).card : ℝ) ∧ ((dyadicBlock x i).card : ℝ) ≤ n := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi
  constructor
  · have h : 0 < (dyadicBlock x (dyadicIndex x u)).card :=
      Finset.card_pos.2 ⟨u, mem_dyadicBlock.2 ⟨mem_support.1 hu, rfl⟩⟩
    exact_mod_cast h
  · have h := Finset.card_le_univ (dyadicBlock x (dyadicIndex x u))
    rw [Fintype.card_fin] at h
    exact_mod_cast h

/-- `∑ᵢ |S_i| 4^i / n ≤ 4`: each `u ∈ S_i` has `4^i / n < 4 xᵤ²`. -/
private lemma sum_card_mul_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∑ u, x u ^ 2 ≤ 1) :
    ∑ i ∈ blockIndices x, ((dyadicBlock x i).card : ℝ) * (4 : ℝ) ^ i / n ≤ 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ u, x u ≠ 0 → (4 : ℝ) ^ dyadicIndex x u / n ≤ 4 * x u ^ 2 := by
    intro u hu
    have h1 := zpow_dyadicIndex_lt hn x hu
    have hpos : 0 < (2 : ℝ) ^ dyadicIndex x u := zpow_pos two_pos _
    have h4 : (4 : ℝ) ^ dyadicIndex x u =
        (2 : ℝ) ^ dyadicIndex x u * (2 : ℝ) ^ dyadicIndex x u := by
      rw [← mul_zpow]; norm_num
    have hsq : (√n * |x u|) ^ 2 = n * x u ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn'.le, sq_abs]
    have h5 := mul_self_lt_mul_self hpos.le h1
    rw [div_le_iff₀ hn', h4]
    nlinarith [h5, hsq]
  calc ∑ i ∈ blockIndices x, ((dyadicBlock x i).card : ℝ) * (4 : ℝ) ^ i / n
      = ∑ i ∈ blockIndices x, ∑ u ∈ dyadicBlock x i, (4 : ℝ) ^ i / n := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    _ = ∑ i ∈ blockIndices x, ∑ u ∈ dyadicBlock x i, (4 : ℝ) ^ dyadicIndex x u / n := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u hu => ?_
        rw [(mem_dyadicBlock.1 hu).2]
    _ ≤ ∑ i ∈ blockIndices x, ∑ u ∈ dyadicBlock x i, 4 * x u ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u hu =>
          key u (mem_dyadicBlock.1 hu).1
    _ = ∑ u ∈ support x, 4 * x u ^ 2 := sum_dyadicBlock x _
    _ ≤ ∑ u, 4 * x u ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => by positivity
    _ = 4 * ∑ u, x u ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 4 := by linarith

/-! ### From the pairs of coordinates to the pairs of blocks -/

/-- With `i, j` the dyadic indices of `u` and `v`: `|xᵤ| |y_v| ≤ 2^(i+j) / n`, so a heavy couple
`(u, v)` has `√d < 2^(i+j)` and `|xᵤ| a |y_v| ≤ a 2^(i+j) / n` (for `a ≥ 0`). -/
private lemma term_le_zpow {n : ℕ} (hn : 0 < n) {d a : ℝ} (ha : 0 ≤ a) (x y : Fin n → ℝ)
    {u v : Fin n} :
    (if √d / n < |x u * y v| then |x u| * a * |y v| else 0) ≤
      if √d < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) then
        a * (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) / n else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := le_zpow_dyadicIndex x u
  have h2 := le_zpow_dyadicIndex y v
  have hsq : √n * √n = n := Real.mul_self_sqrt hn'.le
  have hKpos : 0 < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) := zpow_pos two_pos _
  have hprod : n * (|x u| * |y v|) ≤ (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) := by
    rw [zpow_add₀ two_ne_zero]
    calc n * (|x u| * |y v|) = (√n * √n) * (|x u| * |y v|) := by rw [hsq]
      _ = (√n * |x u|) * (√n * |y v|) := by ring
      _ ≤ (2 : ℝ) ^ dyadicIndex x u * (2 : ℝ) ^ dyadicIndex y v :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  by_cases h3 : √d / n < |x u * y v|
  · have h4 : √d < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) := by
      rw [abs_mul, div_lt_iff₀ hn'] at h3
      linarith
    rw [ite_eq_left h3, ite_eq_left h4, le_div_iff₀ hn']
    calc |x u| * a * |y v| * n = a * (n * (|x u| * |y v|)) := by ring
      _ ≤ a * (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) :=
          mul_le_mul_of_nonneg_left hprod ha
  · rw [ite_eq_right h3]
    split_ifs
    · exact div_nonneg (mul_nonneg ha hKpos.le) hn'.le
    · exact le_rfl

/-- The couples `(u, v) ∈ S_i × T_j` together contribute
`[√d < 2^(i+j)] e(S_i, T_j) 2^(i+j) / n`. -/
private lemma sum_dyadicBlock_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (x y : Fin n → ℝ)
    (i j : ℤ) :
    ∑ u ∈ dyadicBlock x i, ∑ v ∈ dyadicBlock y j,
        (if √d < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) then
          A u v * (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) / n else 0) =
      if √d < (2 : ℝ) ^ (i + j) then
        edgeCount A (dyadicBlock x i) (dyadicBlock y j) * (2 : ℝ) ^ (i + j) / n else 0 := by
  have h : ∀ u ∈ dyadicBlock x i, ∀ v ∈ dyadicBlock y j,
      (if √d < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) then
        A u v * (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) / n else 0) =
      if √d < (2 : ℝ) ^ (i + j) then A u v * (2 : ℝ) ^ (i + j) / n else 0 := by
    intro u hu v hv
    rw [(mem_dyadicBlock.1 hu).2, (mem_dyadicBlock.1 hv).2]
  rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h u hu v hv]
  split_ifs
  · simp only [edgeCount, Finset.sum_mul, Finset.sum_div]
  · simp

/-- Bounded degrees inside `U` and the discrepancy property for sets with at most `n / e` elements
give the discrepancy property for all subsets of `U`, if `c₂ ≥ e c₁`. -/
private lemma discrepancy_of_subset {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix)
    {d c₁ c₂ c₃ : ℝ} (hn : 0 < n) (hd : 0 < d) (hc₁ : 0 ≤ c₁) (hc₂ : Real.exp 1 * c₁ ≤ c₂)
    (hdisc : Discrepancy A d c₂ c₃) {U S T : Finset (Fin n)}
    (hdeg : ∀ u ∈ U, ∑ v ∈ U, A u v ≤ c₁ * d) (hS : S ⊆ U) (hT : T ⊆ U) :
    edgeCount A S T ≤ c₂ * (S.card * T.card * d / n) ∨
      edgeCount A S T * Real.log (edgeCount A S T / (S.card * T.card * d / n)) ≤
        c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hm : Real.exp 1 * max (S.card : ℝ) T.card ≤ n
  · exact hdisc S T hm
  left
  have hm' := (not_le.mp hm).le
  have hl := edgeCount_le_mul_card hA hdeg hS hT
  have hr := edgeCount_le_mul_card hA hdeg hT hS
  rw [edgeCount_comm hA] at hr
  have h3 : Real.exp 1 * c₁ * (S.card * T.card * d / n) ≤ c₂ * (S.card * T.card * d / n) :=
    mul_le_mul_of_nonneg_right hc₂ (by positivity)
  refine le_trans ?_ h3
  rcases le_total (S.card : ℝ) T.card with hst | hst
  · rw [max_eq_right hst] at hm'
    refine hl.trans ?_
    calc c₁ * d * S.card = c₁ * d * S.card / n * n := by field_simp
      _ ≤ c₁ * d * S.card / n * (Real.exp 1 * T.card) := by gcongr
      _ = Real.exp 1 * c₁ * (S.card * T.card * d / n) := by ring
  · rw [max_eq_left hst] at hm'
    refine hr.trans ?_
    calc c₁ * d * T.card = c₁ * d * T.card / n * n := by field_simp
      _ ≤ c₁ * d * T.card / n * (Real.exp 1 * S.card) := by gcongr
      _ = Real.exp 1 * c₁ * (S.card * T.card * d / n) := by ring

/-- **The heavy couples** (Chin, Rao and Vu 2015, Lemma A.2). If every degree inside `U` is at most
`c₁ d` and the discrepancy property holds with `c₂ ≥ e`, `c₂ ≥ e c₁` and `c₃ ≥ 0`, then for all
`x, y` supported in `U` with `∑ xᵤ² ≤ 1` and `∑ y_v² ≤ 1`,
`∑_{|xᵤ y_v| > √d/n} |xᵤ| A_{uv} |y_v| ≤ 2 (24 + 8 c₁ + 16 c₂ + 64 c₃) √d`. The constant is a sum,
where Lemma A.2 has the maximum of `16`, `8 c₁`, `32 c₂` and `32 c₃`: its proof bounds the couples
of each of the six cases, and the couples together may fall into all of them. The hypothesis
`c₂ ≥ e`, which Lemma A.2 does not state, is needed in case 4(b) of its proof, and `c₂ ≥ e c₁` gives
the first alternative of the discrepancy property for sets with more than `n / e` elements. -/
theorem heavySum_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsAdjMatrix)
    {d c₁ c₂ c₃ : ℝ} (hn : 0 < n) (hd : 0 < d) (hc₁ : 0 ≤ c₁) (hc₂ : Real.exp 1 ≤ c₂)
    (hc₁₂ : Real.exp 1 * c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hdisc : Discrepancy A d c₂ c₃)
    {U : Finset (Fin n)} (hdeg : ∀ u ∈ U, ∑ v ∈ U, A u v ≤ c₁ * d) {x y : Fin n → ℝ}
    (hxU : ∀ u, u ∉ U → x u = 0) (hyU : ∀ v, v ∉ U → y v = 0) (hx : ∑ u, x u ^ 2 ≤ 1)
    (hy : ∑ v, y v ^ 2 ≤ 1) :
    heavySum A d x y ≤ 2 * (24 + 8 * c₁ + 16 * c₂ + 64 * c₃) * √d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the blocks are subsets of `U`
  have hblock : ∀ {z : Fin n → ℝ}, (∀ u, u ∉ U → z u = 0) → ∀ i, dyadicBlock z i ⊆ U := by
    intro z hz i u hu
    by_contra h
    exact (mem_dyadicBlock.1 hu).1 (hz u h)
  -- (a) the heavy couples are at most the block sum
  have hstep : heavySum A d x y ≤ ∑ i ∈ blockIndices x, ∑ j ∈ blockIndices y,
      (if √d < (2 : ℝ) ^ (i + j) then
        edgeCount A (dyadicBlock x i) (dyadicBlock y j) * (2 : ℝ) ^ (i + j) / n else 0) := by
    calc heavySum A d x y
        = ∑ u, ∑ v, (if √d / n < |x u * y v| then |x u| * A u v * |y v| else 0) := rfl
      _ = ∑ u ∈ support x, ∑ v,
            (if √d / n < |x u * y v| then |x u| * A u v * |y v| else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
          have hu0 : x u = 0 := by simpa [mem_support] using hu
          simp [hu0]
      _ = ∑ u ∈ support x, ∑ v ∈ support y,
            (if √d / n < |x u * y v| then |x u| * A u v * |y v| else 0) := by
          refine Finset.sum_congr rfl fun u _ =>
            (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
          have hv0 : y v = 0 := by simpa [mem_support] using hv
          simp [hv0]
      _ ≤ ∑ u ∈ support x, ∑ v ∈ support y,
            (if √d < (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) then
              A u v * (2 : ℝ) ^ (dyadicIndex x u + dyadicIndex y v) / n else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
            term_le_zpow hn (apply_nonneg hA u v) x y
      _ = _ := by
          rw [sum_support_eq]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            sum_dyadicBlock_eq A d x y i j
  -- (b) the six cases on the block data
  refine hstep.trans (sum_blocks_le hn' hd hc₁ hc₂ hc₃ (blockIndices x) (blockIndices y)
    (fun i => ((dyadicBlock x i).card : ℝ)) (fun j => ((dyadicBlock y j).card : ℝ))
    (fun i j => edgeCount A (dyadicBlock x i) (dyadicBlock y j))
    (fun _ hi => card_dyadicBlock x hi) (fun _ hj => card_dyadicBlock y hj)
    (sum_card_mul_le hn x hx) (sum_card_mul_le hn y hy)
    (fun _ _ _ _ => edgeCount_nonneg hA _ _)
    (fun i _ j _ => ⟨edgeCount_le_mul_card hA hdeg (hblock hxU i) (hblock hyU j), ?_⟩)
    (fun i _ j _ => discrepancy_of_subset hA hn hd hc₁ hc₁₂ hdisc hdeg (hblock hxU i)
      (hblock hyU j)))
  rw [edgeCount_comm hA]
  exact edgeCount_le_mul_card hA hdeg (hblock hyU j) (hblock hxU i)

/-! ### The mean of the heavy couples -/

/-- For `x, y` in the unit ball, `∑_{heavy} |xᵤ y_v| ≤ (n / √d) ∑ xᵤ² y_v² ≤ n / √d`. So the heavy
couples of a matrix `P` with entries at most `d / n` contribute `∑ P_{uv} |xᵤ y_v| ≤ √d`. -/
theorem heavySum_mean_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hP : ∀ u v, P u v ≤ d / n) {x y : Fin n → ℝ}
    (hx : ∑ u, x u ^ 2 ≤ 1) (hy : ∑ v, y v ^ 2 ≤ 1) : heavySum P d x y ≤ √d := by
  have hsd : 0 < √d := Real.sqrt_pos.mpr hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : √d * √d = d := Real.mul_self_sqrt hd.le
  have hterm : ∀ u v, (if √d / n < |x u * y v| then |x u| * P u v * |y v| else 0) ≤
      √d * (x u ^ 2 * y v ^ 2) := by
    intro u v
    split_ifs with h
    · have h1 : x u ^ 2 * y v ^ 2 = |x u * y v| * |x u * y v| := by rw [abs_mul_abs_self]; ring
      calc |x u| * P u v * |y v| = P u v * |x u * y v| := by rw [abs_mul]; ring
        _ ≤ d / n * |x u * y v| := by gcongr; exact hP u v
        _ = √d * √d / n * |x u * y v| := by rw [hsq]
        _ = √d * (√d / n * |x u * y v|) := by ring
        _ ≤ √d * (|x u * y v| * |x u * y v|) := by gcongr
        _ = √d * (x u ^ 2 * y v ^ 2) := by rw [h1]
    · positivity
  have hy0 : 0 ≤ ∑ v, y v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg (y v)
  calc heavySum P d x y ≤ ∑ u, ∑ v, √d * (x u ^ 2 * y v ^ 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ = √d * ((∑ u, x u ^ 2) * ∑ v, y v ^ 2) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ ≤ √d * (1 * 1) := by gcongr
    _ = √d := by ring

end MatrixConcentration.FeigeOfek
