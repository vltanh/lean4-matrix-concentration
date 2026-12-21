module

public import MatrixConcentration.FeigeOfek.Defs

/-!
# The discrepancy property of a sparse random graph

Let `A` be the adjacency matrix of a random graph on `n` vertices with independent edges of
probabilities at most `d / n`. For every `a > 0`, with probability at least `1 − n^(−(a + 1))` the
discrepancy property holds with `c₂ = 4e²`, or any larger constant, and `c₃ = 4(a + 9)`. This is the
discrepancy half of Lemma A.3 of Chin, Rao and Vu 2015. The lemma also bounds the maximum degree by
`20 d`, which is not proved here: in `feigeOfek` the bound for the degrees is a condition on the set
of vertices.

For nonempty sets `S, T` with `m = max(|S|, |T|) ≤ n / e` and `μ = |S| |T| d / n`:

* `e(S, T)` is at most twice a sum of at most `|S| |T|` independent indicators of edges, of mean at
  most `μ`, so `P(e(S, T) ≥ k) ≤ (2eμ / k)^(k/2)`
  (`IsBernoulliFamily.measureReal_le_sum_le_exp_mul_log`). The factor `2` is there because an edge
  with both ends in `S ∩ T` counts twice in `e(S, T)`: when `S` and `T` have two common vertices,
  `e(S, T)` is not a sum of independent indicators, to which the printed proof applies Chernoff's
  bound;
* let `k*` be the least natural number that violates both alternatives; then `k* / μ > c₂ ≥ 4e²`,
  so `(2eμ / k*)^(k*/2) ≤ exp(−(k*/4) log(k* / μ)) ≤ exp(−(c₃/4) m log(n / m))`;
* the number of pairs of sets of sizes `s, t ≤ m` is at most `(en / m)^(2m) ≤ exp(4 m log(n / m))`,
  and `m log(n / m) ≥ log n`, so the union bound over the sets, grouped by their sizes, gives
  `(n + 1)² n^(−(c₃/4 − 4)) ≤ n^(−(a + 1))`.

The second alternative has `m = max(|S|, |T|)`. Lemma A.3 is printed with `|T|` for any two sets
`S, T`, and it needs `|S| ≤ |T|`: for edges of probability `n^(−1/2)`, `T = {v}` and `S` the set of
the neighbours of `v`, `e(S, T) / μ(S, T) = √n` and the printed alternative is `|S| ≤ 2 c₃`, while
`|S|` is about `√n`.

## References

* P. Chin, A. Rao and V. Vu, *Stochastic block model and community detection in sparse graphs: a
  spectral algorithm with optimal rate of recovery*, COLT 2015, arXiv:1501.05021.

Adapted from `External/FeigeOfek/Properties.lean` of lean4-power-of-few
(https://github.com/vltanh/lean4-power-of-few, commit 9a6a8eda312226a3d573a1419fb8006423b86e6a,
Apache-2.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace MatrixConcentration.FeigeOfek

/-! ### Elementary inequalities -/

/-- `C(n, s) ≤ (e n / s)^s = exp(s (1 + log(n / s)))` for `s ≥ 1`. -/
private lemma choose_le_exp {n s : ℕ} (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ Real.exp (s * (1 + Real.log (n / s))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact (Real.exp_pos _).le
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  calc (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    _ = ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / s.factorial) := by
        rw [div_pow]
        field_simp
    _ ≤ ((n : ℝ) / s) ^ s * Real.exp s := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ hs'.le s
    _ = Real.exp (s * (1 + Real.log (n / s))) := by
        rw [show (s : ℝ) * (1 + Real.log (n / s)) = s * Real.log (n / s) + s by ring,
          Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]

/-- `x (1 + log(n / x))` is nondecreasing on `(0, n]`. -/
private lemma mul_one_add_log_le {n s m : ℝ} (hs : 0 < s) (hsm : s ≤ m) (hmn : m ≤ n) :
    s * (1 + Real.log (n / s)) ≤ m * (1 + Real.log (n / m)) := by
  have hm : 0 < m := hs.trans_le hsm
  have hn : 0 < n := hm.trans_le hmn
  have h1 : Real.log (n / s) = Real.log (n / m) + Real.log (m / s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h3 : 0 ≤ Real.log (n / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
  have h4 : s * Real.log (m / s) ≤ m - s := by
    calc s * Real.log (m / s) ≤ s * (m / s - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by positivity)
      _ = m - s := by field_simp
  have h5 : s * Real.log (n / m) ≤ m * Real.log (n / m) := mul_le_mul_of_nonneg_right hsm h3
  rw [h1]
  nlinarith

/-- `log n ≤ m log(n / m)` for `1 ≤ m ≤ n / e`. -/
private lemma log_le_mul_log {n m : ℝ} (hm : 1 ≤ m) (hmn : Real.exp 1 * m ≤ n) :
    Real.log n ≤ m * Real.log (n / m) := by
  have hm0 : 0 < m := by linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hmn
  have h1 : 1 ≤ Real.log (n / m) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hm0]
    exact hmn
  have h2 : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have h3 : Real.log n = Real.log (n / m) + Real.log m := by
    rw [← Real.log_mul (by positivity) hm0.ne']
    congr 1
    field_simp
  have h4 : 0 ≤ (m - 1) * (Real.log (n / m) - 1) := mul_nonneg (by linarith) (by linarith)
  rw [h3]
  nlinarith

/-- The number of pairs of sets of sizes `s, t`: `C(n, s) C(n, t) ≤ exp(4 m log(n / m))` for
`1 ≤ s, t` and `m = max(s, t) ≤ n / e`. -/
private lemma choose_mul_choose_le {n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hm : Real.exp 1 * max (s : ℝ) t ≤ n) :
    (n.choose s : ℝ) * n.choose t ≤
      Real.exp (4 * (max (s : ℝ) t * Real.log (n / max (s : ℝ) t))) := by
  set m := max (s : ℝ) t
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsm : (s : ℝ) ≤ m := le_max_left _ _
  have htm : (t : ℝ) ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := hs'.trans hsm
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hmn : m ≤ n := by nlinarith
  have hm0 : 0 < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log (n / m) := by
    rw [Real.le_log_iff_exp_le (div_pos hn0 hm0), le_div_iff₀ hm0]
    exact hm
  have h1 := choose_le_exp (n := n) hs
  have h2 := choose_le_exp (n := n) ht
  have h3 := mul_one_add_log_le (n := n) (by linarith) hsm hmn
  have h4 := mul_one_add_log_le (n := n) (by linarith) htm hmn
  have h5 : m * 1 ≤ m * Real.log (n / m) := mul_le_mul_of_nonneg_left hlog (by positivity)
  calc (n.choose s : ℝ) * n.choose t
      ≤ Real.exp (s * (1 + Real.log (n / s))) * Real.exp (t * (1 + Real.log (n / t))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (s * (1 + Real.log (n / s)) + t * (1 + Real.log (n / t))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (4 * (m * Real.log (n / m))) := by
        rw [Real.exp_le_exp]
        nlinarith

/-! ### One pair of sets -/

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Ω → Matrix (Fin n) (Fin n) ℝ}

/-- `e(S, T)` is at most twice a sum of at most `|S| |T|` entries above the diagonal: those of the
pairs with one end in `S` and the other in `T`. A pair with both ends in `S ∩ T` counts twice in
`e(S, T)`. -/
private lemma exists_pairs (S T : Finset (Fin n)) :
    ∃ P : Finset (UpperPair n), (P.card : ℝ) ≤ S.card * T.card ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsAdjMatrix →
        edgeCount M S T ≤ 2 * ∑ e ∈ P, M e.1.1 e.1.2 := by
  refine ⟨Finset.univ.filter fun e : UpperPair n =>
    (e.1.1 ∈ S ∧ e.1.2 ∈ T) ∨ (e.1.2 ∈ S ∧ e.1.1 ∈ T), ?_, fun M hM => ?_⟩
  · rw [← Nat.cast_mul, ← Finset.card_product, Nat.cast_le]
    refine Finset.card_le_card_of_injOn
      (fun e => if e.1.1 ∈ S ∧ e.1.2 ∈ T then e.1 else e.1.swap) (fun e he => ?_)
      fun e _ f _ hef => ?_
    · have he' := (Finset.mem_filter.mp he).2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      split_ifs with h
      · exact h
      · exact he'.resolve_left h
    · obtain ⟨⟨a, b⟩, hab⟩ := e
      obtain ⟨⟨a', b'⟩, hab'⟩ := f
      simp only at hef hab hab'
      rw [Subtype.mk.injEq]
      split_ifs at hef
      · exact hef
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hef
        omega
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hef
        omega
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hef
        rw [Prod.mk.injEq]
        exact ⟨hef.2, hef.1⟩
  · have h1 : edgeCount M S T = ∑ u, ∑ v, if u ∈ S ∧ v ∈ T then M u v else 0 := by
      simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem,
        Finset.univ_inter, edgeCount]
    rw [h1, sum_sum_eq_sum_upperPair _ (fun u => by simp [hM.apply_diag]), Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    have h0 := apply_nonneg hM e.1.1 e.1.2
    rw [hM.symm.apply e.1.1 e.1.2]
    split_ifs <;> first | linarith | (exfalso; tauto)

variable [IsProbabilityMeasure μ]

/-- **One pair of sets.** For nonempty `S, T`, with `μ = |S| |T| d / n` and `m = max(|S|, |T|)`,
both alternatives of the discrepancy property fail for `(S, T)` with probability at most
`exp(−(c₃/4) m log(n/m))` when `c₂ ≥ 4e²`: with `k*` the least natural number violating both,
`e(S, T) ≥ k*` forces the sum `Z` of at most `|S| |T|` indicators of edges to be at least `k*/2`,
and `P(Z ≥ k*/2) ≤ (2eμ/k*)^(k*/2) ≤ exp(−(k*/4) log(k*/μ))`. -/
private lemma measureReal_bad_le {d c₂ c₃ : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    (hA : IsSparseRandomGraph μ A (d / n)) (hc₂ : 4 * Real.exp 1 ^ 2 ≤ c₂)
    (S T : Finset (Fin n)) (hS : 1 ≤ S.card) (hT : 1 ≤ T.card) :
    μ.real {ω | c₂ * (S.card * T.card * d / n) < edgeCount (A ω) S T ∧
        c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card) <
          edgeCount (A ω) S T *
            Real.log (edgeCount (A ω) S T / (S.card * T.card * d / n))} ≤
      Real.exp (-(c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card) / 4)) := by
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = S.card * T.card * d / n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
    L = c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card) := ⟨_, rfl⟩
  rw [← hν, ← hL]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS' : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hT' : (1 : ℝ) ≤ T.card := by exact_mod_cast hT
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hν0 : 0 < ν := by
    rw [hν]
    positivity
  by_cases hex : ∃ k : ℕ, c₂ * ν < k ∧ L < k * Real.log (k / ν)
  · obtain ⟨P, hPcard, hPsum⟩ := exists_pairs S T
    obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
    set k : ℕ := Nat.find hex
    have hc₂0 : 0 ≤ c₂ := le_trans (by positivity) hc₂
    have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk1
    have hsub : {ω | c₂ * ν < edgeCount (A ω) S T ∧
        L < edgeCount (A ω) S T * Real.log (edgeCount (A ω) S T / ν)} ⊆
        {ω | (k : ℝ) / 2 ≤ ∑ e ∈ P, A ω e.1.1 e.1.2} := by
      rintro ω ⟨h1, h2⟩
      obtain ⟨N, hN⟩ := exists_edgeCount_eq_natCast (hA.isAdjMatrix ω) S T
      rw [hN] at h1 h2
      have hkN : (k : ℝ) ≤ N := by exact_mod_cast Nat.find_min' hex ⟨h1, h2⟩
      have h3 := hPsum (A ω) (hA.isAdjMatrix ω)
      rw [hN] at h3
      change (k : ℝ) / 2 ≤ ∑ e ∈ P, A ω e.1.1 e.1.2
      linarith
    refine (measureReal_mono hsub).trans ?_
    -- the mean of the sum is at most `#P d / n ≤ ν`
    have hmean : ∑ e ∈ P, expect μ A e.1.1 e.1.2 ≤ ν := by
      calc ∑ e ∈ P, expect μ A e.1.1 e.1.2 ≤ ∑ _e ∈ P, d / n :=
            Finset.sum_le_sum fun e _ => hA.expect_le _ _
        _ = P.card * (d / n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S.card * T.card * (d / n) := by gcongr
        _ = ν := by rw [hν, mul_div_assoc]
    refine (hA.isBernoulliFamily.measureReal_le_sum_le_exp_mul_log P hν0 hmean
      (half_pos hkpos)).trans ?_
    rw [Real.exp_le_exp]
    -- `log(k / (2eν)) ≥ log(k/ν) / 2`, as `k / ν > c₂ ≥ 4e²`
    have h3 : Real.log (k / ν) / 2 ≤ Real.log (k / 2 / (Real.exp 1 * ν)) := by
      have hkν : (2 * Real.exp 1) ^ 2 ≤ k / ν := by
        rw [le_div_iff₀ hν0]
        nlinarith
      have h4 : Real.log (k / 2 / (Real.exp 1 * ν)) =
          Real.log (k / ν) - Real.log (2 * Real.exp 1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp
      have h5 : Real.log ((2 * Real.exp 1) ^ 2) = 2 * Real.log (2 * Real.exp 1) := by
        rw [Real.log_pow]
        norm_num
      have h6 : Real.log ((2 * Real.exp 1) ^ 2) ≤ Real.log (k / ν) :=
        Real.log_le_log (by positivity) hkν
      linarith
    have h6 : (k : ℝ) / 2 * (Real.log (k / ν) / 2) ≤
        (k : ℝ) / 2 * Real.log (k / 2 / (Real.exp 1 * ν)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · have hempty : {ω | c₂ * ν < edgeCount (A ω) S T ∧
        L < edgeCount (A ω) S T * Real.log (edgeCount (A ω) S T / ν)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ω ⟨h1, h2⟩
      obtain ⟨N, hN⟩ := exists_edgeCount_eq_natCast (hA.isAdjMatrix ω) S T
      rw [hN] at h1 h2
      exact hex ⟨N, h1, h2⟩
    rw [hempty, measureReal_empty]
    positivity

/-! ### The union bound -/

/-- The union bound weight of the pairs of sets of sizes `s, t`: `exp(−(c₃/4) m log(n/m))` with
`m = max(s, t)` when `1 ≤ s, t` and `m ≤ n/e`, and `0` otherwise. -/
private def weight (n : ℕ) (c₃ : ℝ) (s t : ℕ) : ℝ :=
  if 1 ≤ s ∧ 1 ≤ t ∧ Real.exp 1 * max (s : ℝ) t ≤ n then
    Real.exp (-(c₃ * max (s : ℝ) t * Real.log (n / max (s : ℝ) t) / 4))
  else 0

/-- The pairs of sets of sizes `s, t` contribute at most `n^(−(a + 5))`:
`C(n, s) C(n, t) ≤ exp(4 m log(n/m))`, `c₃/4 = a + 9`, and `m log(n/m) ≥ log n`. -/
private lemma term_le {n : ℕ} {a : ℝ} (ha : 0 < a) (hn : 2 ≤ n) (s t : ℕ) :
    (n.choose s : ℝ) * ((n.choose t : ℝ) * weight n (4 * (a + 9)) s t) ≤
      (n : ℝ) ^ (-(a + 5)) := by
  have hn' : (0 : ℝ) < n := by positivity
  unfold weight
  split_ifs with h
  · obtain ⟨hs, ht, hm⟩ := h
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hm1 : (1 : ℝ) ≤ max (s : ℝ) t := hs'.trans (le_max_left _ _)
    have h1 := choose_mul_choose_le hs ht hm
    have h2 := log_le_mul_log hm1 hm
    rw [← mul_assoc]
    calc (n.choose s : ℝ) * n.choose t *
          Real.exp (-(4 * (a + 9) * max (s : ℝ) t * Real.log (n / max (s : ℝ) t) / 4))
        ≤ Real.exp (4 * (max (s : ℝ) t * Real.log (n / max (s : ℝ) t))) *
          Real.exp (-(4 * (a + 9) * max (s : ℝ) t * Real.log (n / max (s : ℝ) t) / 4)) := by
          gcongr
      _ = Real.exp (-((a + 5) * (max (s : ℝ) t * Real.log (n / max (s : ℝ) t)))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-((a + 5) * Real.log n)) := by
          rw [Real.exp_le_exp, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (n : ℝ) ^ (-(a + 5)) := by
          rw [Real.rpow_def_of_pos hn']
          congr 1
          ring
  · rw [mul_zero, mul_zero]
    positivity

/-- **Discrepancy** (Chin, Rao and Vu 2015, Lemma A.3, the part on the edge counts). In a random
graph on `n ≥ 2` vertices with independent edges of probabilities at most `d / n`, the discrepancy
property with constants `c₂ ≥ 4e²` and `c₃ = 4(a + 9)` fails with probability at most
`n^(−(a + 1))`. -/
theorem measureReal_not_discrepancy_le {d c₂ a : ℝ} (hn : 2 ≤ n) (hd : 0 < d) (ha : 0 < a)
    (hc₂ : 4 * Real.exp 1 ^ 2 ≤ c₂) (hA : IsSparseRandomGraph μ A (d / n)) :
    μ.real {ω | ¬ Discrepancy (A ω) d c₂ (4 * (a + 9))} ≤ (n : ℝ) ^ (-(a + 1)) := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 4 * (a + 9) := ⟨_, rfl⟩
  set U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset with hU
  -- the event that `(S, T)` is a pair of small nonempty sets violating both alternatives
  let E : Finset (Fin n) → Finset (Fin n) → Set Ω := fun S T => {ω |
    (1 ≤ S.card ∧ 1 ≤ T.card ∧ Real.exp 1 * max (S.card : ℝ) T.card ≤ n) ∧
      (c₂ * (S.card * T.card * d / n) < edgeCount (A ω) S T ∧
        c₃ * max (S.card : ℝ) T.card * Real.log (n / max (S.card : ℝ) T.card) <
          edgeCount (A ω) S T * Real.log (edgeCount (A ω) S T / (S.card * T.card * d / n)))}
  -- (1) a pair violating both alternatives consists of nonempty sets
  have hsub : {ω | ¬ Discrepancy (A ω) d c₂ c₃} ⊆ {ω | ∃ S ∈ U, ω ∈ {ω | ∃ T ∈ U, ω ∈ E S T}} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Discrepancy] at hω
    push Not at hω
    obtain ⟨S, T, hm, h1, h2⟩ := hω
    refine ⟨S, Finset.mem_powerset.2 (Finset.subset_univ _), T,
      Finset.mem_powerset.2 (Finset.subset_univ _), ⟨?_, ?_, hm⟩, h1, h2⟩
    · by_contra hS
      have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this
      simp [edgeCount] at h1
    · by_contra hT
      have : T = ∅ := Finset.card_eq_zero.1 (by omega)
      subst this
      simp [edgeCount] at h1
  -- (2) the bound for one pair of sets
  have hE : ∀ S T : Finset (Fin n), μ.real (E S T) ≤ weight n c₃ S.card T.card := by
    intro S T
    unfold weight
    by_cases h : 1 ≤ S.card ∧ 1 ≤ T.card ∧ Real.exp 1 * max (S.card : ℝ) T.card ≤ n
    · rw [ite_eq_left h]
      exact le_trans (measureReal_mono fun ω hω => hω.2)
        (measureReal_bad_le (by omega) hd hA hc₂ S T h.1 h.2.1)
    · rw [ite_eq_right h, Set.eq_empty_of_forall_notMem fun ω (hω : ω ∈ E S T) => h hω.1,
        measureReal_empty]
  -- (3) the union bound, grouped by the sizes of the sets
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hgroup : ∀ f : ℕ → ℝ, ∑ S ∈ U, f S.card =
      ∑ s ∈ Finset.range (n + 1), n.choose s • f s := by
    intro f
    rw [hU, Finset.sum_powerset_apply_card, hcard]
  rw [← hc₃]
  calc μ.real {ω | ¬ Discrepancy (A ω) d c₂ c₃}
      ≤ μ.real {ω | ∃ S ∈ U, ω ∈ {ω | ∃ T ∈ U, ω ∈ E S T}} := measureReal_mono hsub
    _ ≤ ∑ S ∈ U, μ.real {ω | ∃ T ∈ U, ω ∈ E S T} := measureReal_exists_mem_le _ _
    _ ≤ ∑ S ∈ U, ∑ T ∈ U, μ.real (E S T) :=
        Finset.sum_le_sum fun S _ => measureReal_exists_mem_le _ _
    _ ≤ ∑ S ∈ U, ∑ T ∈ U, weight n c₃ S.card T.card :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => hE S T
    _ = ∑ s ∈ Finset.range (n + 1),
          n.choose s • ∑ t ∈ Finset.range (n + 1), n.choose t • weight n c₃ s t := by
        rw [← hgroup (fun s => ∑ t ∈ Finset.range (n + 1), n.choose t • weight n c₃ s t)]
        exact Finset.sum_congr rfl fun S _ => hgroup (fun t => weight n c₃ S.card t)
    _ ≤ ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1), (n : ℝ) ^ (-(a + 5)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [nsmul_eq_mul, hc₃]
        exact term_le ha hn s t
    _ = ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (-(a + 5)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n : ℝ) ^ (-(a + 1)) := by
        have h4 : (n : ℝ) ^ (-(a + 1)) = (n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(a + 5)) := by
          rw [← Real.rpow_add hn']
          congr 1
          ring
        rw [h4]
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have h5 : ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h6 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
          calc ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
            _ = (n : ℝ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_right h5 (by positivity)

end MatrixConcentration.FeigeOfek
