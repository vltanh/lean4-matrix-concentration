module

public import Mathlib

/-!
# Independent Bernoulli variables with different probabilities

A family `X : ι → Ω → ℝ` of independent random variables with values in `{0, 1}`, where `X i` equals
`1` with probability `p i`.

## Main declarations

* `ProbabilityTheory.IsBernoulliFamily`: the predicate.
* `IsBernoulliFamily.measureReal_le_sum_mul_sub_le`: a tail bound of Bernstein type for the weighted
  centred sums. If `p i ≤ q` and `θ |aᵢ| ≤ 1` for every `i`, then
  `P(t ≤ ∑ aᵢ (Xᵢ − pᵢ)) ≤ exp(q θ² ∑ aᵢ² − θ t)`. Each factor of the exponential moment is
  `E exp(θ aᵢ (Xᵢ − pᵢ)) = e^(−θ aᵢ pᵢ) (1 − pᵢ + pᵢ e^(θ aᵢ)) ≤ exp(pᵢ (e^(θ aᵢ) − 1 − θ aᵢ))`,
  and `eˢ − 1 − s ≤ s²` for `|s| ≤ 1`.
* `IsBernoulliFamily.measureReal_le_sum_le_exp_mul_log`: Chernoff's bound for the upper tail, in the
  form `P(k ≤ ∑ Xᵢ) ≤ (e m / k)^k` for every `m ≥ ∑ pᵢ`.

Adapted from `Basic/Probability/WeightedBernoulli.lean` and `Basic/Probability/BernoulliFamily.lean`
of lean4-power-of-few (https://github.com/vltanh/lean4-power-of-few, commit
9a6a8eda312226a3d573a1419fb8006423b86e6a, Apache-2.0).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- `X` is a family of independent random variables with values in `{0, 1}`, where `X i` equals `1`
with probability `p i`. -/
structure IsBernoulliFamily (μ : Measure Ω) (p : ι → ℝ) (X : ι → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  zero_or_one : ∀ i ω, X i ω = 0 ∨ X i ω = 1
  prob_one : ∀ i, μ.real {ω | X i ω = 1} = p i

namespace IsBernoulliFamily

variable {μ : Measure Ω} {p : ι → ℝ} {X : ι → Ω → ℝ}

theorem prob_nonneg (hX : IsBernoulliFamily μ p X) (i : ι) : 0 ≤ p i :=
  hX.prob_one i ▸ measureReal_nonneg

/-- The mean of each variable is its probability of being `1`. -/
theorem integral_eq (hX : IsBernoulliFamily μ p X) (i : ι) : ∫ ω, X i ω ∂μ = p i := by
  have h : (fun ω => X i ω) = Set.indicator {ω | X i ω = 1} 1 := by
    ext ω
    rcases hX.zero_or_one i ω with h | h <;> simp [Set.indicator, h]
  rw [h, integral_indicator_one (s := {ω | X i ω = 1})
    (hX.measurable i (measurableSet_singleton 1)), hX.prob_one i]

variable [IsProbabilityMeasure μ]

theorem prob_le_one (hX : IsBernoulliFamily μ p X) (i : ι) : p i ≤ 1 :=
  hX.prob_one i ▸ measureReal_le_one

/-- Each variable is bounded, hence integrable. -/
theorem integrable (hX : IsBernoulliFamily μ p X) (i : ι) : Integrable (X i) μ := by
  refine Integrable.of_bound (hX.measurable i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rcases hX.zero_or_one i ω with h | h <;> simp [h]

/-- The exponential moment of one variable: `E e^(c Xᵢ) = 1 + pᵢ (eᶜ − 1)`. -/
theorem integral_exp_mul (hX : IsBernoulliFamily μ p X) (i : ι) (c : ℝ) :
    ∫ ω, Real.exp (c * X i ω) ∂μ = 1 + p i * (Real.exp c - 1) := by
  -- `e^(c Xᵢ) = 1 + (eᶜ − 1) Xᵢ` since `Xᵢ ∈ {0, 1}`.
  have hfun : (fun ω => Real.exp (c * X i ω)) = fun ω => 1 + (Real.exp c - 1) * X i ω := by
    ext ω
    rcases hX.zero_or_one i ω with h | h <;> rw [h] <;> simp
  rw [hfun, integral_add (integrable_const _) ((hX.integrable i).const_mul _), integral_const,
    integral_const_mul, hX.integral_eq i, probReal_univ, one_smul, mul_comm]

/-! ### Weighted centred sums -/

/-- One centred variable: `E e^(c (Xᵢ − pᵢ)) = e^(−c pᵢ) (1 − pᵢ + pᵢ eᶜ) ≤ e^(pᵢ (eᶜ − 1 − c))
≤ e^(q c²)` for `|c| ≤ 1` and `pᵢ ≤ q`. -/
theorem integral_exp_mul_sub_le (hX : IsBernoulliFamily μ p X) {i : ι} {q c : ℝ} (hq : p i ≤ q)
    (hc : |c| ≤ 1) : ∫ ω, Real.exp (c * (X i ω - p i)) ∂μ ≤ Real.exp (q * c ^ 2) := by
  have hp0 := hX.prob_nonneg i
  have hfun : (fun ω => Real.exp (c * (X i ω - p i))) =
      fun ω => Real.exp (-(c * p i)) * Real.exp (c * X i ω) := by
    ext ω
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul, hX.integral_exp_mul i c]
  have h2 : 1 + p i * (Real.exp c - 1) ≤ Real.exp (p i * (Real.exp c - 1)) := by
    linarith [Real.add_one_le_exp (p i * (Real.exp c - 1))]
  have h3 : Real.exp c - 1 - c ≤ c ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hc)
  calc Real.exp (-(c * p i)) * (1 + p i * (Real.exp c - 1))
      ≤ Real.exp (-(c * p i)) * Real.exp (p i * (Real.exp c - 1)) := by gcongr
    _ = Real.exp (p i * (Real.exp c - 1 - c)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (q * c ^ 2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left h3 hp0).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg c)))

/-- The exponential moment of a weighted centred sum: if `θ ≥ 0`, and `pᵢ ≤ q` and `θ |aᵢ| ≤ 1` for
`i ∈ s`, then `E exp(θ ∑_{i ∈ s} aᵢ (Xᵢ − pᵢ)) ≤ exp(q θ² ∑_{i ∈ s} aᵢ²)`. -/
theorem integral_exp_mul_sum_le (hX : IsBernoulliFamily μ p X) (s : Finset ι) (a : ι → ℝ)
    {q θ : ℝ} (hq : ∀ i ∈ s, p i ≤ q) (hθ : 0 ≤ θ) (ha : ∀ i ∈ s, θ * |a i| ≤ 1) :
    ∫ ω, Real.exp (θ * ∑ i ∈ s, a i * (X i ω - p i)) ∂μ ≤
      Real.exp (q * θ ^ 2 * ∑ i ∈ s, a i ^ 2) := by
  -- The variables `Yᵢ = aᵢ (Xᵢ − pᵢ)` are independent, so the exponential moment of their sum is
  -- the product of theirs.
  set Y : ι → Ω → ℝ := fun i => (fun x => a i * (x - p i)) ∘ X i with hY
  have hYmeas : ∀ i, Measurable (Y i) := fun i =>
    (measurable_const.mul (measurable_id.sub_const (p i))).comp (hX.measurable i)
  have hYind : iIndepFun Y μ :=
    hX.indep.comp _ fun i => measurable_const.mul (measurable_id.sub_const (p i))
  have hint : ∫ ω, Real.exp (θ * ∑ i ∈ s, a i * (X i ω - p i)) ∂μ = mgf (∑ i ∈ s, Y i) μ θ := by
    simp only [mgf, Finset.sum_apply, hY, Function.comp_apply]
  rw [hint, hYind.mgf_sum hYmeas s]
  calc ∏ i ∈ s, mgf (Y i) μ θ ≤ ∏ i ∈ s, Real.exp (q * (θ * a i) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi => ?_
        have hc : |θ * a i| ≤ 1 := by rw [abs_mul, abs_of_nonneg hθ]; exact ha i hi
        have h := hX.integral_exp_mul_sub_le (hq i hi) hc
        simp only [mgf, hY, Function.comp_apply]
        convert h using 3 with ω
        rw [mul_assoc]
    _ = Real.exp (q * θ ^ 2 * ∑ i ∈ s, a i ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring

/-- The upper tail of a weighted centred sum (Markov's inequality for the exponential moment): if
`θ ≥ 0`, and `pᵢ ≤ q` and `θ |aᵢ| ≤ 1` for `i ∈ s`, then
`P(t ≤ ∑_{i ∈ s} aᵢ (Xᵢ − pᵢ)) ≤ exp(q θ² ∑_{i ∈ s} aᵢ² − θ t)` for every `t`. -/
theorem measureReal_le_sum_mul_sub_le (hX : IsBernoulliFamily μ p X) (s : Finset ι) (a : ι → ℝ)
    {q θ : ℝ} (hq : ∀ i ∈ s, p i ≤ q) (hθ : 0 ≤ θ) (ha : ∀ i ∈ s, θ * |a i| ≤ 1) (t : ℝ) :
    μ.real {ω | t ≤ ∑ i ∈ s, a i * (X i ω - p i)} ≤
      Real.exp (q * θ ^ 2 * ∑ i ∈ s, a i ^ 2 - θ * t) := by
  -- The sum lies in `[−∑ |aᵢ|, ∑ |aᵢ|]`, since `|Xᵢ − pᵢ| ≤ 1`; so its exponential is integrable.
  have hbd : ∀ ω, ∑ i ∈ s, a i * (X i ω - p i) ∈
      Set.Icc (-∑ i ∈ s, |a i|) (∑ i ∈ s, |a i|) := by
    intro ω
    have h : |∑ i ∈ s, a i * (X i ω - p i)| ≤ ∑ i ∈ s, |a i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hx : |X i ω - p i| ≤ 1 := by
        have h0 := hX.prob_nonneg i
        have h1 := hX.prob_le_one i
        rcases hX.zero_or_one i ω with h | h <;> rw [h] <;> rw [abs_le] <;>
          constructor <;> linarith
      rw [abs_mul]
      calc |a i| * |X i ω - p i| ≤ |a i| * 1 := by gcongr
        _ = |a i| := mul_one _
    exact abs_le.mp h
  have hmeas : Measurable fun ω => ∑ i ∈ s, a i * (X i ω - p i) :=
    Finset.measurable_sum s fun i _ => measurable_const.mul ((hX.measurable i).sub_const (p i))
  have hint : Integrable (fun ω => Real.exp (θ * ∑ i ∈ s, a i * (X i ω - p i))) μ :=
    integrable_exp_mul_of_mem_Icc hmeas.aemeasurable (ae_of_all _ hbd)
  refine (measure_ge_le_exp_mul_mgf (X := fun ω => ∑ i ∈ s, a i * (X i ω - p i)) t hθ hint).trans ?_
  calc Real.exp (-θ * t) * mgf (fun ω => ∑ i ∈ s, a i * (X i ω - p i)) μ θ
      ≤ Real.exp (-θ * t) * Real.exp (q * θ ^ 2 * ∑ i ∈ s, a i ^ 2) := by
        gcongr
        exact hX.integral_exp_mul_sum_le s a hq hθ ha
    _ = Real.exp (q * θ ^ 2 * ∑ i ∈ s, a i ^ 2 - θ * t) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ### The upper tail of a sum -/

/-- The exponential moment of a sum: `E e^(θ ∑ Xᵢ) = ∏ (1 + pᵢ (e^θ − 1)) ≤ exp(m (e^θ − 1))` for
`θ ≥ 0` and `∑ pᵢ ≤ m`. -/
theorem mgf_sum_le (hX : IsBernoulliFamily μ p X) (s : Finset ι) {m θ : ℝ}
    (hm : ∑ i ∈ s, p i ≤ m) (hθ : 0 ≤ θ) :
    mgf (fun ω => ∑ i ∈ s, X i ω) μ θ ≤ Real.exp (m * (Real.exp θ - 1)) := by
  have hfun : (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by
    ext ω
    simp
  have h1 : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  rw [hfun, hX.indep.mgf_sum hX.measurable s]
  calc ∏ i ∈ s, mgf (X i) μ θ ≤ ∏ i ∈ s, Real.exp (p i * (Real.exp θ - 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => ?_
        rw [mgf, hX.integral_exp_mul i θ]
        linarith [Real.add_one_le_exp (p i * (Real.exp θ - 1))]
    _ = Real.exp ((∑ i ∈ s, p i) * (Real.exp θ - 1)) := by
        rw [← Real.exp_sum, Finset.sum_mul]
    _ ≤ Real.exp (m * (Real.exp θ - 1)) := by gcongr

/-- Chernoff's bound for the upper tail in the form `P(k ≤ ∑ Xᵢ) ≤ (e m / k)^k` for `k > 0` and
`m ≥ ∑ pᵢ`, `m > 0`, written `exp(−k log(k / (e m)))`: Markov's inequality for `e^(θ ∑ Xᵢ)` with
`θ = log(k / m)`. When `k ≤ e m` the right-hand side is at least `1`. -/
theorem measureReal_le_sum_le_exp_mul_log (hX : IsBernoulliFamily μ p X) (s : Finset ι)
    {m k : ℝ} (hm0 : 0 < m) (hm : ∑ i ∈ s, p i ≤ m) (hk : 0 < k) :
    μ.real {ω | k ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(k * Real.log (k / (Real.exp 1 * m)))) := by
  by_cases hle : k ≤ Real.exp 1 * m
  · refine measureReal_le_one.trans (Real.one_le_exp_iff.mpr ?_)
    have hlog : Real.log (k / (Real.exp 1 * m)) ≤ 0 :=
      Real.log_nonpos (by positivity) (div_le_one_of_le₀ hle (by positivity))
    nlinarith
  push Not at hle
  have hkm : m ≤ k := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hθ : 0 ≤ Real.log (k / m) := Real.log_nonneg (by rwa [le_div_iff₀ hm0, one_mul])
  have hexp : Real.exp (Real.log (k / m)) = k / m := Real.exp_log (div_pos hk hm0)
  have hlog : Real.log (k / (Real.exp 1 * m)) = Real.log (k / m) - 1 := by
    rw [Real.log_div hk.ne' (by positivity), Real.log_mul (Real.exp_pos 1).ne' hm0.ne',
      Real.log_exp, Real.log_div hk.ne' hm0.ne']
    ring
  have hint : Integrable (fun ω => Real.exp (Real.log (k / m) * ∑ i ∈ s, X i ω)) μ := by
    refine integrable_exp_mul_of_mem_Icc (a := 0) (b := s.card)
      (Finset.measurable_sum s fun i _ => hX.measurable i).aemeasurable (ae_of_all _ fun ω => ?_)
    constructor
    · exact Finset.sum_nonneg fun i _ => by rcases hX.zero_or_one i ω with h | h <;> simp [h]
    · calc ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by rcases hX.zero_or_one i ω with h | h <;> simp [h]
        _ = s.card := by simp
  refine (measure_ge_le_exp_mul_mgf (X := fun ω => ∑ i ∈ s, X i ω) k hθ hint).trans ?_
  calc Real.exp (-Real.log (k / m) * k) * mgf (fun ω => ∑ i ∈ s, X i ω) μ (Real.log (k / m))
      ≤ Real.exp (-Real.log (k / m) * k) * Real.exp (m * (Real.exp (Real.log (k / m)) - 1)) := by
        gcongr
        exact hX.mgf_sum_le s hm hθ
    _ = Real.exp (-Real.log (k / m) * k + (k - m)) := by
        rw [← Real.exp_add, hexp, mul_sub, mul_one, mul_div_cancel₀ _ hm0.ne']
    _ ≤ Real.exp (-(k * Real.log (k / (Real.exp 1 * m)))) := by
        rw [hlog]
        gcongr
        nlinarith

end IsBernoulliFamily

end ProbabilityTheory
