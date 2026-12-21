module

public import Mathlib

/-!
# The second-order remainder quotient of the exponential

`Real.expRemainder x = (exp x - x - 1) / x ^ 2`, with the value `1 / 2` at `0`, is an increasing
function, and it is at most `(1 / 2) / (1 - x / 3)` for `0 ≤ x < 3`.
-/

@[expose] public section

namespace Real

/-- The function `(exp x - x - 1) / x ^ 2`, extended by continuity by `1 / 2` at `0`. -/
noncomputable def expRemainder (x : ℝ) : ℝ :=
  if x = 0 then 1 / 2 else (exp x - x - 1) / x ^ 2

@[simp]
theorem expRemainder_zero : expRemainder 0 = 1 / 2 := by simp [expRemainder]

/-- The value of `expRemainder` away from `0`. -/
theorem expRemainder_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    expRemainder x = (exp x - x - 1) / x ^ 2 := by simp [expRemainder, hx]

/-- The expansion `exp x = 1 + x + expRemainder x * x ^ 2`. -/
theorem exp_eq_add_expRemainder (x : ℝ) : exp x = 1 + x + expRemainder x * x ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [expRemainder_of_ne_zero hx]
    field_simp
    ring

private theorem hasDerivAt_quotient {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => (exp x - x - 1) / x ^ 2) (((x - 2) * exp x + x + 2) / x ^ 3) x := by
  have h := (((hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1).div (hasDerivAt_pow 2 x)
    (pow_ne_zero 2 hx)
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id]
  field_simp
  push_cast
  ring

private theorem monotone_numerator : Monotone fun x : ℝ => (x - 2) * exp x + x + 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x - 2) * exp x + x + 2) ((x - 1) * exp x + 1) x := by
    intro x
    have h := (((((hasDerivAt_id x).sub_const 2).mul (hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => ?_
  rw [(hd x).deriv]
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add] at h1
  simp only [neg_add_cancel, exp_zero] at h1
  linarith

private theorem numerator_div_nonneg {x : ℝ} (hx : x ≠ 0) :
    0 ≤ ((x - 2) * exp x + x + 2) / x ^ 3 := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine div_nonneg_of_nonpos (by simpa using monotone_numerator h.le) ?_
    exact (Odd.pow_neg (by decide) h).le
  · exact div_nonneg (by simpa using monotone_numerator h.le) (by positivity)

private theorem monotoneOn_quotient {s : Set ℝ} (hs : Convex ℝ s) (ho : IsOpen s)
    (h0 : ∀ x ∈ s, x ≠ 0) : MonotoneOn expRemainder s := by
  refine (monotoneOn_of_deriv_nonneg hs
    (fun x hx => (hasDerivAt_quotient (h0 x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_quotient (h0 x (ho.interior_eq ▸ hx))).differentiableAt
      |>.differentiableWithinAt)
    (fun x hx => ?_)).congr fun x hx => (expRemainder_of_ne_zero (h0 x hx)).symm
  rw [ho.interior_eq] at hx
  rw [(hasDerivAt_quotient (h0 x hx)).deriv]
  exact numerator_div_nonneg (h0 x hx)

/-- `1 / 2 ≤ expRemainder x` for `0 < x`. -/
theorem half_le_expRemainder {x : ℝ} (hx : 0 < x) : 1 / 2 ≤ expRemainder x := by
  rw [expRemainder_of_ne_zero hx.ne', le_div_iff₀ (by positivity)]
  linarith [quadratic_le_exp_of_nonneg hx.le]

/-- `expRemainder x ≤ 1 / 2` for `x < 0`. -/
theorem expRemainder_le_half {x : ℝ} (hx : x < 0) : expRemainder x ≤ 1 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 - exp x) (1 + x - exp x) x := by
    intro x
    have h := (((hasDerivAt_id x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
      (hasDerivAt_exp x)
    refine h.congr_deriv ?_
    simp
  have hanti : Antitone fun x : ℝ => 1 + x + x ^ 2 / 2 - exp x := by
    refine antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv]
    linarith [add_one_le_exp x]
  have h := hanti hx.le
  simp only [exp_zero] at h
  rw [expRemainder_of_ne_zero hx.ne, div_le_iff₀ (sq_pos_of_neg hx)]
  linarith

/-- The function `expRemainder` is increasing: its derivative is nonnegative on each side of `0`. -/
theorem monotone_expRemainder : Monotone expRemainder := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact monotoneOn_quotient (convex_Iio 0) isOpen_Iio (fun z hz => ne_of_lt hz) hx hy hxy
    · simpa using expRemainder_le_half hx
    · exact (expRemainder_le_half hx).trans (half_le_expRemainder hy)
  · rcases hxy.eq_or_lt with rfl | hy
    · exact le_rfl
    · simpa using half_le_expRemainder hy
  · exact monotoneOn_quotient (convex_Ioi 0) isOpen_Ioi (fun z hz => ne_of_gt hz) hx
      (hx.trans_le hxy) hxy

/-- `(exp x - x - 1) / x ^ 2 ≤ (1 / 2) / (1 - x / 3)` for `0 ≤ x < 3`: compare the Taylor series of
the left side with a geometric series, by `2 * 3 ^ q ≤ (q + 2)!`. -/
theorem expRemainder_le {x : ℝ} (hx : 0 ≤ x) (hx3 : x < 3) :
    expRemainder x ≤ 1 / 2 / (1 - x / 3) := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  have hs : HasSum (fun q : ℕ => x ^ (q + 2) / (q + 2).factorial) (exp x - x - 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← exp_eq_exp_ℝ] at h
    have h2 := (hasSum_nat_add_iff' 2).2 h
    convert h2 using 1
    simp [Finset.sum_range_succ]
    ring
  have hg : HasSum (fun q : ℕ => x ^ 2 / 2 * (x / 3) ^ q) (x ^ 2 / 2 * (1 - x / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hle : exp x - x - 1 ≤ x ^ 2 / 2 * (1 - x / 3)⁻¹ := by
    refine hasSum_le (fun q => ?_) hs hg
    have hf : (2 * 3 ^ q : ℝ) ≤ (q + 2).factorial := by
      have := Nat.factorial_mul_pow_le_factorial (m := 2) (n := q)
      rw [add_comm 2 q] at this
      exact_mod_cast this
    calc x ^ (q + 2) / (q + 2).factorial ≤ x ^ (q + 2) / (2 * 3 ^ q) := by gcongr
      _ = x ^ 2 / 2 * (x / 3) ^ q := by
        rw [pow_add, div_pow]
        field_simp
  rw [expRemainder_of_ne_zero hx0.ne', div_le_iff₀ (by positivity)]
  calc exp x - x - 1 ≤ x ^ 2 / 2 * (1 - x / 3)⁻¹ := hle
    _ = 1 / 2 / (1 - x / 3) * x ^ 2 := by ring

end Real
