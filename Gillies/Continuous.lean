module

public import Gillies.Fixed

@[expose] public section

/-!
# A single continuous nondecreasing upper endpoint

The dyadically self-similar rule has slopes zero and twelve. We bound
the relative mean error by comparing the predictions at a power of two
and at three halves of that power. The count on the latter block is at
least the count on the former infinitely often.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.ContinuousRule
noncomputable section

/-! ## Geometry and regularity of the rule -/

def base (x : ℝ) : ℝ := (2 : ℝ) ^ Int.log 2 x

def upper (x : ℝ) : ℝ := 6 * max (base x) (2 * (x - base x))

theorem base_formula {x : ℝ} (hx : 0 < x) : base x = (2 : ℝ) ^ ⌊Real.logb 2 x⌋ := by
  have he := Real.floor_logb_natCast (b := 2) hx.le
  norm_num at he
  rw [base, he]

theorem base_bounds {x : ℝ} (hx : 0 < x) : base x ≤ x ∧ x < 2 * base x := by
  have hl := Int.zpow_log_le_self (by decide : 1 < 2) hx
  have hr := Int.lt_zpow_succ_log_self (by decide : 1 < 2) x
  norm_num at hl hr
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hr
  exact ⟨hl,hr⟩

theorem base_eq {x : ℝ} {j : ℤ} (hl : (2:ℝ)^j ≤ x) (hh : x < 2 * (2:ℝ)^j) :
    base x = (2 : ℝ)^j := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hn := Int.zpow_le_iff_le_log (x := j) (by decide : 1 < 2) hx
  have hm := Int.lt_zpow_iff_log_lt (x := j+1) (by decide : 1 < 2) hx
  norm_num at hn hm
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hm
  rw [base, show Int.log 2 x = j from le_antisymm (by have := hm.mp hh; omega) (hn.mp hl)]

theorem upper_bounds {x : ℝ} (hx : 0 < x) : 4*x ≤ upper x ∧ upper x ≤ 6*x := by
  obtain ⟨hl,hh⟩ := base_bounds hx
  unfold upper
  constructor
  · linarith [le_max_left (base x) (2 * (x - base x)),
      le_max_right (base x) (2 * (x - base x))]
  · exact mul_le_mul_of_nonneg_left (max_le hl (by linarith)) (by norm_num)

theorem upper_double {x : ℝ} (hx : 0 < x) : upper (2*x) = 2 * upper x := by
  obtain ⟨hl,hh⟩ := base_bounds hx
  have he : base (2*x) = 2 * base x := by
    have hz : (2 : ℝ)^(Int.log 2 x + 1) = 2 * base x := by
      rw [base, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm]
    rw [← hz]
    exact base_eq (by rw [hz]; linarith) (by rw [hz]; linarith)
  unfold upper
  rw [he, show 2 * (2*x - 2*base x) = 2 * (2 * (x - base x)) by ring,
    ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem upper_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    upper x ≤ upper y ∧ upper y - upper x ≤ 12 * (y - x) := by
  have hy := hx.trans_le hxy
  obtain ⟨hxl,hxh⟩ := base_bounds hx
  obtain ⟨hyl,hyh⟩ := base_bounds hy
  have hP : 6 * base x ≤ upper x :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hQ : 6 * (2 * (x - base x)) ≤ upper x :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  rcases (Int.log_mono_right (b := 2) hx hxy).eq_or_lt with he | ht
  · have hb : base x = base y := by unfold base; rw [he]
    constructor
    · unfold upper
      rw [hb]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le_max le_rfl (by linarith)
    · rw [upper, ← hb]
      rcases max_choice (base x) (2 * (y - base x)) with h | h <;> rw [h] <;> linarith
  · have hb : 2 * base x ≤ base y := by
      have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show Int.log 2 x + 1 ≤ Int.log 2 y by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hh
      exact hh
    constructor
    · have hY : 6 * base y ≤ upper y :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      linarith [(upper_bounds hx).2]
    · rw [upper]
      rcases max_choice (base y) (2 * (y - base y)) with h | h <;> rw [h] <;> linarith

theorem upper_monotone : MonotoneOn upper (Set.Ioi 0) :=
  fun _ hx _ _ hxy => (upper_diff hx hxy).1

theorem upper_lipschitz : LipschitzOnWith 12 upper (Set.Ioi 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq]
  norm_num
  rcases le_total x y with hxy | hyx
  · obtain ⟨hl,hh⟩ := upper_diff hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · obtain ⟨hl,hh⟩ := upper_diff hy hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hh

theorem upper_continuous : ContinuousOn upper (Set.Ioi 0) := upper_lipschitz.continuousOn

/-! ## The two comparison points on each scale -/

def left (n : ℕ) := 2 * 2^n
def right (n : ℕ) := 3 * 2^n

theorem point_bounds (n : ℕ) : 2 ≤ left n ∧ left n ≤ right n ∧ right n < 2 * left n := by
  have : 0 < (2:ℕ)^n := by positivity
  unfold left right
  omega

theorem left_top : Tendsto left atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  have : n < 2^n := Nat.lt_two_pow_self
  change n ≤ left n
  unfold left
  omega

theorem right_top : Tendsto right atTop atTop :=
  tendsto_atTop_mono (fun n => (point_bounds n).2.1) left_top

theorem point_ratio (n : ℕ) : 2 * (right n : ℝ) = 3 * (left n : ℝ) := by
  unfold right left
  push_cast
  ring

theorem plateau (n : ℕ) {x : ℝ} (hl : (left n : ℝ) ≤ x) (hh : x ≤ right n) :
    upper x = 6 * (left n : ℝ) := by
  have hp : (2 : ℝ)^((n+1 : ℕ) : ℤ) = left n := by
    rw [zpow_natCast, pow_succ, left]
    push_cast
    ring
  have ht : (right n : ℝ) < 2 * left n := by exact_mod_cast (point_bounds n).2.2
  have he : base x = left n := by
    rw [← hp]
    exact base_eq (by rw [hp]; exact hl) (by rw [hp]; exact hh.trans_lt ht)
  rw [upper, he, max_eq_left (by linarith [point_ratio n] : 2 * (x - (left n : ℝ)) ≤ left n)]

theorem upper_points (n : ℕ) :
    upper (left n) = 6 * (left n : ℝ) ∧ upper (right n) = 4 * (right n : ℝ) := by
  have h : (left n : ℝ) ≤ right n := by exact_mod_cast (point_bounds n).2.1
  refine ⟨plateau n le_rfl h, ?_⟩
  rw [plateau n h le_rfl]
  linarith [point_ratio n]

/-- On the other part of the interval the slope is twelve. -/
theorem affine (n : ℕ) {x : ℝ} (hl : (right n : ℝ) ≤ x) (hh : x < 2 * left n) :
    upper x = 12 * (x - left n) := by
  have hp : (2 : ℝ)^((n+1 : ℕ) : ℤ) = left n := by
    rw [zpow_natCast, pow_succ, left]
    push_cast
    ring
  have ht : (left n : ℝ) ≤ right n := by exact_mod_cast (point_bounds n).2.1
  have he : base x = left n := by
    rw [← hp]
    exact base_eq (by rw [hp]; exact ht.trans hl) (by rw [hp]; exact hh)
  rw [upper, he, max_eq_right (by linarith [point_ratio n] :
    (left n : ℝ) ≤ 2 * (x - (left n : ℝ)))]
  ring

/-! ## Paired comparisons of the observed totals -/

def actual (u : ℕ) : ℝ := Fixed.observed u (upper u)
def predicted (u : ℕ) : ℝ := Jump.prediction 2 u (upper u)
def relativeError (u : ℕ) : ℝ := |Fixed.meanRatio u (upper u) - 1|

def segment (n : ℕ) : ℕ := (Fixed.pairs (right n)).card - (Fixed.pairs (left n)).card

theorem actual_eq {u : ℕ} (hu : 2 ≤ u) : actual u = Fixed.Y (2*u) - Fixed.Y u := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  exact Fixed.observed_eq hu (upper_bounds hu0).1 (upper_bounds hu0).2

theorem segment_eq (n : ℕ) :
    (segment n : ℝ) = Fixed.Y (right n) - Fixed.Y (left n) := by
  rw [segment, Nat.cast_sub (Finset.card_le_card (Fixed.pairs_mono (point_bounds n).2.1))]
  rfl

theorem actual_diff (n : ℕ) :
    actual (right n) - actual (left n) = (segment (n+1) : ℝ) - segment n := by
  obtain ⟨hl,hm,_⟩ := point_bounds n
  have he : left (n+1) = 2 * left n := by unfold left; rw [pow_succ]; ring
  have hf : right (n+1) = 2 * right n := by unfold right; rw [pow_succ]; ring
  rw [actual_eq (hl.trans hm), actual_eq hl, segment_eq, segment_eq, he, hf]
  ring

theorem frequent_order : ∃ᶠ n in atTop, actual (left n) ≤ actual (right n) := by
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have hc (j : ℕ) : segment (N+j) + j ≤ segment N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := lt_of_not_ge (hN (N+j) (by omega))
      have ht : (segment (N+j+1) : ℝ) < segment (N+j) := by
        linarith [actual_diff (N+j)]
      have ht' : segment (N+j+1) < segment (N+j) := by exact_mod_cast ht
      change segment (N+j+1) + (j+1) ≤ segment N
      omega
  have := hc (segment N + 1)
  omega

/-! ## The limits on a common normalization -/

def a : ℝ := 1 + log (3/4)
def b : ℝ := 3/2 * (1 - log 2)
def bound : ℝ := (a-b)/(a+b)

theorem a_eq : a = Fixed.K 6 := by norm_num [a, Fixed.K]

theorem b_eq : b = 3/2 * Fixed.K 4 := by
  rw [b, Fixed.K, show (4:ℝ)/8 = 2⁻¹ by norm_num, Real.log_inv]
  ring

theorem b_pos : 0 < b := by
  rw [b_eq]
  exact mul_pos (by norm_num) (Fixed.K_pos le_rfl)

theorem a_gt_b : b < a := by
  have he : log ((3:ℝ)/4) = log (3/2) - log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at h₁ h₂
  rw [a, b, he]
  linarith

theorem bound_pos : 0 < bound := div_pos (sub_pos.mpr a_gt_b)
  (add_pos (b_pos.trans a_gt_b) b_pos)

theorem scale_ratio :
    Tendsto (fun n => Jump.scale (left n) / Jump.scale (right n)) atTop (𝓝 (3/2)) := by
  have ht : Tendsto (fun n => (right n : ℝ) / left n) atTop (𝓝 (3/2)) := by
    refine tendsto_const_nhds.congr' ?_
    apply Eventually.of_forall
    intro n
    have hl : 0 < (left n : ℝ) := by
      exact_mod_cast (show 0 < left n from lt_of_lt_of_le (by decide) (point_bounds n).1)
    exact (eq_div_iff hl.ne').mpr (by linarith [point_ratio n])
  have hr := Jump.log_ratio_limit (by norm_num : (0:ℝ) < 3/2) left_top ht
  have h := ht.div (hr.pow 2) (by norm_num)
  rw [one_pow, div_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  simp only [Pi.div_apply, Jump.scale, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem left_limit :
    Tendsto (fun n => predicted (left n) * Jump.scale (left n)) atTop (𝓝 a) := by
  rw [a_eq]
  apply ((Fixed.prediction_limit (by norm_num : (4:ℝ)≤6)).comp left_top).congr'
  apply Eventually.of_forall
  intro n
  simp only [predicted, (upper_points n).1, Function.comp_apply]

theorem right_limit :
    Tendsto (fun n => predicted (right n) * Jump.scale (left n)) atTop (𝓝 b) := by
  rw [b_eq]
  have h := scale_ratio.mul ((Fixed.prediction_limit (le_refl (4:ℝ))).comp right_top)
  apply h.congr'
  apply Eventually.of_forall
  intro n
  obtain ⟨hl,hm,_⟩ := point_bounds n
  have hr := Jump.scale_pos (hl.trans hm)
  simp only [predicted, (upper_points n).2, Function.comp_apply]
  field_simp

/-! ## Exact relative error obstruction -/

private theorem scaled_bounds {T H S ε : ℝ} (hp : 0 < H * S) (he : |T / H - 1| ≤ ε) :
    (1-ε) * (H*S) ≤ T*S ∧ T*S ≤ (1+ε) * (H*S) := by
  rw [← mul_div_mul_right T H (right_ne_zero_of_mul hp.ne')] at he
  obtain ⟨hl,hh⟩ := abs_le.mp he
  exact ⟨(le_div_iff₀ hp).mp (by linarith), (div_le_iff₀ hp).mp (by linarith)⟩

theorem comparison {ε : ℝ} (hε : ∀ᶠ u in atTop, relativeError u ≤ ε) :
    (1-ε) * a ≤ (1+ε) * b := by
  have he : ∀ᶠ u in atTop, |actual u / predicted u - 1| ≤ ε := by
    filter_upwards [hε, Fixed.meanRatio_eq] with u hu hm
    rw [relativeError, hm] at hu
    exact hu
  have ha := left_limit.eventually_const_lt (b_pos.trans a_gt_b)
  have hb := right_limit.eventually_const_lt b_pos
  apply le_of_tendsto_of_tendsto_of_frequently
    (left_limit.const_mul (1-ε)) (right_limit.const_mul (1+ε))
  apply (frequent_order.and_eventually
    ((ha.and hb).and ((left_top.eventually he).and (right_top.eventually he)))).mono
  rintro n ⟨hn, ⟨hl, hr⟩, hl', hr'⟩
  have hmid := mul_le_mul_of_nonneg_right hn (Jump.scale_pos (point_bounds n).1).le
  exact ((scaled_bounds hl hl').1.trans hmid).trans (scaled_bounds hr hr').2

/-- For every ε strictly below (a-b)/(a+b), the relative error exceeds ε
infinitely often. This works even if the relative errors are unbounded. -/
theorem relative_error_frequently {ε : ℝ} (hε : ε < bound) :
    ∃ᶠ u in atTop, ε < relativeError u := by
  by_contra hn
  have h := comparison ((not_frequently.mp hn).mono fun _ he => le_of_not_gt he)
  have he := (lt_div_iff₀ (add_pos (b_pos.trans a_gt_b) b_pos)).mp hε
  linarith

theorem relative_mean_fails :
    ¬ Tendsto (fun u : ℕ => Fixed.meanRatio u (upper u)) atTop (𝓝 1) := by
  intro h
  have hp := bound_pos
  apply relative_error_frequently (show bound / 2 < bound by linarith)
  filter_upwards [Metric.tendsto_nhds.mp h (bound / 2) (by positivity)] with u hu
  rw [Real.dist_eq] at hu
  exact not_lt.mpr hu.le

/-- A fixed continuous, nondecreasing upper endpoint on the positive reals
violates the proposed relative-mean asymptotic on ordinary dyadic samples. -/
theorem continuous_counterexample :
    ContinuousOn upper (Set.Ioi 0) ∧ MonotoneOn upper (Set.Ioi 0) ∧
    LipschitzOnWith 12 upper (Set.Ioi 0) ∧
    (∀ x : ℝ, 0 < x → 4*x ≤ upper x ∧ upper x ≤ 6*x) ∧
    (∀ x : ℝ, 0 < x → upper (2*x) = 2 * upper x) ∧
    (∀ ε : ℝ, ε < bound → ∃ᶠ u in atTop, ε < relativeError u) ∧
    ¬ Tendsto (fun u : ℕ => Fixed.meanRatio u (upper u)) atTop (𝓝 1) :=
  ⟨upper_continuous, upper_monotone, upper_lipschitz, fun _ hx => upper_bounds hx,
    fun _ hx => upper_double hx, fun _ h => relative_error_frequently h, relative_mean_fails⟩

end
end PrimeFactorWindows.ContinuousRule
