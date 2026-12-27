module

public import Gillies.LinearConsequences
public import Gillies.JumpCorollaries

@[expose] public section

/-!
# The varying leading coefficient and the errors at consecutive scales

The scaled prediction tracks a continuous function of B/u throughout the
strip, even along sequences for which B/u has no limit. The bounds below also
identify the finite jump comparison and the uniform logarithmic remainder.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (log exp)
open scoped Topology

namespace PrimeFactorWindows.Jump

noncomputable section

/-- Uniform in the choice of a moving upper endpoint with bounded B/u.
Compactness reduces each possible bad subsequence to a fixed-ratio limit. -/
theorem variable_prediction {r C : ℝ} (hr : 1 < r) {B : ℕ → ℝ}
    (hB : ∀ᶠ u : ℕ in atTop, 2 * r * u ≤ B u ∧ B u ≤ C * u) :
    Tendsto (fun u => prediction r u (B u) * scale u - coefficient r (B u / u))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hf := frequently_atTop.mp (not_eventually.mp hn)
  choose u hu hbad using hf
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have hm : ∀ᶠ j in atTop, B (u j) / u j ∈ Set.Icc (2*r) C := by
    filter_upwards [ht.eventually hB, ht.eventually_gt_atTop 0] with j hj hj0
    have hpos : 0 < (u j : ℝ) := Nat.cast_pos.mpr hj0
    exact ⟨(le_div_iff₀ hpos).mpr hj.1, (div_le_iff₀ hpos).mpr hj.2⟩
  obtain ⟨d, hd, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hm.frequently
  have hd0 : 0 < d := lt_of_lt_of_le (by linarith : 0 < 2 * r) hd.1
  have ht' := ht.comp hφ.tendsto_atTop
  have hc : ContinuousAt (coefficient r) d := by
    unfold coefficient
    fun_prop (disch := exact hd0.ne')
  have hp := prediction_limit hr hd0 ht' (B := fun j => B (u (φ j))) hlim
    ((ht'.eventually hB).mono fun _ h => h.1)
  have he := hp.sub (hc.tendsto.comp hlim)
  rw [sub_self] at he
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  exact hbad (φ j) hj

/-- The asserted asymptotic along the entire jumping sequence. -/
theorem predicted_expansion {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun u => predicted r u * scale u -
      (c r + (r-1) * log (upper r u / (2 * r * u)))) atTop (𝓝 0) := by
  have hB := (eventually_ge_atTop (1 : ℕ)).mono fun u hu =>
    And.intro (upper_bounds hr hr3 hu).1.le (upper_bounds hr hr3 hu).2
  refine (variable_prediction hr hB).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hr' : 0 < 2 * r := by linarith
  have hB' := (mul_pos hr' hu').trans (upper_bounds hr hr3 hu).1
  rw [predicted, c, coefficient, ← Real.log_div (div_pos hB' hu').ne' hr'.ne', div_div,
    mul_comm (u : ℝ)]

/-- Uniform two-sided estimate. The constants are independent of r. -/
theorem logarithmic_error {r : ℝ} (hr : 1 < r) {u p : ℕ} (hu : 2 ≤ u)
    (hp : p ∈ sample r u) {B : ℝ} (hl : 2 * r * u ≤ B) (hh : B ≤ 6 * u) :
    let mean := gilliesMean p (Real.sqrt u) B
    0 ≤ mean ∧ mean ≤ log 3 / log u ∧
      |mean - log (B / (2 * p)) / log u| ≤ log 3 * log 6 / log u ^ 2 := by
  let m := gilliesMean p (Real.sqrt u) B
  let D := log (B / 2) - log p
  have hu' : 1 < (u : ℝ) := by exact_mod_cast hu
  obtain ⟨_, hp₁, hp₂⟩ := (mem_sample hr).mp hp
  have hu₀ := zero_lt_one.trans hu'
  have hp₁' : (u : ℝ) < p := by exact_mod_cast hp₁
  have hp₀ := hu₀.trans hp₁'
  have hB : 2 * (p : ℝ) ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hB₁ : 1 < B := by linarith
  have hL := Real.log_pos hu'
  have h₀ : 0 ≤ D := sub_nonneg.mpr (Real.log_le_log hp₀ (by linarith))
  have hD : D ≤ log 3 := by
    have H := Real.log_le_log (by linarith : 0 < B / 2) (show B / 2 ≤ 3 * p by linarith)
    rw [Real.log_mul (by norm_num) hp₀.ne'] at H
    unfold D
    linarith
  have he : log (B / (2 * p)) = D := by
    rw [← div_div, Real.log_div (by positivity) hp₀.ne']
  have hb : log B - log u ≤ log 6 := by
    have H := Real.log_le_log hB₀ hh
    rw [Real.log_mul (by norm_num) hu₀.ne'] at H
    linarith
  obtain ⟨hle, hge⟩ := squeeze_term hr hu hp hl
  change m * log u ≤ D at hle
  change D ≤ m * log B at hge
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_left (h₀.trans hge) (Real.log_pos hB₁)
  have hc : m ≤ log 3 / log u := (le_div_iff₀ hL).mpr (hle.trans hD)
  refine ⟨hm, hc, ?_⟩
  change |m - _| ≤ _
  rw [he, abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hL).mpr hle)), neg_sub,
    sq, ← div_div, le_div_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']
  have hb' := mul_le_mul_of_nonneg_left hb hm
  have hc' := mul_le_mul_of_nonneg_right hc (Real.log_pos (by norm_num : (1 : ℝ) < 6)).le
  rw [div_mul_eq_mul_div] at hc'
  linarith

theorem upper_log_bound {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {u p : ℕ} (hu : 6 ≤ u) (hp : p ∈ sample r u) :
    0 < log (upper r u) ∧ log (upper r u) ≤ 2 * log p := by
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  have hu' : (6 : ℝ) ≤ u := by exact_mod_cast hu
  have hp' : (u : ℝ) < p := by exact_mod_cast (mem_sample hr).mp hp |>.2.1
  have h₀ : 1 < upper r u := by nlinarith
  have hle : upper r u ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (zero_lt_one.trans h₀) hle
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact ⟨Real.log_pos h₀, hlog⟩

theorem observed_change_abs {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 2 ≤ u) :
    |observed r (u + 1) - observed r u| ≤ 3 := by
  refine abs_le.mpr ⟨?_, by linarith [observed_change hr hr3 hu]⟩
  rw [observed_eq hr hr3 hu, observed_eq hr hr3 (show 2 ≤ u+1 by omega)]
  let s := sample r u
  let t := sample r (u+1)
  have hs : s \ t ⊆ {u + 1} := by
    intro p hp
    obtain ⟨hp, ht⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hlo, hhi⟩ := (mem_sample hr).mp hp
    by_contra hn
    rw [Finset.mem_singleton] at hn
    apply ht
    apply (mem_sample hr).mpr
    refine ⟨hP, by omega, ?_⟩
    push_cast
    linarith
  have hsmall : (∑ p ∈ s \ t, (Small.indicator p : ℝ)) ≤ 1 := by
    simpa using indicator_sum_le hs
  have hb : (∑ p ∈ s, (Small.indicator p : ℝ)) ≤
      ∑ p ∈ t ∪ (s \ t), (Small.indicator p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    rw [Finset.union_sdiff_self_eq_union]
    exact Finset.subset_union_right
  rw [Finset.sum_union Finset.disjoint_sdiff] at hb
  change -(3 : ℝ) ≤ (∑ p ∈ t, (Small.indicator p : ℝ)) - ∑ p ∈ s, (Small.indicator p : ℝ)
  linarith

/-! ## The finite comparison and its exact limit -/

theorem adjacent_comparison {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (x y : ℝ) :
    (B - A - |y - x|) / (B + A) ≤ max |x / A - 1| |y / B - 1| := by
  let e := max |x / A - 1| |y / B - 1|
  have h₁ := (le_abs_self (x / A - 1)).trans (le_max_left _ |y / B - 1|)
  have h₂ := (neg_le_abs (y / B - 1)).trans (le_max_right |x / A - 1| _)
  have hx := (div_le_iff₀ ha).mp (show x / A ≤ e + 1 by unfold e; linarith)
  have hy := (le_div_iff₀ hb).mp (show 1 - e ≤ y / B by unfold e; linarith)
  apply (div_le_iff₀ (add_pos hb ha)).mpr
  change _ ≤ e * _
  linarith [le_abs_self (y - x)]

def comparisonRatio (r : ℝ) (u : ℕ) :=
  (predicted r (u+1) - predicted r u - |observed r (u+1) - observed r u|) /
    (predicted r (u+1) + predicted r u)

theorem comparisonRatio_le {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ∀ᶠ u in atTop, comparisonRatio r u ≤ max (relativeError r u) (relativeError r (u+1)) := by
  have hp := (predicted_grows hr hr3).eventually_gt_atTop 0
  have ht := tendsto_add_atTop_nat 1
  filter_upwards [error_eq hr, ht.eventually (error_eq hr), hp, ht.eventually hp]
    with u h₀ h₁ hu hv
  rw [h₀, h₁]
  exact adjacent_comparison hu hv _ _

theorem jump_size {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun j => (predicted r (cut r j + 1) - predicted r (cut r j)) * scale (cut r j))
      atTop (𝓝 (h r)) := by
  obtain ⟨hl, hh⟩ := jump_limits hr hr3
  simpa only [sub_mul, add_sub_cancel_left] using hh.sub hl

theorem comparisonRatio_limit {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun j => comparisonRatio r (cut r j)) atTop (𝓝 (bound r)) := by
  have ht := cut_limit hr hr3
  have hz : Tendsto (fun j => |observed r (cut r j + 1) - observed r (cut r j)| *
      scale (cut r j)) atTop (𝓝 0) := by
    have hu := (scale_limit.comp ht).const_mul 3
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [ht.eventually_ge_atTop 2] with j hj
      exact mul_nonneg (abs_nonneg _) (scale_pos hj).le
    · filter_upwards [ht.eventually_ge_atTop 2] with j hj
      exact mul_le_mul_of_nonneg_right (observed_change_abs hr hr3 hj) (scale_pos hj).le
  obtain ⟨hl, hh⟩ := jump_limits hr hr3
  have hc := c_pos hr
  have hp := h_pos hr hr3
  have H := ((jump_size hr hr3).sub hz).div (hh.add hl)
    (show c r + h r + c r ≠ 0 by positivity)
  rw [sub_zero, show c r + h r + c r = 2*c r + h r by ring] at H
  refine H.congr' ?_
  filter_upwards [ht.eventually_ge_atTop 2] with j hj
  simp only [Pi.div_apply, comparisonRatio]
  rw [← sub_mul, ← add_mul, mul_div_mul_right _ _ (scale_pos hj).ne']

/-- The lower bound as an extended-real limit superior. -/
theorem relative_error_limsup {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    (bound r : EReal) ≤ limsup (fun u => (relativeError r u : EReal)) atTop :=
  Linear.le_limsup fun _ hb => relative_error_frequently hr hr3 hb

theorem relative_event_limsup {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) :
    (bound r : EReal) ≤ limsup (fun u =>
      ((|(observedLaw r u : Measure ℕ).real E / (mixture r u : Measure ℕ).real E - 1| : ℝ) : EReal))
      atTop :=
  Linear.le_limsup fun _ hb => relative_event_frequently hr hr3 hE hb

/-! ## Exact mixture probabilities and finite sieve products -/

theorem mixture_formulas {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ∀ᶠ u : ℕ in atTop,
      let m := fun p => gilliesMean p (Real.sqrt u) (upper r u)
      (mixture r u : Measure ℕ).real {1} =
        (∑ p ∈ sample r u, m p * exp (-m p)) / (sample r u).card ∧
      (mixture r u : Measure ℕ).real {0}ᶜ =
        (∑ p ∈ sample r u, (1 - exp (-m p))) / (sample r u).card := by
  filter_upwards [means_vanish hr hr3 1 one_pos, (sample_grows hr).eventually_gt_atTop 0]
    with u hu hn
  have hs := Finset.card_pos.mp hn
  dsimp only
  rw [mixture_real hs, mixture_real hs]
  constructor
  · congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [poissonMeasure_real_singleton, parameter, Real.coe_toNNReal _ (hu p hp).1.le]
    simp [mul_comm]
  · congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _), poissonMeasure_real_singleton,
      parameter, Real.coe_toNNReal _ (hu p hp).1.le]
    simp

private theorem product_nonneg {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ Odd q) :
    0 ≤ proportion S := by
  apply Finset.prod_nonneg
  intro q hq
  have hφ := Nat.totient_pos.mpr (hS q hq).1.pos
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hφ))

theorem proportion_eq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ Odd q) :
    proportion S = ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) := by
  apply Finset.prod_congr rfl
  intro q hq
  rw [Nat.totient_prime (hS q hq).1, Nat.cast_sub (hS q hq).1.pos,
    Nat.cast_one, one_div]

theorem sieve_limsup {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime ∧ Odd q) :
    limsup (actualMean r) atTop ≤ ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) := by
  rw [← proportion_eq hS, (actualMean_vanishes hr hr3).limsup_eq]
  exact product_nonneg hS

/-- No ordering of the exhausting sequence of finite prime sets is required. -/
theorem products_vanish {S : ℕ → Finset ℕ} (hS : ∀ n, ∀ q ∈ S n, q.Prime ∧ Odd q)
    (hex : ∀ q : ℕ, q.Prime → Odd q → ∀ᶠ n in atTop, q ∈ S n) :
    Tendsto (fun n => ∏ q ∈ S n, (1 - 1 / ((q : ℝ) - 1))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs, hsε⟩ := small_proportion ε hε
  have ht : ∀ᶠ n in atTop, ∀ q ∈ s, q ∈ S n :=
    (eventually_all_finset s).mpr (fun q hq => hex q (hs q hq).1 (hs q hq).2)
  filter_upwards [ht] with n hn
  rw [← proportion_eq (hS n), Real.dist_eq, sub_zero, abs_of_nonneg (product_nonneg (hS n))]
  refine lt_of_le_of_lt ?_ hsε
  refine Finset.prod_le_prod_of_subset_of_le_one₀ (fun q hq => hn q hq) ?_ ?_
  · intro q hq
    have hφ := Nat.totient_pos.mpr (hS n q hq).1.pos
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hφ))
  · exact fun _ _ _ => sub_le_self _ (by positivity)

/-- Window conditions with a vanishing parameter, simultaneously for
all primes of the block. The upper endpoint is the prescribed rounded grid. -/
theorem uniform_windows {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (t ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ p ∈ sample r u,
      p.Prime ∧ t < p ∧ t < (mersenne p : ℝ) ∧
      1 < Real.sqrt u ∧ Real.sqrt u < upper r u ∧ 2 * p < upper r u ∧
      upper r u < Real.sqrt (mersenne p) ∧ t < upper r u / Real.sqrt u ∧
      log (upper r u) ≤ 2 * log p ∧ log (upper r u) < ε * p ∧
      0 < gilliesMean p (Real.sqrt u) (upper r u) ∧
      gilliesMean p (Real.sqrt u) (upper r u) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Normalized.mersenne_atTop.eventually_gt_atTop t)
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop N, means_vanish hr hr3 ε hε,
    subpower hr hr3 ε hε, (ratio_growth hr hr3).eventually_gt_atTop t,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t]
    with u hu hNu hm hl ht hp p h
  obtain ⟨hP, hA, hB, h2, hM⟩ := window_conditions hr hr3 hu h
  have hup := (mem_sample hr).mp h |>.2.1
  have hup' : (u : ℝ) < p := by exact_mod_cast hup
  exact ⟨hP, hp.trans hup', hN p (hNu.trans hup.le), hA, hB, h2, hM, ht,
    (upper_log_bound hr hr3 (by omega) h).2, hl p h, hm p h⟩

/-- Theorem 4 for one common pair of deterministic endpoints. At the vanishing
parameter, relative errors persist even though the absolute errors vanish. -/
theorem theorem_four {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun u => (sample r u).card) atTop atTop ∧
    Tendsto (fun u : ℕ => upper r u / Real.sqrt u) atTop atTop ∧
    (∀ t ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ p ∈ sample r u,
      p.Prime ∧ t < p ∧ t < (mersenne p : ℝ) ∧
      1 < Real.sqrt u ∧ Real.sqrt u < upper r u ∧ 2 * p < upper r u ∧
      upper r u < Real.sqrt (mersenne p) ∧ t < upper r u / Real.sqrt u ∧
      log (upper r u) ≤ 2 * log p ∧ log (upper r u) < ε * p ∧
      0 < gilliesMean p (Real.sqrt u) (upper r u) ∧
      gilliesMean p (Real.sqrt u) (upper r u) < ε) ∧
    Tendsto (predicted r) atTop atTop ∧
    Tendsto (predictedMean r) atTop (𝓝 0) ∧
    Tendsto (actualMean r) atTop (𝓝 0) ∧
    0 < bound r ∧
    (bound r : EReal) ≤ limsup (fun u => (relativeError r u : EReal)) atTop ∧
    (∀ E : Set ℕ, E = {1} ∨ E = {0}ᶜ →
      (bound r : EReal) ≤ limsup (fun u =>
        ((|(observedLaw r u : Measure ℕ).real E / (mixture r u : Measure ℕ).real E - 1| : ℝ)
          : EReal)) atTop) ∧
    Tendsto (fun u => totalVariation (observedLaw r u) zeroLaw) atTop (𝓝 0) ∧
    Tendsto (fun u => totalVariation (mixture r u) zeroLaw) atTop (𝓝 0) ∧
    Tendsto (fun u => totalVariation (observedLaw r u) (mixture r u)) atTop (𝓝 0) :=
  ⟨sample_grows hr, ratio_growth hr hr3, uniform_windows hr hr3, predicted_grows hr hr3,
    predictedMean_vanishes hr hr3, actualMean_vanishes hr hr3, bound_pos hr hr3,
    relative_error_limsup hr hr3, fun _ h => relative_event_limsup hr hr3 h,
    absolute_convergence hr hr3⟩

end
end PrimeFactorWindows.Jump
