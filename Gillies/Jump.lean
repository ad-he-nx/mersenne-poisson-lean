module

public import Gillies.Small
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# A single common upper endpoint with a jump in the predicted mean

For each fixed 1 < r < 3, sample all primes in (u, ru]. Every endpoint
between 2ru and 6u which contains 2p+1 gives the same count. The predicted
total can nevertheless change by order u / (log u)^2 in one step.
-/

open Filter MeasureTheory Asymptotics
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Jump

noncomputable section

/-! ## Partial summation and the prime number theorem -/

def primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

def density (x : ℝ) : ℝ := primeCount x / x

theorem density_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ density x := by
  unfold density primeCount
  positivity

theorem density_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable density volume x y := by
  have hm : Monotone primeCount := fun _ _ h =>
    Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_id.inv₀ (fun t ht => (hx.trans_le ht.1).ne')
  unfold density
  simpa only [div_eq_mul_inv] using
    (hm.intervalIntegrable.mul_continuousOn hc :
      IntervalIntegrable (fun t => primeCount t * t⁻¹) volume x y)

theorem density_times_log :
    Tendsto (fun x : ℝ => density x * log x) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Pi.div_apply, density, primeCount, div_eq_mul_inv, inv_inv,
    mul_inv_rev]
  ring

theorem density_times_log_sub (r : ℝ) :
    Tendsto (fun x : ℝ => density x * (log x - log r)) atTop (𝓝 1) := by
  have h0 : Tendsto density atTop (𝓝 0) := by
    refine (density_times_log.div_atTop Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_div_cancel_right₀ _ (Real.log_pos hx).ne'
  simpa only [mul_sub, zero_mul, sub_zero] using density_times_log.sub (h0.mul_const (log r))

def mass (r u : ℝ) : ℝ := ∫ t in u..r * u, density t

/-- On u ≤ t ≤ ru we have log t - log r ≤ log u ≤ log t. This gives
uniform upper and lower bounds for the integrand, both tending to one
after multiplication by log u. -/
theorem mass_limit {r : ℝ} (hr : 1 < r) :
    Tendsto (fun u : ℝ => mass r u * log u / u) atTop (𝓝 (r - 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (r - 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have he : δ * (r - 1) = ε / 2 := by
    have hr' : r - 1 ≠ 0 := by linarith
    dsimp [δ]
    field_simp
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (((density_times_log_sub r).eventually (lt_mem_nhds
      (show 1 - δ < 1 by linarith))).and
      (density_times_log.eventually (gt_mem_nhds (show 1 < 1 + δ by linarith))))
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have hru : u ≤ r * u := by nlinarith
  have hint : IntervalIntegrable (fun t => density t * log u) volume u (r * u) :=
    (density_integrable hu0 hru).mul_continuousOn continuousOn_const
  have hlower : (r * u - u) * (1 - δ) ≤ mass r u * log u := by
    rw [mass, ← intervalIntegral.integral_mul_const, ← smul_eq_mul,
      ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hru intervalIntegrable_const hint
    intro t ht
    have ht0 := hu0.trans_le ht.1
    have hl := Real.log_le_log ht0 ht.2
    rw [Real.log_mul (by linarith) hu0.ne'] at hl
    exact le_trans (hX t (hu.trans ht.1)).1.le
      (mul_le_mul_of_nonneg_left (by linarith) (density_nonneg ht0.le))
  have hupper : mass r u * log u ≤ (r * u - u) * (1 + δ) := by
    rw [mass, ← intervalIntegral.integral_mul_const]
    conv_rhs => rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hru hint intervalIntegrable_const
    intro t ht
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 ht.1)
      (density_nonneg (hu0.le.trans ht.1))) (hX t (hu.trans ht.1)).2.le
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hu0, div_lt_iff₀ hu0]
  constructor <;> nlinarith [congrArg (fun z : ℝ => z * u) he]

theorem primeCount_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ => primeCount (r * u) * log u / u) atTop (𝓝 r) := by
  have ht := ((density_times_log_sub r).comp
    (Tendsto.const_mul_atTop hr (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))).const_mul r
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  simp only [Function.comp_def, density, Real.log_mul hr.ne' hu.ne', add_sub_cancel_left]
  field_simp

/-- All primes in (u, ru]. -/
def sample (r : ℝ) (u : ℕ) : Finset ℕ := Nat.primesLE ⌊r * u⌋₊ \ Nat.primesLE u

theorem mem_sample {r : ℝ} (hr : 1 < r) {u p : ℕ} :
    p ∈ sample r u ↔ p.Prime ∧ u < p ∧ (p : ℝ) ≤ r * u := by
  have hr0 : 0 < r := by linarith
  rw [sample, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (by positivity)]
  grind

def linearTotal (r : ℝ) (u : ℕ) (B : ℝ) : ℝ :=
  ∑ p ∈ sample r u, (log (B / 2) - log p)

theorem linearTotal_eq {r : ℝ} (hr : 1 < r) {u : ℕ} (hu : 2 ≤ u) (B : ℝ) :
    linearTotal r u B =
      primeCount (r * u) * (log (B / 2) - log (r * u)) -
      primeCount u * (log (B / 2) - log u) + mass r u := by
  have hu' : 2 ≤ (u : ℝ) := by exact_mod_cast hu
  have hru : (u : ℝ) ≤ r * u := by nlinarith
  have hsub : Nat.primesLE u ⊆ Nat.primesLE ⌊r * u⌋₊ :=
    Nat.primesLE_mono (Nat.le_floor hru)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable (by norm_num : (0 : ℝ) < 2) hu')
    (density_integrable (by linarith) hru)
  unfold density primeCount at hsplit
  unfold linearTotal sample
  rw [Finset.sum_sdiff_eq_sub hsub, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    ← Chebyshev.theta_eq_sum_primesLE (r * u), ← Chebyshev.theta_eq_sum_primesLE_log u,
    Chebyshev.theta_eq_primeCounting_mul_log_sub_integral (hu'.trans hru),
    Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hu', ← hsplit]
  unfold mass density primeCount
  rw [Nat.floor_natCast]
  ring

def coefficient (r d : ℝ) : ℝ :=
  r - 1 - log r + (r - 1) * (log d - log (2 * r))

theorem linearTotal_limit {r d : ℝ} (hr : 1 < r) (hd : 0 < d)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {B : ℕ → ℝ}
    (hB : Tendsto (fun j => B j / u j) atTop (𝓝 d)) :
    Tendsto (fun j => linearTotal r (u j) (B j) * log (u j) / u j)
      atTop (𝓝 (coefficient r d)) := by
  have hr0 : 0 < r := by linarith
  have hu' : Tendsto (fun j => (u j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have h1 : Tendsto (fun x : ℝ => primeCount x * log x / x) atTop (𝓝 1) := by
    simpa only [one_mul] using primeCount_limit (r := 1) one_pos
  have htop := (primeCount_limit hr0).comp hu'
  have hbottom := h1.comp hu'
  have hlog := hB.log hd.ne'
  have H := ((htop.mul (hlog.sub_const (log (2 * r)))).sub
    (hbottom.mul (hlog.sub_const (log 2)))).add ((mass_limit hr).comp hu')
  have he : r * (log d - log (2 * r)) - 1 * (log d - log 2) + (r - 1) =
      coefficient r d := by
    rw [coefficient, Real.log_mul (by norm_num) hr0.ne']
    ring
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [hu.eventually (eventually_ge_atTop 2), hB.eventually (lt_mem_nhds hd)]
    with j huj hBj
  have hu0 : 0 < (u j : ℝ) := by exact_mod_cast (show 0 < u j by omega)
  have hB0 : 0 < B j := (div_pos_iff_of_pos_right hu0).mp hBj
  simp only [Function.comp_def, linearTotal_eq hr huj,
    Real.log_div hB0.ne' hu0.ne', Real.log_div hB0.ne' (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_mul hr0.ne' hu0.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr0.ne']
  ring

theorem log_ratio_limit {d : ℝ} (hd : 0 < d)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {B : ℕ → ℝ}
    (hB : Tendsto (fun j => B j / u j) atTop (𝓝 d)) :
    Tendsto (fun j => log (B j) / log (u j)) atTop (𝓝 1) := by
  have hu' : Tendsto (fun j => (u j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have H := ((hB.log hd.ne').div_atTop (Real.tendsto_log_atTop.comp hu')).add_const 1
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [hu'.eventually (eventually_gt_atTop 1), hB.eventually (lt_mem_nhds hd)]
    with j huj hBj
  have hu0 : 0 < (u j : ℝ) := zero_lt_one.trans huj
  have hB0 : 0 < B j := (div_pos_iff_of_pos_right hu0).mp hBj
  simp only [Function.comp_def, Real.log_div hB0.ne' hu0.ne', sub_div,
    div_self (Real.log_pos huj).ne', sub_add_cancel]

/-- Comparison by the two endpoint derivatives of the logarithm. -/
theorem squeeze_term {r : ℝ} (hr : 1 < r) {u p : ℕ} (hu : 2 ≤ u)
    (hp : p ∈ sample r u) {B : ℝ} (hB : 2 * r * u ≤ B) :
    gilliesMean p (Real.sqrt u) B * log u ≤ log (B / 2) - log p ∧
    log (B / 2) - log p ≤ gilliesMean p (Real.sqrt u) B * log B := by
  obtain ⟨_, hlo, hhi⟩ := (mem_sample hr).mp hp
  have hu1 : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hp1 : (u : ℝ) < p := by exact_mod_cast hlo
  have h2p : 1 < (2 : ℝ) * p := by linarith
  have h2B : (2 : ℝ) * p ≤ B := by linarith
  have hpp : 0 < (p : ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  have hlp := Real.log_pos h2p
  have hlB := Real.log_pos (h2p.trans_le h2B)
  have hmax : Real.sqrt u ≤ 2 * p := (Real.sqrt_lt_self_iff.mpr hu1).le.trans (by linarith)
  have hL : 0 ≤ log (log B / log (2 * p)) := Real.log_nonneg ((one_le_div hlp).mpr
    (Real.log_le_log (by linarith) h2B))
  have he : log (B / 2) - log p = log B - log (2 * p) := by
    rw [Real.log_div hB0.ne' (by norm_num), Real.log_mul (by norm_num) hpp.ne']
    ring
  rw [gilliesMean, max_eq_right hmax, he]
  constructor
  · calc
      _ ≤ log (log B / log (2 * p)) * log (2 * p) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hL
      _ ≤ (log B / log (2 * p) - 1) * log (2 * p) :=
        mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hlB hlp)) hlp.le
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hlp.ne', one_mul]
  · calc
      _ = (1 - (log B / log (2 * p))⁻¹) * log B := by
        rw [inv_div, sub_mul, one_mul, div_mul_cancel₀ _ hlB.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos hlB hlp)) hlB.le

def prediction (r : ℝ) (u : ℕ) (B : ℝ) : ℝ :=
  ∑ p ∈ sample r u, gilliesMean p (Real.sqrt u) B

theorem squeeze_sum {r : ℝ} (hr : 1 < r) {u : ℕ} (hu : 2 ≤ u)
    {B : ℝ} (hB : 2 * r * u ≤ B) :
    prediction r u B * log u ≤ linearTotal r u B ∧
    linearTotal r u B ≤ prediction r u B * log B := by
  unfold prediction linearTotal
  rw [Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum (fun p hp => (squeeze_term hr hu hp hB).1),
    Finset.sum_le_sum (fun p hp => (squeeze_term hr hu hp hB).2)⟩

def scale (u : ℕ) : ℝ := log u ^ 2 / u

theorem scale_pos {u : ℕ} (hu : 2 ≤ u) : 0 < scale u := by
  have h : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  exact div_pos (pow_pos (Real.log_pos h) 2) (by linarith)

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  unfold scale
  simpa only [Function.comp_def, one_mul, add_zero] using H

/-- When B / u tends to d, the predicted total on the block is asymptotic
to coefficient(r,d) times u / log² u. -/
theorem prediction_limit {r d : ℝ} (hr : 1 < r) (hd : 0 < d)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {B : ℕ → ℝ}
    (hB : Tendsto (fun j => B j / u j) atTop (𝓝 d))
    (hlo : ∀ᶠ j in atTop, 2 * r * u j ≤ B j) :
    Tendsto (fun j => prediction r (u j) (B j) * scale (u j))
      atTop (𝓝 (coefficient r d)) := by
  have hlin := linearTotal_limit hr hd hu hB
  have hl := hlin.div (log_ratio_limit hd hu hB) one_ne_zero
  rw [div_one] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hlin
  · filter_upwards [hu.eventually (eventually_ge_atTop 2), hlo] with j huj hBj
    have hu1 : 1 < (u j : ℝ) := by exact_mod_cast (show 1 < u j by omega)
    have hu0 : 0 < (u j : ℝ) := by linarith
    have hrx : (u j : ℝ) < r * u j := by nlinarith
    have hlB : 0 < log (B j) := Real.log_pos (by linarith)
    apply (div_le_iff₀ (div_pos hlB (Real.log_pos hu1))).mpr
    calc
      _ ≤ prediction r (u j) (B j) * log (B j) * log (u j) / u j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (squeeze_sum hr huj hBj).2 (Real.log_pos hu1).le) hu0.le
      _ = _ := by
        have hlog := Real.log_pos hu1
        unfold scale
        field_simp
  · filter_upwards [hu.eventually (eventually_ge_atTop 2), hlo] with j huj hBj
    have hu1 : 1 < (u j : ℝ) := by exact_mod_cast (show 1 < u j by omega)
    calc
      _ = prediction r (u j) (B j) * log (u j) * log (u j) / u j := by unfold scale; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (squeeze_sum hr huj hBj).1 (Real.log_pos hu1).le) (by positivity)

/-! ## The count stays an indicator across the whole jump -/

theorem indicator_eq_count {r : ℝ} (hr : 1 < r) {u p : ℕ} (hu : 2 ≤ u)
    (hp : p ∈ sample r u) {B : ℝ} (hB : 2 * r * u + 1 ≤ B ∨
      (∃ n : ℕ, B = n ∧ 2 * r * u < B)) (h6 : B ≤ 6 * u) :
    realCount (Real.sqrt u) B p = Small.indicator p := by
  obtain ⟨hprime, hlo, hhi⟩ := (mem_sample hr).mp hp
  have h1 : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hleft : Real.sqrt u ≤ ((2 * p + 1 : ℕ) : ℝ) :=
    (Real.sqrt_lt_self_iff.mpr h1).le.trans (by exact_mod_cast (show u ≤ 2 * p + 1 by omega))
  have hright : ((2 * p + 1 : ℕ) : ℝ) ≤ B := by
    rcases hB with h | ⟨n, rfl, h⟩
    · push_cast
      linarith
    · have hlt : 2 * p < n := by exact_mod_cast (show 2 * (p : ℝ) < n by linarith)
      exact_mod_cast hlt
  have he : ((mersenne p).primeFactors.filter fun q : ℕ =>
      Real.sqrt u ≤ (q : ℝ) ∧ (q : ℝ) ≤ B) =
      (if 2 * p + 1 ∈ (mersenne p).primeFactors then {2 * p + 1} else ∅) := by
    ext q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hq, _, hr⟩
      have hq6 : q ≤ 6 * u := by exact_mod_cast hr.trans h6
      obtain ⟨k, hk, hqk, hmod⟩ := Small.divisor_constraints hprime (by omega)
        (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
      have hk2 : k ≤ 2 := by
        by_contra! h
        have : 6 * p ≤ 2 * k * p := Nat.mul_le_mul_right p (by omega)
        omega
      obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by omega)
      have he : q = 2 * p + 1 := by interval_cases k <;> norm_num at hqk <;> omega
      rw [he] at hq ⊢
      simp only [ite_eq_left hq, Finset.mem_singleton]
    · split_ifs with h
      · intro hmem
        obtain rfl := Finset.mem_singleton.mp hmem
        exact ⟨h, hleft, hright⟩
      · simp
  unfold realCount Small.indicator
  rw [he]
  split <;> simp

/-! ## The geometric rounding rule -/

def base (r : ℝ) : ℝ := 3 / r
def grid (r : ℝ) (u : ℕ) : ℝ := base r ^ ⌈Real.logb (base r) (2 * r * u)⌉₊
def upper (r : ℝ) (u : ℕ) : ℝ := ((⌊grid r u⌋₊ + 1 : ℕ) : ℝ)
def cut (r : ℝ) (j : ℕ) : ℕ := ⌊base r ^ (j + 1) / (2 * r)⌋₊

theorem base_gt_one {r : ℝ} (hr : 1 < r) (hr3 : r < 3) : 1 < base r :=
  (one_lt_div (by linarith : 0 < r)).mpr hr3

theorem grid_bounds {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 1 ≤ u) :
    2 * r * u ≤ grid r u ∧ grid r u < 6 * u := by
  have hb := base_gt_one hr hr3
  have hb0 : 0 < base r := by linarith
  have hr0 : 0 < r := by linarith
  have hu1 : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hru : 1 ≤ 2 * r * u := by nlinarith
  have hru0 : 0 < 2 * r * u := by linarith
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg hb hru)
  unfold grid
  rw [← Real.rpow_natCast]
  constructor
  · exact (Real.logb_le_iff_le_rpow hb hru0).mp (Nat.le_ceil _)
  · apply (Real.rpow_lt_rpow_of_exponent_lt hb hc).trans_eq
    rw [Real.rpow_add_one hb0.ne', Real.rpow_logb hb0 hb.ne' hru0, base]
    field_simp
    ring

theorem upper_bounds {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 1 ≤ u) :
    2 * r * u < upper r u ∧ upper r u ≤ 6 * u := by
  obtain ⟨hl, hh⟩ := grid_bounds hr hr3 hu
  have hr0 : 0 < r := by linarith
  have hpos : 0 ≤ grid r u := le_trans (by positivity) hl
  have h : ⌊grid r u⌋₊ < 6 * u := (Nat.floor_lt hpos).mpr (by push_cast; exact hh)
  constructor
  · unfold upper
    push_cast
    exact hl.trans_lt (Nat.lt_floor_add_one _)
  · unfold upper
    exact_mod_cast (show ⌊grid r u⌋₊ + 1 ≤ 6 * u by omega)

theorem cut_limit {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (cut r) atTop atTop := by
  have hb := base_gt_one hr hr3
  have hr0 : 0 < r := by linarith
  exact tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (by positivity : 0 < 2 * r)
    ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)))

theorem cut_bounds {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (j : ℕ) :
    2 * r * cut r j ≤ base r ^ (j + 1) ∧ base r ^ (j + 1) < 2 * r * (cut r j + 1 : ℝ) := by
  have h2r : 0 < 2 * r := by linarith
  have hb : 0 < base r := zero_lt_one.trans (base_gt_one hr hr3)
  exact ⟨(le_div_iff₀' h2r).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀' h2r).mp (Nat.lt_floor_add_one _)⟩

theorem grid_eq_pow {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u k : ℕ}
    (hl : base r ^ k < 2 * r * u) (hh : 2 * r * u ≤ base r ^ (k + 1)) :
    grid r u = base r ^ (k + 1) := by
  have hb := base_gt_one hr hr3
  have hb0 : 0 < base r := by linarith
  have hru : 0 < 2 * r * u := (pow_pos hb0 k).trans hl
  have he : ⌈Real.logb (base r) (2 * r * u)⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega : k + 1 ≠ 0), Nat.add_sub_cancel,
      Real.lt_logb_iff_rpow_lt hb hru, Real.logb_le_iff_le_rpow hb hru,
      Real.rpow_natCast, Real.rpow_natCast]
    exact ⟨hl, hh⟩
  rw [grid, he]

theorem grid_jumps {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ∀ᶠ j in atTop, grid r (cut r j) = base r ^ (j + 1) ∧
      grid r (cut r j + 1) = base r ^ (j + 2) := by
  have hb := base_gt_one hr hr3
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hb
  have ht := hpow.atTop_mul_const (sub_pos.mpr hb)
  filter_upwards [ht.eventually_gt_atTop (2 * r),
    (ht.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop (2 * r)] with j h₀ h₁
  obtain ⟨hl, hh⟩ := cut_bounds hr hr3 j
  change 2 * r < base r ^ (j + 1) * (base r - 1) at h₁
  refine ⟨grid_eq_pow hr hr3 ?_ hl, grid_eq_pow (k := j + 1) hr hr3 ?_ ?_⟩
  · rw [pow_succ] at hh
    linarith
  · push_cast
    exact hh
  · push_cast
    rw [pow_succ]
    linarith

theorem ratio_of_bounded_diff {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    {B : ℕ → ℝ} {a C : ℝ} (h : ∀ᶠ j in atTop, |B j - a * u j| ≤ C) :
    Tendsto (fun j => B j / u j) atTop (𝓝 a) := by
  have ht : Tendsto (fun j => (u j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, ht.eventually_gt_atTop 0,
    (ht.const_div_atTop C).eventually (gt_mem_nhds hε)] with j hj huj hεj
  rw [Real.dist_eq, div_sub' huj.ne', mul_comm (u j : ℝ) a, abs_div, abs_of_pos huj]
  exact (div_le_div_of_nonneg_right hj huj.le).trans_lt hεj

theorem upper_cut_ratios {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun j => upper r (cut r j) / cut r j) atTop (𝓝 (2 * r)) ∧
    Tendsto (fun j => upper r (cut r j + 1) / (↑(cut r j + 1) : ℝ)) atTop (𝓝 6) := by
  have ht := cut_limit hr hr3
  have hb : 0 < base r := zero_lt_one.trans (base_gt_one hr hr3)
  have he : base r * (2 * r) = 6 := by
    have hr0 : 0 < r := by linarith
    unfold base
    field_simp
    ring
  constructor
  · apply ratio_of_bounded_diff ht (C := 2 * r + 1)
    filter_upwards [grid_jumps hr hr3, ht.eventually_ge_atTop 1] with j hj hu
    have h₀ := (upper_bounds hr hr3 hu).1
    have h₁ := (cut_bounds hr hr3 j).2
    rw [abs_of_pos (sub_pos.mpr h₀), upper, hj.1]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ base r ^ (j + 1) by positivity)]
  · apply ratio_of_bounded_diff ((tendsto_add_atTop_nat 1).comp ht) (C := 6)
    filter_upwards [grid_jumps hr hr3] with j hj
    have h₀ := (upper_bounds hr hr3 (show 1 ≤ cut r j + 1 by omega)).2
    have h₁ : 6 * cut r j ≤ base r ^ (j + 2) := by
      rw [pow_succ, mul_comm _ (base r), ← he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (cut_bounds hr hr3 j).1 hb.le
    change |upper r (cut r j + 1) - 6 * (↑(cut r j + 1) : ℝ)| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr h₀), upper, hj.2]
    push_cast
    linarith [Nat.lt_floor_add_one (base r ^ (j + 2))]

/-! ## The empirical counts change by a bounded amount -/

/-- The observed total and predicted total, before dividing by sample size. -/
def observed (r : ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ sample r u, (realCount (Real.sqrt u) (upper r u) p : ℝ)

def predicted (r : ℝ) (u : ℕ) : ℝ := prediction r u (upper r u)

theorem observed_eq {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 2 ≤ u) :
    observed r u = ∑ p ∈ sample r u, (Small.indicator p : ℝ) := by
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  unfold observed
  apply Finset.sum_congr rfl
  intro p hp
  rw [indicator_eq_count hr hu hp (B := upper r u) (.inr ⟨_, rfl, hl⟩) hh]

theorem indicator_sum_le {s t : Finset ℕ} (h : s ⊆ t) :
    ∑ p ∈ s, (Small.indicator p : ℝ) ≤ t.card := by
  calc
    _ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      unfold Small.indicator
      split <;> norm_num
    _ = (s.card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card h)

theorem observed_change {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 2 ≤ u) :
    observed r (u + 1) ≤ observed r u + 3 := by
  rw [observed_eq hr hr3 hu, observed_eq hr hr3 (show 2 ≤ u + 1 by omega)]
  let s := sample r u
  let t := sample r (u + 1)
  have hs : t \ s ⊆ Finset.Ioc ⌊r * u⌋₊ (⌊r * u⌋₊ + 3) := by
    intro p hp
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprime, hlo, hhi⟩ := (mem_sample hr).mp ht
    have hr0 : 0 < r := by linarith
    have hpL : r * u < (p : ℝ) := by
      by_contra! h
      exact hn ((mem_sample hr).mpr ⟨hprime, by omega, h⟩)
    have hpl := (Nat.floor_lt (by positivity)).mpr hpL
    have hph : (p : ℝ) < ↑(⌊r * u⌋₊ + 4) := by
      push_cast at hhi ⊢
      linarith [Nat.lt_floor_add_one (r * u)]
    have hph' : p < ⌊r * u⌋₊ + 4 := by exact_mod_cast hph
    exact Finset.mem_Ioc.mpr ⟨hpl, by omega⟩
  have hnew : (∑ p ∈ t \ s, (Small.indicator p : ℝ)) ≤ 3 := by
    simpa using indicator_sum_le hs
  have hsum : ∑ p ∈ t, (Small.indicator p : ℝ) ≤
      ∑ p ∈ (s ∪ (t \ s)), (Small.indicator p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    by_cases h : p ∈ s
    · exact Finset.mem_union.mpr (.inl h)
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hp, h⟩))
  have hd : Disjoint s (t \ s) :=
    Finset.disjoint_left.mpr fun _ hs ht => (Finset.mem_sdiff.mp ht).2 hs
  rw [Finset.sum_union hd] at hsum
  exact hsum.trans (add_le_add_right hnew _)

/-! ## Exact jump constants -/

def c (r : ℝ) : ℝ := r - 1 - log r
def h (r : ℝ) : ℝ := (r - 1) * log (3 / r)
def bound (r : ℝ) : ℝ := h r / (2 * c r + h r)

theorem c_pos {r : ℝ} (hr : 1 < r) : 0 < c r :=
  sub_pos.mpr (Real.log_lt_sub_one_of_pos (zero_lt_one.trans hr) hr.ne')

theorem h_pos {r : ℝ} (hr : 1 < r) (hr3 : r < 3) : 0 < h r :=
  mul_pos (sub_pos.mpr hr) (Real.log_pos (base_gt_one hr hr3))

theorem bound_pos {r : ℝ} (hr : 1 < r) (hr3 : r < 3) : 0 < bound r := by
  have hc := c_pos hr
  have hh := h_pos hr hr3
  exact div_pos hh (by positivity)

theorem coefficient_left (r : ℝ) : coefficient r (2 * r) = c r := by
  simp [coefficient, c]

theorem coefficient_right {r : ℝ} (hr : 1 < r) : coefficient r 6 = c r + h r := by
  have hr0 : 0 < r := by linarith
  have he : log 6 - log (2 * r) = log (3 / r) := by
    rw [← Real.log_div (by norm_num) (by positivity)]
    congr 1
    field_simp
    ring
  rw [coefficient, he, c, h]

theorem scale_ratio : Tendsto (fun u : ℕ => scale (u + 1) / scale u) atTop (𝓝 1) := by
  have hq : Tendsto (fun u : ℕ => (↑(u + 1) : ℝ) / u) atTop (𝓝 1) := by
    refine ratio_of_bounded_diff tendsto_id (C := 1) ?_
    exact Eventually.of_forall fun u => by simp
  have hl := log_ratio_limit one_pos tendsto_id hq
  have ht := (hl.pow 2).div hq one_ne_zero
  rw [one_pow, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with u hu
  simp only [Pi.div_apply, id_eq, scale, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem jump_limits {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun j => predicted r (cut r j) * scale (cut r j)) atTop (𝓝 (c r)) ∧
    Tendsto (fun j => predicted r (cut r j + 1) * scale (cut r j)) atTop (𝓝 (c r + h r)) := by
  have ht := cut_limit hr hr3
  have ht' : Tendsto (fun j => cut r j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ht
  obtain ⟨hl, hh⟩ := upper_cut_ratios hr hr3
  have hr0 : 0 < r := by linarith
  have h₀ := prediction_limit hr (by positivity : 0 < 2 * r) ht hl
    ((ht.eventually_ge_atTop 1).mono fun j hj => (upper_bounds hr hr3 hj).1.le)
  have h₁ := prediction_limit hr (by norm_num : (0 : ℝ) < 6) ht' hh
    ((ht'.eventually_ge_atTop 1).mono fun j hj => (upper_bounds hr hr3 hj).1.le)
  rw [coefficient_left] at h₀
  rw [coefficient_right hr] at h₁
  have H := h₁.div (scale_ratio.comp ht) one_ne_zero
  rw [div_one] at H
  refine ⟨h₀, H.congr' ?_⟩
  filter_upwards [ht.eventually_ge_atTop 2] with j hj
  have hsu := scale_pos hj
  have hsv := scale_pos (show 2 ≤ cut r j + 1 by omega)
  simp only [Pi.div_apply, Function.comp_def, predicted]
  field_simp

theorem predicted_grows {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (predicted r) atTop atTop := by
  have hr0 : 0 < r := by linarith
  have hB : Tendsto (fun u : ℕ => 2 * r * u / (u : ℝ)) atTop (𝓝 (2 * r)) := by
    refine ratio_of_bounded_diff tendsto_id (C := 0) ?_
    exact Eventually.of_forall fun u => by simp
  have H := prediction_limit hr (by positivity : 0 < 2 * r) tendsto_id hB
    (Eventually.of_forall fun _ => le_rfl)
  rw [coefficient_left] at H
  apply tendsto_atTop.2
  intro K
  have hc := c_pos hr
  have hk := scale_limit.const_mul K
  rw [mul_zero] at hk
  filter_upwards [eventually_ge_atTop 2, H.eventually_const_lt (show c r / 2 < c r by linarith),
    hk.eventually (gt_mem_nhds (show 0 < c r / 2 by positivity))] with u hu hm hK
  have hcmp : K ≤ prediction r u (2 * r * u) :=
    le_of_mul_le_mul_right (hK.trans hm).le (scale_pos hu)
  apply hcmp.trans
  unfold predicted prediction
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨_, hlo, _⟩ := (mem_sample hr).mp hp
  have hu' : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hp' : (u : ℝ) < p := by exact_mod_cast hlo
  have hb : 1 < 2 * r * u := by nlinarith
  have hmax : Real.sqrt u ≤ 2 * p := (Real.sqrt_lt_self_iff.mpr hu').le.trans (by linarith)
  have hB' := (upper_bounds hr hr3 (show 1 ≤ u by omega)).1
  have hlog := Real.log_pos (show 1 < 2 * (p : ℝ) by linarith)
  simp only [gilliesMean, max_eq_right hmax]
  exact Real.log_le_log (div_pos (Real.log_pos hb) hlog)
    (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hB'.le) hlog.le)

/-! ## The quantitative relative error bound -/

def actualMean (r : ℝ) (u : ℕ) : ℝ := observed r u / (sample r u).card

def predictedMean (r : ℝ) (u : ℕ) : ℝ := predicted r u / (sample r u).card

def relativeError (r : ℝ) (u : ℕ) : ℝ := |actualMean r u / predictedMean r u - 1|

theorem sample_grows {r : ℝ} (hr : 1 < r) :
    Tendsto (fun u => (sample r u).card) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [many_primes one_pos hr k] with u hu
  obtain ⟨s, hs, hp⟩ := hu
  rw [← hs]
  apply Finset.card_le_card
  intro p h
  obtain ⟨hP, hlo, hhi⟩ := hp p h
  rw [one_mul] at hlo
  exact (mem_sample hr).mpr ⟨hP, by exact_mod_cast hlo, hhi⟩

theorem error_eq {r : ℝ} (hr : 1 < r) :
    ∀ᶠ u in atTop, relativeError r u = |observed r u / predicted r u - 1| := by
  filter_upwards [(sample_grows hr).eventually_gt_atTop 0] with u hu
  have hn : (0 : ℝ) < (sample r u).card := by exact_mod_cast hu
  unfold relativeError actualMean predictedMean
  rw [div_div_div_cancel_right₀ hn.ne']

theorem comparison {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {ε : ℝ}
    (hε : ∀ᶠ u in atTop, relativeError r u ≤ ε) :
    (1 - ε) * (c r + h r) ≤ (1 + ε) * c r := by
  have ht := cut_limit hr hr3
  have ht' : Tendsto (fun j => cut r j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ht
  have H : ∀ᶠ u in atTop,
      (1 - ε) * predicted r u ≤ observed r u ∧ observed r u ≤ (1 + ε) * predicted r u := by
    filter_upwards [hε, error_eq hr, (predicted_grows hr hr3).eventually_gt_atTop 0]
      with u he heq hp
    rw [heq] at he
    obtain ⟨hl, hh⟩ := abs_le.mp he
    exact ⟨(le_div_iff₀ hp).mp (by linarith), (div_le_iff₀ hp).mp (by linarith)⟩
  obtain ⟨hl, hh⟩ := jump_limits hr hr3
  have h₀ := (hl.const_mul (1 + ε)).add ((scale_limit.comp ht).const_mul 3)
  rw [mul_zero, add_zero] at h₀
  apply le_of_tendsto_of_tendsto (hh.const_mul (1 - ε)) h₀
  filter_upwards [ht.eventually_ge_atTop 2, ht.eventually H, ht'.eventually H]
    with j hu hL hR
  have he := (hR.1.trans (observed_change hr hr3 hu)).trans (add_le_add_left hL.2 3)
  have he' := mul_le_mul_of_nonneg_right he (scale_pos hu).le
  simpa only [add_mul, mul_assoc, Function.comp_def] using he'

/-- Theorem 4, expressed without a boundedness hypothesis on the error.
For every strict lower threshold below h / (2c + h) the relative error
exceeds that threshold infinitely often. -/
theorem relative_error_frequently {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {ε : ℝ}
    (hε : ε < bound r) :
    ∃ᶠ u in atTop, ε < relativeError r u := by
  by_contra hn
  have H := comparison hr hr3 ((not_frequently.mp hn).mono fun _ h => le_of_not_gt h)
  have hc := c_pos hr
  have hh := h_pos hr hr3
  have hp : 0 < 2 * c r + h r := by positivity
  have he := (lt_div_iff₀ hp).mp hε
  linarith

theorem relative_mean_fails {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ¬ Tendsto (fun u => actualMean r u / predictedMean r u) atTop (𝓝 1) := by
  intro H
  have h := bound_pos hr hr3
  have hf := relative_error_frequently hr hr3 (show bound r / 2 < bound r by linarith)
  apply hf
  filter_upwards [Metric.tendsto_nhds.mp H (bound r / 2) (by positivity)] with u hu
  rw [Real.dist_eq] at hu
  exact not_lt.mpr hu.le

theorem dyadic_bound :
    bound 2 = log (3 / 2) / (2 - 2 * log 2 + log (3 / 2)) := by
  unfold bound c h
  ring

theorem bound_tends_one : Tendsto bound (𝓝[>] 1) (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hright : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  have hc : Tendsto (fun r => c r / (r - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.inv₀ one_ne_zero)
    rw [inv_one, sub_self] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact hright.mono fun r hr => (div_pos (c_pos hr) (sub_pos.mpr hr)).le
    · filter_upwards [hright] with r hr
      have hr0 : 0 < r := by linarith
      have he : (1 - r⁻¹) * (r - 1) = r - 1 - (1 - r⁻¹) := by
        field_simp
      rw [div_le_iff₀ (sub_pos.mpr hr), he, c]
      linarith [Real.one_sub_inv_le_log_of_pos hr0]
  have hlog : Tendsto (fun r => log (3 / r)) (𝓝[>] 1) (𝓝 (log 3)) := by
    have H := (tendsto_const_nhds (x := (3 : ℝ))).div ht one_ne_zero
    rw [div_one] at H
    exact H.log (by norm_num)
  have hl3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have H := hlog.div ((hc.const_mul 2).add hlog) (by linarith)
  rw [mul_zero, zero_add, div_self hl3.ne'] at H
  refine H.congr' ?_
  filter_upwards [hright] with r hr
  have hr' : r - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, bound, h]
  field_simp

/-! ## Window conditions and size of the parameters -/

theorem window_conditions {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u p : ℕ} (hu : 16 ≤ u)
    (hp : p ∈ sample r u) :
    p.Prime ∧ 1 < Real.sqrt u ∧ Real.sqrt u < upper r u ∧
    2 * p < upper r u ∧ upper r u < Real.sqrt (mersenne p) := by
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  obtain ⟨hP, hlo, hhi⟩ := (mem_sample hr).mp hp
  have h1 : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hp1 : (u : ℝ) < p := by exact_mod_cast hlo
  have hB : (2 : ℝ) * p < upper r u := by linarith
  have hs : Real.sqrt u < upper r u := (Real.sqrt_lt_self_iff.mpr h1).trans (by linarith)
  have hB0 : 0 ≤ upper r u := by linarith
  refine ⟨hP, ?_, hs, hB, (Real.lt_sqrt hB0).2 ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) h1
  have hpow : 2 ^ u < (2 : ℕ) ^ p := Nat.pow_lt_pow_right (by decide) hlo
  have hsquare : (6 * u) ^ 2 < mersenne p := by
    have := Small.large_square_bound hu
    unfold mersenne
    omega
  exact lt_of_le_of_lt (pow_le_pow_left₀ hB0 hh 2) (by exact_mod_cast hsquare)

theorem ratio_growth {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun u : ℕ => upper r u / Real.sqrt u) atTop atTop := by
  have hs : Tendsto (fun u : ℕ => Real.sqrt u) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ hs
  filter_upwards [eventually_ge_atTop 1] with u hu
  have hlo := (upper_bounds hr hr3 hu).1
  have hle : (u : ℝ) ≤ upper r u := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
  calc
    Real.sqrt u = u / Real.sqrt u := Real.div_sqrt.symm
    _ ≤ _ := div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)

theorem subpower {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ p ∈ sample r u, log (upper r u) < ε * p := by
  have ht : Tendsto (fun u : ℕ => log (6 * u) / u) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 6) 0 1 (by norm_num)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, pow_one, add_zero, ← mul_assoc, one_div,
      inv_mul_cancel₀ (by norm_num : (6 : ℝ) ≠ 0), one_mul] using H
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds hε)] with u hu huε
  intro p hp
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 hu
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hp1 : (u : ℝ) < p := by exact_mod_cast ((mem_sample hr).mp hp).2.1
  have h₁ := (div_lt_iff₀ hu0).mp huε
  have hr0 := zero_lt_one.trans hr
  exact lt_of_le_of_lt (Real.log_le_log (lt_trans (by positivity) hl) hh)
    (h₁.trans (mul_lt_mul_of_pos_left hp1 hε))

theorem means_vanish {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ p ∈ sample r u,
      0 < gilliesMean p (Real.sqrt u) (upper r u) ∧
      gilliesMean p (Real.sqrt u) (upper r u) < ε := by
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (log 3)
  filter_upwards [eventually_ge_atTop 16, ht.eventually (gt_mem_nhds hε)] with u hu h
  intro p hp
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  have hB := (window_conditions hr hr3 hu hp).2.2.2.1
  have hu1 : 1 < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hp1 : (u : ℝ) < p := by exact_mod_cast ((mem_sample hr).mp hp).2.1
  constructor
  · have hmax : Real.sqrt u ≤ 2 * p := (Real.sqrt_lt_self_iff.mpr hu1).le.trans (by linarith)
    rw [gilliesMean, max_eq_right hmax]
    exact Real.log_pos ((one_lt_div (Real.log_pos (show 1 < 2 * (p : ℝ) by linarith))).2
      (Real.log_lt_log (by linarith) hB))
  · refine lt_of_le_of_lt ((le_div_iff₀ (Real.log_pos hu1)).mpr ?_) h
    apply (squeeze_term hr (show 2 ≤ u by omega) hp hl.le).1.trans
    have H : log (upper r u / 2) ≤ log (3 * p) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at H
    linarith

end
end PrimeFactorWindows.Jump
