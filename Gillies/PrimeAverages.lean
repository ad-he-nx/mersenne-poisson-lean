module

public import Gillies.JumpExpansion
public import Gillies.Modes

@[expose] public section

/-!
# Continuous test functions for prime sampling

Prime counts give the limit on each interval for constant test functions.
Uniform continuity gives upper and lower approximations on short subintervals.
The logarithmic kernel then identifies the two forms of the leading term.
-/

open Filter MeasureTheory
open Real (log)
open scoped Topology

noncomputable section

namespace PrimeFactorWindows.Jump

/-- Scaled sum over au < p ≤ bu. The difference form telescopes exactly. -/
def scaledSum (g : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  log u / u * ((∑ p ∈ Nat.primesLE ⌊b * u⌋₊, g (p / u)) -
    ∑ p ∈ Nat.primesLE ⌊a * u⌋₊, g (p / u))

theorem scaledSum_add (g : ℝ → ℝ) (a b c u : ℝ) :
    scaledSum g a b u + scaledSum g b c u = scaledSum g a c u := by
  unfold scaledSum
  ring

theorem scaledSum_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    Tendsto (scaledSum (fun _ => w) a b) atTop (𝓝 ((b-a)*w)) := by
  apply (((primeCount_limit hb).sub (primeCount_limit ha)).mul_const w).congr
  intro u
  simp only [scaledSum, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
    primeCount]
  ring

theorem scaledSum_mono {f g : ℝ → ℝ} {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 1 < u)
    (h : ∀ t ∈ Set.Icc a b, f t ≤ g t) : scaledSum f a b u ≤ scaledSum g a b u := by
  have hu0 := zero_lt_one.trans hu
  have hsub := Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right hab hu0.le))
  unfold scaledSum
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.log_pos hu).le hu0.le)
  rw [← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_sdiff_eq_sub hsub]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hpb, hP⟩ := Nat.mem_primesLE.mp h1
  have hpa : ⌊a * u⌋₊ < p := lt_of_not_ge fun le => h2 (Nat.mem_primesLE.mpr ⟨le, hP⟩)
  exact h _ ⟨(le_div_iff₀ hu0).mpr ((Nat.floor_lt (by positivity)).mp hpa).le,
    (div_le_iff₀ hu0).mpr ((Nat.le_floor_iff (mul_pos (ha.trans_le hab) hu0).le).mp hpb)⟩

/-- Approximation by a constant gives a bound proportional to the
interval length. The scale threshold may depend on the subinterval. -/
theorem short_interval {g : ℝ → ℝ} {a b w ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : IntervalIntegrable g volume a b) (hε : 0 < ε)
    (h : ∀ t ∈ Set.Icc a b, |g t - w| < ε) :
    ∀ᶠ u in atTop, |scaledSum g a b u - ∫ t in a..b, g t| ≤ 3 * ε * (b-a) := by
  have hlo (t : ℝ) (ht : t ∈ Set.Icc a b) : w - ε ≤ g t := by
    linarith [(abs_lt.mp (h t ht)).1]
  have hhi (t : ℝ) (ht : t ∈ Set.Icc a b) : g t ≤ w + ε := by
    linarith [(abs_lt.mp (h t ht)).2]
  have hl := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hg hlo
  have hu := intervalIntegral.integral_mono_on hab.le hg intervalIntegrable_const hhi
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hu
  have hpos := mul_pos hε (sub_pos.mpr hab)
  have he := scaledSum_const ha (ha.trans hab)
  filter_upwards [eventually_gt_atTop 1,
    (he (w - ε)).eventually_const_lt (show (b-a)*(w-2*ε) < _ by linarith),
    (he (w + ε)).eventually_lt_const (show _ < (b-a)*(w+2*ε) by linarith)]
    with u h1 h2 h3
  have h4 := scaledSum_mono (f := fun _ => w - ε) ha hab.le h1 hlo
  have h5 := scaledSum_mono (g := fun _ => w + ε) ha hab.le h1 hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_prime_limit {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (scaledSum g a b) atTop (𝓝 (∫ t in a..b, g t)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η / (4 * (b-a))
  have hba := sub_pos.mpr hab
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hint {x y : ℝ} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
      IntervalIntegrable g volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy.le]
    exact hg.mono (Set.Icc_subset_Icc hx hy)
  have H (n : ℕ) {x y : ℝ} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b)
      (hlen : y-x < 2 ^ n * δ) :
      ∀ᶠ u in atTop, |scaledSum g x y u - ∫ t in x..y, g t| ≤ 3 * ε * (y-x) := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero, one_mul] at hlen
      apply short_interval (w := g x) (ha.trans_le hx) hxy (hint hx hxy hy) hε
      intro t ht
      rw [← Real.dist_eq]
      apply huc _ (Set.Icc_subset_Icc hx hy ht) x ⟨hx, hxy.le.trans hy⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    | succ n ih =>
      let m := (x+y)/2
      have hxm : x < m := by unfold m; linarith
      have hmy : m < y := by unfold m; linarith
      rw [pow_succ] at hlen
      filter_upwards [ih hx hxm (hmy.le.trans hy) (by unfold m; linarith),
        ih (hx.trans hxm.le) hmy hy (by unfold m; linarith)] with u h1 h2
      rw [← scaledSum_add g x m y, ← intervalIntegral.integral_add_adjacent_intervals
        (hint hx hxm (hmy.le.trans hy)) (hint (hx.trans hxm.le) hmy hy),
        add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (by ring_nf; exact le_rfl))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
  filter_upwards [H n le_rfl hab le_rfl ((div_lt_iff₀ hδ).mp hn)] with u h
  rw [Real.dist_eq]
  refine h.trans_lt ?_
  unfold ε
  field_simp
  norm_num

/-- The continuous test function assertion for the prime block in Theorem 4. -/
theorem prime_test {g : ℝ → ℝ} {r : ℝ} (hr : 1 < r) (hg : ContinuousOn g (Set.Icc 1 r)) :
    Tendsto (fun u : ℕ => log u / u * ∑ p ∈ sample r u, g (p / (u : ℝ)))
      atTop (𝓝 (∫ t in (1:ℝ)..r, g t)) := by
  apply ((continuous_prime_limit one_pos hr hg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr
  intro u
  have hsub : Nat.primesLE u ⊆ Nat.primesLE ⌊r * u⌋₊ := Nat.primesLE_mono
    (Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg u) hr.le))
  simp only [Function.comp_apply, scaledSum, one_mul, Nat.floor_natCast, sample,
    Finset.sum_sdiff_eq_sub hsub]

theorem kernel_integral {r d : ℝ} (hr : 1 < r) (hd : 0 < d) :
    (∫ t in (1:ℝ)..r, log (d / (2*t))) = coefficient r d := by
  have hr0 := zero_lt_one.trans hr
  have hg : IntervalIntegrable log volume 1 r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hr.le]
    exact Real.continuousOn_log.mono fun _ ht => (zero_lt_one.trans_le ht.1).ne'
  calc
    _ = ∫ t in (1:ℝ)..r, log (d / 2) - log t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hr.le] at ht
      dsimp only
      rw [← div_div, Real.log_div (by positivity) (zero_lt_one.trans_le ht.1).ne']
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hg, integral_log,
        intervalIntegral.integral_const, smul_eq_mul, Real.log_one, coefficient,
        Real.log_mul (by norm_num) hr0.ne', Real.log_div hd.ne' (by norm_num)]
      ring

theorem integral_c {r : ℝ} (hr : 1 < r) :
    (∫ t in (1:ℝ)..r, log (r/t)) = c r ∧ 0 < c r := by
  refine ⟨?_, c_pos hr⟩
  rw [← coefficient_left, ← kernel_integral hr (by linarith : 0 < 2 * r)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem moving_kernel {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 1 ≤ u) :
    log r ≤ log (upper r u / (2*u)) ∧ log (upper r u / (2*u)) ≤ log 3 ∧
    (∫ t in (1:ℝ)..r, log (upper r u / (2 * u * t))) =
      c r + (r-1) * log (upper r u / (2 * r * u)) := by
  have hu0 : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hr0 := zero_lt_one.trans hr
  have h2 : (0:ℝ) < 2 * u := by positivity
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 hu
  have hB := lt_trans (show 0 < 2 * r * u by positivity) hl
  refine ⟨Real.log_le_log hr0 ((le_div_iff₀ h2).mpr (by linarith)),
    Real.log_le_log (div_pos hB h2) ((div_le_iff₀ h2).mpr (by linarith)), ?_⟩
  calc
    _ = ∫ t in (1:ℝ)..r, log (upper r u / u / (2 * t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [div_div]
      ring_nf
    _ = _ := by
      rw [kernel_integral hr (div_pos hB hu0), coefficient, c,
        ← Real.log_div (div_pos hB hu0).ne' (by positivity : 2*r ≠ 0), div_div, mul_comm (u : ℝ)]

/-- Both displayed expansions of H hold with the same error term, tending to zero. -/
theorem prediction_integral_expansion {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ u : ℕ, 2 ≤ u →
      predicted r u = u / log u ^ 2 *
        ((∫ t in (1:ℝ)..r, log (upper r u / (2 * u * t))) + e u) ∧
      predicted r u = u / log u ^ 2 *
        (c r + (r-1) * log (upper r u / (2 * r * u)) + e u) := by
  refine ⟨_, predicted_expansion hr hr3, ?_⟩
  intro u hu
  rw [(moving_kernel hr hr3 (by omega : 1 ≤ u)).2.2, and_self, add_sub_cancel, scale]
  have hL := Real.log_pos (Nat.one_lt_cast.mpr hu : (1:ℝ) < u)
  have hu' := zero_lt_one.trans (Nat.one_lt_cast.mpr hu : (1:ℝ) < u)
  field_simp

/-- Uniform averaging written as the integral with respect to the empirical law. -/
theorem finite_average {S : Finset ℕ} (h : S.Nonempty) (f : ℕ → ℝ) :
    (∫ p, f p ∂(empiricalLaw S id : Measure ℕ)) = (∑ p ∈ S, f p) / S.card := by
  rw [empiricalLaw, dite_eq_left h]
  change (∫ p, f p ∂((Measure.uniformOfFinset S).map id)) = _
  rw [Measure.map_id, Measure.uniformOfFinset, ← Finset.smul_sum, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- On a nonempty sample the finite Poisson mixture of Theorem 4 coincides
with the general prescribed law at the same sample and endpoints. -/
theorem mixture_eq_predicted {r : ℝ} {u : ℕ} (h : (sample r u).Nonempty) :
    mixture r u = Modes.predicted (sample r) (fun n => Real.sqrt n) (upper r) u := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro i
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, mixture_real h, Modes.predicted, Modes.mixture,
    Cutoff.mix_real, finite_average h]
  simp only [Refits.pois, Measure.coe_toProbabilityMeasure, Cutoff.level, parameter]

end PrimeFactorWindows.Jump

end
