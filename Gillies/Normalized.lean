module

public import Gillies.Cap

@[expose] public section

/-!
# Endpoints given by fixed powers of the Mersenne number

The second assertion of Theorem 1. One deterministic rule for the endpoints
works for every sequence of exponent laws escaping finite sets. The argument
works even without restricting the laws to prime exponents.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows.Normalized

noncomputable def power (a : ℝ) (p : ℕ) : ℝ := (mersenne p : ℝ) ^ a

noncomputable def count (a b : ℝ) (p : ℕ) : ℕ :=
  realCount (power a p) (power b p) p

/-- First value excluded by the size of the product. -/
noncomputable def cutoff (a : ℝ) : ℕ := ⌊1 / a⌋₊ + 1

theorem mersenne_atTop : Tendsto (fun p : ℕ => (mersenne p : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp strictMono_mersenne.tendsto_atTop

theorem ratio_growth {a b : ℝ} (hab : a < b) :
    Tendsto (fun p => power b p / power a p) atTop atTop := by
  apply ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp mersenne_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact Real.rpow_sub (by exact_mod_cast mersenne_pos.mpr hp : 0 < (mersenne p : ℝ)) b a

theorem ratio_decay {b θ : ℝ} (hbθ : b < θ) :
    Tendsto (fun p => power b p / power θ p) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hbθ)).comp mersenne_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with p hp
  change (mersenne p : ℝ) ^ (-(θ - b)) = _
  rw [neg_sub]
  exact Real.rpow_sub (by exact_mod_cast mersenne_pos.mpr hp : 0 < (mersenne p : ℝ)) b θ

/-- For p ≥ 2, Mₚ² ≥ 2ᵖ. Thus even a small positive power of Mₚ
dominates a fixed geometric sequence of ratio greater than one. -/
theorem above_linear {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p : ℕ in atTop, 2 * (p : ℝ) < power a p := by
  let r := (2 : ℝ) ^ (a / 2)
  have hr : 1 < r := Real.one_lt_rpow one_lt_two (by positivity)
  have ht : Tendsto (fun p : ℕ => (p : ℝ) / r ^ p) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 2] with p hsmall hp
  have hM : (2 : ℝ) ≤ mersenne p := by
    exact_mod_cast (show 2 ≤ mersenne p from one_lt_mersenne.mpr hp)
  have hpow : (2 : ℝ) ^ p ≤ (mersenne p : ℝ) ^ 2 := by
    have he : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
    nlinarith
  calc
    2 * (p : ℝ) < r ^ p := by
      have h := (div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) p)).mp hsmall
      linarith
    _ = ((2 : ℝ) ^ p) ^ (a / 2) := Real.rpow_pow_comm (by norm_num) _ _
    _ ≤ ((mersenne p : ℝ) ^ 2) ^ (a / 2) :=
      Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = power a p := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num [power, show 2 * (a / 2) = a by ring]

theorem count_lt_cutoff {a : ℝ} (ha : 0 < a) (b : ℝ) {p : ℕ} (hp : 1 < p) :
    count a b p < cutoff a := by
  have hM : (1 : ℝ) < mersenne p := by exact_mod_cast one_lt_mersenne.mpr hp
  have hk : 1 < a * (cutoff a : ℝ) := by
    rw [mul_comm, ← div_lt_iff₀ ha]
    simpa only [cutoff, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / a)
  apply realCount_lt_of_pow (zero_lt_one.trans hp) (Real.one_lt_rpow hM ha)
  calc
    (mersenne p : ℝ) = (mersenne p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (mersenne p : ℝ) ^ (a * (cutoff a : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hM hk
    _ = power a p ^ cutoff a := Real.rpow_mul_natCast (by positivity) _ _

/-- The tested interval is strictly below both the proposed power cutoff
and the square root, and its parameter is exactly the prescribed one. -/
def Valid (a b θ : ℝ) (s : NNReal) (p : ℕ) : Prop :=
  1 < power a p ∧ 2 * (p : ℝ) < power a p ∧ power a p < power b p ∧
  power b p < power θ p ∧ power b p < Real.sqrt (mersenne p) ∧
  gilliesMean p (power a p) (power b p) = (s : ℝ)

theorem eventual_valid {s : NNReal} {a b θ : ℝ}
    (ha : 0 < a) (hab : a < b) (hbθ : b < θ) (hθ : θ ≤ 1 / 2)
    (he : a = b * Real.exp (-(s : ℝ))) :
    ∀ᶠ p in atTop, Valid a b θ s p := by
  filter_upwards [above_linear ha, eventually_gt_atTop 1] with p hlin hp
  have hM : (1 : ℝ) < mersenne p := by exact_mod_cast one_lt_mersenne.mpr hp
  have hpos := zero_lt_one.trans hM
  refine ⟨Real.one_lt_rpow hM ha, hlin, Real.rpow_lt_rpow_of_exponent_lt hM hab,
    Real.rpow_lt_rpow_of_exponent_lt hM hbθ, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hM (hbθ.trans_le hθ)
  · rw [gilliesMean, max_eq_left hlin.le]
    unfold power
    rw [Real.log_rpow hpos, Real.log_rpow hpos, mul_div_mul_right _ _ (Real.log_pos hM).ne']
    have hba : b / a = Real.exp (s : ℝ) := by
      rw [div_eq_iff ha.ne', he, Real.exp_neg]
      have hx := Real.exp_pos (s : ℝ)
      field_simp
    rw [hba, Real.log_exp]

/-! ## Passing to arbitrary exponent laws -/

/-- The sampled exponent tends to infinity in probability. -/
def Escapes (μ : ℕ → ProbabilityMeasure ℕ) : Prop :=
  ∀ N : ℕ, Tendsto (fun j => (μ j : Measure ℕ).real (Set.Iio N)) atTop (𝓝 0)

/-- Probability of the exceptional set tends to zero. -/
def HighProbability (μ : ℕ → ProbabilityMeasure ℕ) (P : ℕ → Prop) : Prop :=
  Tendsto (fun j => (μ j : Measure ℕ).real {p | ¬ P p}) atTop (𝓝 0)

theorem Escapes.transfer {μ : ℕ → ProbabilityMeasure ℕ} (hμ : Escapes μ)
    {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) : HighProbability μ P := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hμ N)
    (fun _ => measureReal_nonneg)
  intro j
  exact measureReal_mono (fun p hp => lt_of_not_ge (fun hge => hp (hN p hge)))

theorem Escapes.vanishing_tail {μ : ℕ → ProbabilityMeasure ℕ} (hμ : Escapes μ)
    {X : ℕ → ℕ} {k : ℕ} (hcap : ∀ᶠ p in atTop, X p < k) :
    Tendsto (fun j => ((μ j).map X : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0) := by
  have h := hμ.transfer hcap
  unfold HighProbability at h
  apply h.congr'
  filter_upwards with j
  change _ = ((μ j : Measure ℕ).map X).real (Set.Ici k)
  rw [map_measureReal_apply (measurable_of_countable X) measurableSet_Ici]
  congr 1
  ext p
  simp

theorem event_difference_le (ν ρ : ProbabilityMeasure ℕ) (E : Set ℕ) :
    (ρ : Measure ℕ).real E - (ν : Measure ℕ).real E ≤ totalVariation ν ρ := by
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm]
  apply le_csSup _ (Set.mem_range_self E)
  use 1
  rintro _ ⟨F, rfl⟩
  have hν0 : 0 ≤ (ν : Measure ℕ).real F := measureReal_nonneg
  have hν1 : (ν : Measure ℕ).real F ≤ 1 := measureReal_le_one
  have hρ0 : 0 ≤ (ρ : Measure ℕ).real F := measureReal_nonneg
  have hρ1 : (ρ : Measure ℕ).real F ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- We use the full tail as a lower bound for the limit inferior of total
variation. Sets of natural numbers are clopen, so the same tail also tests
weak convergence. -/
structure Separation (ν : ℕ → ProbabilityMeasure ℕ) (s : NNReal) (k : ℕ) : Prop where
  poisson_positive : 0 < (poissonMeasure s).real (Set.Ici k)
  tail_vanishes : Tendsto (fun j => (ν j : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0)
  tv_lower : ∀ c : ℝ, c < (poissonMeasure s).real (Set.Ici k) →
    ∀ᶠ j in atTop, c < totalVariation (ν j) (poissonMeasure s).toProbabilityMeasure
  not_weak : ¬ Tendsto ν atTop (𝓝 (poissonMeasure s).toProbabilityMeasure)

theorem separation_of_tail {ν : ℕ → ProbabilityMeasure ℕ} {s : NNReal} {k : ℕ}
    (hs : 0 < s) (ht : Tendsto (fun j => (ν j : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0)) :
    Separation ν s k := by
  have hpos : 0 < (poissonMeasure s).real (Set.Ici k) :=
    (poissonMeasure_real_singleton_pos k hs).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
  refine ⟨hpos, ht, ?_, ?_⟩
  · intro c hc
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hc)] with j hj
    apply lt_of_lt_of_le _ (event_difference_le (ν j) (poissonMeasure s).toProbabilityMeasure
      (Set.Ici k))
    rw [Measure.coe_toProbabilityMeasure]
    linarith
  · intro hw
    have ht' : Tendsto (fun j => (ν j : Measure ℕ).real (Set.Ici k)) atTop
        (𝓝 ((poissonMeasure s).real (Set.Ici k))) :=
      (NNReal.continuous_coe.tendsto _).comp
        (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hw (isClopen_discrete _))
    exact hpos.ne' (tendsto_nhds_unique ht' ht)

/-- The deterministic conclusions and their versions for random exponents.
The cap is independent of the sampling law. -/
structure Conclusion (a b θ : ℝ) (s : NNReal) : Prop where
  exponents : 0 < a ∧ a < b ∧ b < θ
  valid : ∀ᶠ p in atTop, Valid a b θ s p
  ratio : Tendsto (fun p => power b p / power a p) atTop atTop
  below : Tendsto (fun p => power b p / power θ p) atTop (𝓝 0)
  cap : ∀ p : ℕ, 1 < p → count a b p < cutoff a
  sampling : ∀ μ : ℕ → ProbabilityMeasure ℕ, Escapes μ →
    HighProbability μ (Valid a b θ s) ∧
    (∀ t : ℝ, HighProbability μ (fun p => t < (mersenne p : ℝ))) ∧
    (∀ t : ℝ, HighProbability μ (fun p => t < power b p / power a p)) ∧
    (∀ ε : ℝ, 0 < ε → HighProbability μ (fun p => |power b p / power θ p| < ε)) ∧
    Separation (fun j => (μ j).map (count a b)) s (cutoff a)

/-- Any fixed exponent strictly between zero and θ works for B. -/
theorem for_any_b {s : NNReal} {b θ : ℝ} (hs : 0 < s)
    (hb : 0 < b) (hbθ : b < θ) (hθ : θ ≤ 1 / 2) :
    Conclusion (b * Real.exp (-(s : ℝ))) b θ s := by
  let a := b * Real.exp (-(s : ℝ))
  have ha : 0 < a := mul_pos hb (Real.exp_pos _)
  have hab : a < b := mul_lt_of_lt_one_right hb
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by exact_mod_cast hs)))
  have hv := eventual_valid (s := s) ha hab hbθ hθ rfl
  have hr := ratio_growth hab
  have hd := ratio_decay hbθ
  refine ⟨⟨ha, hab, hbθ⟩, hv, hr, hd, fun _ hp => count_lt_cutoff ha b hp, ?_⟩
  intro μ hμ
  refine ⟨hμ.transfer hv, fun t => hμ.transfer (mersenne_atTop.eventually (eventually_gt_atTop t)),
    fun t => hμ.transfer (hr.eventually (eventually_gt_atTop t)), ?_, ?_⟩
  · intro ε hε
    apply hμ.transfer
    simpa only [Real.dist_eq, sub_zero] using (Metric.tendsto_nhds.1 hd ε hε)
  · apply separation_of_tail hs
    apply hμ.vanishing_tail
    filter_upwards [eventually_gt_atTop 1] with p hp
    exact count_lt_cutoff ha b hp

/-- Theorem 1(ii). The exponent rule is chosen before quantifying over
sampling laws, which need only escape every fixed finite initial segment. -/
theorem theorem_one_ii {s : NNReal} {θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hhalf : θ ≤ 1 / 2) :
    ∃ b : ℝ, 0 < b ∧ b < θ ∧ Conclusion (b * Real.exp (-(s : ℝ))) b θ s := by
  obtain ⟨b, hb, hbθ⟩ := exists_between hθ
  exact ⟨b, hb, hbθ, for_any_b hs hb hbθ hhalf⟩

end PrimeFactorWindows.Normalized
