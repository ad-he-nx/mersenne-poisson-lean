module

public import Gillies.AllRules
public import Gillies.Selector

@[expose] public section

/-!
Sharp criterion for the universal test with *arbitrary* exponent-dependent
endpoint functions. The chosen rule may read the divisor configuration.
The common-endpoint theorems use no such selection.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
noncomputable section

namespace PrimeFactorWindows.AllRules
open Cutoff

def growth (s : NNReal) (p : ℕ) :=
  min ((2 * (p : ℝ)) ^ (Real.exp (s : ℝ) - 1)) (2 * (p : ℝ) / (3/2))

theorem growth_tendsto {s : NNReal} (hs : 0 < s) : Tendsto (growth s) atTop atTop := by
  have ht : Tendsto (fun p : ℕ => 2 * (p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hh := (tendsto_rpow_atTop
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (NNReal.coe_pos.mpr hs)))).comp ht
  have hb := ht.atTop_div_const (by norm_num : (0:ℝ) < 3/2)
  apply tendsto_atTop.2
  intro t
  filter_upwards [hh.eventually_ge_atTop t, hb.eventually_ge_atTop t] with p ha h'
  exact le_min ha h'

theorem room {u t : ℝ} {p : ℕ} (hg : Good p u) {s : NNReal} (hs : 2 * (s : ℝ) < t)
    (ht : t ≤ peak p u) :
    ((2 * (p : ℝ)) ^ Real.exp (s : ℝ)) ^ Real.exp (s : ℝ) < u := by
  have hp := (good_logs hg).2.1
  have h2 := zero_lt_one.trans hp
  have hu := hp.trans_le hg.2.2.1
  have hh := Real.exp_lt_exp.mpr (hs.trans_le ht)
  rw [peak, Real.exp_log (div_pos (Real.log_pos hu) (Real.log_pos hp)), two_mul, Real.exp_add] at hh
  apply (Real.log_lt_log_iff (by positivity) (zero_lt_one.trans hu)).mp
  rw [Real.log_rpow (by positivity), Real.log_rpow h2, ← mul_assoc]
  exact (lt_div_iff₀ (Real.log_pos hp)).mp hh

theorem one_exclusion {p : ℕ} {u t : ℝ} {s : NNReal} (hs : 0 < s)
    (hst : 2 * (s : ℝ) < t) :
    ∃ a b : ℝ, Good p u → Window p u a b ∧ growth s p ≤ b/a ∧
      realCount a b p ≠ 1 ∧ (t ≤ peak p u → level p a b = s) := by
  by_cases hg : Good p u
  · have hp := (good_logs hg).2.1
    by_cases ht : t ≤ peak p u
    · obtain ⟨a,b,ha,hab,hb,hr,he,hc⟩ := Selector.choose_window_below s hs p (2*p) u hp le_rfl
        (room hg hst ht)
      refine ⟨a,b,fun _ => ⟨⟨hp.trans_le ha,hab,hb.le,ha.trans hab.le⟩,
        (min_le_left _ _).trans hr,hc,fun _ => ?_⟩⟩
      rw [level,he,Real.toNNReal_coe]
    · refine ⟨3/2, 2*p, fun _ => ⟨⟨by norm_num, ?_,hg.2.2.1,le_rfl⟩, min_le_right _ _,
        ?_, fun h => (ht h).elim⟩⟩
      · linarith [(good_logs hg).1]
      · rw [zero_top hg]
        decide
  · exact ⟨0,0,fun h => (hg h).elim⟩

theorem choose_rules {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} {s : NNReal} (hs : 0 < s) (hst : 2 * (s : ℝ) < t) :
    ∃ A B : Rule, Cutoff.Admissible μ U A B ∧
      ∀ n p, Good p (U n p) → realCount (A n p) (B n p) p ≠ 1 ∧
        (t ≤ peak p (U n p) → level p (A n p) (B n p) = s) := by
  choose A B hab using fun (n p : ℕ) => one_exclusion (p := p) (u := U n p) hs hst
  refine ⟨A,B,⟨fun n => (h.ceiling n).mono fun p hg => (hab n p hg).1, ?_⟩,
    fun n p hg => (hab n p hg).2.2⟩
  intro r
  have hh := h.escapes.transfer ((growth_tendsto hs).eventually_gt_atTop r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => measureReal_nonneg)
  intro n
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.ceiling n] with p hg
  exact fun hp => ((hab n p hg).2.1.trans hp).not_gt


theorem selection_gap {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} {s : NNReal} (hs : 0 < s) (hst : 2 * (s : ℝ) < t) :
    ∃ A B : Rule, Cutoff.Admissible μ U A B ∧
      ∀ n, (observation μ arithmetic A B n : Measure ℕ).real {1} = 0 ∧
        (μ n : Measure ℕ).real (high U t n) * (poissonMeasure s).real {1} ≤
          error μ arithmetic A B n := by
  obtain ⟨A,B,hv,hh⟩ := choose_rules h hs hst
  refine ⟨A,B,hv,fun n => ?_⟩
  have hz : (observation μ arithmetic A B n : Measure ℕ).real {1} = 0 := by
    rw [observation, mix_real]
    apply integral_eq_zero_of_ae
    filter_upwards [h.ceiling n] with p hg
    have hc := (hh n p hg).1
    simp [arithmetic, measureReal_def, hc]
  refine ⟨hz, ?_⟩
  apply le_trans _ (Normalized.event_difference_le (observation μ arithmetic A B n)
    (observation μ target A B n) {1})
  rw [hz, sub_zero, observation, mix_real]
  have hH := (Set.to_countable (high U t n)).measurableSet
  rw [← smul_eq_mul, ← integral_indicator_const _ hH]
  apply integral_mono_ae ((integrable_const _).indicator hH) (integ_prob _ _ _)
  filter_upwards [h.ceiling n] with p hg
  by_cases hp : p ∈ high U t n
  · rw [Set.indicator_of_mem hp]
    change _ ≤ (poissonMeasure (level p (A n p) (B n p))).real {1}
    rw [(hh n p hg).2 hp]
  · rw [Set.indicator_of_notMem hp]
    exact measureReal_nonneg

theorem tiny {μ : Laws} {U : Rule} (h : Sampling μ U) (hu : Universal μ U arithmetic) :
    Tiny μ U := by
  intro t ht
  let s : NNReal := ⟨t/3, by positivity⟩
  have hs : 0 < s := NNReal.coe_pos.mp (by change 0 < t/3; positivity)
  have he : 2 * (s : ℝ) < t := by change 2 * (t/3) < t; linarith
  obtain ⟨A,B,hv,hh⟩ := selection_gap h hs he
  have hp := poissonMeasure_real_singleton_pos 1 hs
  have h0 := (hu A B hv).div_const ((poissonMeasure s).real {1})
  rw [zero_div] at h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => measureReal_nonneg)
  exact fun n => (le_div_iff₀ hp).mpr (hh n).2

/-- Complete characterization for the endpoint quantifier that includes
factor-dependent functions. Both necessary conditions concern the ceiling
alone. In the converse every allowed count law degenerates at zero. -/
theorem universal_iff {μ : Laws} {U : Rule} (h : Sampling μ U) :
    Universal μ U arithmetic ↔ Tiny μ U ∧ Rare μ U :=
  ⟨fun hu => ⟨tiny h hu, rare h (tiny h hu) hu⟩, fun hh => sufficient h hh.1 hh.2⟩

end PrimeFactorWindows.AllRules
