module

public import Gillies.FinalCriteria
public import Gillies.JumpCorollaries

@[expose] public section

/-! Theorem 10 in terms of actual prime factors, absolute void errors and
uniform concentration of each law at zero. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.AllRules
open Cutoff

theorem mem_someFactor {U : Rule} {n p : ℕ} (hg : Good p (U n p)) :
    p ∈ someFactor U n ↔ ∃ q : ℕ, q.Prime ∧ q ∣ mersenne p ∧ (q : ℝ) ≤ U n p := by
  change realCount _ _ _ ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, realCount, Finset.card_pos]
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨h,_,hb⟩ := Finset.mem_filter.mp hq
    exact ⟨q,Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h,hb⟩
  · rintro ⟨q,hq,hd,hb⟩
    have hl : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    exact ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq,hd,(mersenne_pos.mpr hg.1.pos).ne'⟩,by linarith,hb⟩⟩

theorem rare_iff {μ : Laws} {U : Rule} (h : Sampling μ U) :
    Rare μ U ↔ Tendsto (fun n => (μ n : Measure ℕ).real
      {p | ∃ q : ℕ, q.Prime ∧ q ∣ mersenne p ∧ (q : ℝ) ≤ U n p}) atTop (𝓝 0) := by
  unfold Rare
  apply tendsto_congr'
  filter_upwards with n
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.ceiling n] with p hg
  exact mem_someFactor hg

theorem tiny_iff {μ : Laws} {U : Rule} (h : Sampling μ U) :
    Tiny μ U ↔ ∀ t : ℝ, 0 < t → Tendsto (fun n =>
      (μ n : Measure ℕ).real {p | t ≤ |peak p (U n p)|}) atTop (𝓝 0) := by
  unfold Tiny
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  apply tendsto_congr'
  filter_upwards with n
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.ceiling n] with p hg
  simp [abs_of_nonneg (peak_nonneg hg)]

theorem zeros_iff_abs {μ : Laws} {U : Rule} :
    Zeros μ U ↔ ∀ A B, Cutoff.Admissible μ U A B → Tendsto (fun n =>
      |(observation μ arithmetic A B n : Measure ℕ).real {0} -
       (observation μ target A B n : Measure ℕ).real {0}|) atTop (𝓝 0) := by
  unfold Zeros
  exact forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => tendsto_zero_iff_abs_tendsto_zero _

theorem arithmetic_nonzero (μ : Laws) (A B : Rule) (n : ℕ) :
    (observation μ arithmetic A B n : Measure ℕ).real {0}ᶜ =
      (μ n : Measure ℕ).real {p | realCount (A n p) (B n p) p ≠ 0} := by
  rw [observation, mix_real]
  have hm := (Set.to_countable {p | realCount (A n p) (B n p) p ≠ 0}).measurableSet
  rw [← mul_one ((μ n : Measure ℕ).real _), ← smul_eq_mul, ← integral_indicator_const (1 : ℝ) hm]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hz : realCount (A n p) (B n p) p = 0 <;>
    simp [arithmetic,measureReal_def,hz,Set.indicator]

theorem target_nonzero (μ : Laws) (A B : Rule) (n : ℕ) :
    (observation μ target A B n : Measure ℕ).real {0}ᶜ =
      ∫ p, 1 - Real.exp (-(level p (A n p) (B n p) : ℝ)) ∂(μ n : Measure ℕ) := by
  rw [observation, mix_real]
  apply integral_congr_ae
  filter_upwards with p
  change (poissonMeasure _).real {0}ᶜ = _
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), poissonMeasure_real_singleton]
  simp

theorem level_maximal {p : ℕ} {u : ℝ} (hg : Good p u) :
    (level p (3/2) u : ℝ) = peak p u := by
  have he : gilliesMean p (3/2) u = peak p u := by
    rw [gilliesMean, max_eq_right (by linarith [(good_logs hg).1] : (3:ℝ)/2 ≤ 2*p)]
    rfl
  rw [level, he, Real.coe_toNNReal _ (peak_nonneg hg)]

/-- Both maximal nonzero probabilities are attained by the same admissible rule. -/
theorem maximal_exact {μ : Laws} {U : Rule} (h : Sampling μ U) (n : ℕ) :
    (observation μ arithmetic baseEnd U n : Measure ℕ).real {0}ᶜ =
      (μ n : Measure ℕ).real (someFactor U n) ∧
    (observation μ target baseEnd U n : Measure ℕ).real {0}ᶜ =
      ∫ p, 1 - Real.exp (-peak p (U n p)) ∂(μ n : Measure ℕ) := by
  refine ⟨arithmetic_nonzero _ _ _ _, ?_⟩
  rw [target_nonzero]
  apply integral_congr_ae
  filter_upwards [h.ceiling n] with p hg
  rw [baseEnd, level_maximal hg]

theorem maximal_bound {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (observation μ target baseEnd U n : Measure ℕ).real {0}ᶜ ≤
      t + (μ n : Measure ℕ).real (high U t n) := by
  rw [observation, mix_real, ← cost_integral]
  apply integral_mono_ae (integ_prob _ _ _) (cost_integrable _ _ _ _)
  filter_upwards [h.ceiling n, (maximal h).window n] with p hg hp
  have hx := target_bound hg hp ht {0}ᶜ
  have hz : (Measure.dirac 0 : Measure ℕ).real {0}ᶜ = 0 := by simp [measureReal_def]
  rw [hz, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hx
  exact hx

theorem nonzero_le {μ : Laws} {U A B : Rule} (h : Sampling μ U) {n : ℕ}
    (hw : ∀ᵐ p ∂(μ n : Measure ℕ), Window p (U n p) (A n p) (B n p)) :
    (observation μ arithmetic A B n : Measure ℕ).real {0}ᶜ ≤
      (μ n : Measure ℕ).real (someFactor U n) ∧
    (observation μ target A B n : Measure ℕ).real {0}ᶜ ≤
      (observation μ target baseEnd U n : Measure ℕ).real {0}ᶜ := by
  constructor
  · rw [arithmetic_nonzero]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hw] with p hp
    exact mt (no_factor hp.2.2.1)
  · rw [observation, observation, mix_real, mix_real]
    apply integral_mono_ae (integ_prob _ _ _) (integ_prob _ _ _)
    filter_upwards [h.ceiling n, hw] with p hg hp
    change (poissonMeasure _).real {0}ᶜ ≤ (poissonMeasure _).real {0}ᶜ
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
      probReal_compl_eq_one_sub (measurableSet_singleton _),
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, baseEnd,
      level_maximal hg, sub_le_sub_iff_left, Real.exp_le_exp, neg_le_neg_iff]
    exact level_le hg hp

/-- Uniform in *all* stagewise valid windows, even without a ratio condition.
The sample size threshold is chosen before the endpoints. -/
theorem uniform_concentration {μ : Laws} {U : Rule} (h : Sampling μ U)
    (ht : Tiny μ U) (hr : Rare μ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A B : Rule,
      (∀ᵐ p ∂(μ n : Measure ℕ), Window p (U n p) (A n p) (B n p)) →
      totalVariation (observation μ arithmetic A B n) Jump.zeroLaw < ε ∧
      totalVariation (observation μ target A B n) Jump.zeroLaw < ε ∧
      error μ arithmetic A B n < ε := by
  have hε' : 0 < ε/3 := by positivity
  have hz : (Jump.zeroLaw : Measure ℕ).real {0}ᶜ = 0 := by
    simp [Jump.zeroLaw,measureReal_def]
  filter_upwards [(ht _ hε').eventually_lt_const hε', hr.eventually_lt_const hε'] with n hn hm
  intro A B hw
  obtain ⟨ha,hb⟩ := nonzero_le h hw
  have hb' := hb.trans (maximal_bound h hε' n)
  unfold high at hb'
  refine ⟨(Jump.tv_le_off_zero _ _).trans_lt ?_,(Jump.tv_le_off_zero _ _).trans_lt ?_,
    (Jump.tv_le_off_zero _ _).trans_lt ?_⟩ <;> linarith

theorem maximal_prediction_tends_zero {μ : Laws} {U : Rule} (h : Sampling μ U)
    (ht : Tiny μ U) : Tendsto (fun n =>
      ∫ p, 1 - Real.exp (-peak p (U n p)) ∂(μ n : Measure ℕ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  filter_upwards [(ht _ he).eventually_lt_const he] with n hn
  rw [← (maximal_exact h n).2, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply (maximal_bound h he n).trans_lt
  unfold high
  linarith

/-- The probability and absolute-error formulations of all three criteria. -/
theorem theorem_ten_explicit {μ : Laws} {U : Rule} (h : Sampling μ U) :
    (Universal μ U arithmetic ↔ ∀ A B, Cutoff.Admissible μ U A B → Tendsto (fun n =>
      |(observation μ arithmetic A B n : Measure ℕ).real {0} -
       (observation μ target A B n : Measure ℕ).real {0}|) atTop (𝓝 0)) ∧
    (Universal μ U arithmetic ↔
      (∀ t : ℝ, 0 < t → Tendsto (fun n => (μ n : Measure ℕ).real
        {p | t ≤ |peak p (U n p)|}) atTop (𝓝 0)) ∧
      Tendsto (fun n => (μ n : Measure ℕ).real
        {p | ∃ q : ℕ, q.Prime ∧ q ∣ mersenne p ∧ (q : ℝ) ≤ U n p}) atTop (𝓝 0)) := by
  rw [← zeros_iff_abs, ← tiny_iff h, ← rare_iff h]
  exact ⟨(theorem_ten h).1, universal_iff h⟩

end PrimeFactorWindows.AllRules
