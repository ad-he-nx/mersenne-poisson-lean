module

public import Gillies.AllRules

@[expose] public section

/-! A void probability test at the single largest window detects the
presence of any prime factor below the ceiling. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
noncomputable section

namespace PrimeFactorWindows.AllRules
open Cutoff

theorem rare_bound_zero {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (μ n : Measure ℕ).real (someFactor U n) ≤ t + (μ n : Measure ℕ).real (high U t n) +
      ((observation μ target baseEnd U n : Measure ℕ).real {0} -
        (observation μ arithmetic baseEnd U n : Measure ℕ).real {0}) := by
  let E := ({0} : Set ℕ)ᶜ
  have he : (observation μ arithmetic baseEnd U n : Measure ℕ).real E =
      (μ n : Measure ℕ).real (someFactor U n) := by
    rw [observation, mix_real]
    have hm := (Set.to_countable (someFactor U n)).measurableSet
    rw [← mul_one ((μ n : Measure ℕ).real (someFactor U n)), ← smul_eq_mul,
      ← integral_indicator_const (1 : ℝ) hm]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hz : realCount (3/2) (U n p) p = 0 <;>
      simp [arithmetic, baseEnd, measureReal_def, E, someFactor, hz, Set.indicator]
  have hb : (observation μ target baseEnd U n : Measure ℕ).real E ≤
      t + (μ n : Measure ℕ).real (high U t n) := by
    rw [observation, mix_real, ← cost_integral]
    apply integral_mono_ae (integ_prob _ _ _) (cost_integrable _ _ _ _)
    filter_upwards [h.ceiling n, (maximal h).window n] with p hg hp
    have hx := target_bound hg hp ht E
    have hz : (Measure.dirac 0 : Measure ℕ).real E = 0 := by simp [E,measureReal_def]
    rw [hz, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hx
    exact hx
  dsimp only [E] at he hb
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at he hb
  linarith

theorem rare_of_maximal_zero {μ : Laws} {U : Rule} (h : Sampling μ U) (ht : Tiny μ U)
    (hz : Tendsto (fun n => (observation μ arithmetic baseEnd U n : Measure ℕ).real {0} -
      (observation μ target baseEnd U n : Measure ℕ).real {0}) atTop (𝓝 0)) :
    Rare μ U := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht' : 0 < ε/3 := by positivity
  filter_upwards [(ht _ ht').eventually_lt_const ht',
    hz.eventually_const_lt (neg_lt_zero.mpr ht')] with n h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply (rare_bound_zero h ht' n).trans_lt
  unfold high
  linarith

theorem event_of_tv {P Q : ℕ → ProbabilityMeasure ℕ}
    (ht : Tendsto (fun n => totalVariation (P n) (Q n)) atTop (𝓝 0)) (E : Set ℕ) :
    Tendsto (fun n => (P n : Measure ℕ).real E - (Q n : Measure ℕ).real E) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hn
  apply le_csSup _ (Set.mem_range_self E)
  exact ⟨1,by rintro _ ⟨F,rfl⟩; exact prob_diff _ _ _⟩

end PrimeFactorWindows.AllRules
