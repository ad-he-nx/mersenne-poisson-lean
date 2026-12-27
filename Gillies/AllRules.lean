module

public import Gillies.Cutoff

@[expose] public section

/-!
Here the endpoint rules are arbitrary functions of the stage and the
sampled exponent. This includes rules that use the arithmetic counts.
Nothing in this module is used for the disproof with fixed common endpoints.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
noncomputable section

namespace PrimeFactorWindows.AllRules
open Cutoff

/-- The maximum predicted rate for an exponent with ceiling U. -/
def peak (p : ℕ) (u : ℝ) : ℝ := Real.log (Real.log u / Real.log (2 * p))

def Tiny (μ : Laws) (U : Rule) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n =>
    (μ n : Measure ℕ).real {p | t ≤ peak p (U n p)}) atTop (𝓝 0)

/-- D(3/2,U) counts every prime factor up to U. -/
def someFactor (U : Rule) (n : ℕ) := {p : ℕ | realCount (3/2) (U n p) p ≠ 0}

def Rare (μ : Laws) (U : Rule) :=
  Tendsto (fun n => (μ n : Measure ℕ).real (someFactor U n)) atTop (𝓝 0)

theorem peak_nonneg {p : ℕ} {u : ℝ} (hg : Good p u) : 0 ≤ peak p u := by
  have hh := (good_logs hg).2.1
  exact Real.log_nonneg ((one_le_div (Real.log_pos hh)).mpr
    (Real.log_le_log (zero_lt_one.trans hh) hg.2.2.1))

theorem level_le {p : ℕ} {u a b : ℝ} (hg : Good p u) (hw : Window p u a b) :
    (level p a b : ℝ) ≤ peak p u := by
  have hx := (good_logs hg).2.1
  have ha := hw.1
  have hb := ha.trans hw.2.1
  have hm := Real.log_pos (ha.trans_le (le_max_left a (2 * p)))
  have hh := Real.log_le_log (zero_lt_one.trans hx) (le_max_right a (2 * p))
  unfold level
  change max (gilliesMean p a b) 0 ≤ _
  refine max_le ?_ (peak_nonneg hg)
  apply Real.log_le_log (div_pos (Real.log_pos hb) hm)
  exact (div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans hb) hw.2.2.1) hm.le).trans
    (div_le_div_of_nonneg_left (Real.log_pos (hb.trans_le hw.2.2.1)).le (Real.log_pos hx) hh)

theorem no_factor {p : ℕ} {u a b : ℝ} (hb : b ≤ u) (hz : realCount (3/2) u p = 0) :
    realCount a b p = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← hz]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq,_,hu⟩ := Finset.mem_filter.mp hq
  have hl : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  exact Finset.mem_filter.mpr ⟨hq,by linarith,hu.trans hb⟩

theorem prob_diff (P Q : ProbabilityMeasure ℕ) (E : Set ℕ) :
    |(P : Measure ℕ).real E - (Q : Measure ℕ).real E| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [show (Q : Measure ℕ).real E ≤ 1 from measureReal_le_one,
    show 0 ≤ (P : Measure ℕ).real E from measureReal_nonneg],
    by linarith [show (P : Measure ℕ).real E ≤ 1 from measureReal_le_one,
    show 0 ≤ (Q : Measure ℕ).real E from measureReal_nonneg]⟩

theorem zero_top {p : ℕ} {u : ℝ} (hg : Good p u) :
    realCount (3/2) (2 * p) p = 0 := by
  unfold realCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hq,_,hu⟩ := Finset.mem_filter.mp hq
  obtain ⟨j,hj,he,_⟩ := Small.divisor_constraints hg.1 hg.2.1
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have h₁ : q ≤ 2 * p := by exact_mod_cast hu
  have h₂ : 2 * p ≤ 2 * j * p := Nat.mul_le_mul_right p (by omega)
  omega


def high (U : Rule) (t : ℝ) (n : ℕ) := {p | t ≤ peak p (U n p)}

def cost (U : Rule) (t : ℝ) (n : ℕ) (p : ℕ) : ℝ :=
  t + (high U t n).indicator (fun _ => 1) p

theorem cost_integrable (m : ProbabilityMeasure ℕ) (U : Rule) (t : ℝ) (n : ℕ) :
    Integrable (cost U t n) (m : Measure ℕ) :=
  (integrable_const t).add ((integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet)

theorem cost_integral (m : ProbabilityMeasure ℕ) (U : Rule) (t : ℝ) (n : ℕ) :
    ∫ p, cost U t n p ∂(m : Measure ℕ) = t + (m : Measure ℕ).real (high U t n) := by
  have hh := (Set.to_countable (high U t n)).measurableSet
  unfold cost
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hh), integral_const,
    integral_indicator_const _ hh]
  simp

theorem target_bound {p n : ℕ} {a b : ℝ} {U : Rule} (hg : Good p (U n p))
    (hw : Window p (U n p) a b) {t : ℝ} (ht : 0 < t) (E : Set ℕ) :
    |(Measure.dirac 0 : Measure ℕ).real E - (target n p a b : Measure ℕ).real E| ≤
      cost U t n p := by
  by_cases hh : p ∈ high U t n
  · have h := prob_diff (Measure.dirac (0:ℕ)).toProbabilityMeasure (target n p a b) E
    rw [cost, Set.indicator_of_mem hh]
    exact h.trans (by linarith)
  · have h := MeshProof.poisson_lipschitz 0 (level p a b) E
    rw [MeshProof.poisson_zero, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg _)] at h
    rw [cost, Set.indicator_of_notMem hh, add_zero]
    exact h.trans ((level_le hg hw).trans (lt_of_not_ge hh).le)

theorem bounds {μ : Laws} {U A B : Rule} (h : Sampling μ U)
    (hw : Cutoff.Admissible μ U A B) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    error μ arithmetic A B n ≤ t + (μ n : Measure ℕ).real (high U t n) +
      (μ n : Measure ℕ).real (someFactor U n) := by
  let Z := someFactor U n
  let w := fun p => cost U t n p + Z.indicator (fun _ => (1 : ℝ)) p
  have hZ := (Set.to_countable Z).measurableSet
  have hi := cost_integrable (μ n) U t n
  have hj := (integrable_const (μ := (μ n : Measure ℕ)) (1 : ℝ)).indicator hZ
  have hh : error μ arithmetic A B n ≤ ∫ p, w p ∂(μ n : Measure ℕ) := by
    apply mixture_bound _ _ _ _ (hi.add hj)
    intro E
    filter_upwards [h.ceiling n, hw.window n] with p hg hp
    change |(arithmetic n p (A n p) (B n p) : Measure ℕ).real E -
      (target n p (A n p) (B n p) : Measure ℕ).real E| ≤ w p
    have hu := target_bound hg hp ht E
    by_cases hz : p ∈ Z
    · rw [show w p = cost U t n p + 1 from by simp [w,hz]]
      exact (prob_diff _ _ _).trans (le_add_of_nonneg_left ((abs_nonneg _).trans hu))
    · have h₀ : realCount (3/2) (U n p) p = 0 := not_ne_iff.mp hz
      simpa only [w, arithmetic, no_factor (a := A n p) hp.2.2.1 h₀,
        Measure.coe_toProbabilityMeasure, Set.indicator_of_notMem hz, add_zero] using hu
  rw [show (∫ p, w p ∂(μ n : Measure ℕ)) =
    t + (μ n : Measure ℕ).real (high U t n) + (μ n : Measure ℕ).real Z by
    unfold w
    rw [integral_add hi hj, cost_integral, integral_indicator_const _ hZ]
    simp] at hh
  exact hh


theorem sufficient {μ : Laws} {U : Rule} (h : Sampling μ U)
    (ht : Tiny μ U) (hz : Rare μ U) : Universal μ U arithmetic := by
  intro A B hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht' : 0 < ε/3 := by positivity
  filter_upwards [(ht _ ht').eventually_lt_const ht', hz.eventually_lt_const ht'] with n h1 h2
  have hnn : 0 ≤ error μ arithmetic A B n := by
    simpa [error] using Normalized.event_difference_le (observation μ arithmetic A B n)
      (observation μ target A B n) ∅
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  apply (bounds h hw ht' n).trans_lt
  unfold high
  linarith

def baseEnd : Rule := fun _ _ => 3/2

theorem maximal {μ : Laws} {U : Rule} (h : Sampling μ U) :
    Cutoff.Admissible μ U baseEnd U := by
  constructor
  · intro n
    filter_upwards [h.ceiling n] with p hg
    have hp := (good_logs hg).1
    exact ⟨by norm_num [baseEnd], by unfold baseEnd; linarith [hg.2.2.1], le_rfl, hg.2.2.1⟩
  · intro t
    have hh := h.escapes.transfer (show ∀ᶠ p : ℕ in atTop, t < (2 * (p : ℝ)) / (3/2) by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t,
        eventually_gt_atTop 0] with p h₁ h₂
      linarith [Nat.cast_nonneg (α := ℝ) p])
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => measureReal_nonneg)
    intro n
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h.ceiling n] with p hg
    intro hp
    change U n p / (3 / 2) ≤ t at hp
    linarith [hg.2.2.1]

theorem rare_bound {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (μ n : Measure ℕ).real (someFactor U n) ≤ t + (μ n : Measure ℕ).real (high U t n) +
      error μ arithmetic baseEnd U n := by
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
  have ha := Normalized.event_difference_le (observation μ target baseEnd U n)
    (observation μ arithmetic baseEnd U n) E
  have hs (P Q : ProbabilityMeasure ℕ) : totalVariation P Q = totalVariation Q P := by
    unfold totalVariation
    congr 2
    exact funext fun _ => abs_sub_comm _ _
  rw [he, hs] at ha
  unfold error
  linarith

theorem rare {μ : Laws} {U : Rule} (h : Sampling μ U) (ht : Tiny μ U)
    (hh : Universal μ U arithmetic) : Rare μ U := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht' : 0 < ε/3 := by positivity
  filter_upwards [(ht _ ht').eventually_lt_const ht',
    (hh _ _ (maximal h)).eventually_lt_const ht'] with n h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply (rare_bound h ht' n).trans_lt
  unfold high
  linarith

end PrimeFactorWindows.AllRules
