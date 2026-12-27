module

public import Gillies.Grouped

@[expose] public section

/-!
# Grouped counts in fixed prime progressions

The grouped obstruction and Pearson lower bound apply to every nonempty
subsample of the prime block. In any fixed reduced residue class the prime
number theorem in progressions supplies the exact limiting proportion. For
arbitrary common weights across the three windows, one fixed window and one
fixed cell must miss their targets by at least the sharp gap infinitely often.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Residues
noncomputable section

open Grouped

abbrev block := primeBlock 72 75 1

/-- The three closed windows in the grouped test. -/
inductive Probe where
  | left
  | right
  | full
  deriving DecidableEq

instance : Fintype Probe := ⟨{.left, .right, .full}, by rintro (_ | _ | _) <;> simp⟩

def Probe.lower : Probe → ℕ
  | .left | .full => 25
  | .right => 30

def Probe.upper : Probe → ℕ
  | .left => 30
  | .right | .full => 36

def Probe.level (i : Probe) := rate i.lower i.upper
def Probe.count (i : Probe) (m : ℕ) := countAt (endpoint i.lower m) (endpoint i.upper m)
def Probe.target (i : Probe) := group (poissonMeasure i.level).toProbabilityMeasure

/-- The same three admissible tests work on every sequence of growing subsets. -/
theorem probes_admissible {s : ℕ → Finset ℕ} (hs : ∀ m, s m ⊆ block m)
    (hg : Tendsto (fun m => (s m).card) atTop atTop) (i : Probe) :
    Admissible s (endpoint i.lower) (endpoint i.upper) i.level ∧
    (∀ᶠ m in atTop, ∀ p ∈ s m, 2 * p ≤ endpoint i.lower m) ∧
    (∀ t : ℕ, ∀ᶠ m in atTop, ∀ p ∈ s m, t < p) := by
  have hw : Witness block (endpoint i.lower) (endpoint i.upper) i.level := by
    unfold Probe.level
    apply block_witness <;> cases i <;> decide
  refine ⟨⟨hw.1.positive_rate, hg, hw.1.ratio_grows, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    filter_upwards [hw.1.mersennes_grow t] with m hm
    exact fun p hp => hm p (hs m hp)
  · filter_upwards [hw.1.windows] with m hm
    exact fun p hp => hm p (hs m hp)
  · filter_upwards [eventually_ge_atTop 150] with m hm
    intro p hp
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs m hp)).1).2
    have hi : 1 ≤ i.lower := by cases i <;> decide
    calc
      2 * p ≤ 150 * m := by omega
      _ ≤ m * m := Nat.mul_le_mul_right m hm
      _ ≤ 2 ^ m := sq_le_two_pow (by omega)
      _ ≤ endpoint i.lower m :=
        Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right m hi)
  · intro t
    filter_upwards [eventually_ge_atTop t] with m hm
    intro p hp
    have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs m hp)).1).1
    omega

/-- Finite-sample grouped separation, allowing arbitrary subsets and weights. -/
theorem sample_gap {m : ℕ} (hm : 0 < m) {s : Finset ℕ} (hs : s ⊆ block m)
    {w : ℕ → ℝ} (hw : Weights s w) :
    ∃ i : Probe, gap ≤ (observed s w (i.count m)).dist (model i.level) := by
  have hAC : endpoint 25 m ≤ endpoint 30 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hCB : endpoint 30 m ≤ endpoint 36 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : ¬ (endpoint 30 m).Prime := by
    have hdiv : 2 ∣ endpoint 30 m := dvd_pow_self 2 (by omega : 30 * m ≠ 0)
    have hfour : 4 ≤ endpoint 30 m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 30 * m by omega)
    intro hp
    have h := (Nat.dvd_prime hp).mp hdiv
    omega
  have h := universal_bound (U := leftCount m) (V := rightCount m) (W := fullCount m) hw
    (fun p _ => split_count (p := p) hAC hCB hC)
    (fun _ hp => second_cap hm (hs hp) le_rfl)
  simp only [maxError, le_max_iff] at h
  rcases h with (h | h) | h
  · refine ⟨.left, ?_⟩
    rw [Probe.level, Probe.lower, Probe.upper, adjacent_rates.1]
    exact h
  · refine ⟨.right, ?_⟩
    rw [Probe.level, Probe.lower, Probe.upper, adjacent_rates.2]
    exact h
  · exact ⟨.full, h⟩

private theorem positive_model {r : NNReal} (hr : 0 < r) : (model r).Positive := by
  refine ⟨poissonMeasure_real_singleton_pos 0 hr, poissonMeasure_real_singleton_pos 1 hr, ?_⟩
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have he := Real.add_one_lt_exp hr'.ne'
  simp only [Cells.p2, model, cells, Measure.coe_toProbabilityMeasure,
    poissonMeasure_real_singleton, Real.exp_neg, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  have hpos := Real.exp_pos (r : ℝ)
  field_simp
  linarith

private theorem observed_uniform (s : Finset ℕ) (X : ℕ → ℕ) :
    observed s (fun _ => (s.card : ℝ)⁻¹) X = proportions s X := by
  classical
  simp only [observed, proportions, eventMass, Set.mem_singleton_iff, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem uniform_weights {s : Finset ℕ} (hs : s.Nonempty) :
    Weights s (fun _ => (s.card : ℝ)⁻¹) := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  constructor
  · intros
    positivity
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]

def statistic (s : Finset ℕ) (m : ℕ) (i : Probe) : ℝ :=
  pearson s.card (proportions s (i.count m)) (model i.level)

def largest (s : Finset ℕ) (m : ℕ) : ℝ :=
  max (max (statistic s m .left) (statistic s m .right)) (statistic s m .full)

theorem largest_full (m : ℕ) : largest (block m) m = maxPearson m := by
  simp only [largest, statistic, Probe.level, Probe.lower, Probe.upper, adjacent_rates.1,
    adjacent_rates.2]
  rfl

theorem finite_pearson {m : ℕ} (hm : 0 < m) {s : Finset ℕ}
    (hs : s ⊆ block m) (hn : s.Nonempty) :
    ∃ i : Probe, (s.card : ℝ) * (4 * gap ^ 2) ≤ statistic s m i := by
  obtain ⟨i, hi⟩ := sample_gap hm hs (uniform_weights hn)
  rw [observed_uniform] at hi
  have hr : 0 < i.level := (probes_admissible (s := block) (fun _ => Finset.Subset.refl _)
    (block_card_tendsto (by decide) (by decide) (by decide)) i).1.positive_rate
  refine ⟨i, le_trans ?_ (pearson_lower _ _ _ (positive_model hr))⟩
  have h := gap_pos.le
  gcongr

/-- The maximum Pearson statistic over the three windows is at least 4Nδ²
for every nonempty subsample of N primes. -/
theorem finite_max_pearson {m : ℕ} (hm : 0 < m) {s : Finset ℕ}
    (hs : s ⊆ block m) (hn : s.Nonempty) :
    (s.card : ℝ) * (4 * gap ^ 2) ≤ largest s m := by
  obtain ⟨i, hi⟩ := finite_pearson hm hs hn
  unfold largest
  cases i with
  | left => exact hi.trans ((le_max_left _ _).trans (le_max_left _ _))
  | right => exact hi.trans ((le_max_right _ _).trans (le_max_left _ _))
  | full => exact hi.trans (le_max_right _ _)

theorem subsample_pearson {s : ℕ → Finset ℕ} (hs : ∀ m, s m ⊆ block m)
    (hg : Tendsto (fun m => (s m).card) atTop atTop) :
    Tendsto (fun m => largest (s m) m) atTop atTop := by
  have hreal : Tendsto (fun m => ((s m).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hpos : 0 < 4 * gap ^ 2 := by
    have := gap_pos
    positivity
  apply tendsto_atTop_mono' atTop _ (hreal.atTop_mul_const hpos)
  filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.1 hg) 1] with m hm hcard
  exact finite_max_pearson hm (hs m) (Finset.card_pos.mp hcard)

/-! ## A single fixed failing window and category -/

private theorem grouped_atoms (P : ProbabilityMeasure ℕ) :
    (group P : Measure ℕ).real {0} = (cells P).p0 ∧
    (group P : Measure ℕ).real {1} = (cells P).p1 ∧
    (group P : Measure ℕ).real {2} = (cells P).p2 := by
  have he (k : ℕ) : (group P : Measure ℕ).real {k} =
      (P : Measure ℕ).real {n | min n 2 = k} := by
    change ((P : Measure ℕ).map (fun n => min n 2)).real {k} = _
    rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton k)]
    rfl
  have he₀ : {n : ℕ | min n 2 = 0} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  have he₁ : {n : ℕ | min n 2 = 1} = {1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  have he₂ : {n : ℕ | min n 2 = 2} = ({0} ∪ {1} : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [he 0, he 1, he 2, he₀, he₁, he₂,
    probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1)]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only [Cells.p2, cells]
  ring

private theorem cell_gap {P Q : ProbabilityMeasure ℕ} (h : gap ≤ (cells P).dist (cells Q)) :
    ∃ k : Fin 3, gap ≤ |(group P : Measure ℕ).real {(k : ℕ)} -
      (group Q : Measure ℕ).real {(k : ℕ)}| := by
  obtain ⟨hP₀, hP₁, hP₂⟩ := grouped_atoms P
  obtain ⟨hQ₀, hQ₁, hQ₂⟩ := grouped_atoms Q
  simp only [Cells.dist, le_max_iff] at h
  rcases h with (h | h) | h
  · exact ⟨0, by simpa only [Fin.val_zero, hP₀, hQ₀] using h⟩
  · exact ⟨1, by simpa only [Fin.val_one, hP₁, hQ₁] using h⟩
  · exact ⟨2, by simpa only [show ((2 : Fin 3) : ℕ) = 2 from rfl, hP₂, hQ₂] using h⟩

abbrev Laws := ℕ → Probe → ProbabilityMeasure ℕ

/-- At each stage all three counts use the same weights. The weights may
change with the stage. Empty initial samples are harmless. -/
def CommonWeights (s : ℕ → Finset ℕ) (μ : Laws) : Prop :=
  ∀ᶠ m in atTop, ∃ (w : ℕ → ℝ) (hw : Weights (s m) w),
    ∀ i : Probe, μ m i = weightedLaw hw (i.count m)

def Miss (μ : Laws) (i : Probe) (k : Fin 3) (m : ℕ) : Prop :=
  gap ≤ |(group (μ m i) : Measure ℕ).real {(k : ℕ)} -
    (i.target : Measure ℕ).real {(k : ℕ)}| ∧
  gap ≤ totalVariation (group (μ m i)) i.target

structure Failure (μ : Laws) (i : Probe) (k : Fin 3) : Prop where
  often : ∃ᶠ m in atTop, Miss μ i k m
  not_weak : ¬ Tendsto (fun m => group (μ m i)) atTop (𝓝 i.target)

/-- One fixed window and one fixed grouped cell fail along an unbounded
sequence of stages. In particular weak convergence of all three grouped laws
is impossible, for any sequence of common weights. -/
theorem weighted_failure {s : ℕ → Finset ℕ} (hs : ∀ m, s m ⊆ block m)
    {μ : Laws} (hw : CommonWeights s μ) : ∃ (i : Probe) (k : Fin 3), Failure μ i k := by
  have h : ∀ᶠ m in atTop, ∃ (i : Probe) (k : Fin 3), Miss μ i k m := by
    filter_upwards [eventually_ge_atTop 1, hw] with m hm hweights
    obtain ⟨w, hw', he⟩ := hweights
    obtain ⟨i, hi⟩ := sample_gap hm (hs m) hw'
    have hgap : gap ≤ (cells (μ m i)).dist
        (cells (poissonMeasure i.level).toProbabilityMeasure) := by
      rw [he, cells_weightedLaw]
      exact hi
    obtain ⟨k, hk⟩ := cell_gap hgap
    exact ⟨i, k, hk, by rw [Probe.target, grouped_tv]; exact hgap⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp h.frequently
  obtain ⟨k, hk⟩ := frequently_exists.mp hi
  refine ⟨i, k, hk, ?_⟩
  intro hweak
  have ht : Tendsto (fun m => (group (μ m i) : Measure ℕ).real {(k : ℕ)}) atTop
      (𝓝 ((i.target : Measure ℕ).real {(k : ℕ)})) :=
    (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak
        (isClopen_discrete ({(k : ℕ)} : Set ℕ)))
  obtain ⟨m, hm, hnear⟩ := (hk.and_eventually (Metric.tendsto_nhds.mp ht gap gap_pos)).exists
  rw [Real.dist_eq] at hnear
  exact hm.1.not_gt hnear

def uniform (s : ℕ → Finset ℕ) : Laws := fun m i => empiricalLaw (s m) (i.count m)

theorem uniform_common {s : ℕ → Finset ℕ}
    (hg : Tendsto (fun m => (s m).card) atTop atTop) : CommonWeights s (uniform s) := by
  filter_upwards [(tendsto_atTop.1 hg) 1] with m hm
  have hn := Finset.card_pos.mp hm
  refine ⟨_, uniform_weights hn, ?_⟩
  intro i
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro k
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [uniform, empiricalLaw_singleton hn, weightedLaw_real]
  classical
  simp only [eventMass, Set.mem_singleton_iff, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- In a uniform sample the same fixed window has Pearson statistic at least
4Nδ² infinitely often. No assertion that this window always maximizes the
error is needed. -/
theorem uniform_failure {s : ℕ → Finset ℕ} (hs : ∀ m, s m ⊆ block m)
    (hg : Tendsto (fun m => (s m).card) atTop atTop) :
    ∃ (i : Probe) (k : Fin 3), Failure (uniform s) i k ∧
      ∃ᶠ m in atTop, Miss (uniform s) i k m ∧
        ((s m).card : ℝ) * (4 * gap ^ 2) ≤ statistic (s m) m i := by
  obtain ⟨i,k,h⟩ := weighted_failure hs (uniform_common hg)
  refine ⟨i,k,h,?_⟩
  apply (h.often.and_eventually ((tendsto_atTop.1 hg) 1)).mono
  rintro m ⟨hm,hcard⟩
  have hn := Finset.card_pos.mp hcard
  have hd := hm.2
  rw [Probe.target, grouped_tv] at hd
  have he : cells (uniform s m i) = proportions (s m) (i.count m) := by
    simp only [uniform, cells, empiricalLaw_singleton hn, proportions]
  rw [he] at hd
  change gap ≤ (proportions (s m) (i.count m)).dist (model i.level) at hd
  have hr := (probes_admissible hs hg i).1.positive_rate
  refine ⟨hm, le_trans ?_ (pearson_lower _ _ _ (positive_model hr))⟩
  have hpos := gap_pos.le
  gcongr

/-- A grouped counterexample using real endpoints and uniform sampling of
all the primes in the block. The same chosen window is used at every stage. -/
theorem full_grouped_counterexample :
    ∃ i : Probe,
      GilliesAdmissible block (fun m => (endpoint i.lower m : ℝ))
        (fun m => (endpoint i.upper m : ℝ)) i.level ∧
      (∀ᶠ m in atTop, ∀ p ∈ block m, 2 * p ≤ endpoint i.upper m) ∧
      (∀ t : ℕ, ∀ᶠ m in atTop, ∀ p ∈ block m, t < p) ∧
      ¬ Tendsto (fun m => group (empiricalLaw (block m)
        (realCount (endpoint i.lower m) (endpoint i.upper m)))) atTop
        (𝓝 (group (poissonMeasure i.level).toProbabilityMeasure)) := by
  have hg : Tendsto (fun m => (block m).card) atTop atTop :=
    block_card_tendsto (by decide) (by decide) (by decide)
  have hs : ∀ m, block m ⊆ block m := fun m => Finset.Subset.refl _
  obtain ⟨i, k, h⟩ := weighted_failure hs (uniform_common hg)
  obtain ⟨ha, hl, hp⟩ := probes_admissible hs hg i
  refine ⟨i, ha.toGillies (fun m => by unfold endpoint; positivity), ?_, hp, ?_⟩
  · filter_upwards [hl, ha.windows] with m hm hw
    exact fun p hmem => (hm p hmem).trans (hw p hmem).2.2.1.le
  · have he (m : ℕ) :
        realCount (endpoint i.lower m) (endpoint i.upper m) = i.count m := by
      funext p
      exact realCount_natCast _ _ _
    simp only [he]
    exact h.not_weak

/-! ## The size and proportion of every fixed reduced class -/

/-- All primes in (72m,75m] in the residue class a modulo q. -/
def sample (q a m : ℕ) := (block m).filter (fun p => p ≡ a [MOD q])

theorem sample_subset (q a m : ℕ) : sample q a m ⊆ block m := Finset.filter_subset _ _

private def cumulative (q a x : ℕ) :=
  (Finset.Ioc 0 x).filter (fun p => p.Prime ∧ p ≡ a [MOD q])

private theorem mem_cumulative {q a x p : ℕ} : p ∈ cumulative q a x ↔
    p ≤ x ∧ p.Prime ∧ p ≡ a [MOD q] := by
  rw [cumulative, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.pos, h.1⟩, h.2⟩⟩

private theorem sample_card_eq (q a m : ℕ) : ((sample q a m).card : ℝ) =
    ((cumulative q a (75 * m)).card : ℝ) - (cumulative q a (72 * m)).card := by
  have he : sample q a m = cumulative q a (75 * m) \ cumulative q a (72 * m) := by
    ext p
    rw [sample, Finset.mem_filter, block, primeBlock, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_sdiff, mem_cumulative, mem_cumulative]
    constructor
    · rintro ⟨⟨⟨hl,hu⟩,hP⟩,hr⟩
      exact ⟨⟨hu,hP,hr⟩, fun h => (not_le_of_gt hl) h.1⟩
    · rintro ⟨⟨hu,hP,hr⟩,h⟩
      have hl := lt_of_not_ge (fun hl => h ⟨hl,hP,hr⟩)
      exact ⟨⟨⟨hl,hu⟩,hP⟩,hr⟩
  have hs : cumulative q a (72 * m) ⊆ cumulative q a (75 * m) := by
    intro p hp
    obtain ⟨hu,hP,hr⟩ := mem_cumulative.mp hp
    exact mem_cumulative.mpr ⟨by omega,hP,hr⟩
  rw [he, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]

variable {q a : ℕ} [NeZero q]

private theorem scaled_pnt (ha : a.Coprime q) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => (cumulative q a (d * m)).card * log m / m)
      atTop (𝓝 ((d : ℝ) * (q.totient : ℝ)⁻¹)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht : Tendsto (fun m : ℕ => d * m) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun m =>
      show m ≤ d * m by simpa using Nat.mul_le_mul_right m hd) tendsto_id
  have hp : Tendsto (fun x : ℕ => (cumulative q a x).card * log x / x)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
    simpa only [Function.comp_def, Nat.floor_natCast, cumulative] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun m : ℕ => log ((d : ℝ) * m) / log m) atTop (𝓝 1) := by
    have H := ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (log d)).add_const 1
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hx : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
    simp only [Function.comp_def, Real.log_mul hd'.ne' (zero_lt_one.trans hx).ne',
      add_div, div_self (Real.log_pos hx).ne']
  have H := ((hp.comp ht).const_mul (d : ℝ)).div hr one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hx : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx' := Real.log_pos hx
  have hdx := Real.log_pos (show 1 < (d : ℝ) * m by nlinarith)
  have hx0 := zero_lt_one.trans hx
  simp only [Function.comp_def, Pi.div_apply, Nat.cast_mul]
  field_simp

theorem sample_scaled (ha : a.Coprime q) :
    Tendsto (fun m : ℕ => (sample q a m).card * log m / m)
      atTop (𝓝 (3 * (q.totient : ℝ)⁻¹)) := by
  have h := (scaled_pnt ha (d := 75) (by decide)).sub (scaled_pnt ha (d := 72) (by decide))
  simp only [Nat.cast_ofNat, ← sub_mul, show (75:ℝ) - 72 = 3 by norm_num] at h
  simpa only [sample_card_eq, sub_mul, sub_div] using h

theorem block_scaled : Tendsto (fun m : ℕ => (block m).card * log m / m) atTop (𝓝 3) := by
  have he (m : ℕ) : sample 1 1 m = block m :=
    Finset.filter_true_of_mem (fun _ _ => Nat.modEq_one)
  simpa only [he, Nat.totient_one, Nat.cast_one, inv_one, mul_one] using
    sample_scaled (q := 1) (a := 1) (by decide)

/-- Every fixed reduced class occupies its expected positive proportion. -/
theorem proportion_limit (ha : a.Coprime q) :
    Tendsto (fun m : ℕ => ((sample q a m).card : ℝ) / (block m).card)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have H := (sample_scaled ha).div block_scaled (by norm_num)
  rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hx : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (zero_lt_one.trans hx).ne',
    mul_div_mul_right _ _ (Real.log_pos hx).ne']

theorem sample_grows (ha : a.Coprime q) :
    Tendsto (fun m => (sample q a m).card) atTop atTop := by
  have hg := block_card_tendsto (c := 72) (d := 75) (offset := 1)
    (by decide) (by decide) (by decide)
  have hr : Tendsto (fun m => ((block m).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine ((proportion_limit ha).pos_mul_atTop (inv_pos.mpr hφ) hr).congr' ?_
  filter_upwards [(tendsto_atTop.1 hg) 1] with m hm
  have hn : (0 : ℝ) < (block m).card := Nat.cast_pos.mpr hm
  exact div_mul_cancel₀ _ hn.ne'

theorem residue_pearson (ha : a.Coprime q) :
    Tendsto (fun m => largest (sample q a m) m) atTop atTop :=
  subsample_pearson (sample_subset q a) (sample_grows ha)

/-- For every fixed reduced residue class the lower bound has scale m/log m
and explicit leading coefficient 12δ²/φ(q). -/
theorem scaled_pearson (ha : a.Coprime q) {c : ℝ} (hc : c < 12 * gap ^ 2 / q.totient) :
    ∀ᶠ m in atTop, c < largest (sample q a m) m * log m / m := by
  have H := (sample_scaled ha).mul_const (4 * gap ^ 2)
  rw [show 3 * (q.totient : ℝ)⁻¹ * (4 * gap ^ 2) = 12 * gap ^ 2 / q.totient by
    rw [div_eq_mul_inv]
    ring] at H
  filter_upwards [H.eventually_const_lt hc, (tendsto_atTop.1 (sample_grows ha)) 1,
    eventually_ge_atTop 2] with m h hm h₂
  have hx : 1 < (m : ℝ) := Nat.one_lt_cast.mpr h₂
  have hlog := Real.log_pos hx
  have hmax := finite_max_pearson (m := m) (by omega) (sample_subset q a m)
    (Finset.card_pos.mp hm)
  refine h.trans_le ?_
  calc
    _ = ((sample q a m).card * (4 * gap ^ 2)) * log m / m := by ring
    _ ≤ _ := by gcongr

theorem residue_failure (ha : a.Coprime q) :
    ∃ (i : Probe) (k : Fin 3), Failure (uniform (sample q a)) i k ∧
      ∃ᶠ m in atTop, Miss (uniform (sample q a)) i k m ∧
        ((sample q a m).card : ℝ) * (4 * gap ^ 2) ≤ statistic (sample q a m) m i :=
  uniform_failure (sample_subset q a) (sample_grows ha)

/-- Both odd classes modulo four have proportion one half. Within each one
the maximum Pearson statistic diverges, and a single fixed window and single
fixed cell witness failure of the grouped law infinitely often. -/
theorem odd_classes {r : ℕ} (hr : r = 1 ∨ r = 3) :
    Tendsto (fun m : ℕ => ((sample 4 r m).card : ℝ) / (block m).card) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun m => (sample 4 r m).card) atTop atTop ∧
    Tendsto (fun m => largest (sample 4 r m) m) atTop atTop ∧
    (∀ c : ℝ, c < 6 * gap ^ 2 →
      ∀ᶠ m in atTop, c < largest (sample 4 r m) m * log m / m) ∧
    ∃ (i : Probe) (k : Fin 3), Failure (uniform (sample 4 r)) i k ∧
      ∃ᶠ m in atTop, Miss (uniform (sample 4 r)) i k m ∧
        ((sample 4 r m).card : ℝ) * (4 * gap ^ 2) ≤ statistic (sample 4 r m) m i := by
  have hc : r.Coprime 4 := by rcases hr with rfl | rfl <;> decide
  have hφ : Nat.totient 4 = 2 := by decide
  refine ⟨?_, sample_grows hc, residue_pearson hc, ?_, residue_failure hc⟩
  · simpa only [hφ, Nat.cast_ofNat, one_div] using proportion_limit hc
  · intro c h
    apply scaled_pearson hc
    rw [hφ, Nat.cast_ofNat]
    linarith

end
end PrimeFactorWindows.Residues
