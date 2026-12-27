module

public import Gillies.Jump

@[expose] public section

/-!
# Relative probability errors and absolute convergence for the jumping endpoints

The relative error lower bound is unchanged for the probabilities of exactly one
and of at least one divisor. Nonetheless the counts and the proposed mixture
become concentrated at zero. For the arithmetic counts the proof uses the prime
number theorem in fixed progressions and divergence of the prime reciprocal sum.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (log exp)
open scoped Topology

namespace PrimeFactorWindows.Jump

noncomputable section

/-! ## Fixed congruences among the prime exponents -/

def congruenceCount (m : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, if m ∣ 2 * p + 1 then (1 : ℝ) else 0

theorem divisor_modEq {m p a : ℕ} (hm : m = 2 * a + 1) :
    m ∣ 2 * p + 1 ↔ p ≡ a [MOD m] := by
  have hma : 2 * a + 1 ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (by rw [hm])
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    have hc : Nat.Coprime m 2 := Nat.coprime_two_right.mpr ⟨a, hm⟩
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h.trans hma.symm))
  · intro h
    exact ((h.mul_left 2).add_right 1).trans hma

theorem congruence_PNT {m : ℕ} (hm : Odd m) :
    Tendsto (fun x => congruenceCount m x * log x / x) atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  obtain ⟨a, ha⟩ := hm
  let _ : NeZero m := ⟨by omega⟩
  have hcop : Nat.Coprime a m := by
    rw [ha, Nat.coprime_mul_right_add_right]
    simp
  refine (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hcop).congr ?_
  intro x
  simp only [congruenceCount, Nat.primesLE_eq_filter_Ioc_zero, divisor_modEq ha,
    Finset.sum_boole, Finset.filter_filter]

theorem congruence_scaled {m : ℕ} (hm : Odd m) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℕ => congruenceCount m (r * u) * log u / u)
      atTop (𝓝 (r * (m.totient : ℝ)⁻¹)) := by
  have hu : Tendsto (fun u : ℕ => r * (u : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun u : ℕ => r * u / (u : ℝ)) atTop (𝓝 r) := by
    refine ratio_of_bounded_diff tendsto_id (C := 0) ?_
    exact Eventually.of_forall fun _ => by simp
  have hl := log_ratio_limit hr tendsto_id hratio
  have H := (((congruence_PNT hm).comp hu).const_mul r).div hl one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hu.eventually_gt_atTop 1] with u hu hur
  have hu' := Real.log_pos (show 1 < (u : ℝ) by exact_mod_cast (show 1 < u by omega))
  have hur' := Real.log_pos hur
  simp only [Function.comp_def, Pi.div_apply, id_eq]
  field_simp

def sieveCount (r : ℝ) (u m : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ p ∈ sample r u,
    if m ∣ 2 * p + 1 ∧ ∀ q ∈ s, ¬ q ∣ 2 * p + 1 then (1 : ℝ) else 0

def proportion (s : Finset ℕ) : ℝ :=
  ∏ q ∈ s, (1 - (q.totient : ℝ)⁻¹)

theorem sieve_empty {r : ℝ} (hr : 1 < r) (u m : ℕ) :
    sieveCount r u m ∅ = congruenceCount m (r * u) - congruenceCount m u := by
  have hru : (u : ℝ) ≤ r * u := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
  have hsub : Nat.primesLE u ⊆ Nat.primesLE ⌊r * u⌋₊ :=
    Nat.primesLE_mono (Nat.le_floor hru)
  simp only [sieveCount, sample, Finset.notMem_empty, false_implies, implies_true, and_true,
    Finset.sum_sdiff_eq_sub hsub, congruenceCount, Nat.floor_natCast]

theorem sieve_insert (r : ℝ) (u : ℕ) {m q : ℕ} (hc : Nat.Coprime m q) (s : Finset ℕ) :
    sieveCount r u m (insert q s) = sieveCount r u m s - sieveCount r u (m * q) s := by
  unfold sieveCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hd : m * q ∣ 2 * p + 1 ↔ m ∣ 2 * p + 1 ∧ q ∣ 2 * p + 1 :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [Finset.forall_mem_insert, hd]
  split_ifs <;> first | norm_num; done | tauto

theorem sieve_limit {r : ℝ} (hr : 1 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q) {m : ℕ} (hm : Odd m)
    (hc : ∀ q ∈ s, Nat.Coprime m q) :
    Tendsto (fun u : ℕ => sieveCount r u m s * log u / u)
      atTop (𝓝 ((r - 1) * (m.totient : ℝ)⁻¹ * proportion s)) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have H := (congruence_scaled hm (zero_lt_one.trans hr)).sub
      (congruence_scaled hm (r := 1) one_pos)
    simpa only [sieve_empty hr, sub_mul, sub_div, proportion, Finset.prod_empty, mul_one, one_mul]
      using H
  | @insert q s hq ih =>
    rw [Finset.forall_mem_insert] at hs hc
    have H₀ := ih hs.2 hm hc.2
    have hc' : ∀ t ∈ s, Nat.Coprime (m * q) t := by
      intro t ht
      refine Nat.coprime_mul_iff_left.mpr ⟨hc.2 t ht,
        (Nat.coprime_primes hs.1.1 (hs.2 t ht).1).mpr ?_⟩
      exact fun he => hq (he.symm ▸ ht)
    have H₁ := ih hs.2 (hm.mul hs.1.2) hc'
    have H := H₀.sub H₁
    rw [Nat.totient_mul hc.1, Nat.cast_mul, mul_inv] at H
    convert H using 1
    · ext u
      rw [sieve_insert r u hc.1, sub_mul, sub_div]
    · unfold proportion
      rw [Finset.prod_insert hq]
      congr 1
      ring

theorem sieve_proportion {r : ℝ} (hr : 1 < r) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q) :
    Tendsto (fun u => sieveCount r u 1 s / (sample r u).card) atTop (𝓝 (proportion s)) := by
  have H := sieve_limit hr s hs (m := 1) odd_one (by simp)
  have D := sieve_limit hr ∅ (by simp) (m := 1) odd_one (by simp)
  have he (u : ℕ) : sieveCount r u 1 ∅ = (sample r u).card := by simp [sieveCount]
  simp only [he, Nat.totient_one, Nat.cast_one, inv_one, mul_one] at H D
  simp only [proportion, Finset.prod_empty, mul_one] at D
  have hr' := (sub_pos.mpr hr).ne'
  have ht := H.div D hr'
  rw [mul_div_cancel_left₀ _ hr'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with u hu
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hlog := Real.log_pos (show 1 < (u : ℝ) by exact_mod_cast (show 1 < u by omega))
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hu0.ne', mul_div_mul_right _ _ hlog.ne']

theorem small_proportion (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ Odd q) ∧ proportion s < ε := by
  let f := {p : ℕ | Nat.Prime p}.indicator (fun n => (1 : ℝ) / n)
  have hf : ∀ n, 0 ≤ f n := by
    intro n
    simp only [f, Set.indicator_apply]
    split <;> positivity
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop atTop := by
    by_contra hn
    exact not_summable_one_div_on_primes
      ((summable_iff_not_tendsto_nat_atTop_of_nonneg hf).mpr hn)
  obtain ⟨n, hn, hsum⟩ := ((eventually_gt_atTop 2).and
    (ht.eventually_gt_atTop (1 / 2 - log ε))).exists
  let t := (Finset.range n).filter Nat.Prime
  let s := t.erase 2
  have hs : ∀ q ∈ s, q.Prime ∧ Odd q := by
    intro q hq
    obtain ⟨hne, htq⟩ := Finset.mem_erase.mp hq
    have hP := (Finset.mem_filter.mp htq).2
    exact ⟨hP, hP.odd_of_ne_two hne⟩
  have htwo : 2 ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, Nat.prime_two⟩
  have he : ∑ i ∈ Finset.range n, f i = ∑ q ∈ t, (1 : ℝ) / q := by
    simp only [f, t, Finset.sum_filter, Set.indicator_apply, Set.mem_ofPred_eq]
  have hlarge : (∑ q ∈ s, -(1 / (q : ℝ))) < log ε := by
    rw [Finset.sum_neg_distrib]
    dsimp [s]
    rw [Finset.sum_erase_eq_sub htwo, ← he]
    norm_num
    linarith
  refine ⟨s, hs, ?_⟩
  calc
    proportion s ≤ ∏ q ∈ s, exp (-(1 / (q : ℝ))) := by
      apply Finset.prod_le_prod₀
      · intro q hq
        have hφ := Nat.totient_pos.mpr (hs q hq).1.pos
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hφ))
      · intro q hq
        have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr (hs q hq).1.pos
        have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (hs q hq).1.pos)
        have hle := (inv_le_inv₀ hp hφ).mpr (Nat.cast_le.mpr (Nat.totient_le q))
        rw [one_div]
        linarith [Real.add_one_le_exp (-(q : ℝ)⁻¹)]
    _ = exp (∑ q ∈ s, -(1 / (q : ℝ))) := (Real.exp_sum _ _).symm
    _ < ε := (Real.exp_lt_exp.mpr hlarge).trans_eq (Real.exp_log hε)

theorem observed_le_sieve {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime ∧ Odd q) {u : ℕ}
    (hu : 2 ≤ u) (hsu : s.sup id ≤ u) : observed r u ≤ sieveCount r u 1 s := by
  rw [observed_eq hr hr3 hu]
  apply Finset.sum_le_sum
  intro p hp
  have hlo := ((mem_sample hr).mp hp).2.1
  unfold Small.indicator
  split_ifs with h h' <;> norm_num
  exfalso
  apply h'
  refine ⟨one_dvd _, ?_⟩
  intro q hq hd
  have hq1 := (hs q hq).1.one_lt
  have hsmall : q ≤ u := (Finset.le_sup (f := id) hq).trans hsu
  have := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors h)).mp hd
  omega

/-- The probability that the observed count is nonzero tends to zero. -/
theorem actualMean_vanishes {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (actualMean r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs, hsε⟩ := small_proportion ε hε
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (s.sup id),
    (sieve_proportion hr s hs).eventually (gt_mem_nhds hsε)] with u hu hsu h
  have hn : 0 ≤ actualMean r u := by unfold actualMean observed; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (div_le_div_of_nonneg_right (observed_le_sieve hr hr3 hs hu hsu)
    (Nat.cast_nonneg _)).trans_lt h

/-! ## The empirical law and its Poisson mixture -/

def observedLaw (r : ℝ) (u : ℕ) : ProbabilityMeasure ℕ :=
  empiricalLaw (sample r u) (realCount (Real.sqrt u) (upper r u))

def parameter (r : ℝ) (u p : ℕ) : NNReal :=
  (gilliesMean p (Real.sqrt u) (upper r u)).toNNReal

def mixture (r : ℝ) (u : ℕ) : ProbabilityMeasure ℕ :=
  if hs : (sample r u).Nonempty then
    ⟨((sample r u).card : ENNReal)⁻¹ • (∑ p ∈ sample r u, poissonMeasure (parameter r u p)), by
      constructor
      have hn : ((sample r u).card : ENNReal) ≠ 0 :=
        by exact_mod_cast (Finset.card_pos.mpr hs).ne'
      rw [smul_apply, smul_eq_mul, sum_apply]
      simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)⟩
  else (Measure.dirac 0).toProbabilityMeasure

theorem mixture_real {r : ℝ} {u : ℕ} (hs : (sample r u).Nonempty) (E : Set ℕ) :
    (mixture r u : Measure ℕ).real E =
      (∑ p ∈ sample r u, (poissonMeasure (parameter r u p)).real E) / (sample r u).card := by
  erw [mixture, dite_eq_left hs]
  change (((sample r u).card : ENNReal)⁻¹ •
    (∑ p ∈ sample r u, poissonMeasure (parameter r u p))).real E = _
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    measureReal_def, sum_apply, ENNReal.toReal_sum (by intros; finiteness),
    div_eq_mul_inv, mul_comm]
  rfl

theorem observed_one {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 2 ≤ u)
    (hs : (sample r u).Nonempty) :
    (observedLaw r u : Measure ℕ).real {1} = actualMean r u := by
  rw [observedLaw, empiricalLaw_singleton hs, actualMean, observed_eq hr hr3 hu,
    ← Finset.sum_boole]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  rw [indicator_eq_count hr hu hp (B := upper r u) (.inr ⟨_, rfl, hl⟩) hh]
  unfold Small.indicator
  split <;> simp

theorem observed_nonzero {r : ℝ} (hr : 1 < r) (hr3 : r < 3) {u : ℕ} (hu : 2 ≤ u)
    (hs : (sample r u).Nonempty) :
    (observedLaw r u : Measure ℕ).real {0}ᶜ = actualMean r u := by
  have hn : (0 : ℝ) < (sample r u).card := by exact_mod_cast Finset.card_pos.mpr hs
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), observedLaw,
    empiricalLaw_singleton hs, actualMean, observed_eq hr hr3 hu, ← Finset.sum_boole,
    one_sub_div hn.ne']
  congr 1
  have he : ((sample r u).card : ℝ) = ∑ _p ∈ sample r u, (1 : ℝ) := by simp
  rw [he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hl, hh⟩ := upper_bounds hr hr3 (show 1 ≤ u by omega)
  rw [indicator_eq_count hr hu hp (B := upper r u) (.inr ⟨_, rfl, hl⟩) hh]
  unfold Small.indicator
  split <;> simp

/-- Either tested event has probability between (1-δ)λ and λ for 0 ≤ λ ≤ δ. -/
theorem poisson_bounds {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) {x δ : ℝ}
    (hx : 0 ≤ x) (hδ : x ≤ δ) :
    (1 - δ) * x ≤ (poissonMeasure x.toNNReal).real E ∧
      (poissonMeasure x.toNNReal).real E ≤ x := by
  have he : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hl := Real.one_sub_le_exp_neg x
  have hlow : (1 - δ) * x ≤ exp (-x) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx
  rcases hE with rfl | rfl
  · rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hx]
    norm_num
    exact ⟨hlow, by nlinarith⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
      poissonMeasure_real_singleton, Real.coe_toNNReal _ hx]
    norm_num
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
    constructor <;> linarith

theorem mixture_bounds {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in atTop, (1 - δ) * predictedMean r u ≤ (mixture r u : Measure ℕ).real E ∧
      (mixture r u : Measure ℕ).real E ≤ predictedMean r u := by
  filter_upwards [means_vanish hr hr3 δ hδ, (sample_grows hr).eventually_gt_atTop 0]
    with u hu hs
  rw [mixture_real (Finset.card_pos.mp hs)]
  unfold predictedMean predicted prediction
  rw [← mul_div_assoc, Finset.mul_sum]
  have h := fun p hp => poisson_bounds hE (hu p hp).1.le (hu p hp).2.le
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p hp => (h p hp).1))
      (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p hp => (h p hp).2))
      (Nat.cast_nonneg _)⟩

theorem predictedMean_eventually_pos {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    ∀ᶠ u in atTop, 0 < predictedMean r u := by
  filter_upwards [(predicted_grows hr hr3).eventually_gt_atTop 0,
    (sample_grows hr).eventually_gt_atTop 0] with u hu hs
  exact div_pos hu (Nat.cast_pos.mpr hs)

theorem predictedMean_vanishes {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (predictedMean r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [means_vanish hr hr3 ε hε, predictedMean_eventually_pos hr hr3,
    (sample_grows hr).eventually_gt_atTop 0] with u hu hpos hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos, predictedMean, div_lt_iff₀ (Nat.cast_pos.mpr hs)]
  calc
    _ < ∑ _p ∈ sample r u, ε :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hs) fun p hp => (hu p hp).2
    _ = _ := by simp [mul_comm]

theorem mixture_ratio {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) :
    Tendsto (fun u => (mixture r u : Measure ℕ).real E / predictedMean r u) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [mixture_bounds hr hr3 hE (show 0 < ε / 2 by positivity),
    predictedMean_eventually_pos hr hr3] with u h hp
  obtain ⟨hl, hh⟩ := h
  have ha := (le_div_iff₀ hp).mpr hl
  have hb := (div_le_one hp).mpr hh
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem observed_event {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) :
    ∀ᶠ u in atTop, (observedLaw r u : Measure ℕ).real E = actualMean r u := by
  filter_upwards [eventually_ge_atTop 2, (sample_grows hr).eventually_gt_atTop 0] with u hu hs
  rcases hE with rfl | rfl
  · exact observed_one hr hr3 hu (Finset.card_pos.mp hs)
  · exact observed_nonzero hr hr3 hu (Finset.card_pos.mp hs)

/-- The same relative error obstruction as for the mean holds at one
and on the complement of zero. -/
theorem relative_event_frequently {r : ℝ} (hr : 1 < r) (hr3 : r < 3)
    {E : Set ℕ} (hE : E = {1} ∨ E = {0}ᶜ) {ε : ℝ} (hε : ε < bound r) :
    ∃ᶠ u in atTop, ε <
      |(observedLaw r u : Measure ℕ).real E / (mixture r u : Measure ℕ).real E - 1| := by
  by_contra hn
  have he := (not_frequently.mp hn).mono (fun u h => le_of_not_gt h)
  let t (u : ℕ) := (mixture r u : Measure ℕ).real E
  let f (u : ℕ) := t u / predictedMean r u
  have ht : Tendsto f atTop (𝓝 1) := mixture_ratio hr hr3 hE
  have hb : Tendsto (fun u => ε * |f u| + |f u - 1|) atTop (𝓝 ε) := by
    simpa only [abs_one, mul_one, sub_self, abs_zero, add_zero] using
      (ht.abs.const_mul ε).add ((ht.sub_const 1).abs)
  obtain ⟨v, hεv, hv⟩ := exists_between hε
  apply relative_error_frequently hr hr3 hv
  filter_upwards [he, observed_event hr hr3 hE, ht.eventually_const_lt zero_lt_one,
    hb.eventually (gt_mem_nhds hεv)] with u he' hobs hf hsmall
  rw [hobs] at he'
  have hne : t u ≠ 0 := by
    intro hz
    simp [f, hz] at hf
  have hid : actualMean r u / predictedMean r u - 1 =
      (actualMean r u / t u - 1) * f u + (f u - 1) := by
    unfold f
    rw [sub_mul, one_mul, div_mul_div_cancel₀ hne]
    ring
  unfold relativeError
  rw [hid]
  apply not_lt.mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add_left (mul_le_mul_of_nonneg_right he' (abs_nonneg _)) _).trans hsmall.le

/-! ## Convergence in total variation -/

theorem tv_le_off_zero (P Q : ProbabilityMeasure ℕ) :
    totalVariation P Q ≤ (P : Measure ℕ).real {0}ᶜ + (Q : Measure ℕ).real {0}ᶜ := by
  have H (E : Set ℕ) (hE : 0 ∉ E) :
      |(P : Measure ℕ).real E - (Q : Measure ℕ).real E| ≤
        (P : Measure ℕ).real {0}ᶜ + (Q : Measure ℕ).real {0}ᶜ := by
    have hs : E ⊆ ({0} : Set ℕ)ᶜ := by
      intro n hn he
      exact hE ((Set.mem_singleton_iff.mp he) ▸ hn)
    have hP := measureReal_mono (μ := (P : Measure ℕ)) hs
    have hQ := measureReal_mono (μ := (Q : Measure ℕ)) hs
    have hP0 : 0 ≤ (P : Measure ℕ).real E := measureReal_nonneg
    have hQ0 : 0 ≤ (Q : Measure ℕ).real E := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  by_cases h : 0 ∈ E
  · have hc := H (Eᶜ) (by simpa using h)
    rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
        probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
        sub_sub_sub_cancel_left, abs_sub_comm] at hc
    exact hc
  · exact H E h

theorem tv_tends_zero {P Q : ℕ → ProbabilityMeasure ℕ}
    (hP : Tendsto (fun u => (P u : Measure ℕ).real {0}ᶜ) atTop (𝓝 0))
    (hQ : Tendsto (fun u => (Q u : Measure ℕ).real {0}ᶜ) atTop (𝓝 0)) :
    Tendsto (fun u => totalVariation (P u) (Q u)) atTop (𝓝 0) := by
  have H := hP.add hQ
  rw [zero_add] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
  · intro u
    apply Real.sSup_nonneg
    rintro _ ⟨E, rfl⟩
    exact abs_nonneg _
  · exact fun u => tv_le_off_zero _ _

def zeroLaw : ProbabilityMeasure ℕ := (Measure.dirac 0).toProbabilityMeasure

/-- Both laws concentrate at zero, even though relative accuracy fails. -/
theorem absolute_convergence {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun u => totalVariation (observedLaw r u) zeroLaw) atTop (𝓝 0) ∧
    Tendsto (fun u => totalVariation (mixture r u) zeroLaw) atTop (𝓝 0) ∧
    Tendsto (fun u => totalVariation (observedLaw r u) (mixture r u)) atTop (𝓝 0) := by
  have hobs : Tendsto (fun u => (observedLaw r u : Measure ℕ).real {0}ᶜ) atTop (𝓝 0) :=
    (actualMean_vanishes hr hr3).congr' (EventuallyEq.symm (observed_event hr hr3 (.inr rfl)))
  have hmix : Tendsto (fun u => (mixture r u : Measure ℕ).real {0}ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (predictedMean_vanishes hr hr3)
    · exact Eventually.of_forall fun _ => measureReal_nonneg
    · exact (mixture_bounds hr hr3 (.inr rfl) one_pos).mono fun _ h => h.2
  have hzero : Tendsto (fun _u : ℕ => (zeroLaw : Measure ℕ).real {0}ᶜ) atTop (𝓝 0) := by
    simp [zeroLaw, measureReal_def]
  exact ⟨tv_tends_zero hobs hzero, tv_tends_zero hmix hzero, tv_tends_zero hobs hmix⟩

end
end PrimeFactorWindows.Jump
