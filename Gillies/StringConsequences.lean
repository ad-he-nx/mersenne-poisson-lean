module

public import Gillies.ManyStrings
public import Gillies.Subblocks

@[expose] public section

/-!
# Simultaneous assertions for strings and the polynomial block obstruction

All strings use the same endpoints at each scale. The staircase of lengths
is fixed before choosing the starts or the weights.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (log exp)
open scoped Topology

noncomputable section

namespace PrimeFactorWindows.ManyStrings

open Strings

/-- Starting scales for the staircase. A spare factor of two ensures
the number of possible starts grows even at the full cap. -/
def startScale : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun n x => max (x + 1)
    (eventually_atTop.mp (lengthCap_growth.eventually_ge_atTop (2 * (n+1)))).choose

theorem startScale_succ (n : ℕ) : startScale (n + 1) = max (startScale n + 1)
    (eventually_atTop.mp (lengthCap_growth.eventually_ge_atTop (2 * (n+1)))).choose := rfl

theorem startScale_strict : StrictMono startScale := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [startScale_succ]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem startScale_spec {n X : ℕ} (h : startScale n ≤ X) : 2 * n ≤ lengthCap X := by
  cases n with
  | zero => simp
  | succ n =>
    rw [startScale_succ] at h
    exact (eventually_atTop.mp (lengthCap_growth.eventually_ge_atTop (2 * (n+1)))
      ).choose_spec X (le_of_max_le_right h)

/-- The selected length stays at n from startScale n until the next scale. -/
def staircase (X : ℕ) := Nat.findGreatest (fun n => startScale n ≤ X) X

theorem le_staircase {n X : ℕ} : n ≤ staircase X ↔ startScale n ≤ X := by
  constructor
  · intro hn
    have hz : startScale 0 ≤ X := Nat.zero_le _
    exact (startScale_strict.monotone hn).trans
      (Nat.findGreatest_spec (P := fun k => startScale k ≤ X) (Nat.zero_le X) hz)
  · intro hn
    exact Nat.le_findGreatest (le_trans (startScale_strict.id_le n) hn) hn

theorem staircase_eq {n X : ℕ} :
    staircase X = n ↔ startScale n ≤ X ∧ X < startScale (n + 1) := by
  rw [← le_staircase, ← not_le, ← le_staircase]
  omega

theorem staircase_mono : Monotone staircase := by
  intro X Y h
  exact le_staircase.mpr ((le_staircase.mp le_rfl).trans h)

theorem staircase_grows : Tendsto staircase atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (startScale n)).mono fun _ h =>
    le_staircase.mpr h

theorem staircase_bound (X : ℕ) : 2 * staircase X ≤ lengthCap X :=
  startScale_spec (le_staircase.mp le_rfl)

theorem starts_many {n X : ℕ} (hn : 2 ≤ n) (hu : n ≤ staircase X) :
    n ≤ (starts n X).card := by
  have hh : 2 * n ≤ lengthCap X := (Nat.mul_le_mul_left 2 hu).trans (staircase_bound X)
  obtain ⟨r, hr⟩ := (rich_of_le_lengthCap (by omega : 2 ≤ 2 * n) hh).2
  have hc := Finset.card_le_card (run_subset hr.length hr.start)
  rw [run_card hr.length] at hc
  rw [starts_card]
  omega

/-- Success is simultaneous for every choice of starting position and
every normalized weighting on that run. -/
theorem successful_start {n X r : ℕ} (hn : 2 ≤ n) (hu : n ≤ lengthCap X)
    (hr : r ∈ zeroStarts n X) :
    EmptyRun n X r ∧
    ∀ w : ℕ → ℝ, Weights (run n r) w →
      (∑ p ∈ run n r, w p * gilliesMean p (A n X) (B n X)) = prediction n X ∧
      0 < prediction n X ∧ average (run n r) w (realCount (A n X) (B n X)) = 0 ∧
      |average (run n r) w (realCount (A n X) (B n X)) / prediction n X - 1| = 1 := by
  obtain ⟨_, h⟩ := (rich_of_le_lengthCap hn hu).2
  have H : EmptyRun n X r := ⟨hn, h.large, hr⟩
  refine ⟨H, fun w hw => ?_⟩
  obtain ⟨ha, hb, hc⟩ := H.relative_error hw
  exact ⟨ha, hb, Finset.sum_eq_zero fun p hp => by simp [H.zero p hp], hc⟩

theorem successful_sequence {m r : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hle : ∀ᶠ X in atTop, m X ≤ lengthCap X)
    (hr : ∀ᶠ X in atTop, r X ∈ zeroStarts (m X) X) :
    Asymptotics m id r := by
  apply asymptotics hm
  filter_upwards [hm.eventually_ge_atTop 2, hle, hr] with X hn hu h
  exact (successful_start hn hu h).1

/-- Uniform in *all* primes of the dyadic block, before choosing a string. -/
theorem block_windows {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hle : ∀ᶠ X in atTop, m X ≤ lengthCap X) (t ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ p ∈ block X,
      p.Prime ∧ 1 < A (m X) X ∧ 2 * (p : ℝ) ≤ A (m X) X ∧ A (m X) X < B (m X) X ∧
      B (m X) X < Real.sqrt (mersenne p) ∧ t < A (m X) X / (2 * p) ∧
      B (m X) X / A (m X) X = m X ∧ |log (B (m X) X) / log p - 1| < ε ∧
      log (B (m X) X) < ε * p ∧ gilliesMean p (A (m X) X) (B (m X) X) = prediction (m X) X ∧
      prediction (m X) X = log (1 + log (m X) / log (2 * m X * (X : ℝ))) ∧
      0 < prediction (m X) X ∧ prediction (m X) X < ε := by
  have hm' : Tendsto (fun X => (m X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have ht := hm'.const_div_atTop 3
  have hl : Tendsto (fun X : ℕ => log X / X) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := (ht.const_add 1).mul hl
  rw [mul_zero] at hz
  obtain ⟨r, hr⟩ := (all_scales hm hle).2
  filter_upwards [hr.strings, hr.mean_limit.eventually_lt_const hε, ht.eventually_lt_const hε,
    hz.eventually_lt_const hε,
    (hm'.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_gt_atTop t]
    with X h hmean hlog hsub hab p hp
  simp only [id_eq] at h
  obtain ⟨hP, hlo, hup⟩ := mem_block.mp hp
  have hx : 0 < (X : ℝ) := zero_lt_one.trans h.large.X_gt
  rw [← mul_div_assoc, div_lt_iff₀ hx] at hsub
  obtain ⟨h1, h2⟩ := log_comparison h.length h.large hlo.le hup
  refine ⟨hP, h.large.X_gt.trans (A_gt h.length h.large), A_lower h.length hup,
    A_lt_B h.length h.large, h.large.ceiling p hlo.le, hab.trans_le (far_above hP hup),
    ratio h.length h.large, ?_, ?_, common_mean h.length hup, prediction_eq h.length h.large,
    prediction_pos h.length h.large, hmean⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  · exact (log_B_le h.length h.large).trans_lt
      (hsub.trans (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlo) hε))

/-- The diagonal conclusion with all the quantifiers on starts, weights,
and choices of a sequence of successful runs made explicit. -/
structure Simultaneous (m : ℕ → ℕ) : Prop where
  starts_grow : Tendsto (fun X => (starts (m X) X).card) atTop atTop
  successes_grow : Tendsto (fun X => (zeroStarts (m X) X).card) atTop atTop
  density_one : Tendsto (fun X => zeroProportion (m X) X) atTop (𝓝 1)
  log_large : ∀ᶠ X in atTop, (m X : ℝ) ^ 2 ≤ log X
  common_ratio : Tendsto (fun X => B (m X) X / A (m X) X) atTop atTop
  windows : ∀ t ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ block X,
    p.Prime ∧ 1 < A (m X) X ∧ 2 * (p : ℝ) ≤ A (m X) X ∧ A (m X) X < B (m X) X ∧
    B (m X) X < Real.sqrt (mersenne p) ∧ t < A (m X) X / (2 * p) ∧
    B (m X) X / A (m X) X = m X ∧ |log (B (m X) X) / log p - 1| < ε ∧
    log (B (m X) X) < ε * p ∧ gilliesMean p (A (m X) X) (B (m X) X) = prediction (m X) X ∧
    prediction (m X) X = log (1 + log (m X) / log (2 * m X * (X : ℝ))) ∧
    0 < prediction (m X) X ∧ prediction (m X) X < ε
  mean_equiv : Tendsto (fun X => prediction (m X) X / (log (m X) / log X)) atTop (𝓝 1)
  mean_vanishes : Tendsto (fun X => prediction (m X) X) atTop (𝓝 0)
  total_vanishes : Tendsto (fun X => m X * prediction (m X) X) atTop (𝓝 0)
  all_starts : ∀ᶠ X in atTop, ∀ r ∈ zeroStarts (m X) X, EmptyRun (m X) X r ∧
    ∀ w : ℕ → ℝ, Weights (run (m X) r) w →
      (∑ p ∈ run (m X) r, w p * gilliesMean p (A (m X) X) (B (m X) X)) = prediction (m X) X ∧
      0 < prediction (m X) X ∧
      average (run (m X) r) w (realCount (A (m X) X) (B (m X) X)) = 0 ∧
      |average (run (m X) r) w (realCount (A (m X) X) (B (m X) X)) / prediction (m X) X - 1| = 1
  all_choices : ∀ r : ℕ → ℕ, (∀ᶠ X in atTop, r X ∈ zeroStarts (m X) X) → Asymptotics m id r

theorem simultaneous {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hle : ∀ᶠ X in atTop, m X ≤ staircase X) : Simultaneous m := by
  have hu : ∀ᶠ X in atTop, m X ≤ lengthCap X := by
    filter_upwards [hle] with X hh
    have := staircase_bound X
    omega
  obtain ⟨hden, r, hr⟩ := all_scales hm hu
  have hs : Tendsto (fun X => (starts (m X) X).card) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hm
    filter_upwards [hm.eventually_ge_atTop 2, hle] with X hn h
    exact starts_many hn h
  refine ⟨hs, ?_, hden, hr.strings.mono (fun _ h => h.large.log_ge), hr.ratio_growth,
    block_windows hm hu, hr.mean_equiv, hr.mean_limit, ?_, ?_, fun _ => successful_sequence hm hu⟩
  · apply tendsto_atTop.mpr
    intro k
    filter_upwards [hs.eventually_gt_atTop (2 * k),
      hden.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)] with X hc hh
    have hpos : (0 : ℝ) < (starts (m X) X).card := Nat.cast_pos.mpr (by omega)
    rw [zeroProportion, lt_div_iff₀ hpos] at hh
    have h' : (starts (m X) X).card < 2 * (zeroStarts (m X) X).card := by
      exact_mod_cast (show ((starts (m X) X).card : ℝ) < 2 * (zeroStarts (m X) X).card by
        linarith)
    omega
  · exact hr.total_limit.congr' (hr.strings.mono fun _ h => h.total)
  · filter_upwards [hm.eventually_ge_atTop 2, hu] with X hn h r h'
    exact successful_start hn h h'

/-- Theorem 5 at every scale. The staircase assumes every natural
length on a nonempty interval of scales, and every slower choice works. -/
theorem theorem_five_every_scale :
    StrictMono startScale ∧ Monotone staircase ∧ Tendsto staircase atTop atTop ∧
    (∀ n X, staircase X = n ↔ startScale n ≤ X ∧ X < startScale (n + 1)) ∧
    Simultaneous staircase ∧
    ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ᶠ X in atTop, m X ≤ staircase X) → Simultaneous m :=
  ⟨startScale_strict, staircase_mono, staircase_grows, fun _ _ => staircase_eq,
    simultaneous staircase_grows (Eventually.of_forall fun _ => le_rfl),
    fun _ => simultaneous⟩

end PrimeFactorWindows.ManyStrings

namespace PrimeFactorWindows.Strings

/-- Entire dyadic progression with a growing predicted total. The same
prediction and relative error apply to every probability weighting. -/
theorem larger_sample :
    ∃ X : ℕ → ℕ, Limits X (fun n => classBlock n (X n)) ∧
      (∀ n : ℕ, 2 ≤ n →
        modulus n < X n ∧ (n : ℝ)^2 ≤ log (X n) ∧ (residue n).Coprime (modulus n) ∧
        (log (X n))^2 ≤ ((classBlock n (X n)).card : ℝ) ∧
        1 / (1 + 3 / (n : ℝ)) * (log n * log (X n)) ≤
          predictedTotal n (X n) (classBlock n (X n)) ∧
        (∀ p ∈ classBlock n (X n), p.Prime ∧ X n < p ∧ p ≤ 2 * X n ∧
          p ≡ residue n [MOD modulus n] ∧ realCount (A n (X n)) (B n (X n)) p = 0) ∧
        ∀ w : ℕ → ℝ, Weights (classBlock n (X n)) w →
          (∑ p ∈ classBlock n (X n), w p * gilliesMean p (A n (X n)) (B n (X n))) =
            prediction n (X n) ∧ 0 < prediction n (X n) ∧
          |average (classBlock n (X n)) w (realCount (A n (X n)) (B n (X n))) /
            prediction n (X n) - 1| = 1) ∧
      Tendsto (fun n : ℕ => 1 / (1 + 3 / (n : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun n => predictedTotal n (X n) (classBlock n (X n))) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ classBlock n (X n), log (B n (X n)) < ε * p := by
  obtain ⟨X, hX, hb, ht⟩ := sample_size
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3
  refine ⟨X, hX, ?_, ?_, ht, ?_⟩
  · intro n hn
    have hs := hX.samples n hn
    refine ⟨hs.large.beyond, hs.large.log_ge, residue_coprime n, (hb n hn).1,
      (hb n hn).2, ?_, fun _ hw => hs.relative_error hn hw⟩
    intro p hp
    obtain ⟨hP, hl, hu, hr⟩ := mem_classBlock.mp hp
    exact ⟨hP, hl, hu, hr, hs.zero hn p hp⟩
  · simpa using (hz.const_add 1).inv₀ (by norm_num)
  · intro ε hε
    have hl : Tendsto (fun n : ℕ => log (X n) / X n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hX.escapes)
    have h := (hz.const_add 1).mul hl
    rw [mul_zero] at h
    filter_upwards [eventually_ge_atTop 2, h.eventually_lt_const hε] with n hn hsub p hp
    have hs := (hX.samples n hn).large
    rw [← mul_div_assoc, div_lt_iff₀ (zero_lt_one.trans hs.X_gt)] at hsub
    exact (log_B_le hn hs).trans_lt
      (hsub.trans (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_classBlock.mp hp).2.1) hε))

end PrimeFactorWindows.Strings

namespace PrimeFactorWindows.Subblocks
open PrimeFactorWindows.Polynomial

/-- The selected subinterval contains an actual maximizer. -/
theorem segment_max {S : Finset ℕ} {D : ℕ → ℕ} (h : 0 < size S D) :
    ∃ T : Finset ℕ, Segment T S ∧ T.card = size S D ∧
      (∃ p ∈ T, S.sup D = D p) ∧
      Real.sqrt (S.sup D : ℕ) ≤ ((S.sup D : ℕ) : ℝ) / size S D ∧
      ((S.sup D : ℕ) : ℝ) / size S D ≤ avg T D := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup S (Finset.card_pos.mp (lt_min_iff.mp h).1) D
  obtain ⟨T, ht, hpt, hc⟩ := choose_segment hp h (min_le_left _ _)
  have hk : 0 < (size S D : ℝ) := Nat.cast_pos.mpr h
  refine ⟨T, ht, hc, ⟨p, hpt, he⟩, ?_, ?_⟩
  · have hsq := Nat.le_sqrt.mp (show size S D ≤ (S.sup D).sqrt from min_le_right _ _)
    have hs : (size S D : ℝ) ≤ Real.sqrt (S.sup D : ℕ) := by
      apply (Real.le_sqrt hk.le (Nat.cast_nonneg _)).mpr
      rw [pow_two]
      exact_mod_cast hsq
    rw [le_div_iff₀ hk]
    exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).le
  · rw [avg, hc, he]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun i => (D i : ℝ)) (fun _ _ => by positivity) hpt) hk.le

theorem upper_power (s : NNReal) (X : ℕ) :
    high s square X = (X : ℝ) ^ (2 * exp s) := by
  simpa only [high, square, Nat.cast_ofNat] using
    (Real.rpow_natCast_mul (Nat.cast_nonneg X) 2 (exp s)).symm

theorem power_windows {s : NNReal} (hs : 0 < s) :
    FullAdmissible block (fun X => (X : ℝ)^2) (fun X => (X : ℝ)^(2 * exp s)) s ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ block X,
      gilliesMean p ((X : ℝ)^2) ((X : ℝ)^(2 * exp s)) = s ∧
      log ((X : ℝ)^(2 * exp s)) < ε * p := by
  have he : (fun X : ℕ => (X : ℝ) ^ (2 * exp s)) = high s square :=
    funext fun X => (upper_power s X).symm
  refine ⟨by rw [he]; exact square_valid hs, ?_⟩
  intro ε hε
  filter_upwards [square_exact s, (sublinear s square_bounds).eventually_lt_const hε,
    eventually_gt_atTop 0] with X h hsub hX p hp
  rw [← upper_power]
  have hx : (X : ℝ) < p := Nat.cast_lt.mpr (ManyStrings.mem_block.mp hp).2.1
  exact ⟨h p hp, ((div_lt_iff₀ (Nat.cast_pos.mpr hX)).mp hsub).trans
    (mul_lt_mul_of_pos_left hx hε)⟩

/-- If the entire block has the claimed law, there are growing consecutive
subintervals whose means diverge. The lower bound holds with the actual
maximum and the rounded square-root size. -/
theorem power_divergence {s : NNReal} (hs : 0 < s) :
    let D := fun X : ℕ => realCount ((X : ℝ)^2) ((X : ℝ)^(2 * exp s))
    let L := fun X => (block X).sup (D X)
    let k := fun X => min (block X).card (L X).sqrt
    Tendsto (fun X => empiricalLaw (block X) (D X)) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure) →
    Tendsto L atTop atTop ∧ Tendsto k atTop atTop ∧
    ∃ T : ℕ → Finset ℕ, (∀ X, Segment (T X) (block X) ∧ (T X).card = k X) ∧
      (∀ᶠ X in atTop, (∃ p ∈ T X, L X = D X p) ∧
        Real.sqrt (L X) ≤ (L X : ℝ) / k X ∧ (L X : ℝ) / k X ≤ avg (T X) (D X)) ∧
      Tendsto (fun X => (T X).card) atTop atTop ∧
      Tendsto (fun X => avg (T X) (D X)) atTop atTop := by
  intro D L k hlim
  have hv := (power_windows hs).1
  have hr : Blocks.Realizes block (fun X => (X : ℝ)^2) (fun X => (X : ℝ)^(2 * exp s)) := by
    apply Blocks.realizes_of_convergence hs hlim
    intro j
    filter_upwards [hv.sample_grows.eventually_gt_atTop 0] with X h
    exact empirical_tail_zero (Finset.card_pos.mp h)
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hr j] with X hh
    obtain ⟨p, hp, hj⟩ := hh
    exact hj.trans (Finset.le_sup (f := D X) hp)
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hv.sample_grows.eventually_ge_atTop j, hL.eventually_ge_atTop (j*j)]
      with X h1 h2
    exact le_min h1 (Nat.le_sqrt.mpr h2)
  have hall (X : ℕ) : ∃ T : Finset ℕ, (Segment T (block X) ∧ T.card = k X) ∧
      (0 < k X → (∃ p ∈ T, L X = D X p) ∧ Real.sqrt (L X) ≤ (L X : ℝ) / k X ∧
        (L X : ℝ) / k X ≤ avg T (D X)) := by
    by_cases h : 0 < k X
    · obtain ⟨T, ht, hc, hmax⟩ := segment_max (S := block X) (D := D X) h
      exact ⟨T, ⟨ht, hc⟩, fun _ => hmax⟩
    · obtain ⟨T, ht, hc, _⟩ := segment_avg (block X) (D X)
      exact ⟨T, ⟨ht, hc⟩, fun hh => (h hh).elim⟩
  choose T hT hm using hall
  have hp := hk.eventually_gt_atTop 0
  refine ⟨hL, hk, T, hT, hp.mono hm, hk.congr (fun X => (hT X).2.symm), ?_⟩
  apply tendsto_atTop_mono' _ _
    (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL))
  filter_upwards [hp] with X h
  exact (hm X h).2.1.trans (hm X h).2.2

theorem power_incompatible {s : NNReal} (hs : 0 < s) :
    let D := fun X : ℕ => realCount ((X : ℝ)^2) ((X : ℝ)^(2 * exp s))
    ¬ (Tendsto (fun X => empiricalLaw (block X) (D X)) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure) ∧
      ∀ T : ℕ → Finset ℕ, (∀ X, Segment (T X) (block X)) →
      Tendsto (fun X => (T X).card) atTop atTop →
      Tendsto (fun X => avg (T X) (D X)) atTop (𝓝 (s : ℝ))) := by
  rintro D ⟨hlim, hmean⟩
  obtain ⟨_, _, T, hT, _, hg, hd⟩ := power_divergence hs hlim
  exact not_tendsto_nhds_of_tendsto_atTop hd _ (hmean T (fun X => (hT X).1) hg)

end PrimeFactorWindows.Subblocks

end
