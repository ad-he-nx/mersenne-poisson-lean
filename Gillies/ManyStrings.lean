module

public import Gillies.Sparse
public import Gillies.Strings

@[expose] public section

/-!
# Consecutive prime strings with no small divisors

We count starting positions in the full ordered list of primes in (X, 2X].
Every exceptional prime excludes at most n positions. For fixed n the
exceptional primes have density zero, so a proportion tending to one of the
strings of length n avoid *all* prime candidates 2kp+1 with 1 ≤ k ≤ n².
This argument needs no theorem about consecutive primes in a residue class.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.ManyStrings

open Strings

noncomputable section

/-! ## Starting positions in prime order -/

abbrev block (X : ℕ) := primeBlock 1 2 1 X

theorem mem_block {p X : ℕ} : p ∈ block X ↔ p.Prime ∧ X < p ∧ p ≤ 2 * X := by
  simp only [block, primeBlock, Finset.mem_filter, Finset.mem_Icc, one_mul]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem block_card (X : ℕ) :
    (block X).card = (2 * X).primeCounting - X.primeCounting := by
  have he : block X = Nat.primesLE (2 * X) \ Nat.primesLE X := by
    ext p
    rw [mem_block, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hl, hu⟩
      exact ⟨⟨hu, hp⟩, fun h => hl.not_ge h.1⟩
    · rintro ⟨⟨hu, hp⟩, h⟩
      exact ⟨hp, lt_of_not_ge (fun hl => h ⟨hl, hp⟩), hu⟩
  rw [he, Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega : X ≤ 2 * X)),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem block_growth : Tendsto (fun X => (block X).card) atTop atTop :=
  block_card_tendsto (by decide : 0 < 1) (by decide : 1 < 2) le_rfl

/-- All indices are zero-based. Each admissible r corresponds to exactly
one string, from prime number r to prime number r+n-1 inclusive. -/
def starts (n X : ℕ) := Finset.Ico X.primeCounting ((2 * X).primeCounting + 1 - n)

def run (n r : ℕ) := interval (Nat.nth Nat.Prime r) (Nat.nth Nat.Prime (r + (n - 1)))

theorem mem_starts {n X r : ℕ} (hn : 2 ≤ n) :
    r ∈ starts n X ↔ X < Nat.nth Nat.Prime r ∧ Nat.nth Nat.Prime (r + (n - 1)) ≤ 2 * X := by
  have hl : X.primeCounting ≤ r ↔ X < Nat.nth Nat.Prime r :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  have hu : r + (n - 1) < (2 * X).primeCounting ↔
      Nat.nth Nat.Prime (r + (n - 1)) ≤ 2 * X :=
    by rw [← Nat.lt_succ_iff]; exact Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
  rw [starts, Finset.mem_Ico, ← hl, ← hu]
  omega

theorem starts_card (n X : ℕ) :
    (starts n X).card = (block X).card + 1 - n := by
  rw [starts, Nat.card_Ico, block_card]
  have := Nat.monotone_primeCounting (by omega : X ≤ 2 * X)
  omega

theorem run_card {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : (run n r).card = n := interval_card hn r

theorem run_subset {n X r : ℕ} (hn : 2 ≤ n) (hr : r ∈ starts n X) :
    run n r ⊆ block X := by
  obtain ⟨hl, hu⟩ := (mem_starts hn).mp hr
  intro p hp
  obtain ⟨hl', hu', hp'⟩ := mem_interval.mp hp
  exact mem_block.mpr ⟨hp', hl.trans_le hl', hu'.trans hu⟩

theorem run_endpoints {n X r : ℕ} (hn : 2 ≤ n) (hr : r ∈ starts n X) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ X < a ∧ a < b ∧ b ≤ 2 * X ∧
      run n r = interval a b ∧ (interval a b).card = n := by
  obtain ⟨hl, hu⟩ := (mem_starts hn).mp hr
  exact ⟨_, _, Nat.prime_nth_prime _, Nat.prime_nth_prime _, hl, prime_mono (by omega),
    hu, rfl, interval_card hn r⟩

/-! ## The union bound for overlapping strings -/

def safe (n K X : ℕ) :=
  (starts n X).filter (fun r => ∀ p ∈ run n r, p ∉ Sparse.bad K X)

theorem mem_safe {n K X r : ℕ} :
    r ∈ safe n K X ↔ r ∈ starts n X ∧ ∀ p ∈ run n r, p ∉ Sparse.bad K X :=
  Finset.mem_filter

/-- Prime p can spoil only the starting indices π'(p)-i, for 0 ≤ i < n. -/
theorem excluded_subset {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) :
    starts n X \ safe n K X ⊆
      ((Sparse.bad K X) ×ˢ Finset.range n).image (fun t => t.1.primeCounting' - t.2) := by
  intro r hr
  obtain ⟨hr', hbad⟩ := Finset.mem_sdiff.mp hr
  rw [mem_safe, and_iff_right hr'] at hbad
  push Not at hbad
  obtain ⟨p, hp, hpb⟩ := hbad
  rw [run, interval_eq hn] at hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
  refine Finset.mem_image.mpr ⟨(Nat.nth Nat.Prime j, j - r),
    Finset.mem_product.mpr ⟨hpb, Finset.mem_range.mpr (by omega)⟩, ?_⟩
  simp only [Nat.primeCounting'_nth_eq]
  omega

theorem excluded_bound {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) :
    (starts n X).card - (safe n K X).card ≤ (Sparse.bad K X).card * n := by
  have hs : safe n K X ⊆ starts n X := Finset.filter_subset _ _
  rw [← Finset.card_sdiff_of_subset hs]
  apply le_trans (Finset.card_le_card (excluded_subset hn K X))
  exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])

theorem safe_le {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) :
    (safe n K X).card ≤ (starts n X).card ∧ (starts n X).card ≤ (block X).card := by
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  rw [starts_card]
  omega

theorem safe_bound {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) :
    ((block X).card : ℝ) ≤ (safe n K X).card + (Sparse.bad K X).card * (n : ℝ) + n := by
  have hh := excluded_bound hn K X
  rw [starts_card] at hh
  exact_mod_cast (show (block X).card ≤ (safe n K X).card + (Sparse.bad K X).card * n + n
    by omega)

def proportion (n K X : ℕ) : ℝ := ((safe n K X).card : ℝ) / (starts n X).card

theorem block_real_growth : Tendsto (fun X => ((block X).card : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp block_growth

theorem starts_growth (n : ℕ) : Tendsto (fun X => (starts n X).card) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [block_growth.eventually_ge_atTop (t + n)] with X hX
  rw [starts_card]
  omega

theorem proportion_le_one {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) :
    proportion n K X ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (safe_le hn K X).1) (by positivity)

theorem proportion_lower {n : ℕ} (hn : 2 ≤ n) (K X : ℕ) (hX : 0 < (starts n X).card) :
    1 - (((Sparse.bad K X).card : ℝ) / (block X).card * n + n / (block X).card) ≤
      proportion n K X := by
  have hp : (0 : ℝ) < (starts n X).card := Nat.cast_pos.mpr hX
  have hle : ((starts n X).card : ℝ) ≤ (block X).card := Nat.cast_le.mpr (safe_le hn K X).2
  refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hle)
  rw [le_div_iff₀ (hp.trans_le hle)]
  have hb := hp.trans_le hle
  rw [sub_mul, one_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne']
  linarith [safe_bound hn K X]

theorem density_of_sparse {n K : ℕ} (hn : 2 ≤ n)
    (hs : Tendsto (fun X => ((Sparse.bad K X).card : ℝ) / (block X).card) atTop (𝓝 0)) :
    Tendsto (proportion n K) atTop (𝓝 1) := by
  have hlo := ((hs.mul_const (n : ℝ)).add (block_real_growth.const_div_atTop n)).const_sub 1
  rw [zero_mul, add_zero, sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [(starts_growth n).eventually_gt_atTop 0] with X hX
    exact proportion_lower hn K X hX
  · exact Eventually.of_forall (proportion_le_one hn K)

/-! ## The windows on a string -/

/-- Each safe exponent has no prime divisor at all up to B. The lower
endpoint can be chosen arbitrarily in this lemma. -/
theorem no_divisors {n X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ block X)
    (hs : p ∉ Sparse.bad (n^2) X) (a : ℝ) : realCount a (B n X) p = 0 := by
  obtain ⟨hP, hl, _⟩ := mem_block.mp hp
  rw [realCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hf, _, hu⟩ := Finset.mem_filter.mp hq
  have hq' := Nat.prime_of_mem_primeFactors hf
  obtain ⟨k, hk, hqk, _⟩ := Small.divisor_constraints hP (by omega) hq'
    (Nat.dvd_of_mem_primeFactors hf)
  have hB : q ≤ 2 * n^2 * X := by unfold B at hu; exact_mod_cast hu
  have hkn : k ≤ n^2 := by
    have hlt : 2 * k * X < 2 * n^2 * X := by
      have := Nat.mul_le_mul_left (2 * k) hl.le
      omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  exact hs (Finset.mem_filter.mpr ⟨hp, k, Finset.mem_Icc.mpr ⟨hk, hkn⟩, hqk ▸ hq'⟩)

/-- The set whose proportion is of interest can be defined directly using
the arithmetic counts, independently of the sieve. -/
def zeroStarts (n X : ℕ) :=
  (starts n X).filter (fun r => ∀ p ∈ run n r, realCount (A n X) (B n X) p = 0)

def zeroProportion (n X : ℕ) := ((zeroStarts n X).card : ℝ) / (starts n X).card

theorem safe_subset_zero {n X : ℕ} (hn : 2 ≤ n) (hX : 2 ≤ X) :
    safe n (n^2) X ⊆ zeroStarts n X := by
  intro r hr
  obtain ⟨hr', hsafe⟩ := mem_safe.mp hr
  exact Finset.mem_filter.mpr ⟨hr', fun p hp =>
    no_divisors hX (run_subset hn hr' hp) (hsafe p hp) _⟩

theorem zero_bounds {n X : ℕ} (hn : 2 ≤ n) (hX : 2 ≤ X) :
    proportion n (n^2) X ≤ zeroProportion n X ∧ zeroProportion n X ≤ 1 := by
  have hu : zeroStarts n X ⊆ starts n X := Finset.filter_subset _ _
  exact ⟨div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (safe_subset_zero hn hX))) (by positivity),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hu)) (by positivity)⟩

structure EmptyRun (n X r : ℕ) : Prop where
  length : 2 ≤ n
  large : Large n X
  empty : r ∈ zeroStarts n X

namespace EmptyRun

variable {n X r : ℕ} (h : EmptyRun n X r)

include h

theorem start : r ∈ starts n X := (Finset.mem_filter.mp h.empty).1

theorem consecutive :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ X < a ∧ a < b ∧ b ≤ 2 * X ∧
      run n r = interval a b ∧ (interval a b).card = n :=
  run_endpoints h.length h.start

theorem member {p : ℕ} (hp : p ∈ run n r) : p.Prime ∧ X < p ∧ p ≤ 2 * X :=
  mem_block.mp (run_subset h.length h.start hp)

theorem zero : ∀ p ∈ run n r, realCount (A n X) (B n X) p = 0 :=
  (Finset.mem_filter.mp h.empty).2

theorem window {p : ℕ} (hp : p ∈ run n r) :
    p.Prime ∧ 1 < A n X ∧ 2 * (p : ℝ) ≤ A n X ∧ A n X < B n X ∧
    B n X < Real.sqrt (mersenne p) ∧ (n : ℝ) / 2 ≤ A n X / (2 * p) ∧
    B n X / A n X = n ∧ gilliesMean p (A n X) (B n X) = prediction n X ∧
    0 < prediction n X ∧ realCount (A n X) (B n X) p = 0 := by
  obtain ⟨hP, hl, hu⟩ := h.member hp
  exact ⟨hP, h.large.X_gt.trans (A_gt h.length h.large), A_lower h.length hu,
    A_lt_B h.length h.large, h.large.ceiling p hl.le, far_above hP hu,
    ratio h.length h.large, common_mean h.length hu, prediction_pos h.length h.large, h.zero p hp⟩

theorem total : predictedTotal n X (run n r) = n * prediction n X := by
  unfold predictedTotal
  rw [Finset.sum_congr rfl (g := fun _ => prediction n X)
    (fun p hp => common_mean h.length (h.member hp).2.2)]
  simp [run_card h.length]

theorem uniform_error :
    predictedTotal n X (run n r) / (run n r).card = prediction n X ∧ 0 < prediction n X ∧
    |((∑ p ∈ run n r, (realCount (A n X) (B n X) p : ℝ)) / (run n r).card) /
      prediction n X - 1| = 1 := by
  have hc : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := h.length; omega)
  have hz : (∑ p ∈ run n r, (realCount (A n X) (B n X) p : ℝ)) = 0 :=
    Finset.sum_eq_zero fun p hp => by simp [h.zero p hp]
  exact ⟨by rw [h.total, run_card h.length, mul_div_cancel_left₀ _ hc.ne'],
    prediction_pos h.length h.large, by simp [hz]⟩

theorem relative_error {w : ℕ → ℝ} (hw : Weights (run n r) w) :
    (∑ p ∈ run n r, w p * gilliesMean p (A n X) (B n X)) = prediction n X ∧
    0 < prediction n X ∧
    |average (run n r) w (realCount (A n X) (B n X)) / prediction n X - 1| = 1 := by
  refine ⟨?_, prediction_pos h.length h.large, ?_⟩
  · rw [Finset.sum_congr rfl (g := fun p => w p * prediction n X)
      (fun p hp => congrArg (w p * ·) (common_mean h.length (h.member hp).2.2)),
      ← Finset.sum_mul, hw.total, one_mul]
  · have hz : average (run n r) w (realCount (A n X) (B n X)) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [h.zero p hp]
    simp [hz]

end EmptyRun

/-! ## Moving lengths and scales -/

/-- Uniform estimates hold along any sequence of the selected strings with
length m tending to infinity. The sample need not start at the scale X. -/
structure Asymptotics (m X r : ℕ → ℕ) : Prop where
  strings : ∀ᶠ j in atTop, EmptyRun (m j) (X j) (r j)
  growth : Tendsto (fun j => (run (m j) (r j)).card) atTop atTop
  escapes : Tendsto X atTop atTop
  ratio_growth : Tendsto (fun j => B (m j) (X j) / A (m j) (X j)) atTop atTop
  above : ∀ t : ℝ, ∀ᶠ j in atTop, ∀ p ∈ run (m j) (r j),
    t ≤ A (m j) (X j) / (2 * p)
  log_equiv : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ run (m j) (r j),
    |log (B (m j) (X j)) / log p - 1| < ε
  mean_equiv : Tendsto (fun j => prediction (m j) (X j) / (log (m j) / log (X j)))
    atTop (𝓝 1)
  mean_limit : Tendsto (fun j => prediction (m j) (X j)) atTop (𝓝 0)
  total_limit : Tendsto (fun j => predictedTotal (m j) (X j) (run (m j) (r j))) atTop (𝓝 0)

theorem asymptotics {m X r : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ j in atTop, EmptyRun (m j) (X j) (r j)) : Asymptotics m X r := by
  have hm' : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hp := h.mono (fun _ hj => prediction_pos hj.length hj.large)
  have hl : Tendsto (fun j => log (m j) / m j) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hm'
  have ht := hm'.const_div_atTop 3
  have hn : Tendsto (fun j => m j * prediction (m j) (X j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · exact hp.mono fun _ h0 => mul_nonneg (Nat.cast_nonneg _) h0.le
    · exact h.mono fun _ hj => n_mean_le hj.length hj.large
  refine ⟨h, hm.congr' ?_, tendsto_atTop_mono' _ ?_ hm, hm'.congr' ?_, ?_, ?_, ?_, ?_,
    hn.congr' (h.mono fun _ hj => hj.total.symm)⟩
  · exact h.mono fun _ hj => (run_card hj.length _).symm
  · filter_upwards [h] with j hj
    have hu := Real.log_le_sub_one_of_pos (zero_lt_one.trans hj.large.X_gt)
    have h1 : (1 : ℝ) < m j := Nat.one_lt_cast.mpr hj.length
    exact_mod_cast (show (m j : ℝ) ≤ X j by nlinarith [hj.large.log_ge])
  · exact h.mono fun _ hj => (ratio hj.length hj.large).symm
  · intro t
    filter_upwards [h, (hm'.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop t]
      with j hj ht' p hp'
    obtain ⟨hP, _, hu⟩ := hj.member hp'
    exact ht'.trans (far_above hP hu)
  · intro ε hε
    filter_upwards [h, ht.eventually_lt_const hε] with j hj ht' p hp'
    obtain ⟨_, hl', hu⟩ := hj.member hp'
    obtain ⟨hlo, hhi⟩ := log_comparison hj.length hj.large hl'.le hu
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  · have h1 : Tendsto (fun j => 1 / (1 + 3 / (m j : ℝ))) atTop (𝓝 1) := by
      simpa using (ht.const_add 1).inv₀ (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      (h.mono fun _ hj => (relative_prediction hj.length hj.large).1)
      (h.mono fun _ hj => (relative_prediction hj.length hj.large).2)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
    · exact hp.mono fun _ h0 => h0.le
    · filter_upwards [hp, hm'.eventually_ge_atTop 1] with j h0 h1
      exact le_mul_of_one_le_left h0.le h1

/-- At each index, the same endpoints apply to all the strings. -/
def Rich (n X : ℕ) : Prop :=
  1 - 1 / (n : ℝ) < zeroProportion n X ∧ ∃ r : ℕ, EmptyRun n X r

theorem rich_of_proportion {n X : ℕ} (hn : 2 ≤ n) (hX : Large n X)
    (hp : 1 - 1 / (n : ℝ) < zeroProportion n X) : Rich n X := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hpos := (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn1)).mpr hn1)).trans hp
  have hc : 0 < ((zeroStarts n X).card : ℝ) :=
    pos_of_mul_pos_left (by simpa only [zeroProportion, div_eq_mul_inv] using hpos)
      (show 0 ≤ (((starts n X).card : ℝ))⁻¹ by positivity)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
  exact ⟨hp, r, hn, hX, hr⟩

theorem rich_sequence {m X : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ j in atTop, Rich (m j) (X j)) :
    Tendsto (fun j => zeroProportion (m j) (X j)) atTop (𝓝 1) ∧
    ∃ r : ℕ → ℕ, Asymptotics m X r := by
  have hm' : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hl := (hm'.const_div_atTop 1).const_sub 1
  rw [sub_zero] at hl
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · exact h.mono fun _ hj => hj.1.le
    · filter_upwards [h] with j hj
      obtain ⟨r, hr⟩ := hj.2
      have hX : 2 ≤ X j := Nat.one_lt_cast.mp hr.large.X_gt
      exact (zero_bounds hr.length hX).2
  · choose! r hr using fun (j : ℕ) (hj : Rich (m j) (X j)) => hj.2
    exact ⟨r, asymptotics hm (h.mono hr)⟩

/-! ## Density one and the unconditional consecutive-prime theorem -/

/-- For any fixed multiplier cutoff K and string length n, the proportion
of strings avoiding the exceptional primes tends to one. -/
theorem density {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    Tendsto (proportion n K) atTop (𝓝 1) :=
  density_of_sparse hn (Sparse.sparse K)

/-- In particular, almost every length-n string has identically zero counts. -/
theorem zero_density {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (zeroProportion n) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (density hn (n^2)) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (zero_bounds hn hX).1
  · filter_upwards [eventually_ge_atTop 2] with X hX
    exact (zero_bounds hn hX).2

/-- At every sufficiently large scale X, more than 1-1/n of the starts work,
and in particular at least one such start exists. -/
theorem eventually_rich {n : ℕ} (hn : 2 ≤ n) : ∀ᶠ X in atTop, Rich n X := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [eventually_large n, (zero_density hn).eventually_const_lt
    (sub_lt_self 1 (by positivity : 0 < 1 / (n : ℝ)))] with X hX hp
  exact rich_of_proportion hn hX hp

theorem eventually_exists {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ X in atTop, ∃ r : ℕ, EmptyRun n X r :=
  (eventually_rich hn).mono (fun _ h => h.2)

/-- Theorem 5, with a density-one conclusion also along the diagonal.
There is no hypothesis on strings of congruent primes. -/
theorem theorem_five :
    ∃ X r : ℕ → ℕ, (∀ n : ℕ, 2 ≤ n → EmptyRun n (X n) (r n)) ∧
      Asymptotics id X r ∧ Tendsto (fun n => zeroProportion n (X n)) atTop (𝓝 1) := by
  choose! X hX using fun (n : ℕ) (hn : 2 ≤ n) => (eventually_rich hn).exists
  choose! r hr using fun (n : ℕ) (hn : 2 ≤ n) => (hX n hn).2
  exact ⟨X, r, hr, asymptotics tendsto_id ((eventually_ge_atTop 2).mono hr),
    (rich_sequence (X := X) tendsto_id ((eventually_ge_atTop 2).mono hX)).1⟩

/-! ## A diverging range of lengths valid at every scale -/

open scoped Classical in
def lengthCap (X : ℕ) : ℕ :=
  Nat.findGreatest (fun j => ∀ n ∈ Finset.Icc 2 j, Rich n X) X

theorem lengthCap_growth : Tendsto lengthCap atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro j
  have h : ∀ᶠ X in atTop, ∀ n ∈ Finset.Icc 2 j, Rich n X :=
    (Finset.eventually_all _).mpr fun n hn => eventually_rich (Finset.mem_Icc.mp hn).1
  filter_upwards [eventually_ge_atTop j, h] with X hX h'
  exact Nat.le_findGreatest (P := fun k => ∀ n ∈ Finset.Icc 2 k, Rich n X) hX h'

theorem rich_of_le_lengthCap {n X : ℕ} (hn : 2 ≤ n) (hu : n ≤ lengthCap X) :
    Rich n X := by
  classical
  have hz : ∀ k ∈ Finset.Icc 2 (0 : ℕ), Rich k X := by simp
  have h := Nat.findGreatest_spec (P := fun j => ∀ k ∈ Finset.Icc 2 j, Rich k X)
    (Nat.zero_le X) hz
  exact h n (Finset.mem_Icc.mpr ⟨hn, hu⟩)

/-- One may prescribe any sufficiently slowly growing string length and use
every large dyadic scale, without passing to a subsequence of scales. -/
theorem all_scales {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hle : ∀ᶠ X in atTop, m X ≤ lengthCap X) :
    Tendsto (fun X => zeroProportion (m X) X) atTop (𝓝 1) ∧
    ∃ r : ℕ → ℕ, Asymptotics m id r := by
  apply rich_sequence (X := id) hm
  filter_upwards [hm.eventually_ge_atTop 2, hle] with X hn hu
  exact rich_of_le_lengthCap hn hu

theorem all_scales_witness :
    ∃ m r : ℕ → ℕ, Tendsto m atTop atTop ∧ Asymptotics m id r ∧
      Tendsto (fun X => zeroProportion (m X) X) atTop (𝓝 1) := by
  obtain ⟨h, r, hr⟩ := all_scales lengthCap_growth (Eventually.of_forall fun _ => le_rfl)
  exact ⟨lengthCap, r, lengthCap_growth, hr, h⟩

end
end PrimeFactorWindows.ManyStrings
