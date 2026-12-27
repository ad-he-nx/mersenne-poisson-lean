module

public import Gillies.Target

@[expose] public section

/-!
# Adjacent windows with a common constant rate

The full sample consists of the prime exponents in (X n, 2 X n]. At stage
n the 4n successive windows are common to the entire sample. Even the last
endpoint has logarithm o(X n). The endpoints are never prime, so either
closed or half-open windows give exactly the same observations.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Joint

def X (n : ℕ) : ℕ := 2 ^ (5 * n)
def L (n i : ℕ) : ℕ := X n ^ (2 ^ (i + 1))

theorem X_pos (n : ℕ) : 0 < X n := by unfold X; positivity

theorem X_large {n : ℕ} (hn : 0 < n) : 4 < X n := by
  have hh : (2 : ℕ)^5 ≤ 2^(5*n) := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_lt_of_le (by decide : 4 < (2 : ℕ)^5) hh

theorem X_growth : Tendsto X atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  exact Eventually.of_forall fun n =>
    le_trans (show n ≤ 5 * n by omega) Nat.lt_two_pow_self.le

theorem sample_growth :
    Tendsto (fun n => (primeBlock 1 2 1 (X n)).card) atTop atTop :=
  (block_card_tendsto (by decide : 0 < 1) (by decide : 1 < 2) le_rfl).comp X_growth

theorem sample_card_le_X (n : ℕ) : (primeBlock 1 2 1 (X n)).card ≤ X n := by
  unfold primeBlock
  apply le_trans (Finset.card_filter_le _ _)
  rw [Nat.card_Icc, one_mul]
  omega

theorem sample_mem {n p : ℕ} :
    p ∈ primeBlock 1 2 1 (X n) ↔ p.Prime ∧ X n < p ∧ p ≤ 2 * X n := by
  simp only [primeBlock, Finset.mem_filter, Finset.mem_Icc, one_mul]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem exponent_growth (t : ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ primeBlock 1 2 1 (X n), t < p := by
  filter_upwards [X_growth.eventually_ge_atTop t] with n hn p hp
  exact hn.trans_lt (sample_mem.mp hp).2.1

theorem L_zero (n : ℕ) : L n 0 = X n ^ 2 := rfl

theorem L_succ (n i : ℕ) : L n (i + 1) = L n i ^ 2 := by
  rw [L, L, pow_succ (2 : ℕ) (i + 1), pow_mul]

theorem L_pos (n i : ℕ) : 0 < L n i := pow_pos (X_pos n) _

theorem L_mono (n : ℕ) : Monotone (L n) :=
  fun _ _ h => Nat.pow_le_pow_right (X_pos n)
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 1))

theorem L_gt {n : ℕ} (hn : 0 < n) (i : ℕ) : 1 < L n i := by
  have hx := X_large hn
  have h := L_mono n (Nat.zero_le i)
  rw [L_zero] at h
  nlinarith

theorem L_strict {n : ℕ} (hn : 0 < n) : StrictMono (L n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [L_succ]
  nlinarith [L_gt hn i]

theorem above_threshold {n p : ℕ} (hn : 0 < n) (hp : p ≤ 2 * X n) (i : ℕ) :
    2 * p < L n i := by
  have hx := X_large hn
  have h := L_mono n (Nat.zero_le i)
  rw [L_zero] at h
  nlinarith

theorem L_not_prime (n i : ℕ) : ¬ (L n i).Prime :=
  Nat.Prime.not_prime_pow (by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i + 1 by omega))

/-- The arithmetic counts agree exactly, even at small stages. -/
theorem half_open_eq (n i p : ℕ) :
    ((mersenne p).primeFactors.filter
      (fun q => L n i < q ∧ q ≤ L n (i + 1))).card =
    realCount (L n i) (L n (i + 1)) p := by
  rw [realCount_natCast, countAt, window]
  congr 1
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.1.le, h.2.2⟩
  · rintro ⟨hq, hl, hu⟩
    refine ⟨hq, hl.lt_of_ne ?_, hu⟩
    rintro rfl
    exact L_not_prime n i (Nat.prime_of_mem_primeFactors hq)

theorem half_open_disjoint (n : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (Set.Ioc (L n i) (L n (i+1))) (Set.Ioc (L n j) (L n (j+1))) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  exact hq'.1.not_ge (hq.2.trans (L_mono n hij))

theorem exact_mean {n p : ℕ} (hn : 0 < n) (hp : p ≤ 2 * X n) (i : ℕ) :
    gilliesMean p (L n i) (L n (i+1)) = log 2 := by
  have hl : 2 * (p : ℝ) ≤ L n i := by exact_mod_cast (above_threshold hn hp i).le
  have hl' : 1 < (L n i : ℝ) := by exact_mod_cast L_gt hn i
  rw [gilliesMean, max_eq_left hl, L_succ, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos hl').ne']
  norm_num

theorem ratio_eq (n i : ℕ) : (L n (i+1) : ℝ) / L n i = L n i := by
  have hp : (0 : ℝ) < L n i := Nat.cast_pos.mpr (L_pos n i)
  rw [L_succ, Nat.cast_pow, sq, mul_div_cancel_right₀ _ hp.ne']

/-- The first ratio is the minimum over all the consecutive windows. -/
theorem ratio_min (n i : ℕ) :
    (L n 1 : ℝ) / L n 0 = (X n : ℝ)^2 ∧
    (X n : ℝ)^2 ≤ (L n (i+1) : ℝ) / L n i := by
  rw [ratio_eq, ratio_eq, L_zero, Nat.cast_pow]
  exact ⟨rfl, by exact_mod_cast (show X n ^ 2 ≤ L n i from L_mono n (Nat.zero_le i))⟩

theorem ratio_growth (t : ℝ) :
    ∀ᶠ n in atTop, ∀ i : ℕ, t < (L n (i+1) : ℝ) / L n i := by
  have ht : Tendsto (fun n => (X n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp X_growth
  filter_upwards [ht.eventually_gt_atTop t, ht.eventually_gt_atTop 1] with n hn h1 i
  exact lt_of_lt_of_le (by nlinarith : t < (X n : ℝ)^2) (ratio_min n i).2

theorem min_ratio_growth :
    Tendsto (fun n => (L n 1 : ℝ) / L n 0) atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  exact (ratio_growth t).mono fun _ h => (h 0).le

theorem last_log_formula (n : ℕ) :
    log (L n (4*n)) / X n = (10 * log 2) * ((n : ℝ) / 2^n) := by
  simp only [L, X, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  rw [show (2 : ℝ)^(5*n) = 2^(4*n) * 2^n by rw [← pow_add]; ring,
    pow_succ (2 : ℝ) (4*n)]
  field_simp
  ring

theorem last_subpower :
    Tendsto (fun n => log (L n (4*n)) / X n) atTop (𝓝 0) := by
  simp_rw [last_log_formula]
  simpa only [pow_one, mul_zero] using
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)).const_mul
      (10 * log 2)

theorem uniform_subpower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ primeBlock 1 2 1 (X n), ∀ i < 4*n,
      log (L n (i+1)) < ε * p := by
  filter_upwards [last_subpower.eventually_lt_const hε] with n hn p hp i hi
  have hx : (0 : ℝ) < X n := Nat.cast_pos.mpr (X_pos n)
  have hl : (X n : ℝ) < p := by exact_mod_cast (sample_mem.mp hp).2.1
  have hu : (L n (i+1) : ℝ) ≤ L n (4*n) := Nat.cast_le.mpr (L_mono n hi)
  exact lt_trans ((Real.log_le_log (Nat.cast_pos.mpr (L_pos n (i+1))) hu).trans_lt
    ((div_lt_iff₀ hx).mp hn)) (mul_lt_mul_of_pos_left hl hε)

private theorem exp_bound {n : ℕ} (hn : 8 ≤ n) : 20 * n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- 2 log₂ L(n,4n) = 20 n 2^(4n) ≤ 2^(5n) = X(n). -/
theorem last_square_le {n : ℕ} (hn : 8 ≤ n) :
    L n (4*n)^2 ≤ 2^(X n) := by
  rw [L, X, ← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = 20 * n * 2^(4*n) := by rw [pow_succ]; ring
    _ ≤ 2^n * 2^(4*n) := Nat.mul_le_mul_right _ (exp_bound hn)
    _ = _ := by rw [← pow_add]; ring

theorem last_square_lt {n p : ℕ} (hn : 8 ≤ n) (hp : X n < p) :
    L n (4*n)^2 < mersenne p := by
  have h : (2 : ℕ) ^ (X n + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  rw [pow_succ] at h
  have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ X n := Nat.pow_le_pow_right (by decide) (X_pos n)
  have hl := last_square_le hn
  unfold mersenne
  omega

theorem window_conditions {n p i : ℕ} (hn : 8 ≤ n) (hp : p ∈ primeBlock 1 2 1 (X n))
    (hi : i < 4*n) :
    p.Prime ∧ 1 < (L n i : ℝ) ∧ 2 * (p : ℝ) < L n i ∧
      (L n i : ℝ) < L n (i+1) ∧ (L n (i+1) : ℝ) < Real.sqrt (mersenne p) ∧
      gilliesMean p (L n i) (L n (i+1)) = log 2 := by
  obtain ⟨hP, hL, hU⟩ := sample_mem.mp hp
  have hn' : 0 < n := by omega
  have hs : L n (i + 1)^2 < mersenne p :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (L_mono n hi) 2) (last_square_lt hn hL)
  exact ⟨hP, Nat.one_lt_cast.mpr (L_gt hn' i), by exact_mod_cast above_threshold hn' hU i,
    Nat.cast_lt.mpr (L_strict hn' (Nat.lt_succ_self i)),
    (Real.lt_sqrt (Nat.cast_nonneg _)).mpr (by exact_mod_cast hs), exact_mean hn' hU i⟩

/-- The window and exact-mean conditions simultaneously for all 4n intervals
and every prime exponent in the dyadic block. -/
theorem geometry :
    ∀ᶠ n in atTop, ∀ p ∈ primeBlock 1 2 1 (X n), ∀ i < 4*n,
      p.Prime ∧ 1 < (L n i : ℝ) ∧ 2 * (p : ℝ) < L n i ∧
        (L n i : ℝ) < L n (i+1) ∧ (L n (i+1) : ℝ) < Real.sqrt (mersenne p) ∧
        gilliesMean p (L n i) (L n (i+1)) = log 2 := by
  filter_upwards [eventually_ge_atTop 8] with n hn p hp i hi
  exact window_conditions hn hp hi

end PrimeFactorWindows.Joint
