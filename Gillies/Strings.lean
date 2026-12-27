module

public import Gillies.Small

@[expose] public section

/-!
# Windows far above the lower threshold

For a fixed n we construct a reduced residue class eliminating every possible
multiplier up to n². The large sample in a fixed class uses mathlib's
prime number theorem in progressions. A separate density-one argument
for consecutive primes appears in Gillies.ManyStrings.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Strings

noncomputable section

/-! ## Simultaneous congruences -/

theorem prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Distinct auxiliary primes, all greater than n² on 1 ≤ k ≤ n². -/
def ell (n k : ℕ) := Nat.nth Nat.Prime (2 * n^2 + k)

theorem ell_prime (n k : ℕ) : (ell n k).Prime := Nat.prime_nth_prime _

theorem ell_large {n k : ℕ} (hk : 0 < k) : 2 * n^2 < ell n k :=
  lt_of_lt_of_le (by exact Nat.lt_add_of_pos_right hk) (prime_mono.id_le (2 * n^2 + k))

theorem ell_injective (n : ℕ) : Function.Injective (ell n) :=
  fun _ _ h => Nat.add_left_cancel (prime_mono.injective h)

def modulus (n : ℕ) := ∏ k ∈ Finset.Ioc 0 (n^2), ell n k

theorem modulus_pos (n : ℕ) : 0 < modulus n :=
  Finset.prod_pos fun k _ => (ell_prime n k).pos

theorem ell_dvd {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n^2) : ell n k ∣ modulus n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_Ioc.mpr ⟨hk, hkn⟩)

theorem modulus_ge_three {n : ℕ} (hn : 2 ≤ n) : 3 ≤ modulus n := by
  have hn' : 1 ≤ n^2 := by nlinarith
  have h := Nat.le_of_dvd (modulus_pos n) (ell_dvd (by decide : 0 < 1) hn')
  have := ell_large (n := n) (by decide : 0 < 1)
  omega

theorem single_congruence {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n^2) :
    ∃ b : ℕ, ell n k ∣ 2 * k * b + 1 := by
  let _ : Fact (ell n k).Prime := ⟨ell_prime n k⟩
  let t : ZMod (ell n k) := ↑(2 * k : ℕ)
  have ht : t ≠ 0 := by
    change ¬ (↑(2 * k : ℕ) : ZMod (ell n k)) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := ell_large (n := n) hk; omega)
  refine ⟨(-t⁻¹).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val]
  change t * -t⁻¹ + 1 = 0
  rw [mul_neg, mul_inv_cancel₀ ht, neg_add_cancel]

theorem switch_residue {n k a b : ℕ} (hab : a ≡ b [MOD ell n k])
    (hb : ell n k ∣ 2 * k * b + 1) : ell n k ∣ 2 * k * a + 1 :=
  (((hab.mul_left (2 * k)).add_right 1).dvd_iff (dvd_refl _)).mpr hb

/-- Iteration of the two-modulus Chinese remainder theorem. -/
theorem crt {n : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.Ioc 0 (n^2)) :
    ∃ a : ℕ, ∀ k ∈ s, ell n k ∣ 2 * k * a + 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨hk', hkn⟩ := Finset.mem_Ioc.mp (hs (Finset.mem_insert_self k s))
    obtain ⟨a, ha⟩ := ih ((Finset.subset_insert k s).trans hs)
    obtain ⟨b, hb⟩ := single_congruence hk' hkn
    have hc : (ell n k).Coprime (∏ j ∈ s, ell n j) := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj =>
        (Nat.coprime_primes (ell_prime n k) (ell_prime n j)).mpr ?_
      exact fun he => hk ((ell_injective n he).symm ▸ hj)
    obtain ⟨c, hcb, hca⟩ := Nat.chineseRemainder hc b a
    refine ⟨c, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact switch_residue hcb hb
    · exact switch_residue (hca.of_dvd (Finset.dvd_prod_of_mem _ hj')) (ha j hj')

def residue (n : ℕ) :=
  (crt (n := n) (Finset.Ioc 0 (n^2)) (Finset.Subset.refl _)).choose % modulus n

theorem residue_lt (n : ℕ) : residue n < modulus n := Nat.mod_lt _ (modulus_pos _)

theorem residue_dvd {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n^2) :
    ell n k ∣ 2 * k * residue n + 1 :=
  switch_residue ((Nat.mod_modEq _ (modulus n)).of_dvd (ell_dvd hk hkn))
    ((crt (n := n) (Finset.Ioc 0 (n^2)) (Finset.Subset.refl _)).choose_spec k
      (Finset.mem_Ioc.mpr ⟨hk, hkn⟩))

theorem residue_coprime (n : ℕ) : (residue n).Coprime (modulus n) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro k hk
  obtain ⟨hk', hkn⟩ := Finset.mem_Ioc.mp hk
  refine ((ell_prime n k).coprime_iff_not_dvd.mpr ?_).symm
  intro h
  exact (ell_prime n k).not_dvd_one
    ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h (2 * k))).mpr (residue_dvd hk' hkn))

/-! ## The common window -/

def A (n X : ℕ) : ℝ := 2 * n * (X : ℝ)

def B (n X : ℕ) : ℝ := 2 * (n : ℝ)^2 * X

def prediction (n X : ℕ) : ℝ := log (log (B n X) / log (A n X))

theorem vanishing {n X p : ℕ} (hn : 2 ≤ n) (hX : modulus n < X)
    (hp : p.Prime) (hl : X ≤ p) (hr : p ≡ residue n [MOD modulus n]) :
    realCount (A n X) (B n X) p = 0 := by
  have hX' : 2 < X := by have := modulus_ge_three hn; omega
  rw [realCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hf, _, hu⟩ := Finset.mem_filter.mp hq
  have hq' := Nat.prime_of_mem_primeFactors hf
  obtain ⟨k, hk, hqk, _⟩ := Small.divisor_constraints hp (by omega) hq'
    (Nat.dvd_of_mem_primeFactors hf)
  have hB : q ≤ 2 * n^2 * X := by unfold B at hu; exact_mod_cast hu
  have hkn : k ≤ n^2 := by
    have hlt : 2 * k * X < 2 * n^2 * X := by
      have := Nat.mul_le_mul_left (2 * k) hl
      omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hd : ell n k ∣ q := by
    rw [hqk]
    exact switch_residue (hr.of_dvd (ell_dvd hk hkn)) (residue_dvd hk hkn)
  have hle := Nat.le_of_dvd (modulus_pos n) (ell_dvd hk hkn)
  have he := (Nat.dvd_prime hq').mp hd |>.resolve_left (ell_prime n k).ne_one
  have : 1 * p ≤ 2 * k * p := Nat.mul_le_mul_right _ (by omega)
  omega

/-- We choose X after n and its modulus. The last condition is arranged
uniformly for p ≥ X, including the first prime of the string. -/
structure Large (n X : ℕ) : Prop where
  beyond : modulus n < X
  log_ge : (n : ℝ)^2 ≤ log X
  ceiling : ∀ p : ℕ, X ≤ p → B n X < Real.sqrt (mersenne p)

theorem eventually_large (n : ℕ) : ∀ᶠ X in atTop, Large n X := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two : (1 : ℝ) < 2)
    ).const_mul ((2 * (n : ℝ)^2)^2)
  rw [mul_zero] at ht
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (modulus n), hlog.eventually_ge_atTop ((n : ℝ)^2),
    ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with X hX hl h
  refine ⟨hX, hl, ?_⟩
  intro p hp
  have hM : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
  have h2 : (2 : ℝ) ≤ 2 ^ X := by
    simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 1 ≤ X by omega)
  have hxp : (2 : ℝ) ^ X ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
  rw [← mul_div_assoc] at h
  have h' := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^X)).mp h
  rw [B, Real.lt_sqrt (by positivity), mul_pow]
  linarith

theorem Large.X_gt {n X : ℕ} (h : Large n X) : 1 < (X : ℝ) :=
  Nat.one_lt_cast.mpr (lt_of_le_of_lt (modulus_pos n) h.beyond)

theorem A_gt {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) : (X : ℝ) < A n X := by
  have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hx := h.X_gt
  unfold A
  nlinarith

theorem B_eq (n X : ℕ) : B n X = A n X * (n : ℝ) := by unfold A B; ring

theorem A_lt_B {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) : A n X < B n X := by
  rw [B_eq]
  exact lt_mul_of_one_lt_right (zero_lt_one.trans (h.X_gt.trans (A_gt hn h)))
    (Nat.one_lt_cast.mpr hn)

theorem A_lower {n X p : ℕ} (hn : 2 ≤ n) (hp : p ≤ 2 * X) :
    2 * (p : ℝ) ≤ A n X := by
  unfold A
  exact_mod_cast (show 2 * p ≤ 2 * n * X by
    have := Nat.mul_le_mul_right X (show 4 ≤ 2 * n by omega)
    omega)

theorem ratio {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) : B n X / A n X = n := by
  rw [B_eq, mul_div_cancel_left₀ _ (zero_lt_one.trans (h.X_gt.trans (A_gt hn h))).ne']

theorem far_above {n X p : ℕ} (hp : p.Prime) (hu : p ≤ 2 * X) :
    (n : ℝ) / 2 ≤ A n X / (2 * p) := by
  have h0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht : (p : ℝ) ≤ 2 * X := by exact_mod_cast hu
  rw [A, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

theorem log_B {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    log (B n X) = log (A n X) + log n := by
  have ha := zero_lt_one.trans (h.X_gt.trans (A_gt hn h))
  have hn' := zero_lt_one.trans (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  rw [B_eq, Real.log_mul ha.ne' hn'.ne']

theorem log_B_le {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    log (B n X) ≤ (1 + 3 / (n : ℝ)) * log X := by
  have hn' := zero_lt_one.trans (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  have hx := zero_lt_one.trans h.X_gt
  have h3 : 3 * n ≤ 3 / (n : ℝ) * log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    nlinarith [h.log_ge]
  rw [log_B hn h, A, Real.log_mul (by positivity) hx.ne',
    Real.log_mul (by norm_num) hn'.ne']
  linarith [Real.log_le_sub_one_of_pos hn',
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem log_comparison {n X p : ℕ} (hn : 2 ≤ n) (h : Large n X) (hl : X ≤ p)
    (hu : p ≤ 2 * X) :
    1 ≤ log (B n X) / log p ∧ log (B n X) / log p ≤ 1 + 3 / (n : ℝ) := by
  have hxp : (X : ℝ) ≤ p := by exact_mod_cast hl
  have hpp := Real.log_pos (h.X_gt.trans_le hxp)
  have hpb : (p : ℝ) ≤ B n X := by
    linarith [A_lower hn hu, A_lt_B hn h, h.X_gt]
  exact ⟨(one_le_div hpp).mpr (Real.log_le_log (zero_lt_one.trans (h.X_gt.trans_le hxp)) hpb),
    (div_le_iff₀ hpp).mpr ((log_B_le hn h).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans h.X_gt) hxp) (by positivity)))⟩

theorem common_mean {n X p : ℕ} (hn : 2 ≤ n) (hu : p ≤ 2 * X) :
    gilliesMean p (A n X) (B n X) = prediction n X := by
  rw [gilliesMean, max_eq_left (A_lower hn hu), prediction]

theorem prediction_eq {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    prediction n X = log (1 + log n / log (2 * n * (X : ℝ))) := by
  have ha := Real.log_pos (h.X_gt.trans (A_gt hn h))
  rw [prediction, log_B hn h, add_div, div_self ha.ne', A]

theorem prediction_pos {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) : 0 < prediction n X := by
  have ha := Real.log_pos (h.X_gt.trans (A_gt hn h))
  have hb := Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  exact Real.log_pos ((one_lt_div ha).mpr (by rw [log_B hn h]; linarith))

/-- The two endpoint slopes of log control the error uniformly in X. -/
theorem prediction_bounds {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    log n / log (B n X) ≤ prediction n X ∧ prediction n X ≤ log n / log X := by
  have hx := Real.log_pos h.X_gt
  have ha := Real.log_pos (h.X_gt.trans (A_gt hn h))
  have hb := Real.log_pos (h.X_gt.trans ((A_gt hn h).trans (A_lt_B hn h)))
  have hba := div_pos hb ha
  have hd : log n = log (B n X) - log (A n X) := by rw [log_B hn h]; ring
  constructor
  · rw [hd, sub_div, div_self hb.ne']
    simpa only [inv_div, prediction] using Real.one_sub_inv_le_log_of_pos hba
  · refine (Real.log_le_sub_one_of_pos hba).trans ?_
    have hax := Real.log_le_log (zero_lt_one.trans h.X_gt) (A_gt hn h).le
    calc
      _ = log n / log (A n X) := by rw [hd, sub_div, div_self ha.ne']
      _ ≤ _ := div_le_div_of_nonneg_left
        (Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))).le hx hax

theorem relative_prediction {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    1 / (1 + 3 / (n : ℝ)) ≤ prediction n X / (log n / log X) ∧
    prediction n X / (log n / log X) ≤ 1 := by
  have hx := Real.log_pos h.X_gt
  have hn' := Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  have hb := Real.log_pos (h.X_gt.trans ((A_gt hn h).trans (A_lt_B hn h)))
  obtain ⟨hl, hu⟩ := prediction_bounds hn h
  refine ⟨(le_div_iff₀ (div_pos hn' hx)).mpr ?_, (div_le_one (div_pos hn' hx)).mpr hu⟩
  rw [one_div, inv_mul_eq_div, div_div]
  exact le_trans (div_le_div_of_nonneg_left hn'.le hb (by rw [mul_comm]; exact log_B_le hn h)) hl

/-! ## Statements common to both sampling rules -/

structure Sample (n X : ℕ) (s : Finset ℕ) : Prop where
  large : Large n X
  nonempty : s.Nonempty
  members : ∀ p ∈ s, p.Prime ∧ X ≤ p ∧ p ≤ 2 * X ∧ p ≡ residue n [MOD modulus n]

theorem Sample.zero {n X : ℕ} {s : Finset ℕ} (h : Sample n X s) (hn : 2 ≤ n) :
    ∀ p ∈ s, realCount (A n X) (B n X) p = 0 := by
  intro p hp
  obtain ⟨hprime, hl, _, hr⟩ := h.members p hp
  exact vanishing hn h.large.beyond hprime hl hr

theorem Sample.window {n X : ℕ} {s : Finset ℕ} (h : Sample n X s) (hn : 2 ≤ n) :
    ∀ p ∈ s, p.Prime ∧ 1 < A n X ∧ 2 * (p : ℝ) ≤ A n X ∧ A n X < B n X ∧
      B n X < Real.sqrt (mersenne p) ∧ gilliesMean p (A n X) (B n X) = prediction n X ∧
      realCount (A n X) (B n X) p = 0 := by
  intro p hp
  obtain ⟨hprime, hl, hu, _⟩ := h.members p hp
  exact ⟨hprime, h.large.X_gt.trans (A_gt hn h.large), A_lower hn hu, A_lt_B hn h.large,
    h.large.ceiling p hl, common_mean hn hu, h.zero hn p hp⟩

def predictedTotal (n X : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s, gilliesMean p (A n X) (B n X)

theorem Sample.total {n X : ℕ} {s : Finset ℕ} (h : Sample n X s) (hn : 2 ≤ n) :
    predictedTotal n X s = s.card * prediction n X := by
  unfold predictedTotal
  rw [Finset.sum_congr rfl (g := fun _ => prediction n X)
    (fun p hp => common_mean hn (h.members p hp).2.2.1)]
  simp

/-- Relative error is exactly one, also with arbitrary sampling weights. -/
theorem Sample.relative_error {n X : ℕ} {s : Finset ℕ} (h : Sample n X s) (hn : 2 ≤ n)
    {w : ℕ → ℝ} (hw : Weights s w) :
    (∑ p ∈ s, w p * gilliesMean p (A n X) (B n X)) = prediction n X ∧
    0 < prediction n X ∧
    |average s w (realCount (A n X) (B n X)) / prediction n X - 1| = 1 := by
  refine ⟨?_, prediction_pos hn h.large, ?_⟩
  · rw [Finset.sum_congr rfl (g := fun p => w p * prediction n X)
      (fun p hp => congrArg (w p * ·) (common_mean hn (h.members p hp).2.2.1)),
      ← Finset.sum_mul, hw.total, one_mul]
  · have hz : average s w (realCount (A n X) (B n X)) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [h.zero hn p hp]
    simp [hz]

theorem Sample.uniform_error {n X : ℕ} {s : Finset ℕ} (h : Sample n X s) (hn : 2 ≤ n) :
    predictedTotal n X s / s.card = prediction n X ∧ 0 < prediction n X ∧
    |((∑ p ∈ s, (realCount (A n X) (B n X) p : ℝ)) / s.card) / prediction n X - 1| = 1 := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)
  have hz : (∑ p ∈ s, (realCount (A n X) (B n X) p : ℝ)) = 0 :=
    Finset.sum_eq_zero fun p hp => by simp [h.zero hn p hp]
  exact ⟨by rw [h.total hn, mul_div_cancel_left₀ _ hc.ne'], prediction_pos hn h.large,
    by simp [hz]⟩

/-- All conclusions uniform in the exponent are stated with explicit quantifiers. -/
structure Limits (X : ℕ → ℕ) (s : ℕ → Finset ℕ) : Prop where
  samples : ∀ n : ℕ, 2 ≤ n → Sample n (X n) (s n)
  growing : Tendsto (fun n => (s n).card) atTop atTop
  escapes : Tendsto X atTop atTop
  ratio_growth : Tendsto (fun n => B n (X n) / A n (X n)) atTop atTop
  above : ∀ t : ℝ, ∀ᶠ n in atTop, ∀ p ∈ s n, t ≤ A n (X n) / (2 * p)
  log_equiv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ s n,
    |log (B n (X n)) / log p - 1| < ε
  mean_equiv : Tendsto (fun n => prediction n (X n) / (log n / log (X n))) atTop (𝓝 1)
  mean_limit : Tendsto (fun n => prediction n (X n)) atTop (𝓝 0)
  n_mean_limit : Tendsto (fun n => n * prediction n (X n)) atTop (𝓝 0)

theorem samples_escape {X : ℕ → ℕ} {s : ℕ → Finset ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → Sample n (X n) (s n)) : Tendsto X atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hx := (h n hn).large
  have hu := Real.log_le_sub_one_of_pos (zero_lt_one.trans hx.X_gt)
  have hn' : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  change n ≤ X n
  exact_mod_cast (show (n : ℝ) ≤ X n by nlinarith [hx.log_ge])

theorem n_mean_le {n X : ℕ} (hn : 2 ≤ n) (h : Large n X) :
    n * prediction n X ≤ log n / n := by
  have hn' : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hn0 := zero_lt_one.trans hn'
  calc
    _ ≤ (n : ℝ) * (log n / (n : ℝ)^2) := mul_le_mul_of_nonneg_left
      ((prediction_bounds hn h).2.trans (div_le_div_of_nonneg_left (Real.log_pos hn').le
        (by positivity) h.log_ge)) hn0.le
    _ = _ := by field_simp

theorem limits {X : ℕ → ℕ} {s : ℕ → Finset ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → Sample n (X n) (s n))
    (hg : Tendsto (fun n => (s n).card) atTop atTop) : Limits X s := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n : ℕ in atTop, 0 < prediction n (X n) := by
    filter_upwards [eventually_ge_atTop 2] with n h2
    exact prediction_pos h2 (h n h2).large
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have hm : Tendsto (fun n => n * prediction n (X n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · filter_upwards [hp] with n h0
      exact mul_nonneg (Nat.cast_nonneg n) h0.le
    · filter_upwards [eventually_ge_atTop 2] with n h2
      exact n_mean_le h2 (h n h2).large
  have ht := hn.const_div_atTop 3
  refine ⟨h, hg, samples_escape h, ?_, ?_, ?_, ?_, ?_, hm⟩
  · refine hn.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n h2
    exact (ratio h2 (h n h2).large).symm
  · intro t
    filter_upwards [eventually_ge_atTop 2, (hn.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      ).eventually_ge_atTop t] with n h2 ht' p hp'
    obtain ⟨hP, _, hu, _⟩ := (h n h2).members p hp'
    exact ht'.trans (far_above hP hu)
  · intro ε hε
    filter_upwards [eventually_ge_atTop 2, ht.eventually_lt_const hε] with n h2 ht' p hp'
    obtain ⟨_, hl', hu, _⟩ := (h n h2).members p hp'
    obtain ⟨hlo, hhi⟩ := log_comparison h2 (h n h2).large hl' hu
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  · have h1 : Tendsto (fun n : ℕ => 1 / (1 + 3 / (n : ℝ))) atTop (𝓝 1) := by
      simpa using (ht.const_add 1).inv₀ (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 2] with n h2
      exact (relative_prediction h2 (h n h2).large).1
    · filter_upwards [eventually_ge_atTop 2] with n h2
      exact (relative_prediction h2 (h n h2).large).2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    · exact hp.mono fun _ h0 => h0.le
    · filter_upwards [hp, hn.eventually_ge_atTop 1] with n h0 h1
      exact le_mul_of_one_le_left h0.le h1

/-! ## Exactly n consecutive primes -/

def interval (X Y : ℕ) : Finset ℕ := (Finset.Icc X Y).filter Nat.Prime

theorem mem_interval {X Y p : ℕ} :
    p ∈ interval X Y ↔ X ≤ p ∧ p ≤ Y ∧ p.Prime := by
  simp only [interval, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem interval_eq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    interval (Nat.nth Nat.Prime r) (Nat.nth Nat.Prime (r + (n - 1))) =
      (Finset.Ico r (r + n)).image (Nat.nth Nat.Prime) := by
  ext p
  rw [mem_interval, Finset.mem_image]
  constructor
  · rintro ⟨hl, hu, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    rw [← Nat.nth_count hp] at hl hu
    have := prime_mono.le_iff_le.mp hl
    have := prime_mono.le_iff_le.mp hu
    rw [Finset.mem_Ico]
    omega
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
    exact ⟨prime_mono.monotone hl, prime_mono.monotone (by omega), Nat.prime_nth_prime _⟩

theorem interval_card {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    (interval (Nat.nth Nat.Prime r) (Nat.nth Nat.Prime (r + (n - 1)))).card = n := by
  rw [interval_eq hn, Finset.card_image_of_injective _ prime_mono.injective, Nat.card_Ico]
  omega

/-! ## All primes in a fixed class in (X, 2X] -/

def progression (n X : ℕ) :=
  (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ residue n [MOD modulus n])

def classBlock (n X : ℕ) := progression n (2 * X) \ progression n X

theorem mem_progression {n X p : ℕ} : p ∈ progression n X ↔
    p ≤ X ∧ p.Prime ∧ p ≡ residue n [MOD modulus n] := by
  rw [progression, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.pos, h.1⟩, h.2⟩⟩

theorem mem_classBlock {n X p : ℕ} : p ∈ classBlock n X ↔
    p.Prime ∧ X < p ∧ p ≤ 2 * X ∧ p ≡ residue n [MOD modulus n] := by
  rw [classBlock, Finset.mem_sdiff, mem_progression, mem_progression]
  constructor
  · rintro ⟨⟨hu, hP, hr⟩, h⟩
    exact ⟨hP, lt_of_not_ge (fun hl => h ⟨hl, hP, hr⟩), hu, hr⟩
  · rintro ⟨hP, hl, hu, hr⟩
    exact ⟨⟨hu, hP, hr⟩, fun h => (not_le_of_gt hl) h.1⟩

theorem class_card (n X : ℕ) : ((classBlock n X).card : ℝ) =
    ((progression n (2 * X)).card : ℝ) - (progression n X).card := by
  have hs : progression n X ⊆ progression n (2 * X) := by
    intro p hp
    obtain ⟨hl, hP, hr⟩ := mem_progression.mp hp
    exact mem_progression.mpr ⟨by omega, hP, hr⟩
  rw [classBlock, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]

theorem progression_pnt (n : ℕ) :
    Tendsto (fun X : ℕ => (progression n X).card * log X / X)
      atTop (𝓝 ((modulus n).totient : ℝ)⁻¹) := by
  let _ : NeZero (modulus n) := ⟨(modulus_pos n).ne'⟩
  simpa only [Function.comp_def, Nat.floor_natCast, progression] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (residue_coprime n)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem class_pnt (n : ℕ) :
    Tendsto (fun X : ℕ => (classBlock n X).card * log X / X)
      atTop (𝓝 ((modulus n).totient : ℝ)⁻¹) := by
  have h2 : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun X => show X ≤ 2 * X by omega) tendsto_id
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun X : ℕ => log (2 * X) / log X) atTop (𝓝 1) := by
    have H := (ht.const_div_atTop (log 2)).add_const 1
    rw [zero_add] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hx : 1 < (X : ℝ) := Nat.one_lt_cast.mpr hX
    simp only [Function.comp_def, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (zero_lt_one.trans hx).ne', add_div, div_self (Real.log_pos hx).ne']
  have H := ((((progression_pnt n).comp h2).const_mul 2).div hr one_ne_zero).sub (progression_pnt n)
  rw [div_one, two_mul, add_sub_cancel_right] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hx : 1 < (X : ℝ) := Nat.one_lt_cast.mpr hX
  have hx' := Real.log_pos hx
  have hx2 := Real.log_pos (show 1 < 2 * (X : ℝ) by linarith)
  have hx0 := zero_lt_one.trans hx
  simp only [Function.comp_def, Pi.div_apply, Nat.cast_mul, Nat.cast_ofNat, class_card]
  field_simp

/-- No uniformity in n is needed in the prime number theorem. -/
theorem class_many (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, (log X)^2 ≤ ((classBlock n X).card : ℝ) := by
  have hphi : 0 < ((modulus n).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (modulus_pos n))
  have ht : Tendsto (fun X : ℕ => (log X)^3 / X) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, ht.eventually_lt (class_pnt n) (inv_pos.mpr hphi)]
    with X hX h
  have hx : 1 < (X : ℝ) := Nat.one_lt_cast.mpr hX
  rw [div_lt_div_iff_of_pos_right (zero_lt_one.trans hx), pow_succ] at h
  exact (lt_of_mul_lt_mul_right h (Real.log_pos hx).le).le

theorem class_exists (n : ℕ) :
    ∃ X : ℕ, Sample n X (classBlock n X) ∧ (log X)^2 ≤ ((classBlock n X).card : ℝ) := by
  obtain ⟨X, hX, hcard⟩ := ((eventually_large n).and (class_many n)).exists
  refine ⟨X, ⟨hX, ?_, ?_⟩, hcard⟩
  · have hlog := Real.log_pos hX.X_gt
    exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hcard))
  · intro p hp
    obtain ⟨hP, hl, hu, hr⟩ := mem_classBlock.mp hp
    exact ⟨hP, hl.le, hu, hr⟩

/-- Explicit lower bound with coefficient tending to one. -/
theorem total_lower {n X : ℕ} {s : Finset ℕ} (hn : 2 ≤ n)
    (h : Sample n X s) (hc : (log X)^2 ≤ (s.card : ℝ)) :
    1 / (1 + 3 / (n : ℝ)) * (log n * log X) ≤ predictedTotal n X s := by
  have hx := Real.log_pos h.large.X_gt
  have hl := Real.log_pos (Nat.one_lt_cast.mpr hn : 1 < (n : ℝ))
  have hr := (le_div_iff₀ (div_pos hl hx)).mp (relative_prediction hn h.large).1
  rw [h.total hn]
  calc
    _ = (log X)^2 * (1 / (1 + 3 / (n : ℝ)) * (log n / log X)) := by
      field_simp
    _ ≤ _ := mul_le_mul hc hr (by positivity) (Nat.cast_nonneg _)

/-- The predicted total diverges on the entire residue-class sample, although
each actual observation is zero. This statement has no external hypothesis. -/
theorem sample_size :
    ∃ X : ℕ → ℕ, Limits X (fun n => classBlock n (X n)) ∧
      (∀ n : ℕ, 2 ≤ n → (log (X n))^2 ≤ ((classBlock n (X n)).card : ℝ) ∧
        1 / (1 + 3 / (n : ℝ)) * (log n * log (X n)) ≤
          predictedTotal n (X n) (classBlock n (X n))) ∧
      Tendsto (fun n => predictedTotal n (X n) (classBlock n (X n))) atTop atTop := by
  choose X hs hc using class_exists
  have hg : Tendsto (fun n => (classBlock n (X n)).card) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hlog : (n : ℝ) ≤ log (X n) := by nlinarith [(hs n).large.log_ge]
    change n ≤ (classBlock n (X n)).card
    exact_mod_cast (show (n : ℝ) ≤ ((classBlock n (X n)).card : ℝ) by nlinarith [hc n])
  have hm := limits (X := X) (s := fun n => classBlock n (X n)) (fun n _ => hs n) hg
  refine ⟨X, hm, fun n hn => ⟨hc n, total_lower hn (hs n) (hc n)⟩, ?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : 2 ≤ n := by omega
  have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlo := Real.log_pos (Nat.one_lt_cast.mpr hn' : 1 < (n : ℝ))
  have hl : 1 + 3 / (n : ℝ) ≤ log (X n) := by
    have h3 := (div_le_one hn0).mpr hn3
    nlinarith [(hs n).large.log_ge]
  refine le_trans ?_ (total_lower hn' (hs n) (hc n))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hl hlo.le

end

end PrimeFactorWindows.Strings
