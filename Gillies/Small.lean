module

public import Gillies.Base
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section

/-!
# A uniform relative-mean obstruction in the subpower range

On the primes X < p ≤ 2X, every upper endpoint between 4X and 6X gives
the same count above √X. The two extreme proposed means are separated
by a fixed relative amount, even after averaging with arbitrary weights.
The individual means here tend to zero.
-/

open Filter
open scoped Topology

namespace PrimeFactorWindows.Small

theorem block_bounds {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X) :
    p.Prime ∧ X < p ∧ p < 2 * X := by
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  have hprime := (Finset.mem_filter.mp hp).2
  obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by omega)
  exact ⟨hprime, by omega, by omega⟩

/-- Order and quadratic-residue constraints for a prime divisor of
a Mersenne number with odd prime exponent. -/
theorem divisor_constraints {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hd : q ∣ mersenne p) : ∃ k : ℕ, 0 < k ∧ q = 2*k*p+1 ∧ (k%4=0 ∨ (k+p)%4=0) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨t,ht⟩ := hd
    simp only [mersenne,hj,pow_succ] at ht
    have H : 0 < (2:ℕ)^j := by positivity
    omega
  have hqgt : 2 < q := by have := hq.two_le; omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ¬ ((2:ℕ):ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hqgt
  have hpos : 0 < (2:ℕ)^p := by positivity
  have hv : mersenne p + 1 = 2^p := Nat.sub_add_cancel hpos
  have hc := congrArg (fun n : ℕ => (n : ZMod q)) hv
  push_cast at hc
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hc
  have hpow : (2 : ZMod q)^p = 1 := hc.symm
  have hord : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h | h
    · have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
      have : (1 : ZMod q) = 0 := by linear_combination h21
      exact (one_ne_zero this).elim
    · exact h
  have hpd : p ∣ q-1 := hord ▸ (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one htwo))
  have hoq := hq.eq_two_or_odd.resolve_left hq2
  have hop := hp.odd_of_ne_two (by omega)
  have hcop := (Nat.coprime_two_right.mpr hop).symm
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega) hpd
  have hqe : q = 2*k*p+1 := by
    calc q = (q-1)+1 := by omega
         _ = _ := by rw [hk]; ring
  refine ⟨k,?_,hqe,?_⟩
  · by_contra! hz; have : k=0 := by omega
    simp [this] at hqe; omega
  · obtain ⟨j,hj⟩ := hop
    have hsq : IsSquare (2 : ZMod q) := by
      refine ⟨(2 : ZMod q)^(j+1),?_⟩
      rw [← pow_add,show j+1+(j+1)=p+1 by omega,pow_succ,hpow,one_mul]
    have he := (ZMod.exists_sq_eq_two_iff hq2).mp hsq
    have hmod : 2*k*p+1 ≡ 2*(k%8)*(p%8)+1 [MOD 8] :=
      (((Nat.ModEq.refl 2).mul (Nat.mod_modEq _ _).symm).mul (Nat.mod_modEq _ _).symm).add_right 1
    change (2*k*p+1)%8 = (2*(k%8)*(p%8)+1)%8 at hmod
    rw [←hqe] at hmod
    have hrs : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases hrs with h | h | h | h <;> rw [h] at hmod <;> omega

theorem only_small_divisor {X p q : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    (hq : q ∈ (mersenne p).primeFactors) (hu : q ≤ 6 * X) :
    q = 2 * p + 1 ∧ p % 4 = 3 := by
  obtain ⟨hprime, hlo, _⟩ := block_bounds hX hp
  obtain ⟨k, hk, hqk, hmod⟩ := divisor_constraints hprime (by omega)
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hk2 : k ≤ 2 := by
    by_contra! h
    have : 6 * p ≤ 2 * k * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨j, hj⟩ := hprime.odd_of_ne_two (by omega)
  interval_cases k <;> norm_num at hqk <;> omega

/-- The gap is closed at both ends. -/
theorem dyadic_gap {X p q : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    (hq : q ∈ (mersenne p).primeFactors) (hl : 4 * X ≤ q) (hu : q ≤ 6 * X) : False := by
  have he := (only_small_divisor hX hp hq hu).1
  have hlt := (block_bounds hX hp).2.2
  omega

def indicator (p : ℕ) : ℕ := if 2 * p + 1 ∈ (mersenne p).primeFactors then 1 else 0

/-- The whole interval of possible upper endpoints gives one indicator. -/
theorem count_eq_indicator {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    {B : ℝ} (hl : 4 * X ≤ B) (hu : B ≤ 6 * X) :
    realCount (Real.sqrt X) B p = indicator p := by
  obtain ⟨_, hpL, hpU⟩ := block_bounds hX hp
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hleft : Real.sqrt X ≤ ((2 * p + 1 : ℕ) : ℝ) :=
    (Real.sqrt_lt_self_iff.mpr hX1).le.trans (by exact_mod_cast (show X ≤ 2 * p + 1 by omega))
  have hright : ((2 * p + 1 : ℕ) : ℝ) ≤ B := by
    exact le_trans (by exact_mod_cast (show 2 * p + 1 ≤ 4 * X by omega) :
      ((2 * p + 1 : ℕ) : ℝ) ≤ 4 * X) hl
  have he : ((mersenne p).primeFactors.filter fun q : ℕ =>
      Real.sqrt X ≤ (q : ℝ) ∧ (q : ℝ) ≤ B) =
      (if 2 * p + 1 ∈ (mersenne p).primeFactors then {2 * p + 1} else ∅) := by
    ext q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hq, _, hr⟩
      have hq6 : q ≤ 6 * X := by exact_mod_cast hr.trans hu
      have he := (only_small_divisor hX hp hq hq6).1
      subst q
      simp only [ite_eq_left hq, Finset.mem_singleton]
    · split_ifs with h
      · intro hmem
        obtain rfl := Finset.mem_singleton.mp hmem
        exact ⟨h, hleft, hright⟩
      · simp
  unfold realCount indicator
  rw [he]
  split <;> simp

theorem class_one_zero {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    (hclass : p % 4 = 1) {B : ℝ} (hl : 4 * X ≤ B) (hu : B ≤ 6 * X) :
    realCount (Real.sqrt X) B p = 0 := by
  rw [count_eq_indicator hX hp hl hu, indicator]
  apply ite_eq_right
  intro h
  have hlt := (block_bounds hX hp).2.2
  have h3 := (only_small_divisor hX hp h (by omega)).2
  omega

/-! ## Comparison of the two proposed means -/

noncomputable def step (X : ℕ) : ℝ := Real.log (Real.log (6 * X) / Real.log (4 * X))

theorem mean_formula {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X) (B : ℝ) :
    gilliesMean p (Real.sqrt X) B = Real.log (Real.log B / Real.log (2 * p)) := by
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlo := (block_bounds hX hp).2.1
  have hl : Real.sqrt X ≤ 2 * p :=
    (Real.sqrt_lt_self_iff.mpr hX1).le.trans (by exact_mod_cast (show X ≤ 2 * p by omega))
  rw [gilliesMean, max_eq_right hl]

theorem mean_pos {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    {B : ℝ} (hl : 4 * X ≤ B) : 0 < gilliesMean p (Real.sqrt X) B := by
  obtain ⟨_, hlo, hhi⟩ := block_bounds hX hp
  have h1 : (1 : ℝ) < 2 * p := by exact_mod_cast (show 1 < 2 * p by omega)
  have h2 : (2 : ℝ) * p < 4 * X := by exact_mod_cast (show 2 * p < 4 * X by omega)
  rw [mean_formula hX hp]
  exact Real.log_pos ((one_lt_div (Real.log_pos h1)).2
    (Real.log_lt_log (by linarith) (h2.trans_le hl)))

theorem mean_step {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X) :
    gilliesMean p (Real.sqrt X) (6 * X) = gilliesMean p (Real.sqrt X) (4 * X) + step X := by
  have hlo := (block_bounds hX hp).2.1
  have h4 : 0 < Real.log (4 * (X : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 4 * X by omega))
  have h6 : 0 < Real.log (6 * (X : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 6 * X by omega))
  have h2 : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 2 * p by omega))
  rw [mean_formula hX hp, mean_formula hX hp, step, Real.log_div h6.ne' h2.ne',
    Real.log_div h4.ne' h2.ne', Real.log_div h6.ne' h4.ne']
  ring

/-- A logarithmic upper bound used for both endpoints. -/
theorem mean_mul_log_le {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    {B d : ℝ} (hl : 4 * X ≤ B) (hd : 0 < d) (hu : B ≤ d * (2 * p)) :
    gilliesMean p (Real.sqrt X) B * Real.log (2 * p) ≤ Real.log d := by
  have hlo := (block_bounds hX hp).2.1
  have h2 : 1 < (2 : ℝ) * p := by exact_mod_cast (show 1 < 2 * p by omega)
  have h2' : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos h2
  have hB : 1 < B := lt_of_lt_of_le (by exact_mod_cast (show 1 < 4 * X by omega) :
    (1 : ℝ) < 4 * X) hl
  rw [mean_formula hX hp]
  calc
    _ ≤ (Real.log B / Real.log (2 * p) - 1) * Real.log (2 * p) :=
      mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (div_pos (Real.log_pos hB) h2')) h2'.le
    _ = Real.log B - Real.log (2 * p) := by rw [sub_mul, div_mul_cancel₀ _ h2'.ne', one_mul]
    _ ≤ Real.log d := by
      have H := Real.log_le_log (by linarith : 0 < B) hu
      rw [Real.log_mul hd.ne' (by linarith)] at H
      linarith

theorem step_mul_log_ge {X : ℕ} (hX : 2 ≤ X) :
    Real.log (3 / 2) ≤ step X * Real.log (6 * X) := by
  have h4 : 0 < Real.log (4 * (X : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 4 * X by omega))
  have h6 : 0 < Real.log (6 * (X : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 6 * X by omega))
  have hratio : Real.log (6 * X) - Real.log (4 * X) = Real.log (3 / 2) := by
    have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  calc
    _ = (1 - (Real.log (6 * X) / Real.log (4 * X))⁻¹) * Real.log (6 * X) := by
      rw [inv_div, sub_mul, one_mul, div_mul_cancel₀ _ h6.ne', hratio]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos h6 h4)) h6.le

/-- Comparing 2^4 with (3/2)^7 and 3^7 with 2p avoids any numerical
approximation to logarithms. -/
theorem mean_le_twice_step {X p : ℕ} (hX : 2187 ≤ X) (hp : p ∈ primeBlock 1 2 1 X) :
    gilliesMean p (Real.sqrt X) (4 * X) ≤ 2 * step X := by
  have hX2 : 2 ≤ X := by omega
  have hlo := (block_bounds hX2 hp).2.1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : (X : ℝ) < p := by exact_mod_cast hlo
  have hl2 : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos (by exact_mod_cast
    (show 1 < 2 * p by omega))
  have hc : 4 * Real.log 2 ≤ 7 * Real.log (3 / 2) := by
    have H := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4)
      (by norm_num : (2 : ℝ) ^ 4 ≤ (3 / 2) ^ 7)
    rw [Real.log_pow, Real.log_pow] at H
    norm_num at H
    exact H
  have h3 : 7 * Real.log 3 ≤ Real.log (2 * p) := by
    have H := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 7)
      (by exact_mod_cast (show 3 ^ 7 ≤ 2 * p by omega) : (3 : ℝ) ^ 7 ≤ 2 * p)
    rw [Real.log_pow] at H
    norm_num at H
    exact H
  have hb : 7 * Real.log (6 * X) ≤ 8 * Real.log (2 * p) := by
    have H := Real.log_le_log (by positivity : 0 < 6 * (X : ℝ))
      (show (6 : ℝ) * X ≤ 3 * (2 * p) by linarith)
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)] at H
    linarith
  have hm := mean_mul_log_le hX2 hp (B := 4 * X) le_rfl (d := 2) (by norm_num) (by linarith)
  have hs := step_mul_log_ge hX2
  have hspos : 0 < step X := by
    have h4 : 0 < Real.log (4 * (X : ℝ)) := Real.log_pos (by exact_mod_cast
      (show 1 < 4 * X by omega))
    exact Real.log_pos ((one_lt_div h4).2
      (Real.log_lt_log (by positivity) (by linarith)))
  apply le_of_mul_le_mul_right _ hl2
  linarith only [hm, hs, hc, mul_le_mul_of_nonneg_left hb hspos.le]

/-! ## The comparison survives arbitrary weighting -/

noncomputable def prediction (X : ℕ) (w : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ p ∈ primeBlock 1 2 1 X, w p * gilliesMean p (Real.sqrt X) B

noncomputable def observation (X : ℕ) (w : ℕ → ℝ) (B : ℝ) : ℝ :=
  average (primeBlock 1 2 1 X) w (realCount (Real.sqrt X) B)

theorem prediction_pos {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) {B : ℝ} (hl : 4 * X ≤ B) :
    0 < prediction X w B := by
  obtain ⟨p, hp, hw'⟩ := (Finset.sum_pos_iff_of_nonneg hw.nonneg).mp
    (show 0 < ∑ p ∈ primeBlock 1 2 1 X, w p by rw [hw.total]; norm_num)
  exact Finset.sum_pos' (fun q hq => mul_nonneg (hw.nonneg q hq) (mean_pos hX hq hl).le)
    ⟨p, hp, mul_pos hw' (mean_pos hX hp hl)⟩

theorem observation_eq {X : ℕ} (hX : 2 ≤ X) (w : ℕ → ℝ) {B : ℝ}
    (hl : 4 * X ≤ B) (hu : B ≤ 6 * X) :
    observation X w B = average (primeBlock 1 2 1 X) w indicator := by
  unfold observation average
  apply Finset.sum_congr rfl
  intro p hp
  rw [count_eq_indicator hX hp hl hu]

theorem prediction_step {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) :
    prediction X w (6 * X) = prediction X w (4 * X) + step X := by
  calc
    _ = ∑ p ∈ primeBlock 1 2 1 X,
        (w p * gilliesMean p (Real.sqrt X) (4 * X) + w p * step X) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mean_step hX hp, mul_add]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.total, one_mul, prediction]

theorem prediction_le_twice_step {X : ℕ} (hX : 2187 ≤ X) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) :
    prediction X w (4 * X) ≤ 2 * step X := by
  calc
    _ ≤ ∑ p ∈ primeBlock 1 2 1 X, w p * (2 * step X) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (mean_le_twice_step hX hp)
        (hw.nonneg p hp)
    _ = _ := by rw [← Finset.sum_mul, hw.total, one_mul]

theorem relative_gap {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 3 * a ≤ 2 * b) :
    (1 : ℝ) / 5 ≤ max |y / a - 1| |y / b - 1| := by
  by_contra hc
  obtain ⟨ha', hb'⟩ := max_lt_iff.mp (lt_of_not_ge hc)
  have hy₀ := (div_lt_iff₀ ha).mp (show y / a < 6 / 5 by
    linarith [(abs_lt.mp ha').2])
  have hy₁ := (lt_div_iff₀ hb).mp (show 4 / 5 < y / b by
    linarith [(abs_lt.mp hb').1])
  linarith

/-- No choices of sampling weights can give relative accuracy in both windows. -/
theorem relative_mean_failure {X : ℕ} (hX : 2187 ≤ X) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) :
    (1 : ℝ) / 5 ≤ max
      |observation X w (4 * X) / prediction X w (4 * X) - 1|
      |observation X w (6 * X) / prediction X w (6 * X) - 1| := by
  have hX2 : 2 ≤ X := by omega
  have h46 : (4 : ℝ) * X ≤ 6 * X := by exact_mod_cast (show 4 * X ≤ 6 * X by omega)
  rw [observation_eq hX2 w le_rfl h46, observation_eq hX2 w h46 le_rfl]
  apply relative_gap (prediction_pos hX2 hw le_rfl) (prediction_pos hX2 hw h46)
  linarith [prediction_step hX2 hw, prediction_le_twice_step hX hw]

theorem not_both_relative_limits {w : ℕ → ℕ → ℝ}
    (hw : ∀ᶠ X in atTop, Weights (primeBlock 1 2 1 X) (w X)) :
    ¬ (Tendsto (fun X => observation X (w X) (4 * X) / prediction X (w X) (4 * X))
         atTop (𝓝 1) ∧
       Tendsto (fun X => observation X (w X) (6 * X) / prediction X (w X) (6 * X))
         atTop (𝓝 1)) := by
  rintro ⟨h₄, h₆⟩
  have hf := (hw.and (eventually_ge_atTop 2187)).and
    ((Metric.tendsto_nhds.mp h₄ (1 / 5) (by norm_num)).and
      (Metric.tendsto_nhds.mp h₆ (1 / 5) (by norm_num)))
  obtain ⟨X, ⟨hwX, hX⟩, h4, h6⟩ := hf.exists
  rw [Real.dist_eq] at h4 h6
  exact (not_lt_of_ge (relative_mean_failure hX hwX)) (max_lt_iff.mpr ⟨h4, h6⟩)

/-! ## All window hypotheses and the vanishing mean -/

theorem large_square_bound {X : ℕ} (hX : 16 ≤ X) :
    (6 * X) ^ 2 < 2 ^ X := by
  induction X, hX using Nat.le_induction with
  | base => decide
  | succ X hX ih =>
    rw [pow_succ 2 X]
    nlinarith [Nat.mul_le_mul_right X hX]

theorem window_conditions {X p : ℕ} (hX : 16 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    {B : ℝ} (hl : 4 * X ≤ B) (hu : B ≤ 6 * X) :
    p.Prime ∧ 1 < Real.sqrt X ∧ Real.sqrt X < B ∧ 2 * p < B ∧ B < Real.sqrt (mersenne p) := by
  obtain ⟨hP, hlo, hhi⟩ := block_bounds (by omega) hp
  have h1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hB : (2 : ℝ) * p < B :=
    lt_of_lt_of_le (by exact_mod_cast (show 2 * p < 4 * X by omega)) hl
  have hs : Real.sqrt X < B := (Real.sqrt_lt_self_iff.mpr h1).trans_le
    (le_trans (by linarith : (X : ℝ) ≤ 4 * X) hl)
  have hB0 : 0 ≤ B := le_trans (by positivity) hl
  refine ⟨hP, ?_, hs, hB, (Real.lt_sqrt hB0).2 ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) h1
  have hpow : 2 ^ X < (2 : ℕ) ^ p := Nat.pow_lt_pow_right (by decide) hlo
  have hsquare : (6 * X) ^ 2 < mersenne p := by
    have := large_square_bound hX
    unfold mersenne
    omega
  exact lt_of_le_of_lt (pow_le_pow_left₀ hB0 hu 2) (by exact_mod_cast hsquare)

theorem ratio_growth {B : ℕ → ℝ} (hl : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ B X) :
    Tendsto (fun X => B X / Real.sqrt X) atTop atTop := by
  have hs : Tendsto (fun X : ℕ => Real.sqrt X) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ hs
  filter_upwards [hl] with X hX
  calc
    Real.sqrt X = X / Real.sqrt X := Real.div_sqrt.symm
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) X])
      (Real.sqrt_nonneg _)

/-- Uniformly over the whole dyadic block and the full interval of upper endpoints. -/
theorem subpower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ primeBlock 1 2 1 X, ∀ B : ℝ,
      4 * X ≤ B → B ≤ 6 * X → Real.log B < ε * p := by
  have ht : Tendsto (fun X : ℕ => Real.log (6 * X) / X) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop (1 / 6) 0 1 (by norm_num)).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, pow_one, add_zero, ← mul_assoc, one_div,
      inv_mul_cancel₀ (by norm_num : (6 : ℝ) ≠ 0), one_mul] using H
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with X hX h
  intro p hp B hl hu
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpX : (X : ℝ) < p := by exact_mod_cast (block_bounds hX hp).2.1
  have h₁ := (div_lt_iff₀ hX0).mp h
  exact lt_of_le_of_lt (Real.log_le_log (by linarith : 0 < B) hu)
    (h₁.trans (mul_lt_mul_of_pos_left hpX hε))

theorem means_vanish (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ primeBlock 1 2 1 X, ∀ B : ℝ, 4 * X ≤ B → B ≤ 6 * X →
      0 < gilliesMean p (Real.sqrt X) B ∧ gilliesMean p (Real.sqrt X) B < ε := by
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (Real.log 3)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hε)] with X hX h
  intro p hp B hl hu
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hpX : (X : ℝ) < p := by exact_mod_cast (block_bounds hX hp).2.1
  have hm := mean_pos hX hp hl
  refine ⟨hm, lt_of_le_of_lt ((le_div_iff₀ (Real.log_pos hX1)).2 ?_) h⟩
  have hlo : Real.log X ≤ Real.log (2 * p) := Real.log_le_log (by linarith) (by linarith)
  exact (mul_le_mul_of_nonneg_left hlo hm.le).trans
    (mean_mul_log_le hX hp hl (by norm_num) (by linarith))

end PrimeFactorWindows.Small
