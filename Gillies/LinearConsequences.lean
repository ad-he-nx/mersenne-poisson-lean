module

public import Gillies.Continuous
public import Gillies.Residues
public import Gillies.Void

@[expose] public section

/-!
# Consequences for all linear upper endpoints in the dyadic gap

This file relates the congruence obstruction to a growing class of exponents,
computes the limiting two-endpoint bound for uniform weights, and gives the
literal extended-real lower limit superior for the continuous example.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Linear

noncomputable section

abbrev block := primeBlock 1 2 1

/-- All primes in (X, 2X] congruent to one modulo four. -/
def classOne (X : ℕ) := (block X).filter (fun p => p % 4 = 1)

/-- The closed interval itself contains no divisor. -/
theorem gap_zero {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ block X) :
    realCount (4 * X) (6 * X) p = 0 := by
  rw [realCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hf, hl, hu⟩ := Finset.mem_filter.mp hq
  exact Small.dyadic_gap hX hp hf (by exact_mod_cast hl) (by exact_mod_cast hu)

/-- A fixed progression in a narrower proportional block gives a growing
subset at every sufficiently large dyadic scale. -/
theorem class_grows : Tendsto (fun X => (classOne X).card) atTop atTop := by
  have hm : Tendsto (fun X : ℕ => X / 72 + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (72 * N)] with X hX
    omega
  apply tendsto_atTop_mono' _ _ ((Residues.sample_grows (by decide : Nat.Coprime 1 4)).comp hm)
  filter_upwards [eventually_ge_atTop 80] with X hX
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hmod⟩ := Finset.mem_filter.mp hp
  obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hprime⟩, hmod⟩
  dsimp only at hl hh
  omega

/-- Arbitrary probability weights restricted to the class give exact relative
error one, with a strictly positive denominator, throughout the whole strip. -/
theorem class_error {X : ℕ} (hX : 2 ≤ X) {B : ℝ} (hl : 4 * (X : ℝ) ≤ B)
    (hu : B ≤ 6 * X) {w : ℕ → ℝ} (hw : Weights (classOne X) w) :
    let m := average (classOne X) w (realCount (Real.sqrt X) B)
    let μ := ∑ p ∈ classOne X, w p * gilliesMean p (Real.sqrt X) B
    m = 0 ∧ 0 < μ ∧ |m / μ - 1| = 1 := by
  have hz : average (classOne X) w (realCount (Real.sqrt X) B) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    simp [Small.class_one_zero hX hp hm hl hu]
  dsimp only
  rw [hz]
  refine ⟨rfl, ?_, by norm_num⟩
  have hpos (p : ℕ) (hp : p ∈ classOne X) := Small.mean_pos hX (Finset.mem_filter.mp hp).1 hl
  obtain ⟨p, hp, hw'⟩ := (Finset.sum_pos_iff_of_nonneg hw.nonneg).mp
    (show 0 < ∑ p ∈ classOne X, w p by rw [hw.total]; norm_num)
  exact Finset.sum_pos' (fun q hq => mul_nonneg (hw.nonneg q hq) (hpos q hq).le)
    ⟨p, hp, mul_pos hw' (hpos p hp)⟩

def uniform (S : Finset ℕ) (_ : ℕ) : ℝ := (S.card : ℝ)⁻¹

theorem uniform_weights {S : Finset ℕ} (hs : S.Nonempty) : Weights S (uniform S) := by
  have h : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  refine ⟨fun _ _ => inv_nonneg.mpr h.le, ?_⟩
  rw [show (∑ p ∈ S, uniform S p) = (S.card : ℝ) * (S.card : ℝ)⁻¹ by
    simp [uniform, nsmul_eq_mul], mul_inv_cancel₀ h.ne']

theorem class_uniform :
    ∀ᶠ X in atTop, (classOne X).Nonempty ∧
      ∀ B ∈ Set.Icc (4 * (X : ℝ)) (6 * X),
        let w := uniform (classOne X)
        let m := average (classOne X) w (realCount (Real.sqrt X) B)
        let μ := ∑ p ∈ classOne X, w p * gilliesMean p (Real.sqrt X) B
        m = 0 ∧ 0 < μ ∧ |m / μ - 1| = 1 := by
  filter_upwards [class_grows.eventually_gt_atTop 0, eventually_ge_atTop 2] with X hs hX
  have hn := Finset.card_pos.mp hs
  exact ⟨hn, fun _ h => class_error hX h.1 h.2 (uniform_weights hn)⟩

/-! ## Exact two-endpoint comparison -/

def gap (X : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Small.prediction X w (6 * X) - Small.prediction X w (4 * X)) /
  (Small.prediction X w (6 * X) + Small.prediction X w (4 * X))

theorem step_pos {X : ℕ} (hX : 2 ≤ X) : 0 < Small.step X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 := Real.log_pos (show 1 < 4 * (X : ℝ) by linarith)
  exact Real.log_pos ((one_lt_div h4).mpr
    (Real.log_lt_log (by linarith : 0 < 4 * (X : ℝ)) (by linarith)))

theorem prediction_order {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ} (hw : Weights (block X) w) :
    0 < Small.prediction X w (4 * X) ∧
    Small.prediction X w (4 * X) < Small.prediction X w (6 * X) ∧
    Small.prediction X w (6 * X) - Small.prediction X w (4 * X) =
      log (log (6 * X) / log (4 * X)) := by
  rw [Small.prediction_step hX hw, add_sub_cancel_left]
  exact ⟨Small.prediction_pos hX hw le_rfl, lt_add_of_pos_right _ (step_pos hX), rfl⟩

theorem upper_four {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ} (hw : Weights (block X) w) :
    Small.prediction X w (4 * X) ≤ log (log (4 * X) / log (2 * X)) := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx2 := Real.log_pos (show 1 < 2 * (X : ℝ) by linarith)
  have hx4 := Real.log_pos (show 1 < 4 * (X : ℝ) by linarith)
  calc
    _ ≤ ∑ p ∈ block X, w p * log (log (4 * X) / log (2 * X)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Small.mean_formula hX hp]
      have hp' : (X : ℝ) < p := by exact_mod_cast (Small.block_bounds hX hp).2.1
      have hh := Real.log_le_log (by linarith : 0 < 2 * (X : ℝ))
        (show 2 * (X : ℝ) ≤ 2 * p by linarith)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hx4 (hx2.trans_le hh))
        (div_le_div_of_nonneg_left hx4.le hx2 hh)) (hw.nonneg p hp)
    _ = _ := by rw [← Finset.sum_mul, hw.total, one_mul]

theorem gap_lower {X : ℕ} (hX : 2187 ≤ X) {w : ℕ → ℝ} (hw : Weights (block X) w) :
    (1 : ℝ) / 5 ≤ gap X w := by
  have hX' : 2 ≤ X := by omega
  obtain ⟨hp, hl, _⟩ := prediction_order hX' hw
  rw [gap, le_div_iff₀ (add_pos (hp.trans hl) hp)]
  linarith [Small.prediction_step hX' hw, Small.prediction_le_twice_step hX hw]

theorem logarithmic_constant :
    (1 : ℝ) / 5 < log (3/2) / (2 * log 2 + log (3/2)) := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  have he := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem harmonic_choice {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let m := 2 * a * b / (a + b)
    max |m / a - 1| |m / b - 1| = (b-a) / (b+a) := by
  have hb := ha.trans_le hab
  have hg := div_nonneg (sub_nonneg.mpr hab) (add_pos hb ha).le
  have h1 : 2 * a * b / (a+b) / a - 1 = (b-a) / (b+a) := by
    rw [add_comm b a]
    field_simp
    ring
  have h2 : 2 * a * b / (a+b) / b - 1 = -((b-a) / (b+a)) := by
    rw [add_comm b a]
    field_simp
    ring
  dsimp only
  rw [h1, h2, abs_neg, abs_of_nonneg hg, max_self]

theorem uniform_prediction (X : ℕ) (B : ℝ) :
    Small.prediction X (uniform (block X)) B =
      Jump.prediction 2 X B / (block X).card := by
  unfold Small.prediction Jump.prediction uniform
  rw [Fixed.sample_eq, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]

/-- The expected discrepancy for the optimal scalar choice has the same
limit as the lower bound for the jumping endpoints in Theorem 4. -/
theorem uniform_gap_limit :
    Tendsto (fun X => gap X (uniform (block X))) atTop (𝓝 (Jump.bound 2)) := by
  have h4 := Fixed.prediction_limit (d := 4) le_rfl
  have h6 := Fixed.prediction_limit (by norm_num : (4 : ℝ) ≤ 6)
  have hc := Fixed.K_pos (d := 4) le_rfl
  have hh := Fixed.K_pos (by norm_num : (4 : ℝ) ≤ 6)
  have H := (h6.sub h4).div (h6.add h4) (add_pos hh hc).ne'
  have he : (Fixed.K 6 - Fixed.K 4) / (Fixed.K 6 + Fixed.K 4) = Jump.bound 2 := by
    have hc' : Fixed.K 4 = Jump.c 2 := by
      rw [Fixed.K_eq (by norm_num)]
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using Jump.coefficient_left 2
    rw [hc', Fixed.K_eq (by norm_num), Jump.coefficient_right (by norm_num), Jump.bound,
      add_sub_cancel_left, show Jump.c 2 + Jump.h 2 + Jump.c 2 = 2 * Jump.c 2 + Jump.h 2 by ring]
  rw [he] at H
  refine H.congr' ?_
  have hcard : Tendsto (fun X => (block X).card) atTop atTop :=
    block_card_tendsto (by decide) (by decide) le_rfl
  filter_upwards [eventually_ge_atTop 2, hcard.eventually_gt_atTop 0] with X hX hn
  have hn' : 0 < ((block X).card : ℝ) := Nat.cast_pos.mpr hn
  simp only [Pi.div_apply, gap, uniform_prediction]
  rw [← sub_mul, ← add_mul, mul_div_mul_right _ _ (Jump.scale_pos hX).ne',
    ← sub_div, ← add_div, div_div_div_cancel_right₀ hn'.ne']

/-- A direct cumulative sum of the divisor indicators over odd primes. -/
theorem cumulative (x : ℝ) :
    Fixed.Yreal x = ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => 2 < p),
      (Small.indicator p : ℝ) := by
  let S := (Nat.primesLE ⌊x⌋₊).filter (fun p => 2 < p)
  have he : Fixed.pairs ⌊x⌋₊ = S.filter (fun p => (2 * p + 1).Prime ∧ p % 4 = 3) := by
    ext p
    simp only [Fixed.mem_pairs, S, Finset.mem_filter, Nat.mem_primesLE]
    grind
  unfold Fixed.Yreal Fixed.Y
  rw [he, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, h2⟩ := Finset.mem_filter.mp hp
  simp only [Small.indicator, Fixed.indicator_iff (Nat.mem_primesLE.mp hp).2 h2]
  split <;> simp

/-- All the size and logarithm constraints hold simultaneously throughout
the strip, including for any prescribed sequence of linear endpoints. -/
theorem strip (t ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ B ∈ Set.Icc (4 * (X : ℝ)) (6 * X),
      t < B / Real.sqrt X ∧ ∀ p ∈ block X, p.Prime ∧ t < p ∧
        1 < Real.sqrt X ∧ Real.sqrt X < B ∧ 2 * p < B ∧ B < Real.sqrt (mersenne p) ∧
        log B < ε * p ∧ 0 < gilliesMean p (Real.sqrt X) B ∧
        gilliesMean p (Real.sqrt X) B < ε := by
  have hr := Small.ratio_growth (B := fun X => 4 * (X : ℝ)) (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [eventually_ge_atTop 16, Small.subpower ε hε, Small.means_vanish ε hε,
    hr.eventually_gt_atTop t, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t]
    with X hX hs hm ht hXt B hB
  refine ⟨ht.trans_le (div_le_div_of_nonneg_right hB.1 (Real.sqrt_nonneg _)), ?_⟩
  intro p hp
  obtain ⟨hp', h1, hl, hu, hb⟩ := Small.window_conditions hX hp hB.1 hB.2
  have hXp : (X : ℝ) < p := by exact_mod_cast (Small.block_bounds (by omega) hp).2.1
  exact ⟨hp', hXt.trans hXp, h1, hl, hu, hb, hs p hp B hB.1 hB.2, hm p hp B hB.1 hB.2⟩

/-- Both affine pieces on every real dyadic interval, including negative
integer powers of two. -/
theorem continuous_pieces (j : ℤ) {x : ℝ} (hl : (2 : ℝ) ^ j ≤ x) (hu : x < 2 * 2 ^ j) :
    ContinuousRule.upper x =
      if 2*x ≤ 3 * 2^j then 6 * 2^j else 12 * (x - 2^j) := by
  rw [ContinuousRule.upper, ContinuousRule.base_eq hl hu]
  split
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]
    ring

/-- The extended-real formulation also permits an unbounded error. -/
theorem le_limsup {e : ℕ → ℝ} {a : ℝ} (h : ∀ b : ℝ, b < a → ∃ᶠ n in atTop, b < e n) :
    (a : EReal) ≤ limsup (fun n => (e n : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨b, hb, ha⟩ := EReal.exists_between_coe_real hlt
  have hf : ∃ᶠ n in atTop, (b : EReal) ≤ (e n : EReal) :=
    (h b (EReal.coe_lt_coe_iff.mp ha)).mono fun _ h' => EReal.coe_le_coe_iff.mpr h'.le
  exact hb.not_ge (le_limsup_of_frequently_le hf)

theorem continuous_limsup :
    (ContinuousRule.bound : EReal) ≤
      limsup (fun X => (ContinuousRule.relativeError X : EReal)) atTop :=
  le_limsup fun _ h => ContinuousRule.relative_error_frequently h

end
end PrimeFactorWindows.Linear
