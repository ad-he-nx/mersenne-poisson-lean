module

public import Gillies.Target
public import Gillies.Sharp

@[expose] public section

/-! The integer examples in Sections 1 and 2. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Examples

def dilated (a : ℕ) (m : ℕ) : ℝ := endpoint a m

theorem dilated_example {c C a b : ℕ} (hc : 0 < c) (hC : c < C)
    (ha : 0 < a) (hab : a < b) (hs : 2 * b ≤ c) (hu : C ≤ 3 * a) :
    FullAdmissible (primeBlock c C 1) (dilated a) (dilated b) (rate a b) ∧
    ¬ Target.Pointwise (primeBlock c C 1) (dilated a) (dilated b) (rate a b) := by
  have hw := block_witness hc hC (le_refl 1) ha hab
    (by rcases hs.eq_or_lt with h|h; exact Or.inr ⟨h, rfl⟩; exact Or.inl h) hu
  refine ⟨⟨hw.1.toGillies (fun m => by unfold endpoint; positivity), ?_, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop (2*C), eventually_ge_atTop 4] with m h h' p hp
    have hupper := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlin : 2 * p ≤ endpoint b m := by
      calc
        _ ≤ (2 * C) * m := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hupper
        _ ≤ m * m := Nat.mul_le_mul_right m h
        _ ≤ 2 ^ m := sq_le_two_pow h'
        _ ≤ _ := Nat.pow_le_pow_right (by decide)
          (by simpa using Nat.mul_le_mul_right m (ha.trans hab))
    unfold dilated
    exact_mod_cast hlin
  · intro t
    filter_upwards [(Blocks.linear (by exact_mod_cast hc : 0 < (c : ℝ))).eventually_ge_atTop t]
      with m h p hp
    have hh : c * m + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact h.trans_lt (by exact_mod_cast (show c * m < p from hh))
  · apply Target.fails_at_k (k := 3) hw.1.positive_rate
    filter_upwards [eventually_gt_atTop 0] with m hm p hp
    obtain ⟨h₁,h₂,h₃⟩ := block_geometry hab hm
      (by rcases hs.eq_or_lt with h|h; exact Or.inr ⟨h, rfl⟩; exact Or.inl h) hu hp
    obtain ⟨_,_,hpos,hcube⟩ := window_geometry h₁ h₂ h₃
    rw [dilated, dilated, realCount_natCast]
    exact Nat.lt_succ_of_le (window_card_le_two hpos (by unfold endpoint; positivity) hcube)

theorem historical :
    FullAdmissible (primeBlock 68 72 1) (dilated 24) (dilated 34) (rate 24 34) ∧
    ¬ Target.Pointwise (primeBlock 68 72 1) (dilated 24) (dilated 34) (rate 24 34) := by
  apply dilated_example <;> decide

open Blocks

def lo := lower (1/4)
def hi := lower (1/2)
def logTwo := (Real.log 2).toNNReal

theorem square_bound {X p : ℕ} (hX : 0 < X) (hp : p ∈ sample 1 2 X) :
    hi X < Real.sqrt (mersenne p) := by
  have hl : X < p := by simpa using (mem.mp hp).2.1
  have hh : 2 ^ (X + 1) ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ one_le_two hl
  have he : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
  have h1 : (1 : ℝ) < 2 ^ X := one_lt_pow₀ one_lt_two hX.ne'
  rw [hi, lower, Real.lt_sqrt (by positivity), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 2 : ℝ) * X * (↑(2 : ℕ) : ℝ) = X by push_cast; ring, Real.rpow_natCast]
  rw [pow_succ] at hh
  linarith

theorem eighth {X p : ℕ} (hp : p ∈ sample 1 2 X) :
    (mersenne p : ℝ) < lo X ^ 8 := by
  have h := cap_pow (by norm_num : (0 : ℝ) < 1 / 4) (mem.mp hp).2.2
  norm_num at h
  exact h


theorem dyadic_geometry :
    ∀ᶠ X in atTop, ∀ p ∈ sample 1 2 X, 2 * (p : ℝ) < lo X ∧
      1 < lo X ∧ lo X < hi X ∧ hi X < Real.sqrt (mersenne p) ∧
      gilliesMean p (lo X) (hi X) = logTwo ∧ realCount (lo X) (hi X) p < 8 := by
  filter_upwards [above (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 2),
    eventually_gt_atTop 0] with X h hX p hp
  obtain ⟨hpr,_,hu⟩ := mem.mp hp
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hlin : 2 * (p : ℝ) < lo X := by unfold lo; linarith
  have hone : 1 < lo X := Real.one_lt_rpow one_lt_two (by positivity)
  have he : lo X < hi X :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (show (1 / 4 : ℝ) * X < 1 / 2 * X by linarith)
  refine ⟨hlin,hone,he,square_bound hX hp,?_,realCount_lt_of_pow hpr.pos hone (eighth hp)⟩
  change gilliesMean p (lower (1/4) X) (upper (fun m : ℕ => 1 / 2 * (m : ℝ)) X) = _
  rw [mean_eq (by norm_num : (0 : ℝ) < 1/4) hX hlin, mul_div_cancel_right₀ _ hx.ne',
    logTwo, Real.coe_toNNReal _ log_two_pos.le]
  norm_num

theorem dyadic_valid : FullAdmissible (sample 1 2) lo hi logTwo := by
  have ht : Tendsto (fun X : ℕ => (1 / 2 : ℝ) * X / X) atTop (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact (mul_div_cancel_right₀ _ (by positivity : (X : ℝ) ≠ 0)).symm
  refine ⟨⟨Real.toNNReal_pos.mpr log_two_pos, grows zero_lt_one one_lt_two,
    ratio_growth (f := fun m : ℕ => (1/2 : ℝ) * m)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) ht, numbers zero_lt_one 2, ?_, ?_⟩, ?_,
    exponents zero_lt_one 2⟩
  · filter_upwards [dyadic_geometry] with X h p hp
    obtain ⟨_,h1,h2,h3,_⟩ := h p hp
    exact ⟨(mem.mp hp).1,h1,h2,h3⟩
  · intro ε hε
    filter_upwards [dyadic_geometry] with X h p hp
    simpa [(h p hp).2.2.2.2.1]
  · filter_upwards [dyadic_geometry] with X h p hp
    exact ((h p hp).1.trans (h p hp).2.2.1).le

theorem dyadic_eight :
    FullAdmissible (primeBlock 1 2 1) lo hi logTwo ∧
    (∀ᶠ X in atTop, commonFloor 1 2 lo X = 7) ∧
    (∀ᶠ X in atTop, Target.fraction (primeBlock 1 2 1) lo hi 8 X = 0) ∧
    ¬ Target.Pointwise (primeBlock 1 2 1) lo hi logTwo := by
  rw [show primeBlock 1 2 1 = sample 1 2 from (funext dyadic).symm]
  have hc : ∀ᶠ X in atTop, ∀ p ∈ sample 1 2 X, realCount (lo X) (hi X) p < 8 :=
    dyadic_geometry.mono fun _ h p hp => (h p hp).2.2.2.2.2
  refine ⟨dyadic_valid, ?_, Target.fraction_zero hc,
    Target.fails_at_k dyadic_valid.positive_rate hc⟩
  have hcut : ∀ᶠ X in atTop, ∀ p ∈ sample 1 2 X, hi X < (mersenne p : ℝ) ^ ((1 : ℝ)/2) := by
    filter_upwards [dyadic_geometry] with X h p hp
    rw [← Real.sqrt_eq_rpow]
    exact (h p hp).2.2.2.1
  have hh := lower_bound zero_lt_one one_lt_two (by norm_num : (0 : ℝ) < 1/2)
    dyadic_valid hcut
  have hk : firstExcluded 1 2 (1/2) logTwo = 8 := by
    rw [firstExcluded, logTwo, Real.coe_toNNReal _ log_two_pos.le, Real.exp_log (by norm_num)]
    norm_num
  rw [hk] at hh
  filter_upwards [hh, eventually_gt_atTop 0] with X h hX
  exact le_antisymm (floor_le_of_bound (Real.one_lt_rpow one_lt_two (by positivity :
    (0 : ℝ) < 1/4 * X)) (fun _ hp => eighth hp)) h

end PrimeFactorWindows.Examples
