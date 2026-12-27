module

public import Gillies.Blocks
public import Gillies.Small

@[expose] public section

/-! Admissibility for the two polynomial families in Sections 6 and 8. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Polynomial

def block := primeBlock 1 2 1

def high (s : NNReal) (F : ℕ → ℝ) (X : ℕ) := F X ^ Real.exp (s : ℝ)

/-- The upper endpoint has sublinear logarithm. -/
theorem sublinear {F : ℕ → ℝ} (s : NNReal)
    (hf : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ F X ∧ F X ≤ (X : ℝ) ^ 2) :
    Tendsto (fun X => Real.log (high s F X) / (X : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ) / X) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, add_zero, one_mul] using H
  have h := ht.const_mul (Real.exp (s : ℝ) * 2)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [hf, eventually_ge_atTop 1] with X hf' hX
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have h1 : 1 < F X := by linarith [hf'.1]
    exact div_nonneg (Real.log_nonneg (Real.one_lt_rpow h1 (Real.exp_pos (s : ℝ))).le)
      (Nat.cast_nonneg X)
  · filter_upwards [hf, eventually_gt_atTop 0] with X hf' hX
    have h0 : 0 < F X := (show (0 : ℝ) < 4 * X by positivity).trans_le hf'.1
    rw [high, Real.log_rpow h0, ← mul_div_assoc, mul_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa using Real.log_le_log h0 hf'.2

theorem power_bound {B : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hB : ∀ᶠ X : ℕ in atTop, 0 < B X)
    (hl : Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ block X, B X < (mersenne p : ℝ) ^ θ := by
  have ht := hl.eventually_lt_const (mul_pos hθ Blocks.log_two_pos)
  filter_upwards [hB, ht, eventually_ge_atTop 2] with X hB' h hX p hp
  obtain ⟨hprime, hp', _⟩ := Small.block_bounds hX hp
  have hp0 : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr hprime.pos
  have hh : (X : ℝ) ≤ (p : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hp'
  apply (Real.log_lt_log_iff hB' (by positivity)).mp
  rw [Real.log_rpow hp0]
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  calc
    _ < θ * Real.log 2 * X := (div_lt_iff₀ hx).mp h
    _ = θ * ((X : ℝ) * Real.log 2) := by ring
    _ ≤ θ * (((p : ℝ) - 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh Blocks.log_two_pos.le) hθ.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Blocks.log_bounds hprime.pos).1 hθ.le

theorem ratio_growth {s : NNReal} {F A : ℕ → ℝ} (hs : 0 < s)
    (hf : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ F X)
    (ha : ∀ᶠ X : ℕ in atTop, F X ≤ A X ∧ A X ≤ 2 * F X) :
    Tendsto (fun X => high s F X / A X) atTop atTop := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h := tendsto_atTop_mono' _ hf (Blocks.linear (by norm_num : (0 : ℝ) < 4))
  have he := (tendsto_rpow_atTop (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs'))).comp h
  refine tendsto_atTop_mono' _ ?_ (he.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [ha, h.eventually_gt_atTop 0] with X ha' hX
  change F X ^ (Real.exp (s : ℝ) - 1) / 2 ≤ high s F X / A X
  rw [Real.rpow_sub hX, Real.rpow_one, div_div, high]
  exact div_le_div_of_nonneg_left (by positivity) (hX.trans_le ha'.1) (by linarith [ha'.2])


theorem valid {F A : ℕ → ℝ} {s : NNReal} (hs : 0 < s)
    (hf : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ F X ∧ F X ≤ (X : ℝ) ^ 2)
    (ha : ∀ᶠ X in atTop, F X ≤ A X ∧ A X ≤ 2 * F X)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ block X,
      |gilliesMean p (A X) (high s F X) - (s : ℝ)| < ε) :
    FullAdmissible block A (high s F) s := by
  have ht := ratio_growth hs (hf.mono (fun _ h => h.1)) ha
  have h1 : ∀ᶠ X in atTop, 1 < A X ∧ A X < high s F X ∧ 4 * (X : ℝ) ≤ A X := by
    filter_upwards [hf, ha, ht.eventually_gt_atTop 1, eventually_ge_atTop 1] with X h h' hu hx
    have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have hl := h.1.trans h'.1
    have hl' : 1 < A X := by linarith
    exact ⟨hl', (one_lt_div (zero_lt_one.trans hl')).mp hu, hl⟩
  have hu := power_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (h1.mono fun _ h => zero_lt_one.trans (h.1.trans h.2.1)) (sublinear s hf)
  have he : block = Blocks.sample 1 2 := funext fun X => (Blocks.dyadic X).symm
  refine ⟨⟨hs, block_card_tendsto (by decide : 0 < 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 1), ht, ?_, ?_, hr⟩, ?_, ?_⟩
  · rw [he]
    exact Blocks.numbers zero_lt_one 2
  · filter_upwards [hu, h1, eventually_ge_atTop 2] with X h h' hx p hp
    rw [Real.sqrt_eq_rpow]
    exact ⟨(Small.block_bounds hx hp).1, h'.1, h'.2.1, h p hp⟩
  · filter_upwards [h1, eventually_ge_atTop 2] with X h hx p hp
    have hp' : (p : ℝ) < 2 * X := by exact_mod_cast (Small.block_bounds hx hp).2.2
    linarith [h.2.2, h.2.1]
  · rw [he]
    exact Blocks.exponents zero_lt_one 2

def square (X : ℕ) := (X : ℝ)^2

theorem square_bounds :
    ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ square X ∧ square X ≤ (X : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 4] with X hX
  have h4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  exact ⟨by unfold square; nlinarith, le_rfl⟩

theorem square_exact (s : NNReal) :
    ∀ᶠ X in atTop, ∀ p ∈ block X, gilliesMean p (square X) (high s square X) = s := by
  filter_upwards [square_bounds, eventually_ge_atTop 2] with X h hx p hp
  have hp' : (p : ℝ) < 2 * X := by exact_mod_cast (Small.block_bounds hx hp).2.2
  have hx' : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hl : 1 < square X := by linarith [h.1]
  rw [gilliesMean, max_eq_left (show 2 * (p : ℝ) ≤ square X by linarith [h.1]),
    high, Real.log_rpow (zero_lt_one.trans hl), mul_div_cancel_right₀ _ (Real.log_pos hl).ne',
    Real.log_exp]

theorem square_valid {s : NNReal} (hs : 0 < s) :
    FullAdmissible block square (high s square) s := by
  apply valid hs square_bounds
  · exact Eventually.of_forall fun X => ⟨le_rfl, by unfold square; nlinarith [sq_nonneg (X : ℝ)]⟩
  · intro ε hε
    filter_upwards [square_exact s] with X h p hp
    simpa [h p hp]

end PrimeFactorWindows.Polynomial
