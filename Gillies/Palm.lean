module

public import Gillies.PalmBase

@[expose] public section

/-!
# Gap integrals for a stationary sequence of spacings

The base is a uniform open square. A quarter-turn preserves the law and makes the
first two gaps independent exponentials. The two formulas at the end compute the
average lengths of the subintervals corresponding to zero or one arrival by time L.
-/

open MeasureTheory Real Set

namespace PrimeFactorWindows.Palm

noncomputable section

private def side : Measure ℝ := volume.restrict (Ioo 0 1)

private instance side_probability : IsProbabilityMeasure side := by
  constructor
  simp [side, Real.volume_Ioo]

private theorem ae_side : ∀ᵐ x ∂side, x ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem rot_preserving : MeasurePreserving rot square square := by
  have H := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := 1))
  have he : (fun x : ℝ => 1 - x) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [he] at H
  have hs : MeasurePreserving (fun x : ℝ => 1 - x) side side := H
  exact ((MeasurePreserving.id side).prod hs).comp Measure.measurePreserving_swap

theorem rot_measurable : Measurable rot := rot_preserving.measurable

theorem gap_measurable : Measurable gap := by
  unfold gap
  fun_prop

theorem square_mem_ae :
    ∀ᵐ z ∂square, 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 := by
  change ∀ᵐ z ∂side.prod side, _
  filter_upwards [(measurePreserving_fst (ν := side)).quasiMeasurePreserving.ae ae_side,
    (measurePreserving_snd (μ := side)).quasiMeasurePreserving.ae ae_side] with z hx hy
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

theorem gap_pos_ae : ∀ᵐ z ∂square, 0 < gap z := by
  filter_upwards [square_mem_ae] with z hz using neg_pos.mpr (log_neg hz.1 hz.2.1)

private theorem side_integrable : Integrable (fun x => -log x) side := by
  rw [side, restrict_Ioo_eq_restrict_Ioc]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    intervalIntegral.intervalIntegrable_log').neg

private theorem side_integral : ∫ x, -log x ∂side = 1 := by
  rw [side, restrict_Ioo_eq_restrict_Ioc, integral_neg,
    ← intervalIntegral.integral_of_le zero_le_one, integral_log_from_zero]
  simp

theorem gap_integrable : Integrable gap square :=
  side_integrable.comp_fst side

theorem gap_integral : ∫ z, gap z ∂square = 1 := by
  change (∫ z, -log z.1 ∂side.prod side) = 1
  rw [integral_fun_fst (fun x => -log x), probReal_univ, one_smul, side_integral]

theorem gap_rot_integrable : Integrable (fun z => gap (rot z)) square :=
  side_integrable.comp_snd side

theorem zero_length_integrable (L : ℝ) :
    Integrable (fun z => max (gap z - L) 0) square :=
  (gap_integrable.sub (integrable_const L)).pos_part

theorem one_length_integrable (L : ℝ) :
    Integrable (fun z => min (gap z) (max (L - gap (rot z)) 0)) square :=
  gap_integrable.inf ((integrable_const L).sub gap_rot_integrable).pos_part

private theorem side_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : ℝ → ℝ) :
    (∫ x, (Ioc a b).indicator f x ∂side) = ∫ x in a..b, f x := by
  rw [integral_indicator measurableSet_Ioc, side, restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), intervalIntegral.integral_of_le hab]

/-- Integrating the excess of a standard exponential over a nonnegative threshold. -/
private theorem side_excess {L : ℝ} (hL : 0 ≤ L) :
    (∫ x, max (-log x - L) 0 ∂side) = exp (-L) := by
  have ha := exp_pos (-L)
  have hb : exp (-L) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  calc
    _ = ∫ x, (Ioc 0 (exp (-L))).indicator (fun u => -log u - L) x ∂side := by
      apply integral_congr_ae
      filter_upwards [ae_side] with x hx
      by_cases h : x ≤ exp (-L)
      · have ht := log_le_log hx.1 h
        rw [log_exp] at ht
        rw [indicator_of_mem (show x ∈ Ioc 0 (exp (-L)) from ⟨hx.1, h⟩),
          max_eq_left (by linarith)]
      · have ht := log_le_log ha (le_of_not_ge h)
        rw [log_exp] at ht
        rw [indicator_of_notMem (show x ∉ Ioc 0 (exp (-L)) from fun h' => h h'.2),
          max_eq_right (by linarith)]
    _ = ∫ x in 0..exp (-L), -log x - L := side_indicator le_rfl ha.le hb _
    _ = exp (-L) := by
      have hi : IntervalIntegrable (fun x => -log x) volume 0 (exp (-L)) :=
        intervalIntegral.intervalIntegrable_log'.neg
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_neg, intervalIntegral.integral_const,
        integral_log_from_zero, log_exp, smul_eq_mul]
      ring

/-- Average length producing no arrivals. -/
theorem zero_length_integral {L : ℝ} (hL : 0 ≤ L) :
    (∫ z, max (gap z - L) 0 ∂square) = exp (-L) := by
  change (∫ z, max (-log z.1 - L) 0 ∂side.prod side) = exp (-L)
  rw [integral_fun_fst (fun x => max (-log x - L) 0), probReal_univ, one_smul,
    side_excess hL]

private theorem side_capped {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, min (-log x) a ∂side) = 1 - exp (-a) := by
  have h (x : ℝ) : min (-log x) a = -log x - max (-log x - a) 0 := by
    rcases le_total (-log x) a with hx | hx
    · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), sub_zero]
    · rw [min_eq_right hx, max_eq_left (sub_nonneg.mpr hx)]
      ring
  simp_rw [h]
  rw [integral_sub side_integrable (show Integrable (fun x => max (-log x - a) 0) side from
    (side_integrable.sub (integrable_const a)).pos_part), side_integral, side_excess ha]

/-- After integrating the first coordinate, the remaining interval of integration
is from exp(-L) to 1. Its reciprocal term contributes L exp(-L). -/
private theorem side_outer {L : ℝ} (hL : 0 ≤ L) :
    (∫ y, 1 - exp (-max (L - -log y) 0) ∂side) = 1 - (1 + L) * exp (-L) := by
  have ha := exp_pos (-L)
  have hb : exp (-L) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hL)
  calc
    _ = ∫ y, (Ioc (exp (-L)) 1).indicator (fun u => 1 - exp (-L) * u⁻¹) y ∂side := by
      apply integral_congr_ae
      filter_upwards [ae_side] with y hy
      by_cases h : exp (-L) < y
      · have ht := log_lt_log ha h
        rw [log_exp] at ht
        rw [indicator_of_mem (show y ∈ Ioc (exp (-L)) 1 from ⟨h, hy.2.le⟩),
          max_eq_left (by linarith), show -(L - -log y) = -L - log y by ring,
          exp_sub, exp_log hy.1, div_eq_mul_inv]
      · have ht := log_le_log hy.1 (le_of_not_gt h)
        rw [log_exp] at ht
        rw [indicator_of_notMem (show y ∉ Ioc (exp (-L)) 1 from fun h' => h h'.1),
          max_eq_right (by linarith), neg_zero, exp_zero, sub_self]
    _ = ∫ y in exp (-L)..1, 1 - exp (-L) * y⁻¹ := side_indicator ha.le hb le_rfl _
    _ = 1 - (1 + L) * exp (-L) := by
      have hi : IntervalIntegrable (fun y : ℝ => y⁻¹) volume (exp (-L)) 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb]
        exact continuousOn_inv₀.mono (fun _ hy => (ha.trans_le hy.1).ne')
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ha one_pos, smul_eq_mul, one_div, log_inv, log_exp]
      ring

/-- Average length producing exactly one arrival. -/
theorem one_length_integral {L : ℝ} (hL : 0 ≤ L) :
    (∫ z, min (gap z) (max (L - gap (rot z)) 0) ∂square) =
      1 - (1 + L) * exp (-L) := by
  rw [show square = side.prod side by rfl,
    integral_prod_symm (μ := side) (ν := side) _ (one_length_integrable L)]
  change (∫ y, ∫ x, min (-log x) (max (L - -log y) 0) ∂side ∂side) = _
  simp_rw [side_capped (le_max_right _ (0 : ℝ))]
  exact side_outer hL

end
end PrimeFactorWindows.Palm
