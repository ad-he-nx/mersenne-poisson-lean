module

public import Gillies.PalmBase

@[expose] public section

/-!
# A single site of the finite Poisson process

The law is uniform in logarithmic coordinates. The two identities use the
unnormalized intensity so that they can be applied directly after Poisson mixing.
-/

open MeasureTheory

noncomputable section

namespace PrimeFactorWindows.Cloud

/-- Exponentiate a uniform point in the log interval. -/
def sites (l u : ℝ) : Measure ℝ :=
  ((ENNReal.ofReal (Real.log u - Real.log l))⁻¹ •
    volume.restrict (Set.Icc (Real.log l) (Real.log u))).map Real.exp

variable {l u : ℝ}

theorem sites_probability (hl : 0 < l) (hu : l < u) : IsProbabilityMeasure (sites l u) := by
  have h := sub_pos.mpr (Real.log_lt_log hl hu)
  constructor
  rw [sites, Measure.map_apply Real.measurable_exp MeasurableSet.univ, Set.preimage_univ,
    smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top

theorem sites_diffuse (_hl : 0 < l) (_hu : l < u) : NullSingletonClass (sites l u) := by
  constructor
  intro x
  have h : (Real.exp ⁻¹' {x}).Subsingleton := by
    intro a ha b hb
    exact Real.exp_injective ((show Real.exp a = x from ha).trans
      (show Real.exp b = x from hb).symm)
  rw [sites, Measure.map_apply Real.measurable_exp (measurableSet_singleton x),
    smul_apply, h.measure_zero, smul_zero]

theorem sites_inside (hl : 0 < l) (hu : l < u) :
    ∀ᵐ x ∂sites l u, x ∈ Set.Icc l u := by
  rw [sites, ae_map_iff (p := fun x => x ∈ Set.Icc l u)
    Real.measurable_exp.aemeasurable measurableSet_Icc]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact ⟨(Real.log_le_iff_le_exp hl).mp hx.1,
    (Real.le_log_iff_exp_le (hl.trans hu)).mp hx.2⟩

theorem sites_integrable (hl : 0 < l) (hu : l < u) :
    Integrable (fun x => x) (sites l u) := by
  let := sites_probability hl hu
  refine (integrable_const u).mono' aestronglyMeasurable_id ?_
  filter_upwards [sites_inside hl hu] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (hl.trans_le hx.1)]
  exact hx.2

theorem sites_mass (hl : 0 < l) (hu : l < u) {a b : ℝ}
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    (Real.log u - Real.log l) * (sites l u).real (Set.Icc a b) = Real.log (b / a) := by
  have h := sub_pos.mpr (Real.log_lt_log hl hu)
  have ha' := hl.trans_le ha
  have hb' := ha'.trans_le hab
  have hpre : Real.exp ⁻¹' Set.Icc a b = Set.Icc (Real.log a) (Real.log b) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Real.log_le_iff_le_exp ha',
      Real.le_log_iff_exp_le hb']
  have hsub := Set.Icc_subset_Icc (Real.log_le_log hl ha) (Real.log_le_log hb' hb)
  rw [sites, measureReal_def, Measure.map_apply Real.measurable_exp measurableSet_Icc, hpre,
    smul_apply, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub,
    Real.volume_Icc, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h.le, ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha' hab)),
    ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, Real.log_div hb'.ne' ha'.ne']

theorem sites_mean (hl : 0 < l) (hu : l < u) :
    (Real.log u - Real.log l) * (∫ x, x ∂sites l u) = u - l := by
  have h := sub_pos.mpr (Real.log_lt_log hl hu)
  rw [sites, integral_map (f := fun x => x) Real.measurable_exp.aemeasurable
    aestronglyMeasurable_id,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal h.le, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Real.log_le_log hl hu.le), integral_exp,
    Real.exp_log (hl.trans hu), Real.exp_log hl]

end PrimeFactorWindows.Cloud
