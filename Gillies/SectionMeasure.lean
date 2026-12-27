module

public import Gillies.Suspension
public import Gillies.Palm

@[expose] public section

/-! # The fundamental region and its sections

The variable w is the residual time to the first point. At time L there
are zero points when L < w and at least two when w + gap (rot z) ≤ L.
We compute the lengths of these sections in w before integrating in z.
-/

open MeasureTheory Set

namespace PrimeFactorWindows.Suspension

open Palm

noncomputable section

def H0 (L : ℝ) : Set State := {y | y ∈ region ∧ L < y.2}

def H2 (L : ℝ) : Set State := {y | y ∈ region ∧ y.2 + gap (rot y.1) ≤ L}

theorem measurable_H0 (L : ℝ) : MeasurableSet (H0 L) :=
  measurable_region.inter (measurableSet_lt measurable_const measurable_snd)

theorem measurable_H2 (L : ℝ) : MeasurableSet (H2 L) :=
  measurable_region.inter (measurableSet_le
    (measurable_snd.add (gap_measurable.comp (rot_measurable.comp measurable_fst)))
    measurable_const)

private theorem good_ae : ∀ᵐ z ∂square, Good z := square_mem_ae

private theorem from_sections {E : Set State} (hE : MeasurableSet E)
    {f : Base → ℝ} (hf : Integrable f square) (hn : ∀ z, Good z → 0 ≤ f z)
    (hs : ∀ z, Good z → volume (Prod.mk z ⁻¹' E) = ENNReal.ofReal (f z)) :
    ambient E = ENNReal.ofReal (∫ z, f z ∂square) := by
  have hp : 0 ≤ᵐ[square] f := good_ae.mono hn
  rw [ambient, Measure.prod_apply hE, ofReal_integral_eq_lintegral_ofReal hf hp]
  exact lintegral_congr_ae (good_ae.mono hs)

private theorem real_from_sections {E : Set State} (hE : MeasurableSet E)
    {f : Base → ℝ} (hf : Integrable f square) (hn : ∀ z, Good z → 0 ≤ f z)
    (hs : ∀ z, Good z → volume (Prod.mk z ⁻¹' E) = ENNReal.ofReal (f z)) :
    ambient.real E = ∫ z, f z ∂square := by
  have hp : 0 ≤ᵐ[square] f := good_ae.mono hn
  rw [measureReal_def, from_sections hE hf hn hs, ENNReal.toReal_ofReal (integral_nonneg_of_ae hp)]

theorem ambient_region : ambient region = 1 := by
  have hs (z : Base) (hz : Good z) :
      volume (Prod.mk z ⁻¹' region) = ENNReal.ofReal (gap z) := by
    have he : Prod.mk z ⁻¹' region = Ico 0 (gap z) := by
      ext w
      simp only [mem_preimage, region, mem_ofPred_eq, hz, true_and, mem_Ico]
    rw [he, Real.volume_Ico, sub_zero]
  rw [from_sections measurable_region gap_integrable (fun _ hz => hz.pos.le) hs,
    gap_integral, ENNReal.ofReal_one]

theorem ambient_H0 {L : ℝ} (hL : 0 ≤ L) : ambient.real (H0 L) = Real.exp (-L) := by
  rw [← zero_length_integral hL]
  refine real_from_sections (measurable_H0 L) (zero_length_integrable L)
    (fun _ _ => le_max_right _ _) ?_
  intro z hz
  have he : Prod.mk z ⁻¹' H0 L = Ioo L (gap z) := by
    ext w
    exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hz, hL.trans h.1.le, h.2⟩, h.1⟩⟩
  rw [he, Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left (by positivity)]

/-- The endpoint at L is included while the endpoint at the roof is excluded.
Splitting at their order treats both conventions exactly. -/
theorem H2_section (L : ℝ) {z : Base} (hz : Good z) :
    volume (Prod.mk z ⁻¹' H2 L) =
      ENNReal.ofReal (min (gap z) (max (L - gap (rot z)) 0)) := by
  rcases lt_or_ge (L - gap (rot z)) (gap z) with h | h
  · have he : Prod.mk z ⁻¹' H2 L = Icc 0 (L - gap (rot z)) := by
      ext w
      exact ⟨fun hw => ⟨hw.1.2.1, le_sub_iff_add_le.mpr hw.2⟩,
        fun hw => ⟨⟨hz, hw.1, hw.2.trans_lt h⟩, le_sub_iff_add_le.mp hw.2⟩⟩
    rw [he, Real.volume_Icc, sub_zero, min_eq_right (max_le h.le hz.pos.le),
      ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  · have he : Prod.mk z ⁻¹' H2 L = Ico 0 (gap z) := by
      ext w
      exact ⟨fun hw => hw.1.2, fun hw => ⟨⟨hz, hw⟩, le_sub_iff_add_le.mp (hw.2.le.trans h)⟩⟩
    rw [he, Real.volume_Ico, sub_zero, min_eq_left (h.trans (le_max_left _ _))]

theorem ambient_H2 {L : ℝ} (hL : 0 ≤ L) :
    ambient.real (H2 L) = 1 - (1 + L) * Real.exp (-L) := by
  rw [← one_length_integral hL]
  exact real_from_sections (measurable_H2 L) (one_length_integrable L)
    (fun _ hz => le_min hz.pos.le (le_max_right _ _)) (fun _ hz => H2_section L hz)

end

end PrimeFactorWindows.Suspension
