module

public import Gillies.GroupedBoundary
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-! The infinite sum, the dependence of repeated gaps and the contrast
between grouped and full counts in Theorem 8. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows

namespace Budget
open Palm Suspension

def prefixTerm (z : ℝ × ℝ) (i : ℕ) := ∏ j ∈ Finset.range i, (rot^[j] z).1

theorem prefix_nonneg {z : ℝ × ℝ} (hz : Good z) (i : ℕ) :
    0 ≤ prefixTerm z i := by
  apply Finset.prod_nonneg
  intro j hj
  clear hj
  have h : Good (rot^[j] z) := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.rot'
  exact h.1.le

theorem summable_prefix {z : ℝ × ℝ} (hz : Good z) : Summable (prefixTerm z) :=
  summable_of_sum_range_le (prefix_nonneg hz) (budget hz)

theorem denominator_pos {z : ℝ × ℝ} (hz : Good z) :
    0 < 1 - z.1*z.2*(1-z.1)*(1-z.2) := by
  have ha := mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.1.le)
  have hb : z.2 * (1-z.2) ≤ 1/4 := by nlinarith [sq_nonneg (z.2 - 1/2)]
  have hc : z.1 * (1-z.1) ≤ 1/4 := by nlinarith [sq_nonneg (z.1 - 1/2)]
  linarith only [mul_le_mul_of_nonneg_left hb ha, hc]

/-- Passing to the limit in the four-term recurrence evaluates the
series from any starting phase. -/
theorem prefix_series {z : ℝ × ℝ} (hz : Good z) :
    (∑' i, prefixTerm z i) =
      (1+z.1+z.1*z.2+z.1*z.2*(1-z.1)) / (1-z.1*z.2*(1-z.1)*(1-z.2)) ∧
    (∑' i, prefixTerm z i) ≤ 3 := by
  refine ⟨?_, Real.tsum_le_of_sum_range_le (prefix_nonneg hz) (budget hz)⟩
  let T := ∑' i, prefixTerm z i
  have ht : Tendsto (partialSum z) atTop (𝓝 T) :=
    (summable_prefix hz).hasSum.tendsto_sum_nat
  have h4 : Tendsto (fun n => partialSum z (n+4)) atTop (𝓝 T) :=
    ht.comp (show Tendsto (fun n : ℕ => n + 4) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_right n 4) tendsto_id)
  have eq : T = 1 + z.1 * (1 + z.2 * (1 + (1-z.1) * (1 + (1-z.2)*T))) := by
    apply tendsto_nhds_unique h4
    simp_rw [partialSum_four]
    exact (((((ht.const_mul (1-z.2)).const_add 1).const_mul
      (1-z.1)).const_add 1).const_mul z.2).const_add 1 |>.const_mul z.1 |>.const_add 1
  apply (eq_div_iff (denominator_pos hz).ne').mpr
  change T * _ = _
  linear_combination eq

end Budget

namespace Suspension
open Palm Cutoff

theorem value_tsum {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) {y : State} (hy : y ∈ region) :
    Summable (value β y) ∧ (∑' i, value β y i) ≤ 1 := by
  have hn (i : ℕ) : 0 ≤ value β y i := by unfold value; positivity
  exact ⟨summable_of_sum_range_le hn (value_sum hb hu hy),
    Real.tsum_le_of_sum_range_le hn (value_sum hb hu hy)⟩

/-- The gap after the point at time T_i. -/
def spacing (i : ℕ) (y : State) : ℝ := time y (i+1) - time y i

theorem spacing_eq (i : ℕ) (y : State) : spacing i y = gap (rot^[i] (rot y.1)) := by
  rw [spacing,time_succ,rot_id,add_sub_cancel_left]

theorem rot_four (z : Base) : rot^[4] z = z := by
  simp [Function.iterate_succ_apply,rot]

theorem periodic_spacing (i : ℕ) : spacing (i+4) = spacing i := by
  funext y
  rw [spacing_eq, spacing_eq, Function.iterate_add_apply, rot_four]

theorem stationary_section {H : Set State} (hm : MeasurableSet H) (h : H ⊆ region) :
    (stationaryLaw : Measure State).real H = ambient.real H := by
  change (ambient.restrict region H).toReal = (ambient H).toReal
  rw [Measure.restrict_apply hm, Set.inter_eq_self_of_subset_left h]

/-- The first gap is nonconstant under the stationary law. For the upper
bound, if the first gap is short then either w is large or two points
arrive by twice the test time. -/
theorem nonconstant_spacing :
    (stationaryLaw : Measure State).real (spacing 0 ⁻¹' Set.Iic (Real.log 2)) ∈
      Set.Ioo (0 : ℝ) 1 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos one_lt_two
  have he : Real.exp (-L) = 1 / 2 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
  have h0 := (stationary_section (measurable_H0 L) (fun _ h => h.1)).trans (ambient_H0 hL.le)
  have h2 (t : ℝ) (ht : 0 ≤ t) := (stationary_section (measurable_H2 t)
    (fun _ h => h.1)).trans (ambient_H2 ht)
  let E := spacing 0 ⁻¹' Set.Iic L
  have hlo : H2 L ⊆ E := by
    intro y hy
    change spacing 0 y ≤ L
    rw [spacing_eq, Function.iterate_zero_apply]
    linarith only [hy.2, hy.1.2.1]
  have hhi : (stationaryLaw : Measure State).real E ≤
      (stationaryLaw : Measure State).real (H0 L ∪ H2 (L+L)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    have hr : ∀ᵐ y ∂(stationaryLaw : Measure State), y ∈ region :=
      ae_restrict_mem measurable_region
    filter_upwards [hr] with y hy
    intro h
    change spacing 0 y ≤ L at h
    rw [spacing_eq, Function.iterate_zero_apply] at h
    rcases lt_or_ge L y.2 with h' | h'
    · exact Or.inl ⟨hy,h'⟩
    exact Or.inr ⟨hy,add_le_add h' h⟩
  have hl : (1:ℝ)/2 < L := by unfold L; linarith [Real.log_two_gt_d9]
  have hu : L < 1 := by unfold L; linarith [Real.log_two_lt_d9]
  constructor
  · apply lt_of_lt_of_le _ (measureReal_mono (μ := (stationaryLaw : Measure State)) hlo)
    rw [h2 L hL.le, he]
    linarith
  · apply (hhi.trans (measureReal_union_le _ _)).trans_lt
    rw [h0, h2 _ (add_nonneg hL.le hL.le), neg_add, Real.exp_add, he]
    linarith

theorem repeated_gaps_dependent :
    ¬ IndepFun (spacing 0) (spacing 4) (stationaryLaw : Measure State) := by
  rw [show spacing 4 = spacing 0 from periodic_spacing 0]
  intro hi
  have he := hi.measure_inter_preimage_eq_mul (Set.Iic (Real.log 2)) (Set.Iic (Real.log 2))
    measurableSet_Iic measurableSet_Iic
  rw [Set.inter_self] at he
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul] at he'
  have hn := nonconstant_spacing
  exact (mul_lt_of_lt_one_right hn.1 hn.2).ne he'.symm

/-- The product constraint excludes an entire positive Poisson tail
in every nondegenerate interval, regardless of the configuration law. -/
theorem full_count_gap {l β a b : ℝ} (hl : 0 < l) (ha : l ≤ a) (hab : a < b)
    (μ : ProbabilityMeasure (Config l β)) :
    let k := Normalized.cutoff a
    let Q := poissonMeasure (Real.log (b/a)).toNNReal
    (μ.map (read a b) : Measure ℕ).real (Set.Ici k) = 0 ∧
    0 < Q.real (Set.Ici k) ∧
    Q.real (Set.Ici k) ≤ totalVariation (μ.map (read a b)) Q.toProbabilityMeasure := by
  have ht := hl.trans_le ha
  have hz := read_tail_zero (x := a) (y := b) μ (fun C => read_bound C hl.le ht)
  have hp := Real.toNNReal_pos.mpr (Real.log_pos ((one_lt_div ht).mpr hab))
  exact ⟨hz, (poissonMeasure_real_singleton_pos (Normalized.cutoff a) hp).trans_le
    (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))),
    tv_of_missing_tail hz _⟩

theorem grouped_exact_full_positive {l β : ℝ} (hl : 0 < l) (hlt : l < β) (hu : β ≤ 1/3) :
    ∃ μ : ProbabilityMeasure (Config l β), ∀ a b, l ≤ a → a < b → b ≤ β →
      groupedTV μ a b = 0 ∧ 0 < totalVariation (μ.map (read a b))
        (poissonMeasure (Real.log (b/a)).toNNReal).toProbabilityMeasure := by
  refine ⟨groupedLaw l (hl.trans hlt) hu,?_⟩
  intro a b ha hab hb
  have hg := full_count_gap hl ha hab (groupedLaw l (hl.trans hlt) hu)
  exact ⟨(exactGrouped_iff_tv hl _).mp (grouped_sufficient hl hlt hu) a b ha hab hb,
    hg.2.1.trans_le hg.2.2⟩

end Suspension
end PrimeFactorWindows
