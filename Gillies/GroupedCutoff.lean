module

public import Gillies.GroupedTarget
public import Gillies.Grouped

@[expose] public section

/-!
# Necessity of the one-third cutoff for exact grouped counts

Above 1/3 there are at most two points, so grouping preserves means. Use
closed intervals with a small gap at the cut. Only the predicted means
pass to a limit. This gives a positive uniform error bound even for laws
that can place an atom at the cut.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows.Cutoff
noncomputable section

variable {l β a z w b ε : ℝ}

/-- Uniform errors in the two cells defining ExactGrouped. -/
def GroupedApprox (μ : ProbabilityMeasure (Config l β)) (ε : ℝ) : Prop :=
  ∀ a b : ℝ, l ≤ a → a < b → b ≤ β →
    |(μ : Measure (Config l β)).real {C | read a b C = 0} - a / b| ≤ ε ∧
    |(μ : Measure (Config l β)).real {C | 2 ≤ read a b C} -
      (1 - (1 + Real.log (b / a)) * (a / b))| ≤ ε

/-- Expected value of the grouped Poisson count with parameter log(b/a). -/
def groupedPrediction (a b : ℝ) : ℝ :=
  2 - (2 + Real.log (b / a)) * (a / b)

/-- Sum of the probabilities for a positive count and for two or more points. -/
def groupedObserved (μ : ProbabilityMeasure (Config l β)) (a b : ℝ) : ℝ :=
  1 - (μ : Measure (Config l β)).real {C | read a b C = 0} +
    (μ : Measure (Config l β)).real {C | 2 ≤ read a b C}

theorem GroupedApprox.mean {μ : ProbabilityMeasure (Config l β)}
    (h : GroupedApprox μ ε) (hla : l ≤ a) (hab : a < b) (hb : b ≤ β) :
    |groupedObserved μ a b - groupedPrediction a b| ≤ 2 * ε := by
  obtain ⟨h0, h2⟩ := h a b hla hab hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp h0
  obtain ⟨h₃,h₄⟩ := abs_le.mp h2
  unfold groupedObserved groupedPrediction
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private theorem read_le_two (hl : 0 < l) (ha : 1 / 3 < a) (b : ℝ) (C : Config l β) :
    read a b C ≤ 2 := by
  have ha' : 0 < a := by linarith
  have hk : ⌊1 / a⌋₊ < 3 := by
    rw [Nat.floor_lt' (by decide : (3 : ℕ) ≠ 0), div_lt_iff₀ ha']
    norm_num
    linarith
  have h := read_bound (b := b) C hl.le ha'
  unfold Normalized.cutoff at h
  omega

private theorem read_separated (haz : a < z) (hzw : z < w) (hwb : w < b)
    (C : Config l β) : read a z C + read w b C ≤ read a b C := by
  let S := C.points.filter (fun t => a ≤ t ∧ t ≤ z)
  let T := C.points.filter (fun t => w ≤ t ∧ t ≤ b)
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht hs
    exact hzw.not_ge ((Finset.mem_filter.mp hs).2.1.trans (Finset.mem_filter.mp ht).2.2)
  change S.card + T.card ≤ _
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card ?_
  intro t ht
  apply Finset.mem_filter.mpr
  rcases Finset.mem_union.mp ht with hs | hs
  · obtain ⟨ht', hat, htz⟩ := Finset.mem_filter.mp hs
    exact ⟨ht', hat, htz.trans (hzw.trans hwb).le⟩
  · obtain ⟨ht', hwt, htb⟩ := Finset.mem_filter.mp hs
    exact ⟨ht', (haz.trans hzw).le.trans hwt, htb⟩

/-- On separated intervals inside the region with cap two, the sum of
grouped means is at most the grouped mean on the enclosing interval. -/
theorem grouped_separated (hl : 0 < l) (μ : ProbabilityMeasure (Config l β))
    (ha : 1 / 3 < a) (haz : a < z) (hzw : z < w) (hwb : w < b) :
    groupedObserved μ a z + groupedObserved μ w b ≤ groupedObserved μ a b := by
  let ν : Measure (Config l β) := μ
  let H := fun x y => {C : Config l β | read x y C = 0}ᶜ
  let T := fun x y => {C : Config l β | 2 ≤ read x y C}
  have hm (x y : ℝ) : MeasurableSet {C : Config l β | read x y C = 0} :=
    measurableSet_eq_fun (measurable_read x y) measurable_const
  have ht (x y : ℝ) : MeasurableSet (T x y) :=
    measurableSet_le measurable_const (measurable_read x y)
  have hid (x y : ℝ) : groupedObserved μ x y = ν.real (H x y) + ν.real (T x y) := by
    rw [show ν.real (H x y) = 1 - ν.real {C | read x y C = 0} from
      probReal_compl_eq_one_sub (hm x y)]
    rfl
  have hu : H a z ∪ H w b ⊆ H a b := by
    intro C hC
    have := read_separated haz hzw hwb C
    simp only [H, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq] at hC ⊢
    omega
  have hv : (H a z ∩ H w b) ∪ T a z ∪ T w b ⊆ T a b := by
    intro C hC
    have := read_separated haz hzw hwb C
    simp only [H, T, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      at hC ⊢
    omega
  have d₁ : Disjoint (H a z ∩ H w b) (T a z) := by
    refine Set.disjoint_left.mpr ?_
    intro C hC hT
    have := read_separated haz hzw hwb C
    have := read_le_two hl ha b C
    simp only [H, T, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq] at hC hT
    omega
  have d₂ : Disjoint ((H a z ∩ H w b) ∪ T a z) (T w b) := by
    refine Set.disjoint_left.mpr ?_
    intro C hC hT
    have := read_separated haz hzw hwb C
    have := read_le_two hl ha b C
    simp only [H, T, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      at hC hT
    omega
  have h₁ := measureReal_mono (μ := ν) hu
  have h₂ := measureReal_mono (μ := ν) hv
  rw [measureReal_union d₂ (ht w b), measureReal_union d₁ (ht a z)] at h₂
  have h₃ := measureReal_union_add_inter (μ := ν) (s := H a z) (t := H w b) (hm w b).compl
  rw [hid, hid, hid]
  linarith only [h₁, h₂, h₃]

private theorem grouped_prediction_cont (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun t => groupedPrediction (a + t) b) 0 := by
  unfold groupedPrediction
  fun_prop (disch := simp [ha.ne', hb.ne'])

/-- Move the two lower endpoints inwards, then pass to the limit only in the
predicted means. No continuity of the observed probabilities is assumed. -/
theorem GroupedApprox.split_bound (hl : 0 < l) {μ : ProbabilityMeasure (Config l β)}
    (h : GroupedApprox μ ε) (hla : l ≤ a) (ha : 1 / 3 ≤ a)
    (haz : a < z) (hzb : z < b) (hb : b ≤ β) :
    groupedPrediction a z + groupedPrediction z b - groupedPrediction a b ≤ 6 * ε := by
  have ha' := hl.trans_le hla
  have hz' := ha'.trans haz
  have hb' := hz'.trans hzb
  have hlim : Tendsto (fun t => groupedPrediction (a + t) z + groupedPrediction (z + t) b -
        groupedPrediction (a + t) b) (𝓝[>] (0:ℝ))
      (𝓝 (groupedPrediction a z + groupedPrediction z b - groupedPrediction a b)) := by
    have hc : ContinuousAt (fun t =>
        groupedPrediction (a + t) z + groupedPrediction (z + t) b - groupedPrediction (a + t) b) 0 :=
      ((grouped_prediction_cont ha' hz').add (grouped_prediction_cont hz' hb')).sub
      (grouped_prediction_cont ha' hb')
    simpa only [add_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply le_of_tendsto hlim
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hs,
      (eventually_lt_nhds (sub_pos.mpr haz)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (sub_pos.mpr hzb)).filter_mono nhdsWithin_le_nhds]
      with t ht ht₁ ht₂
  have hat : a + t < z := by linarith
  have hzt : z + t < b := by linarith
  have hcap := grouped_separated hl μ (ha.trans_lt (lt_add_of_pos_right _ ht)) hat
    (lt_add_of_pos_right _ ht) hzt
  have h₁ := (abs_le.mp (h.mean (by linarith : l ≤ a + t) hat (hzb.le.trans hb))).1
  have h₂ := (abs_le.mp (h.mean (by linarith : l ≤ z + t) hzt hb)).1
  have h₃ := (abs_le.mp (h.mean (by linarith : l ≤ a + t) (hat.trans hzb) hb)).2
  linarith only [hcap, h₁, h₂, h₃]

/-- At the geometric split z = √(ab), the excess of the two predicted
means over the third is six times this quantity. -/
def groupedGap (a b : ℝ) : ℝ :=
  let z := Real.sqrt (a * b)
  (1 - z / b) * (1 - (1 + Real.log (b / z)) * (z / b)) / 3

private theorem sqrt_between (ha : 0 < a) (hab : a < b) :
    a < Real.sqrt (a * b) ∧ Real.sqrt (a * b) < b := by
  rw [Real.lt_sqrt ha.le, Real.sqrt_lt' (ha.trans hab), sq, sq]
  exact ⟨mul_lt_mul_of_pos_left hab ha, mul_lt_mul_of_pos_right hab (ha.trans hab)⟩

theorem groupedGap_pos (ha : 0 < a) (hab : a < b) : 0 < groupedGap a b := by
  let z := Real.sqrt (a * b)
  obtain ⟨haz, hzb⟩ := sqrt_between ha hab
  have hz : 0 < z := ha.trans haz
  have hb : 0 < b := ha.trans hab
  have hu : 1 < b / z := (one_lt_div hz).mpr hzb
  have hv := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hu) hu.ne'
  have hw : 1 + Real.log (b / z) < b / z := by linarith
  have hx : (1 + Real.log (b / z)) * (z / b) < 1 := calc
    _ < (b / z) * (z / b) := mul_lt_mul_of_pos_right hw (div_pos hz hb)
    _ = 1 := by field_simp
  exact div_pos (mul_pos (sub_pos.mpr ((div_lt_one hb).mpr hzb)) (sub_pos.mpr hx))
    (by norm_num)

theorem groupedGap_formula (ha : 0 < a) (hab : a < b) :
    groupedPrediction a (Real.sqrt (a * b)) + groupedPrediction (Real.sqrt (a * b)) b -
      groupedPrediction a b = 6 * groupedGap a b := by
  let z := Real.sqrt (a * b)
  have hz : 0 < z := ha.trans (sqrt_between ha hab).1
  have hb : 0 < b := ha.trans hab
  have hz2 : z ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  have h₁ : z / a = b / z := by
    rw [div_eq_div_iff ha.ne' hz.ne']
    linarith
  have h₂ : a / z = z / b := by
    rw [div_eq_div_iff hz.ne' hb.ne']
    linarith
  have h₃ : b / a = (b / z) ^ 2 := by
    rw [div_pow, hz2]
    field_simp
  have h₄ : a / b = (z / b) ^ 2 := by
    rw [div_pow, hz2]
    field_simp
  simp only [groupedPrediction, groupedGap, ← show z = Real.sqrt (a * b) from rfl,
    h₁, h₂, h₃, h₄, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Quantitative obstruction, valid with the full lower endpoint max(l,1/3).
The bound is positive whenever the normalized window extends above 1/3. -/
theorem GroupedApprox.lower_bound (hl : 0 < l) (hlt : l < β) (hβ : 1 / 3 < β)
    {μ : ProbabilityMeasure (Config l β)} (h : GroupedApprox μ ε) :
    groupedGap (max l (1 / 3)) β ≤ ε := by
  have ha := hl.trans_le (le_max_left l (1 / 3))
  have hab := max_lt hlt hβ
  obtain ⟨haz, hzb⟩ := sqrt_between ha hab
  have he := h.split_bound hl (le_max_left _ _) (le_max_right _ _) haz hzb le_rfl
  rw [groupedGap_formula ha hab] at he
  linarith

theorem ExactGrouped.approx {μ : ProbabilityMeasure (Config l β)} (h : ExactGrouped μ) :
    GroupedApprox μ 0 := by
  intro a b hla hab hb
  obtain ⟨h0, h2⟩ := h a b hla hab hb
  simp only [h0, h2, sub_self, abs_zero, le_refl, and_self]

/-- Necessity for the exact grouped law, without an upper restriction β ≤ 1/2. -/
theorem grouped_necessary (hl : 0 < l) (hlt : l < β)
    (μ : ProbabilityMeasure (Config l β)) (h : ExactGrouped μ) : β ≤ 1 / 3 := by
  by_contra! hβ
  exact (groupedGap_pos (hl.trans_le (le_max_left l (1 / 3))) (max_lt hlt hβ)).not_ge
    (h.approx.lower_bound hl hlt hβ)

/-! ## Connection with total variation on the grouped laws -/

open Grouped

/-- Total variation error of the law of the count truncated at 2. -/
def groupedTV (μ : ProbabilityMeasure (Config l β)) (a b : ℝ) : ℝ :=
  totalVariation (group (μ.map (read a b)))
    (group (poissonMeasure (Real.log (b / a)).toNNReal).toProbabilityMeasure)

private theorem grouped_observed_cells (μ : ProbabilityMeasure (Config l β)) (a b : ℝ) :
    (cells (μ.map (read a b))).p0 = (μ : Measure (Config l β)).real {C | read a b C = 0} ∧
    (cells (μ.map (read a b))).p2 = (μ : Measure (Config l β)).real {C | 2 ≤ read a b C} := by
  let ν : Measure ℕ := (μ : Measure (Config l β)).map (read a b)
  have he : ν.real {k : ℕ | 2 ≤ k} = 1 - ν.real {0} - ν.real {1} := by
    have hc : {k : ℕ | 2 ≤ k} = ({0} ∪ {1} : Set ℕ)ᶜ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
      omega
    have : IsProbabilityMeasure ν := (μ.map (read a b)).2
    rw [hc, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1)]
    ring
  change ν.real {0} = _ ∧ 1 - ν.real {0} - ν.real {1} = _
  rw [← he]
  unfold ν
  rw [map_measureReal_apply (measurable_read a b) (measurableSet_singleton 0),
    map_measureReal_apply (measurable_read a b) (Set.to_countable _).measurableSet]
  exact ⟨rfl, rfl⟩

private theorem grouped_prediction_cells (ha : 0 < a) (hab : a < b) :
    (Grouped.model (Real.log (b / a)).toNNReal).p0 = a / b ∧
    (Grouped.model (Real.log (b / a)).toNNReal).p2 = 1 - (1 + Real.log (b / a)) * (a / b) := by
  have hd := (one_lt_div ha).mpr hab
  have hp := Real.log_pos hd
  simp only [Grouped.model, cells, Cells.p2, Measure.coe_toProbabilityMeasure,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ hp.le, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hd), inv_div, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  exact ⟨trivial, by ring⟩

theorem groupedTV_cells (hl : 0 < l) (μ : ProbabilityMeasure (Config l β))
    (hla : l ≤ a) (hab : a < b) :
    |(μ : Measure (Config l β)).real {C | read a b C = 0} - a / b| ≤ groupedTV μ a b ∧
    |(μ : Measure (Config l β)).real {C | 2 ≤ read a b C} -
      (1 - (1 + Real.log (b / a)) * (a / b))| ≤ groupedTV μ a b := by
  obtain ⟨ho₀, ho₂⟩ := grouped_observed_cells μ a b
  obtain ⟨hp₀, hp₂⟩ := grouped_prediction_cells (hl.trans_le hla) hab
  rw [← ho₀, ← ho₂, ← hp₂, ← hp₀, groupedTV, grouped_tv]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), le_max_right _ _⟩

theorem exactGrouped_iff_tv (hl : 0 < l) (μ : ProbabilityMeasure (Config l β)) :
    ExactGrouped μ ↔ ∀ a b : ℝ, l ≤ a → a < b → b ≤ β → groupedTV μ a b = 0 := by
  constructor
  · intro h a b hla hab hb
    obtain ⟨ho₀, ho₂⟩ := grouped_observed_cells μ a b
    obtain ⟨hp₀, hp₂⟩ := grouped_prediction_cells (hl.trans_le hla) hab
    obtain ⟨he₀, he₂⟩ := h a b hla hab hb
    have hc : cells (μ.map (read a b)) = Grouped.model (Real.log (b / a)).toNNReal := by
      have h₀ := ho₀.trans (he₀.trans hp₀.symm)
      have h₂ := ho₂.trans (he₂.trans hp₂.symm)
      unfold Cells.p2 at h₂
      rw [h₀] at h₂
      have h₁ := sub_right_inj.mp h₂
      exact congrArg₂ Cells.mk h₀ h₁
    rw [groupedTV, grouped_tv, hc]
    simp [Grouped.model, Cells.dist]
  · intro h a b hla hab hb
    have hu := groupedTV_cells hl μ hla hab
    rw [h a b hla hab hb] at hu
    simpa only [abs_nonpos_iff, sub_eq_zero] using hu

/-- Uniform error in total variation is bounded away from zero. -/
theorem groupedTV_lower_bound (hl : 0 < l) (hlt : l < β) (hβ : 1 / 3 < β)
    (μ : ProbabilityMeasure (Config l β))
    (h : ∀ a b : ℝ, l ≤ a → a < b → b ≤ β → groupedTV μ a b ≤ ε) :
    groupedGap (max l (1 / 3)) β ≤ ε := by
  apply GroupedApprox.lower_bound hl hlt hβ (μ := μ)
  intro a b hla hab hb
  obtain ⟨h0, h2⟩ := groupedTV_cells hl μ hla hab
  exact ⟨h0.trans (h a b hla hab hb), h2.trans (h a b hla hab hb)⟩

end
end PrimeFactorWindows.Cutoff
