module

public import Gillies.Refits
public import Gillies.MaxTest

@[expose] public section

/-!
# What counts as an approximate Poisson law?

On ℕ, convergence at every single count to a probability law, weak
convergence and convergence in total variation are equivalent. If the
parameters concentrate at s in probability, the same test is obtained by
comparing the data to the mixture of the conditional Poisson predictions.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Modes

abbrev Law := ProbabilityMeasure ℕ
abbrev Laws := ℕ → Law

def Atoms (P : Laws) (Q : Law) : Prop :=
  ∀ i : ℕ, Tendsto (fun n => (P n : Measure ℕ).real {i}) atTop (𝓝 ((Q : Measure ℕ).real {i}))

def TV (P : Laws) (Q : Law) : Prop :=
  Tendsto (fun n => totalVariation (P n) Q) atTop (𝓝 0)

/-- Overlap of the two laws on a finite test set. -/
def overlap (P Q : Law) (F : Finset ℕ) :=
  ∑ j ∈ F, min ((P : Measure ℕ).real {j}) ((Q : Measure ℕ).real {j})

theorem overlap_event (P Q : Law) (F : Finset ℕ) (E : Set ℕ) :
    overlap P Q F ≤ (P : Measure ℕ).real E + (Q : Measure ℕ).real Eᶜ := by
  classical
  unfold overlap
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j => j ∈ E)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum (fun j _ => min_le_left _ _)).trans ?_
    rw [sum_measureReal_singleton]
    exact measureReal_mono (fun _ hx => (Finset.mem_filter.mp hx).2)
  · refine (Finset.sum_le_sum (fun j _ => min_le_right _ _)).trans ?_
    rw [sum_measureReal_singleton]
    exact measureReal_mono (fun _ hx => (Finset.mem_filter.mp hx).2)

theorem overlap_bound (P Q : Law) (F : Finset ℕ) :
    totalVariation P Q ≤ 1 - overlap P Q F := by
  apply Minimax.tv_le
  intro E
  have ha := overlap_event P Q F E
  have hb := overlap_event P Q F Eᶜ
  rw [compl_compl] at hb
  rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet] at ha hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_nonneg (P Q : Law) : 0 ≤ totalVariation P Q :=
  (abs_nonneg _).trans (Minimax.event_le P Q ∅)

theorem series (Q : Law) : HasSum (fun j : ℕ => (Q : Measure ℕ).real {j}) 1 := by
  have H := (Q : Measure ℕ).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at H
  have hs := ENNReal.summable_toReal (f := fun n : ℕ => (Q : Measure ℕ) {n}) (by rw [H]; simp)
  have he := ENNReal.tsum_toReal_eq (f := fun n : ℕ => (Q : Measure ℕ) {n})
    (fun _ => measure_ne_top _ _)
  rw [H, ENNReal.toReal_one] at he
  exact he.symm ▸ hs.hasSum

variable {P : Laws} {Q : Law}

theorem Atoms.tv (h : Atoms P Q) : TV P Q := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (tv_nonneg _ _), ?_⟩
  intro ε hε
  obtain ⟨F,hF⟩ := ((series Q).eventually_const_lt
    (show 1 - ε < 1 by linarith)).exists
  have ht : Tendsto (fun n => overlap (P n) Q F) atTop
      (𝓝 (∑ j ∈ F, (Q : Measure ℕ).real {j})) := by
    refine tendsto_finsetSum F fun j _ => ?_
    simpa using (h j).min (tendsto_const_nhds (x := (Q : Measure ℕ).real {j}))
  filter_upwards [ht.eventually_const_lt hF] with n hn
  exact lt_of_le_of_lt (overlap_bound _ _ F) (by linarith)

theorem TV.weak (h : TV P Q) : Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro E _
  have hx : Tendsto (fun n => (P n : Measure ℕ).real E) atTop
      (𝓝 ((Q : Measure ℕ).real E)) := by
    have H := (AllRules.event_of_tv (Q := fun _ => Q) h E).add
      (tendsto_const_nhds (x := (Q : Measure ℕ).real E))
    simpa only [zero_add, sub_add_cancel] using H
  have hh : Tendsto (fun n => P n E) atTop (𝓝 (Q E)) := NNReal.tendsto_coe.mp hx
  exact hh.liminf_eq.ge

theorem atoms_of_weak (h : Tendsto P atTop (𝓝 Q)) : Atoms P Q :=
  fun i => (NNReal.continuous_coe.tendsto _).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (isClopen_discrete {i}))

theorem equivalent (P : Laws) (Q : Law) :
    (Atoms P Q ↔ Tendsto P atTop (𝓝 Q)) ∧ (Atoms P Q ↔ TV P Q) :=
  ⟨⟨fun h => h.tv.weak, atoms_of_weak⟩, ⟨Atoms.tv, fun h => atoms_of_weak h.weak⟩⟩

theorem tv_triangle (P Q R : Law) :
    totalVariation P R ≤ totalVariation P Q + totalVariation Q R := by
  apply Minimax.tv_le
  intro E
  exact (abs_sub_le _ ((Q : Measure ℕ).real E) _).trans
    (add_le_add (Minimax.event_le P Q E) (Minimax.event_le Q R E))

theorem tv_symm (P Q : Law) : totalVariation P Q = totalVariation Q P := by
  unfold totalVariation
  congr 2
  exact funext fun _ => abs_sub_comm _ _

theorem limit_iff {R : Laws} (h : TV R Q) :
    TV P Q ↔ Tendsto (fun n => totalVariation (P n) (R n)) atTop (𝓝 0) := by
  constructor
  · intro hP
    have hh := Filter.Tendsto.add hP h
    rw [zero_add] at hh
    exact squeeze_zero (fun _ => tv_nonneg _ _) (fun n => by
      simpa only [tv_symm Q (R n)] using tv_triangle (P n) Q (R n)) hh
  · intro hP
    have hh := Filter.Tendsto.add hP h
    rw [zero_add] at hh
    exact squeeze_zero (fun _ => tv_nonneg _ _) (fun n => tv_triangle (P n) (R n) Q) hh

def mixture (μ : Laws) (r : ℕ → ℕ → NNReal) (n : ℕ) :=
  Cutoff.mix (μ n) fun p => Refits.pois (r n p)

def Concentrates (μ : Laws) (r : ℕ → ℕ → NNReal) (s : NNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    (μ n : Measure ℕ).real {p | ε ≤ |(r n p : ℝ) - s|}) atTop (𝓝 0)

theorem mixture_bound (μ : Laws) (r : ℕ → ℕ → NNReal) (s : NNReal) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    totalVariation (mixture μ r n) (Refits.pois s) ≤
      ε + (μ n : Measure ℕ).real {p | ε ≤ |(r n p : ℝ) - s|} := by
  let D := {p | ε ≤ |(r n p : ℝ) - s|}
  have hD := (Set.to_countable D).measurableSet
  let f : ℕ → ℝ := fun p => ε + D.indicator (fun _ => (1:ℝ)) p
  have hh : Integrable f (μ n : Measure ℕ) :=
    (integrable_const _).add ((integrable_const _).indicator hD)
  have he : ∫ p, f p ∂(μ n : Measure ℕ) = ε + (μ n : Measure ℕ).real D := by
    unfold f
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hD),
      integral_const, integral_indicator_const _ hD]
    simp
  have hconst : Cutoff.mix (μ n) (fun _ => Refits.pois s) = Refits.pois s := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_singleton
    intro i
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [← measureReal_def, ← measureReal_def, Cutoff.mix_real]
    simp
  refine le_trans ?_ he.le
  unfold mixture
  conv_lhs => rhs; rw [← hconst]
  apply Cutoff.mixture_bound _ _ _ _ hh
  intro E
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ D
  · rw [show f p = ε + 1 by simp [f,hp]]
    exact (AllRules.prob_diff _ _ _).trans (by linarith)
  · have hl : |(r n p : ℝ) - s| < ε := lt_of_not_ge hp
    change |(poissonMeasure (r n p)).real E - (poissonMeasure s).real E| ≤ _
    rw [show f p = ε by simp [f, hp]]
    exact (Cutoff.MeshProof.poisson_lipschitz _ _ _).trans hl.le

theorem mixed_limit {μ : Laws} {r : ℕ → ℕ → NNReal} {s : NNReal} (h : Concentrates μ r s) :
    TV (mixture μ r) (Refits.pois s) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (tv_nonneg _ _), ?_⟩
  intro ε hε
  have hh := half_pos hε
  filter_upwards [(h _ hh).eventually_lt_const hh] with n hn
  exact lt_of_le_of_lt (mixture_bound μ r s n hh) (by linarith)

theorem pointwise_iff {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal}
    (hg : Tendsto (fun n => (S n).card) atTop atTop) :
    Target.Pointwise S A B s ↔ TV (fun n => empiricalLaw (S n) (realCount (A n) (B n)))
      (Refits.pois s) := by
  refine ⟨fun H => Atoms.tv ?_, fun h => Target.pointwise_of_weak hg h.weak⟩
  intro i
  rw [Refits.pois, Measure.coe_toProbabilityMeasure, poissonMeasure_real_singleton]
  apply (H i).congr'
  filter_upwards [hg.eventually_gt_atTop 0] with n hn
  exact (empiricalLaw_singleton (Finset.card_pos.mp hn) _ _).symm

theorem pointwise_mixture_iff {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal}
    {μ : Laws} {r : ℕ → ℕ → NNReal} (hg : Tendsto (fun n => (S n).card) atTop atTop)
    (h : Concentrates μ r s) :
    Target.Pointwise S A B s ↔ Tendsto (fun n => totalVariation
      (empiricalLaw (S n) (realCount (A n) (B n))) (mixture μ r n)) atTop (𝓝 0) :=
  (pointwise_iff hg).trans (limit_iff (mixed_limit h))

/-- Uniformly sample a prime from the block and use its own predicted mean. -/
def predicted (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) : Laws :=
  mixture (fun n => empiricalLaw (S n) id) (fun n p => Cutoff.level p (A n) (B n))

theorem prescribed_concentrates {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal}
    (h : FullAdmissible S A B s) :
    Concentrates (fun n => empiricalLaw (S n) id)
      (fun n p => Cutoff.level p (A n) (B n)) s := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hs : (0:ℝ) < s := h.positive_rate
  filter_upwards [h.sample_grows.eventually_gt_atTop 0,
    h.means_converge (min ε s) (lt_min hε hs)] with n hn hm
  let D := {p | ε ≤ |(Cutoff.level p (A n) (B n) : ℝ) - s|}
  have hD (p : ℕ) (hp : p ∈ S n) : p ∉ D := by
    have hh := lt_min_iff.mp (hm p hp)
    have hpos : 0 ≤ gilliesMean p (A n) (B n) := by
      linarith [(abs_lt.mp hh.2).1]
    change ¬ ε ≤ |(Cutoff.level p (A n) (B n) : ℝ) - s|
    rw [Cutoff.level, Real.coe_toNNReal _ hpos]
    exact hh.1.not_ge
  have he : (S n).filter (fun p => p ∈ D) = ∅ := Finset.filter_eq_empty_iff.mpr hD
  change 0 = (empiricalLaw (S n) id : Measure ℕ).real D
  rw [empiricalLaw, dite_eq_left (Finset.card_pos.mp hn), measureReal_def]
  change 0 = (((Measure.uniformOfFinset (S n)).map id) D).toReal
  rw [Measure.map_id, Measure.uniformOfFinset_apply, he]
  simp

/-- Under the actual window hypotheses, the singleton tests are equivalent
to comparing the data to the average of all per-prime Poisson predictions. -/
theorem prescribed_iff {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal}
    (h : FullAdmissible S A B s) :
    Target.Pointwise S A B s ↔ Tendsto (fun n => totalVariation
      (empiricalLaw (S n) (realCount (A n) (B n))) (predicted S A B n)) atTop (𝓝 0) :=
  pointwise_mixture_iff h.sample_grows (prescribed_concentrates h)

def DyadicMixture (s : NNReal) : Prop :=
  ∀ A B : ℕ → ℝ, FullAdmissible (primeBlock 1 2 1) A B s →
    Tendsto (fun n => totalVariation
      (empiricalLaw (primeBlock 1 2 1 n) (realCount (A n) (B n)))
      (predicted (primeBlock 1 2 1) A B n)) atTop (𝓝 0)

theorem dyadic_mixture_false {s : NNReal} (hs : 0 < s) : ¬ DyadicMixture s :=
  fun H => Target.dyadic_law_false hs fun A B h => (prescribed_iff h).mpr (H A B h)

end PrimeFactorWindows.Modes
