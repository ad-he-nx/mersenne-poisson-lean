module

public import Gillies.PointProcess

@[expose] public section

/-!
# The conditional point model from Section 4

The law on finite sets is fixed before the endpoint rule. The joint
estimate applies to every measurable event, with no factor depending
on how many intervals are inspected.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows.Cloud
noncomputable section

open Cutoff

variable {l u : ℝ} {ι : Type}

/-- The retained configuration always satisfies the point budget. -/
def law (l u : ℝ) : ProbabilityMeasure (Config l u) :=
  (process l u).toProbabilityMeasure.map (retain l u)

def scan (a b : ι → ℝ) (C : Config l u) : ι → ℕ := fun i => read (a i) (b i) C

def vector (a b : ι → ℝ) (z : Samples) : ι → ℕ := fun i => visits (Set.Icc (a i) (b i)) z

theorem measurable_scan (a b : ι → ℝ) : Measurable (scan (l := l) (u := u) a b) :=
  Measurable.of_eval fun i => measurable_read (a i) (b i)

theorem measurable_vector (a b : ι → ℝ) : Measurable (vector a b) :=
  visits_vector (fun _ => measurableSet_Icc)

theorem compare {α : Type} [MeasurableSpace α] {X Y : Samples → α}
    (hl : 0 < l) (hu : l ≤ u) (hx : Measurable X) (hy : Measurable Y)
    (h : ∀ z, accepted l u z → X z = Y z) {E : Set α} (hE : MeasurableSet E) :
    |((process l u).map X).real E - ((process l u).map Y).real E| ≤ u - l := by
  let D := {z | accepted l u z}ᶜ
  rw [map_measureReal_apply hx hE, map_measureReal_apply hy hE]
  have aux {F G : Samples → α} (hh : ∀ z, accepted l u z → F z = G z) :
      (process l u).real (F ⁻¹' E) ≤ (process l u).real (G ⁻¹' E) + (process l u).real D := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro z hz
    by_cases ha : accepted l u z
    · exact Or.inl (show G z ∈ E from hh z ha ▸ (show F z ∈ E from hz))
    exact Or.inr ha
  have h₁ := aux h
  have h₂ := aux (F := Y) (G := X) fun z hz => (h z hz).symm
  have h₃ : (process l u).real D ≤ u - l := rejection_bound hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Arbitrary overlapping windows, even the family of all intervals at once. -/
theorem joint (hl : 0 < l) (hu : l ≤ u) (a b : ι → ℝ)
    {E : Set (ι → ℕ)} (hE : MeasurableSet E) :
    |((law l u).map (scan a b) : Measure (ι → ℕ)).real E -
      ((process l u).map (vector a b)).real E| ≤ u - l := by
  rw [law, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure, Measure.map_map (measurable_scan a b) (measurable_retain l u)]
  apply compare hl hu ((measurable_scan a b).comp (measurable_retain l u))
    (measurable_vector a b) _ hE
  intro z hz
  exact funext fun i => read_retain hz.1 hz.2.1 hz.2.2 (a i) (b i)

/-- Disjoint interiors suffice. Shared endpoints have zero site mass. -/
theorem vector_law [Fintype ι] (hl : 0 < l) {a b : ι → ℝ}
    (hr : ∀ i, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ u)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    (process l u).map (vector a b) =
      Measure.pi (fun i => poissonMeasure (Real.log (b i / a i)).toNNReal) := by
  have hd' : ∀ᵐ x ∂base l u, ∀ i j, x ∈ Set.Icc (a i) (b i) →
      x ∈ Set.Icc (a j) (b j) → i = j := by
    have ha : ∀ᵐ x ∂base l u, ∀ i, x ≠ a i :=
      ae_all_iff.mpr fun i => by simp [ae_iff]
    filter_upwards [ha] with x hx i j hi hj
    by_contra hn
    rcases hd i j hn with h | h
    · exact hx j (le_antisymm (hi.2.trans h) hj.1)
    exact hx i (le_antisymm (hj.2.trans h) hi.1)
  have he (i : ι) := interval_rate hl (hr i).1 (hr i).2.1 (hr i).2.2
  exact (splitting (rate l u) (fun _ => measurableSet_Icc) hd').trans
    (congrArg Measure.pi (funext fun i => congrArg poissonMeasure (he i)))

theorem joint_product [Fintype ι] (hl : 0 < l) (hu : l ≤ u) {a b : ι → ℝ}
    (hr : ∀ i, l ≤ a i ∧ a i ≤ b i ∧ b i ≤ u)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) (E : Set (ι → ℕ)) :
    |((law l u).map (scan a b) : Measure (ι → ℕ)).real E -
      (Measure.pi (fun i => poissonMeasure (Real.log (b i / a i)).toNNReal)).real E| ≤ u - l := by
  rw [← vector_law hl hr hd]
  exact joint hl hu a b (Set.to_countable _).measurableSet

def coupled (U : Rule) : Model U := fun n p => law (lower p) (beta U n p)

variable {μ : Laws} {U A B : Rule}

theorem conditional {n p : ℕ} {a b : ℝ} (hg : Good p (U n p))
    (hw : Window p (U n p) a b) (E : Set ℕ) :
    |(fromModel (coupled U) n p a b : Measure ℕ).real E -
      (target n p a b : Measure ℕ).real E| ≤ beta U n p - lower p := by
  obtain ⟨hl, hu, _⟩ := ceiling_range hg
  obtain ⟨hx, hxy, hy, hr⟩ := interval_range hg hw
  have he := interval_law hl hx hxy hy
  rw [← hr, Real.toNNReal_coe] at he
  rw [fromModel, coupled, law, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure, Measure.map_map (measurable_read _ _) (measurable_retain _ _),
    target, Measure.coe_toProbabilityMeasure, ← he]
  apply compare hl hu ((measurable_read _ _).comp (measurable_retain _ _))
    (measurable_visits measurableSet_Icc) _ (Set.to_countable E).measurableSet
  exact fun z hz => read_retain hz.1 hz.2.1 hz.2.2 _ _

def deficit (U : Rule) (n p : ℕ) : ℝ := beta U n p - lower p

theorem deficit_integrable (h : Sampling μ U) (n : ℕ) :
    Integrable (deficit U n) (μ n : Measure ℕ) := by
  refine (beta_integrable h n).mono' (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [h.ceiling n] with p hg
  obtain ⟨hl, hu, _⟩ := ceiling_range hg
  rw [deficit, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ hl.le

theorem error_estimate (h : Sampling μ U) (n : ℕ)
    (hw : ∀ᵐ p ∂(μ n : Measure ℕ), Window p (U n p) (A n p) (B n p)) :
    error μ (fromModel (coupled U)) A B n ≤ (∫ p, deficit U n p ∂(μ n : Measure ℕ)) ∧
    (∫ p, deficit U n p ∂(μ n : Measure ℕ)) ≤ meanBeta μ U n := by
  constructor
  · apply mixture_bound _ _ _ _ (deficit_integrable h n)
    intro E
    filter_upwards [h.ceiling n, hw] with p hg hp
    exact conditional hg hp E
  apply integral_mono_ae (deficit_integrable h n) (beta_integrable h n)
  filter_upwards [h.ceiling n] with p hg
  exact sub_le_self _ (ceiling_range hg).1.le

theorem sufficient (h : Sampling μ U) (hs : SmallCeiling μ U) :
    Universal μ U (fromModel (coupled U)) := by
  intro A B hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (meanBeta_tendsto h hs)
  · intro n
    change 0 ≤ error μ (fromModel (coupled U)) A B n
    unfold error
    simpa using Normalized.event_difference_le (observation μ (fromModel (coupled U)) A B n)
      (observation μ target A B n) ∅
  exact fun n => (error_estimate h n (hw.window n)).1.trans (error_estimate h n (hw.window n)).2

/-- The ceiling criterion, now for the particular Poisson construction
as well as for the existence of some model. -/
theorem theorem_three (h : Sampling μ U) :
    (SmallCeiling μ U ↔ Universal μ U (fromModel (coupled U))) ∧
    (SmallCeiling μ U ↔ ∃ Q : Model U, Universal μ U (fromModel Q)) :=
  ⟨⟨sufficient h, necessary h⟩, ⟨fun hs => ⟨coupled U, sufficient h hs⟩,
    fun ⟨_, hu⟩ => necessary h hu⟩⟩

/-- Average the joint estimate over the exponent distribution. Both the
interval family and the measurable test event may depend on the exponent. -/
theorem joint_averaged (h : Sampling μ U) (n : ℕ)
    (a b : ℕ → ι → ℝ) (E : ℕ → Set (ι → ℕ)) (hE : ∀ p, MeasurableSet (E p)) :
    |(∫ p, ((coupled U n p).map (scan (a p) (b p)) : Measure (ι → ℕ)).real (E p)
        ∂(μ n : Measure ℕ)) -
      (∫ p, ((process (lower p) (beta U n p)).map (vector (a p) (b p))).real (E p)
        ∂(μ n : Measure ℕ))| ≤ meanBeta μ U n := by
  have intP (P : ℕ → ProbabilityMeasure (ι → ℕ)) :
      Integrable (fun p => (P p : Measure (ι → ℕ)).real (E p)) (μ n : Measure ℕ) := by
    refine (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have h₁ := intP (fun p => (coupled U n p).map (scan (a p) (b p)))
  have h₂ := intP (fun p =>
    (process (lower p) (beta U n p)).toProbabilityMeasure.map (vector (a p) (b p)))
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] at h₂
  rw [← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (h₁.sub h₂).abs (beta_integrable h n) ?_)
  filter_upwards [h.ceiling n] with p hg
  obtain ⟨hl,hu,_⟩ := ceiling_range hg
  exact (joint hl hu (a p) (b p) (hE p)).trans (sub_le_self _ hl.le)

end
end PrimeFactorWindows.Cloud
