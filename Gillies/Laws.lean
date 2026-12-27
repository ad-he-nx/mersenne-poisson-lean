module

public import Gillies.Normalized

@[expose] public section

/-! The probabilistic consequences of a missing upper tail. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows

/-- All the displayed window constraints, including 2p ≤ B separately. -/
structure FullAdmissible (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) (s : NNReal)
    : Prop extends GilliesAdmissible S A B s where
  lower : ∀ᶠ m in atTop, ∀ p ∈ S m, 2 * (p : ℝ) ≤ B m
  exponents_grow : ∀ t : ℝ, ∀ᶠ m in atTop, ∀ p ∈ S m, t < (p : ℝ)

/-- The universal claim with the lower restriction included. -/
def FullRangeLaw : Prop :=
  ∀ (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) (s : NNReal), FullAdmissible S A B s →
    Tendsto (fun m => empiricalLaw (S m) (realCount (A m) (B m)))
      atTop (𝓝 (poissonMeasure s).toProbabilityMeasure)

theorem weighted_tail_zero {S : Finset ℕ} {X : ℕ → ℕ} {μ : ProbabilityMeasure ℕ}
    {k : ℕ} (hlaw : IsWeightedCountLaw S X μ) (hc : ∀ p ∈ S, X p < k) :
    (μ : Measure ℕ).real (Set.Ici k) = 0 := by
  obtain ⟨w, hw, rfl⟩ := hlaw
  rw [weightedLaw_real]
  classical
  apply Finset.sum_eq_zero
  intro p hp
  simp [(hc p hp).not_ge]

theorem empirical_tail_zero {S : Finset ℕ} (hne : S.Nonempty) {X : ℕ → ℕ}
    {k : ℕ} (hc : ∀ p ∈ S, X p < k) :
    (empiricalLaw S X : Measure ℕ).real (Set.Ici k) = 0 := by
  classical
  rw [empiricalLaw, dite_eq_left hne, measureReal_def]
  change (((Measure.uniformOfFinset S).map X) (Set.Ici k)).toReal = _
  rw [Measure.map_apply (measurable_of_countable X) measurableSet_Ici,
    Measure.uniformOfFinset_apply]
  simp [Set.preimage]
  exact Or.inl (fun _ hp => hc _ hp)

theorem tv_of_missing_tail {μ : ProbabilityMeasure ℕ} {k : ℕ}
    (ht : (μ : Measure ℕ).real (Set.Ici k) = 0) (s : NNReal) :
    (poissonMeasure s).real (Set.Ici k) ≤ totalVariation μ (poissonMeasure s).toProbabilityMeasure := by
  have h := Normalized.event_difference_le μ (poissonMeasure s).toProbabilityMeasure (Set.Ici k)
  rwa [Measure.coe_toProbabilityMeasure, ht, sub_zero] at h

structure MissingTail (μ : ℕ → ProbabilityMeasure ℕ) (s : NNReal) (k : ℕ) : Prop
    extends Normalized.Separation μ s k where
  zero : ∀ᶠ m in atTop, (μ m : Measure ℕ).real (Set.Ici k) = 0
  gap : ∀ᶠ m in atTop, (poissonMeasure s).real (Set.Ici k) ≤
    totalVariation (μ m) (poissonMeasure s).toProbabilityMeasure
  fitted : ∀ ρ : ℕ → NNReal, Tendsto ρ atTop (𝓝 s) →
    ∀ᶠ m in atTop, (poissonMeasure s).real {k} / 2 <
      totalVariation (μ m) (poissonMeasure (ρ m)).toProbabilityMeasure

theorem missing_tail {μ : ℕ → ProbabilityMeasure ℕ} {k : ℕ} {s : NNReal} (hs : 0 < s)
    (ht : ∀ᶠ m in atTop, (μ m : Measure ℕ).real (Set.Ici k) = 0) :
    MissingTail μ s k := by
  have h0 : Tendsto (fun m => (μ m : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm ht)
  refine ⟨Normalized.separation_of_tail hs h0, ht, ht.mono fun _ h => tv_of_missing_tail h s, ?_⟩
  intro ρ hρ
  have hp := poissonMeasure_real_singleton_pos k hs
  have ha := ((continuous_poisson_atom k).tendsto s).comp hρ
  filter_upwards [ht, ha.eventually_const_lt (half_lt_self hp)] with m hm h
  exact lt_of_lt_of_le h ((measureReal_mono
    (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))).trans (tv_of_missing_tail hm (ρ m)))

end PrimeFactorWindows
