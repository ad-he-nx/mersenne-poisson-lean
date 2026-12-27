module

public import Gillies.Configurations
public import Gillies.SectionMeasure
public import Gillies.GroupedCutoff

@[expose] public section

/-!
The sharp cutoff for the product constraint when only 0, 1, and ≥2
are distinguished. This result is about finite sets of real points.
-/
open MeasureTheory
noncomputable section
namespace PrimeFactorWindows.Suspension
open Palm Cutoff

def stationaryLaw : ProbabilityMeasure State :=
  ⟨ambient.restrict region, ⟨by rw [Measure.restrict_apply_univ, ambient_region]⟩⟩

def groupedLaw (l : ℝ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) :
    ProbabilityMeasure (Config l β) :=
  stationaryLaw.map (config l hb hu)

theorem grouped_apply {l β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3)
    {E : Set (Config l β)} (hE : MeasurableSet E) {t : ℝ} (ht : 0 ≤ t)
    {H : Set State} (hH : MeasurableSet H) (hsub : H ⊆ region)
    (he : ∀ y ∈ region, ∀ n : ℕ, arrive t n y ∈ region →
      (config l hb hu y ∈ E ↔ arrive t n y ∈ H)) :
    (groupedLaw l hb hu : Measure (Config l β)).real E = ambient.real H := by
  have heq : config l hb hu ⁻¹' E ∩ region = {y | y ∈ region ∧ ∃ n : ℕ, arrive t n y ∈ H} := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      obtain ⟨n,hn⟩ := arrival_exists ht h
      exact ⟨h,n,(he y h n hn).mp hy⟩
    · rintro ⟨h,n,hn⟩
      exact ⟨(he y h n (hsub hn)).mpr hn,h⟩
  change ((Measure.map (config l hb hu) (ambient.restrict region)) E).toReal = (ambient H).toReal
  rw [Measure.map_apply (measurable_config l hb hu) hE, Measure.restrict_apply
    (hE.preimage (measurable_config l hb hu)), heq, stationary rot_preserving ht hH hsub]

/-- Every closed interval has the prescribed grouped Poisson probabilities
under a single common law on budget-constrained finite sets. -/
theorem grouped_sufficient {l β : ℝ} (hl : 0 < l) (hlt : l < β) (hu : β ≤ 1 / 3) :
    ExactGrouped (groupedLaw l (hl.trans hlt) hu) := by
  intro a b ha hab hb
  have ha0 := hl.trans_le ha
  have hb0 := ha0.trans hab
  have ht := Real.log_nonneg ((one_le_div hb0).mpr hb)
  have hL := Real.log_nonneg ((one_le_div ha0).mpr hab.le)
  have he : Real.exp (-Real.log (b/a)) = a / b := by
    rw [Real.exp_neg, Real.exp_log (div_pos hb0 ha0), inv_div]
  constructor
  · have hm : MeasurableSet {C : Config l β | Cutoff.read a b C = 0} :=
      (measurable_read a b) (measurableSet_singleton 0)
    rw [grouped_apply _ _ hm ht (measurable_H0 (Real.log (b/a))) (fun _ h => h.1) ?_,
      ambient_H0 hL, he]
    intro y hy n hn
    simp only [Set.mem_ofPred_eq, read_hits, ite_eq_left hy, H0, and_iff_right hn]
    exact (first_two hy ht hn (mem_hits hl ha hab hb hy)).1
  · have hm : MeasurableSet {C : Config l β | 2 ≤ Cutoff.read a b C} :=
      (measurable_read a b) (measurableSet_Ici (a := 2))
    rw [grouped_apply _ _ hm ht (measurable_H2 (Real.log (b/a))) (fun _ h => h.1) ?_,
      ambient_H2 hL, he]
    intro y hy n hn
    simp only [Set.mem_ofPred_eq, read_hits, ite_eq_left hy, H2, and_iff_right hn]
    exact (first_two hy ht hn (mem_hits hl ha hab hb hy)).2

theorem grouped_boundary {l β : ℝ} (hl : 0 < l) (hlt : l < β) :
    (∃ μ : ProbabilityMeasure (Config l β), ExactGrouped μ) ↔ β ≤ 1 / 3 := by
  exact ⟨fun ⟨μ,h⟩ => grouped_necessary hl hlt μ h, fun h => ⟨_, grouped_sufficient hl hlt h⟩⟩

end PrimeFactorWindows.Suspension
