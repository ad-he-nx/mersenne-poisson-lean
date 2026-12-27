module

public import Gillies.Poissonize
public import Gillies.CloudConfig
public import Gillies.Generating

@[expose] public section

/-!
# Poisson splitting

The count vector on a finite family of measurable sets which are disjoint
almost everywhere has the product law. In particular, atomless sites allow
closed adjacent intervals to share endpoints.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace PrimeFactorWindows.Cloud
noncomputable section

variable {ι : Type} [Fintype ι] {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {E : ι → Set ℝ} {z : ι → ℝ}

def marks (E : ι → Set ℝ) (z : ι → ℝ) (x : ℝ) : ℝ :=
  ∏ i, if x ∈ E i then z i else 1

theorem marks_measurable (he : ∀ i, MeasurableSet (E i)) (z : ι → ℝ) :
    Measurable (marks E z) :=
  Finset.measurable_prod _ fun i _ => Measurable.ite (he i) measurable_const measurable_const

theorem marks_range (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    marks E z x ∈ Set.Icc (0 : ℝ) 1 := by
  have h (i : ι) : (if x ∈ E i then z i else 1) ∈ Set.Icc (0 : ℝ) 1 := by
    split
    · exact hz i
    exact ⟨zero_le_one, le_rfl⟩
  exact ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

theorem marks_prod (E : ι → Set ℝ) (z : ι → ℝ) (w : Samples) :
    (∏ i, z i ^ visits (E i) w) = ∏ j, marks E z (w.2 j) := by
  unfold marks
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

theorem marks_sum (z : ι → ℝ) (x : ℝ)
    (hd : ∀ i j, x ∈ E i → x ∈ E j → i = j) :
    marks E z x = 1 + ∑ i, (E i).indicator (fun _ => z i - 1) x := by
  by_cases hx : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := hx
    have hh (j : ι) (hne : j ≠ i) : x ∉ E j := fun hj => hne (hd j i hj hi)
    unfold marks
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => ite_eq_right (hh j hj)),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => Set.indicator_of_notMem (hh j hj) _),
        ite_eq_left hi, Set.indicator_of_mem hi]
    ring
  push Not at hx
  simp [marks, hx, Set.indicator_of_notMem]

theorem marks_integral (he : ∀ i, MeasurableSet (E i))
    (hd : ∀ᵐ x ∂ν, ∀ i j, x ∈ E i → x ∈ E j → i = j) (z : ι → ℝ) :
    (∫ x, marks E z x ∂ν) = 1 + ∑ i, ν.real (E i) * (z i - 1) := by
  have hi (i : ι) : Integrable ((E i).indicator (fun _ => z i - 1)) ν :=
    (integrable_const _).indicator (he i)
  rw [integral_congr_ae (hd.mono (fun x hx => marks_sum z x hx)),
    integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i), integral_const]
  simp [integral_indicator_const, he]

def intensity (r : NNReal) (ν : Measure ℝ) (E : Set ℝ) : NNReal :=
  r * (ν.real E).toNNReal

theorem intensity_coe (r : NNReal) (ν : Measure ℝ) (E : Set ℝ) :
    (intensity r ν E : ℝ) = r * ν.real E := by
  rw [intensity, NNReal.coe_mul, Real.coe_toNNReal _ measureReal_nonneg]

omit [Fintype ι] in
theorem visits_vector (he : ∀ i, MeasurableSet (E i)) :
    Measurable (fun w : Samples => fun i => visits (E i) w) :=
  Measurable.of_eval fun i => measurable_visits (he i)

theorem split_pgf (r : NNReal) (he : ∀ i, MeasurableSet (E i))
    (hd : ∀ᵐ x ∂ν, ∀ i j, x ∈ E i → x ∈ E j → i = j)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ w, ∏ i, z i ^ visits (E i) w ∂cloud r ν) =
    (∫ v, ∏ i, z i ^ v i ∂Measure.pi (fun i => poissonMeasure (intensity r ν (E i)))) := by
  simp_rw [marks_prod E z]
  rw [generating r ν _ (marks_measurable he z) (marks_range hz),
    marks_integral he hd z, add_sub_cancel_left, Finset.mul_sum, Real.exp_sum,
    integral_fintype_prod_eq_prod (f := fun i n => z i ^ (n : ℕ))]
  exact Finset.prod_congr rfl fun i _ => by rw [integral_pgf, intensity_coe, mul_assoc]

theorem splitting (r : NNReal) (he : ∀ i, MeasurableSet (E i))
    (hd : ∀ᵐ x ∂ν, ∀ i j, x ∈ E i → x ∈ E j → i = j) :
    (cloud r ν).map (fun w => fun i => visits (E i) w) =
    Measure.pi (fun i => poissonMeasure (intensity r ν (E i))) := by
  have : IsProbabilityMeasure ((cloud r ν).map (fun w => fun i => visits (E i) w)) :=
    ⟨by rw [Measure.map_apply (visits_vector he) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply pgf_unique
  intro z hz
  rw [integral_map (visits_vector he).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact split_pgf r he hd hz

theorem single (r : NNReal) {S : Set ℝ} (hs : MeasurableSet S) :
    (cloud r ν).map (visits S) = poissonMeasure (intensity r ν S) := by
  let E : Unit → Set ℝ := fun _ => S
  have he (i : Unit) : MeasurableSet (E i) := hs
  have h := splitting (ν := ν) r he (ae_of_all _ fun _ _ _ _ _ => Subsingleton.elim _ _)
  have heval := measurePreserving_eval (fun i => poissonMeasure (intensity r ν (E i))) ()
  have hc := congrArg (Measure.map (Function.eval ())) h
  rw [Measure.map_map heval.measurable (visits_vector he), heval.map_eq] at hc
  exact hc

end
end PrimeFactorWindows.Cloud
