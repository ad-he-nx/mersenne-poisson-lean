module

public import Gillies.Joint

@[expose] public section

/-!
# Theorem 11 for exact counts

The independent Poisson law on exact count vectors pushes forward to the
product of the grouped marginals. The same grouping applied to the observed
counts gives precisely the vector tested in Gillies.Joint. Pulling back events
therefore gives the finite bound and the limit before grouping as well.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Joint

abbrev ExactWord (d : ℕ) := Fin d → ℕ

def exactRecord (n p : ℕ) : ExactWord (4*n) :=
  fun i => realCount (L n i) (L n (i.val + 1)) p

def compress {d : ℕ} (x : ExactWord d) : Word d := fun i => cell (x i)

def exactObserved (n : ℕ) (μ : ProbabilityMeasure ℕ) : ProbabilityMeasure (ExactWord (4*n)) :=
  μ.map (exactRecord n)

def exactIndependent (d : ℕ) : ProbabilityMeasure (ExactWord d) :=
  (Measure.pi (fun _ : Fin d => poissonMeasure s)).toProbabilityMeasure

def exactTV {d : ℕ} (P Q : ProbabilityMeasure (ExactWord d)) : ℝ :=
  sSup (Set.range fun E : Set (ExactWord d) => |(P : Measure _).real E - (Q : Measure _).real E|)

theorem compress_observed (n : ℕ) (μ : ProbabilityMeasure ℕ) :
    (exactObserved n μ).map compress = observed n μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure ℕ).map (exactRecord n)).map compress = (μ : Measure ℕ).map (record n)
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

theorem compress_independent (d : ℕ) :
    (exactIndependent d).map compress = independent d := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun _ : Fin d => poissonMeasure s)).map compress =
    Measure.pi (fun _ : Fin d => (poissonMeasure s).map cell)
  exact Measure.pi_map_pi (μ := fun _ : Fin d => poissonMeasure s) (f := fun _ => cell)
    (fun _ => (measurable_of_countable _).aemeasurable)

private theorem raw_event_bound {d : ℕ} (P Q : ProbabilityMeasure (ExactWord d))
    (E : Set (ExactWord d)) :
    |(P : Measure _).real E - (Q : Measure _).real E| ≤ 1 := by
  have hp0 : 0 ≤ (P : Measure _).real E := measureReal_nonneg
  have hp1 : (P : Measure _).real E ≤ 1 := measureReal_le_one
  have hq0 : 0 ≤ (Q : Measure _).real E := measureReal_nonneg
  have hq1 : (Q : Measure _).real E ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exactTV_upper {d : ℕ} (P Q : ProbabilityMeasure (ExactWord d)) : exactTV P Q ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  exact raw_event_bound P Q E

/-- Each grouped event lifts to an event of the ungrouped vector. -/
theorem tv_compress_le {d : ℕ} (P Q : ProbabilityMeasure (ExactWord d)) :
    tv (P.map compress) (Q.map compress) ≤ exactTV P Q := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  have lift (R : ProbabilityMeasure (ExactWord d)) :
      (R.map compress : Measure (Word d)).real E = (R : Measure _).real (compress ⁻¹' E) :=
    map_measureReal_apply (measurable_of_countable _) (Set.to_countable E).measurableSet
  dsimp only
  rw [lift, lift]
  refine le_csSup ?_ (Set.mem_range_self _)
  exact ⟨1, by rintro _ ⟨F, rfl⟩; exact raw_event_bound P Q F⟩

theorem exact_lower_bound {n : ℕ} {μ : ProbabilityMeasure ℕ} (h : supported n μ) :
    1 - Real.sqrt (((512:ℝ)/625)^n) ≤ exactTV (exactObserved n μ) (exactIndependent (4*n)) := by
  have ht := tv_compress_le (exactObserved n μ) (exactIndependent (4*n))
  rw [compress_observed, compress_independent] at ht
  exact (lower_bound h).trans ht

theorem exact_weighted {μ : ℕ → ProbabilityMeasure ℕ} (h : ∀ᶠ n in atTop, supported n (μ n)) :
    Tendsto (fun n => exactTV (exactObserved n (μ n)) (exactIndependent (4*n))) atTop (𝓝 1) := by
  have ht : ∀ n, tv (observed n (μ n)) (independent (4*n)) ≤
      exactTV (exactObserved n (μ n)) (exactIndependent (4*n)) := by
    intro n
    simpa only [compress_observed, compress_independent] using
      tv_compress_le (exactObserved n (μ n)) (exactIndependent (4*n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (weighted h) tendsto_const_nhds
    ht (fun _ => exactTV_upper _ _)

theorem exact_joint_failure :
    Tendsto (fun n => exactTV (exactObserved n (uniform n)) (exactIndependent (4*n)))
      atTop (𝓝 1) := exact_weighted uniform_supported

theorem sum_squares_strict : (∑ i : Fin 3, w i ^ 2) < 2/5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change w 0 ^ 2 + (w 1 ^ 2 + w 2 ^ 2) < _
  rw [w_zero, w_one, w_two]
  have hlo : (69 : ℝ)/100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

end PrimeFactorWindows.Joint
