module

public import Gillies.Cutoff
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-!
# A finite Poisson sample

First choose the sample size, then draw that many independent sites. The two
identities below evaluate the generating functional and the expected total
charge directly from the probability measure on the disjoint union.
-/

open Filter MeasureTheory ProbabilityTheory

namespace PrimeFactorWindows.Cloud
noncomputable section

abbrev Space := Σ n : ℕ, Fin n → ℝ

theorem fiber (n : ℕ) :
    MeasurableEmbedding (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n) := by
  have hi : Function.Injective (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) n) := by
    intro x y he
    simpa using he
  refine ⟨hi, measurable_iff_le_map.mpr (iInf_le _ n), ?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  change MeasurableSet ((Sigma.mk (β := fun k : ℕ => Fin k → ℝ) m) ⁻¹' (Sigma.mk n '' s))
  by_cases h : m = n
  · subst m
    rwa [Set.preimage_image_eq _ hi]
  · have hh : (Sigma.mk (β := fun k : ℕ => Fin k → ℝ) m) ⁻¹' (Sigma.mk n '' s) = ∅ := by
      ext x
      simp [Ne.symm h]
    rw [hh]
    exact MeasurableSet.empty

def cloud (r : NNReal) (ν : Measure ℝ) : Measure Space :=
  Measure.sum fun n : ℕ => poissonMeasure r {n} •
    ((Measure.pi (fun _ : Fin n => ν)).map (Sigma.mk n))

instance cloud_probability (r : NNReal) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cloud r ν) := by
  constructor
  rw [cloud, Measure.sum_apply _ MeasurableSet.univ]
  have h := Measure.tsum_indicator_apply_singleton (poissonMeasure r) Set.univ MeasurableSet.univ
  simp at h
  simp only [smul_apply, smul_eq_mul, Measure.map_apply (fiber _).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  exact h

theorem ae_cloud {r : NNReal} {ν : Measure ℝ} {P : Space → Prop}
    (h : ∀ n : ℕ, ∀ᵐ f ∂Measure.pi (fun _ : Fin n => ν), P ⟨n,f⟩) :
    ∀ᵐ z ∂cloud r ν, P z :=
  Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure
    ((fiber n).ae_map_iff.mpr (h n)) _

theorem hasSum_pgf (r : NNReal) (t : ℝ) :
    HasSum (fun n : ℕ => (poissonMeasure r).real {n} * t ^ n)
      (Real.exp ((r : ℝ) * (t - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * t)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -(r : ℝ) + r * t = r * (t - 1) by ring] at h
  apply h.congr_fun
  intro n
  rw [poissonMeasure_real_singleton, mul_pow]
  ring

theorem integral_pgf (r : NNReal) (t : ℝ) :
    (∫ n, t ^ n ∂poissonMeasure r) = Real.exp ((r : ℝ) * (t - 1)) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul, poissonMeasure_real_singleton] using (hasSum_pgf r t).tsum_eq

theorem integral_cloud {r : NNReal} {ν : Measure ℝ} {F : Space → ℝ}
    (hF : Integrable F (cloud r ν)) :
    (∫ z, F z ∂cloud r ν) = ∑' n : ℕ, (poissonMeasure r).real {n} *
      (∫ f, F ⟨n,f⟩ ∂Measure.pi (fun _ : Fin n => ν)) := by
  unfold cloud at *
  rw [integral_sum_measure hF]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, (fiber n).integral_map]
  rfl

theorem generating (r : NNReal) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ z, ∏ i : Fin z.1, g (z.2 i) ∂cloud r ν) =
      Real.exp ((r : ℝ) * ((∫ x, g x ∂ν) - 1)) := by
  let F : Space → ℝ := fun z => ∏ i, g (z.2 i)
  have hm : Measurable F := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (show Measurable (fun f : Fin n → ℝ => ∏ i, g (f i)) from
      Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)) hs
  have hF : Integrable F (cloud r ν) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp [F]
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb _).1)]
    exact Finset.prod_le_one₀ (fun i _ => (hb _).1) (fun i _ => (hb _).2)
  rw [integral_cloud hF, ← (hasSum_pgf r (∫ x, g x ∂ν)).tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [F]
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]

theorem hasSum_first (r : NNReal) :
    HasSum (fun n : ℕ => (poissonMeasure r).real {n} * n) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  rw [poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

section Charge
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}

theorem iid_integrable (hg : Integrable g ν) (n : ℕ) :
    Integrable (fun f => ∑ i : Fin n, g (f i)) (Measure.pi (fun _ : Fin n => ν)) := by
  apply integrable_finsetSum
  intro i _
  exact (measurePreserving_eval (fun _ : Fin n => ν) i).integrable_comp
    hg.aestronglyMeasurable |>.mpr hg

theorem iid_integral (hg : Integrable g ν) (n : ℕ) :
    (∫ f, ∑ i : Fin n, g (f i) ∂Measure.pi (fun _ : Fin n => ν)) =
      (n : ℝ) * (∫ x, g x ∂ν) := by
  have he (i : Fin n) := measurePreserving_eval (fun _ : Fin n => ν) i
  have hi (i : Fin n) : Integrable (fun f => g (f i)) (Measure.pi (fun _ : Fin n => ν)) :=
    ((he i).integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have heq (i : Fin n) :
      (∫ f, g (f i) ∂Measure.pi (fun _ : Fin n => ν)) = ∫ x, g x ∂ν := by
    have hm : AEStronglyMeasurable g ((Measure.pi (fun _ : Fin n => ν)).map
        (Function.eval i)) := by rw [(he i).map_eq]; exact hg.aestronglyMeasurable
    exact ((integral_map (he i).measurable.aemeasurable hm).symm.trans
      (congrArg (fun μ => ∫ x, g x ∂μ) (he i).map_eq))
  simp_rw [heq]
  simp

theorem total_integrable (r : NNReal) (hg : Integrable g ν) :
    Integrable (fun z => ∑ i : Fin z.1, g (z.2 i)) (cloud r ν) := by
  unfold cloud
  refine integrable_sum_measure_iff.mpr ⟨fun n =>
    (((fiber n).integrable_map_iff (g := fun z => ∑ i : Fin z.1, g (z.2 i))).mpr (iid_integrable hg n)).smul_measure
      (measure_ne_top _ _), ?_⟩
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
    _ ((hasSum_first r).mul_right (∫ x, ‖g x‖ ∂ν)).summable
  intro n
  rw [integral_smul_measure, (fiber n).integral_map, smul_eq_mul, mul_assoc,
    ← iid_integral hg.norm n]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact integral_mono (iid_integrable hg n).norm (iid_integrable hg.norm n)
    (fun f => norm_sum_le _ _)

theorem expected_total (r : NNReal) (hg : Integrable g ν) :
    (∫ z, ∑ i : Fin z.1, g (z.2 i) ∂cloud r ν) = r * (∫ x, g x ∂ν) := by
  rw [integral_cloud (total_integrable r hg),
    ← ((hasSum_first r).mul_right (∫ x, g x ∂ν)).tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp only
  rw [iid_integral hg, mul_assoc]

end Charge
end
end PrimeFactorWindows.Cloud
