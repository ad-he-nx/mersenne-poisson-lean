module

public import Gillies.Cutoff

@[expose] public section

/-!
# From a finite sample to a configuration

An ordered sample records all visits, including repetitions. The retained
configuration is a set. Simplicity, support and the sum constraint ensure
that the conversion preserves all interval counts on a single event.
-/

open MeasureTheory
open scoped Classical
noncomputable section

namespace PrimeFactorWindows.Cloud

abbrev Samples := Σ n : ℕ, Fin n → ℝ

def charge (z : Samples) := ∑ i, z.2 i

def visits (E : Set ℝ) (z : Samples) :=
  (Finset.univ.filter fun i => z.2 i ∈ E).card

/-- It suffices to check measurability on each fixed sample size. -/
theorem measurable_samples {α : Type*} [MeasurableSpace α] {F : Samples → α}
    (h : ∀ n : ℕ, Measurable (fun x : Fin n → ℝ => F ⟨n,x⟩)) : Measurable F := by
  intro E hE
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  exact fun n => h n hE

theorem measurable_charge : Measurable charge := by
  apply measurable_samples
  intro n
  exact Finset.measurable_fun_sum (f := fun i (f : Fin n → ℝ) => f i) Finset.univ
    (fun i _ => measurable_pi_apply i)

theorem measurable_visits {E : Set ℝ} (hE : MeasurableSet E) : Measurable (visits E) := by
  apply measurable_samples
  intro n
  simp only [visits, Finset.card_filter]
  apply Finset.measurable_fun_sum (f := fun i (x : Fin n → ℝ) => if x i ∈ E then (1:ℕ) else 0) Finset.univ
  intro i _
  exact Measurable.ite ((measurable_pi_apply i) hE) measurable_const measurable_const

/-- The good event is independent of the interval subsequently queried. -/
def accepted (l u : ℝ) (z : Samples) : Prop :=
  (∀ i, z.2 i ∈ Set.Icc l u) ∧ Function.Injective z.2 ∧ charge z ≤ 1

theorem measurable_support (l u : ℝ) :
    MeasurableSet {z : Samples | ∀ i, z.2 i ∈ Set.Icc l u} := by
  apply Measurable.setOf
  apply measurable_samples
  intro n
  change Measurable (fun x : Fin n → ℝ => ∀ i, x i ∈ Set.Icc l u)
  apply Measurable.forall
  intro i
  exact measurable_mem.mpr measurableSet_Icc |>.comp (measurable_pi_apply i)

theorem measurable_simple : MeasurableSet {z : Samples | Function.Injective z.2} := by
  apply Measurable.setOf
  apply measurable_samples
  intro n
  change Measurable (fun f : Fin n → ℝ => ∀ i j : Fin n, f i = f j → i = j)
  refine Measurable.forall fun i => Measurable.forall fun j => ?_
  exact (measurableSet_setOfPred.mp (measurableSet_eq_fun
    (measurable_pi_apply i) (measurable_pi_apply j))).imp measurable_const

theorem measurable_accepted (l u : ℝ) : MeasurableSet {z | accepted l u z} :=
  (measurable_support l u).inter
    (measurable_simple.inter (measurableSet_le measurable_charge measurable_const))

/-- Keep all sites of a simple sample within the window and budget.
For every other sample return the empty configuration. -/
def retain (l u : ℝ) (z : Samples) : Cutoff.Config l u :=
  if h : accepted l u z then
    { points := Finset.univ.image z.2
      window := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact h.1 i
      budget := by
        rw [Finset.sum_image h.2.1.injOn]
        exact h.2.2 }
  else
    { points := ∅
      window := by simp
      budget := by simp }

theorem read_retain {l u : ℝ} {z : Samples} (hw : ∀ i, z.2 i ∈ Set.Icc l u)
    (hi : Function.Injective z.2) (hc : charge z ≤ 1) (a b : ℝ) :
    Cutoff.read a b (retain l u z) = visits (Set.Icc a b) z := by
  have ha : accepted l u z := ⟨hw, hi, hc⟩
  rw [retain, dite_eq_left ha]
  simp only [Cutoff.read, Finset.filter_image, Finset.card_image_of_injective _ hi]
  unfold visits
  congr 1
  ext i
  simp [Set.mem_Icc]

theorem read_retain_eq (l u a b : ℝ) (z : Samples) :
    Cutoff.read a b (retain l u z) =
      if accepted l u z then visits (Set.Icc a b) z else 0 := by
  by_cases h : accepted l u z
  · rw [ite_eq_left h, read_retain h.1 h.2.1 h.2.2]
  · simp [retain, h, Cutoff.read]

theorem measurable_retain (l u : ℝ) : Measurable (retain l u) := by
  rw [measurable_iff_comap_le, Cutoff.configMeasurable, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  apply Measurable.of_eval
  intro xy
  simp only [Function.comp_apply, read_retain_eq]
  exact Measurable.ite (measurable_accepted l u) (measurable_visits measurableSet_Icc)
    measurable_const

open ProbabilityTheory

private theorem null_diagonal {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (ν.prod ν) (Set.diagonal ℝ) = 0 := by
  have he (x : ℝ) : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
    ext y
    simp [Set.diagonal, eq_comm]
  rw [Measure.prod_apply measurableSet_diagonal]
  simp [he]

/-- Two distinct coordinates have product law. Its diagonal has zero mass. -/
theorem iid_simple {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (n : ℕ) :
    ∀ᵐ f ∂Measure.pi (fun _ : Fin n => ν), Function.Injective f := by
  let μ : Fin n → Measure ℝ := fun _ => ν
  have hind : iIndepFun (fun (i : Fin n) (f : Fin n → ℝ) => f i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  change ∀ᵐ f ∂Measure.pi μ, ∀ i j : Fin n, f i = f j → i = j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ _ => hij
  have hmap : (Measure.pi μ).map (fun f => (f i, f j)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp (hind.indepFun hij)]
    exact congrArg₂ Measure.prod (measurePreserving_eval μ i).map_eq
      (measurePreserving_eval μ j).map_eq
  have hd := null_diagonal (ν := ν)
  rw [← hmap, Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    measurableSet_diagonal] at hd
  have hne : ∀ᵐ f ∂Measure.pi μ, f i ≠ f j := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact hd
  exact hne.mono fun _ h h' => (h h').elim

end PrimeFactorWindows.Cloud
