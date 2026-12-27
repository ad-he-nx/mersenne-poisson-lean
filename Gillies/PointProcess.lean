module

public import Gillies.LogSites
public import Gillies.Splitting

@[expose] public section

/-!
# The log-uniform point process and its simultaneous coupling

The list of sites has Poisson independent counts on disjoint intervals.
A single event controls every interval query after enforcing the budget.
The underlying site distribution can be arbitrary at zero total intensity.
-/

open Filter MeasureTheory ProbabilityTheory

namespace PrimeFactorWindows.Cloud
noncomputable section

def base (l u : ℝ) : Measure ℝ :=
  if 0 < l ∧ l < u then sites l u else sites 1 2

instance base_probability (l u : ℝ) : IsProbabilityMeasure (base l u) := by
  unfold base
  split
  · next h => exact sites_probability h.1 h.2
  exact sites_probability zero_lt_one one_lt_two

instance base_diffuse (l u : ℝ) : NullSingletonClass (base l u) := by
  unfold base
  split
  · next h => exact sites_diffuse h.1 h.2
  exact sites_diffuse zero_lt_one one_lt_two

theorem base_integrable (l u : ℝ) : Integrable (fun x => x) (base l u) := by
  unfold base
  split
  · next h => exact sites_integrable h.1 h.2
  exact sites_integrable zero_lt_one one_lt_two

def rate (l u : ℝ) : NNReal := (Real.log u - Real.log l).toNNReal

def process (l u : ℝ) := cloud (rate l u) (base l u)

instance process_probability (l u : ℝ) : IsProbabilityMeasure (process l u) := by
  unfold process
  infer_instance

variable {l u a b : ℝ}

theorem rate_coe (hl : 0 < l) (hu : l ≤ u) :
    (rate l u : ℝ) = Real.log u - Real.log l :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (Real.log_le_log hl hu))

theorem interval_rate (hl : 0 < l) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    intensity (rate l u) (base l u) (Set.Icc a b) = (Real.log (b / a)).toNNReal := by
  have hu := ha.trans (hab.trans hb)
  apply NNReal.eq
  rw [intensity_coe, rate_coe hl hu, Real.coe_toNNReal _
    (Real.log_nonneg ((one_le_div (hl.trans_le ha)).mpr hab))]
  rcases hu.eq_or_lt with he | h
  · have hh : b = a := by linarith
    rw [he, sub_self, zero_mul, hh, div_self (hl.trans_le ha).ne', Real.log_one]
  rw [base, ite_eq_left ⟨hl, h⟩]
  exact sites_mass hl h ha hab hb

/-- Each closed interval, including a singleton, has the specified law. -/
theorem interval_law (hl : 0 < l) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    (process l u).map (visits (Set.Icc a b)) = poissonMeasure (Real.log (b / a)).toNNReal := by
  rw [process, single _ measurableSet_Icc, interval_rate hl ha hab hb]

theorem charge_integrable (l u : ℝ) : Integrable charge (process l u) :=
  total_integrable _ (base_integrable l u)

theorem expected_charge (hl : 0 < l) (hu : l ≤ u) :
    (∫ z, charge z ∂process l u) = u - l := by
  refine (expected_total (rate l u) (base_integrable l u)).trans ?_
  rw [rate_coe hl hu]
  rcases hu.eq_or_lt with h | h
  · rw [h, sub_self, zero_mul, sub_self]
  rw [base, ite_eq_left ⟨hl, h⟩]
  exact sites_mean hl h

theorem simple (l u : ℝ) : ∀ᵐ z ∂process l u, Function.Injective z.2 :=
  ae_cloud fun n => iid_simple n

theorem supported (hl : 0 < l) (hu : l ≤ u) :
    ∀ᵐ z ∂process l u, ∀ i, z.2 i ∈ Set.Icc l u := by
  rcases hu.eq_or_lt with he | h
  · subst u
    have hm := measurable_visits (E := Set.univ) MeasurableSet.univ
    have hv : (process l l).map (visits Set.univ) = Measure.dirac 0 := by
      rw [process, single _ MeasurableSet.univ]
      simp [intensity, rate, Cutoff.MeshProof.poisson_zero]
    have hz : ∀ᵐ z ∂process l l, visits Set.univ z = 0 := by
      rw [← ae_map_iff hm.aemeasurable (p := fun k => k = 0) (measurableSet_singleton _), hv]
      exact ae_eq_dirac _
    filter_upwards [hz] with z hz
    simp [visits] at hz
    exact fun i => (Nat.not_lt_zero i.val (hz ▸ i.isLt)).elim
  apply ae_cloud
  intro n
  change ∀ᵐ f ∂Measure.pi (fun _ : Fin n => base l u), ∀ i, f i ∈ Set.Icc l u
  apply ae_all_iff.mpr
  intro i
  have hi : ∀ᵐ x ∂base l u, x ∈ Set.Icc l u := by
    rw [base, ite_eq_left ⟨hl,h⟩]
    exact sites_inside hl h
  exact (measurePreserving_eval (fun _ : Fin n => base l u) i).quasiMeasurePreserving.ae hi

theorem rejection_bound (hl : 0 < l) (hu : l ≤ u) :
    (process l u).real {z | accepted l u z}ᶜ ≤ u - l := by
  let D := {z | accepted l u z}ᶜ
  have hm : MeasurableSet D := (measurable_accepted _ _).compl
  rw [← expected_charge hl hu, ← integral_indicator_one hm]
  apply integral_mono_ae ((integrable_const _).indicator hm) (charge_integrable _ _)
  filter_upwards [supported hl hu, simple l u] with z hw hi
  by_cases hc : charge z ≤ 1
  · have hd : z ∉ D := fun h => h ⟨hw, hi, hc⟩
    rw [Set.indicator_of_notMem hd]
    exact Finset.sum_nonneg fun i _ => hl.le.trans (hw i).1
  have hd : z ∈ D := fun h => hc h.2.2
  rw [Set.indicator_of_mem hd]
  exact (lt_of_not_ge hc).le

/-- One measurable event, selected before any choice of query. -/
theorem simultaneous (hl : 0 < l) (hu : l ≤ u) :
    ∃ G : Set Samples, MeasurableSet G ∧ 1 - (u - l) ≤ (process l u).real G ∧
      ∀ z ∈ G, ∀ a b, Cutoff.read a b (retain l u z) = visits (Set.Icc a b) z := by
  refine ⟨{z | accepted l u z}, measurable_accepted _ _, ?_, ?_⟩
  · have h := rejection_bound hl hu
    rw [probReal_compl_eq_one_sub (measurable_accepted _ _)] at h
    linarith
  exact fun z hz => read_retain hz.1 hz.2.1 hz.2.2

end
end PrimeFactorWindows.Cloud
