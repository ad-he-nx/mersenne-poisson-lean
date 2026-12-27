module

public import Gillies.Modes
public import Gillies.Exceptions

@[expose] public section

/-!
# Sampling prime exponents and testing convergence

The weights live on exponents. The observed count is a pushforward of
those weights. The forecast averages the Poisson laws with their own
exponent-dependent rates. A common block, pair of endpoints and missing
count are selected before the weights are quantified.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Workbook

open Blocks

abbrev Law := ProbabilityMeasure ℕ
abbrev Laws := ℕ → Law

def Supported (c C : ℝ) (X : ℕ) (μ : Law) : Prop :=
  ∀ᵐ (p : ℕ) ∂(μ : Measure ℕ), p.Prime ∧ c * X < (p : ℝ) ∧ (p : ℝ) ≤ C * X

def Sampling (c C : ℝ) (μ : Laws) : Prop :=
  ∀ᶠ X in atTop, Supported c C X (μ X)

def uniform (c C : ℝ) (X : ℕ) : Law := empiricalLaw (sample c C X) id

def observed (μ : Law) (a b : ℝ) : Law := μ.map (realCount a b)

def forecast (μ : Law) (a b : ℝ) : Law :=
  Cutoff.mix μ (fun p => (poissonMeasure (Cutoff.level p a b)).toProbabilityMeasure)

def data (μ : Laws) (A B : ℕ → ℝ) (X : ℕ) := observed (μ X) (A X) (B X)
def predicted (μ : Laws) (A B : ℕ → ℝ) (X : ℕ) := forecast (μ X) (A X) (B X)

variable {c C θ a b : ℝ} {μ : Law} {s : NNReal} {A B : ℕ → ℝ} {k X : ℕ}

theorem uniform_supported (hne : (sample c C X).Nonempty) :
    Supported c C X (uniform c C X) := by
  rw [Supported, ae_iff, uniform, empiricalLaw, dite_eq_left hne]
  change ((Measure.uniformOfFinset (sample c C X)).map id) _ = 0
  rw [Measure.map_id, Measure.uniformOfFinset_apply]
  simp

theorem uniform_sampling (hc : 0 < c) (hC : c < C) : Sampling c C (uniform c C) :=
  ((grows hc hC).eventually_gt_atTop 0).mono fun _ hn =>
    uniform_supported (Finset.card_pos.mp hn)

theorem uniform_observed (hne : (sample c C X).Nonempty) (a b : ℝ) :
    observed (uniform c C X) a b = empiricalLaw (sample c C X) (realCount a b) := by
  apply Subtype.ext
  rw [observed, uniform, empiricalLaw, dite_eq_left hne, empiricalLaw, dite_eq_left hne]
  change (((Measure.uniformOfFinset (sample c C X)).map id).map (realCount a b) : Measure ℕ) = _
  rw [Measure.map_id]
  rfl

theorem uniform_frequency (hne : (sample c C X).Nonempty) (A B : ℕ → ℝ) (k : ℕ) :
    (data (uniform c C) A B X : Measure ℕ).real {k} = Target.fraction (sample c C) A B k X := by
  rw [data, uniform_observed hne, empiricalLaw_singleton hne]
  rfl

theorem uniform_prediction (c C : ℝ) (A B : ℕ → ℝ) :
    predicted (uniform c C) A B = Modes.predicted (sample c C) A B := rfl

theorem forecast_real (μ : Law) (a b : ℝ) (E : Set ℕ) :
    (forecast μ a b : Measure ℕ).real E =
      ∫ p, (poissonMeasure (gilliesMean p a b).toNNReal).real E ∂(μ : Measure ℕ) := by
  rw [forecast, Cutoff.mix_real]
  rfl

theorem forecast_exact (hm : ∀ᵐ p ∂(μ : Measure ℕ), gilliesMean p a b = s) :
    forecast μ a b = (poissonMeasure s).toProbabilityMeasure := by
  apply Subtype.ext
  apply Measure.ext
  intro E _
  apply (measureReal_eq_measureReal_iff (measure_ne_top (forecast μ a b : Measure ℕ) _)
    (measure_ne_top (poissonMeasure s) _)).mp
  rw [forecast_real]
  calc
    _ = ∫ _ : ℕ, (poissonMeasure s).real E ∂(μ : Measure ℕ) := by
      apply integral_congr_ae
      filter_upwards [hm] with p hp
      rw [hp, Real.toNNReal_coe]
    _ = _ := by simp

theorem tail_zero (hm : ∀ᵐ p ∂(μ : Measure ℕ), realCount a b p < k) :
    (observed μ a b : Measure ℕ).real (Set.Ici k) = 0 := by
  rw [observed, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (measurable_of_countable _) measurableSet_Ici, measureReal_def]
  have h : (μ : Measure ℕ) (realCount a b ⁻¹' Set.Ici k) = 0 := by
    simpa [ae_iff, Set.preimage, Set.Ici] using hm
  rw [h, ENNReal.toReal_zero]

/-- The order of quantifiers is uniform in the weights at every large X. -/
def Stage (s : NNReal) (k : ℕ) (μ : Law) (a b : ℝ) : Prop :=
  forecast μ a b = (poissonMeasure s).toProbabilityMeasure ∧
  (observed μ a b : Measure ℕ).real {k} = 0 ∧
  (observed μ a b : Measure ℕ).real (Set.Ici k) = 0 ∧
  (poissonMeasure s).real (Set.Ici k) ≤ totalVariation (observed μ a b) (forecast μ a b)

theorem at_stage (h : Result c C θ s A B k) (he : Exact c C s A B) :
    ∀ᶠ X in atTop, ∀ μ : Law, Supported c C X μ → Stage s k μ (A X) (B X) := by
  filter_upwards [h.cap, he] with X hc hm μ hμ
  have ht := tail_zero (μ := μ) (a := A X) (b := B X) (k := k)
    (hμ.mono fun p hp => hc p (Blocks.mem.mpr hp))
  have hf := forecast_exact (μ := μ) (a := A X) (b := B X) (s := s)
    (hμ.mono fun p hp => hm p (Blocks.mem.mpr hp))
  refine ⟨hf, ?_, ht, ?_⟩
  · exact le_antisymm ((measureReal_mono
      (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))).trans_eq ht) measureReal_nonneg
  rw [hf]
  exact tv_of_missing_tail ht _

/-- All four distribution tests fail for the same endpoints. -/
def Failure (ν : Laws) (A B : ℕ → ℝ) (s : NNReal) (k : ℕ) : Prop :=
  MissingTail (data ν A B) s k ∧
  ¬ Tendsto (fun X => (data ν A B X : Measure ℕ).real {k}) atTop
    (𝓝 ((poissonMeasure s).real {k})) ∧
  ¬ Tendsto (data ν A B) atTop (𝓝 (poissonMeasure s).toProbabilityMeasure) ∧
  ¬ Modes.TV (data ν A B) (poissonMeasure s).toProbabilityMeasure ∧
  ¬ Tendsto (fun X => totalVariation (data ν A B X) (predicted ν A B X)) atTop (𝓝 0)

theorem failure (h : Result c C θ s A B k) (he : Exact c C s A B)
    {ν : Laws} (hν : Sampling c C ν) : Failure ν A B s k := by
  have ht : ∀ᶠ X in atTop, Stage s k (ν X) (A X) (B X) :=
    ((at_stage h he).and hν).mono fun X hh => hh.1 (ν X) hh.2
  have hh : MissingTail (data ν A B) s k :=
    missing_tail h.valid.positive_rate (ht.mono fun _ hx => hx.2.2.1)
  refine ⟨hh, hh.singleton_failure h.valid.positive_rate, hh.not_weak,
    fun hv => hh.not_weak hv.weak, ?_⟩
  intro hv
  obtain ⟨X,hX,hx⟩ := (ht.and (hv.eventually_lt_const hh.poisson_positive)).exists
  exact hX.2.2.2.not_gt hx

/-- The window, the integer k and the threshold for the finite inequality
are independent of the sampling weights. -/
def Resolution (c C θ : ℝ) (s : NNReal) (A B : ℕ → ℝ) (k : ℕ) : Prop :=
  FullAdmissible (sample c C) A B s ∧ Exact c C s A B ∧
  (∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) ∧
  Below (sample c C) B θ ∧
  (∀ᶠ X in atTop, ∀ p ∈ sample c C X, realCount (A X) (B X) p < k) ∧
  (∀ᶠ X in atTop, Target.fraction (sample c C) A B k X = 0) ∧
  0 < (poissonMeasure s).real {k} ∧
  0 < (poissonMeasure s).real (Set.Ici k) ∧
  (∀ᶠ X in atTop, ∀ μ : Law, Supported c C X μ → Stage s k μ (A X) (B X)) ∧
  ¬ Target.Pointwise (sample c C) A B s ∧
  Failure (uniform c C) A B s k ∧
  ∀ ν : Laws, Sampling c C ν → Failure ν A B s k

theorem resolve (hc : 0 < c) (hC : c < C)
    (h : Result c C θ s A B k) (he : Exact c C s A B) :
    Resolution c C θ s A B k :=
  ⟨h.valid, he, h.cutoff, h.negligible, h.cap, Target.fraction_zero h.cap,
    poissonMeasure_real_singleton_pos k h.valid.positive_rate, h.empirical.poisson_positive,
    at_stage h he, Target.fails_at_k h.valid.positive_rate h.cap,
    failure h he (uniform_sampling hc hC), fun _ hν => failure h he hν⟩

/-- All positive means, all positive dilation blocks, every fixed power
cutoff through one half and every allowed upper exponent b. -/
theorem for_any_b (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2)
    (hs : 0 < s) (hb : 0 < b) (hbc : b < c * θ) :
    let a := b * Real.exp (-(s : ℝ))
    Resolution c C θ s (lower a) (lower b) ⌈C / a⌉₊ := by
  obtain ⟨h, he⟩ := Blocks.for_any_b hc hC hθ hh hs hb hbc
  exact resolve hc hC h he

theorem end_to_end (hc : 0 < c) (hC : c < C)
    (hθ : 0 < θ) (hh : θ ≤ 1 / 2) (hs : 0 < s) :
    ∃ (A B : ℕ → ℝ) (k : ℕ), Resolution c C θ s A B k := by
  obtain ⟨A,B,k,h,he⟩ := Blocks.theorem_one_i hc hC hθ hh hs
  exact ⟨A,B,k,resolve hc hC h he⟩

/-- The prediction at a fixed prescribed s, for a sampling scheme chosen
before any endpoint sequence. The forecast keeps the finite-stage means. -/
def Prediction (c C : ℝ) (s : NNReal) (ν : Laws) : Prop :=
  ∀ A B, FullAdmissible (sample c C) A B s →
    Tendsto (fun X => totalVariation (data ν A B X) (predicted ν A B X)) atTop (𝓝 0)

theorem prediction_false (hc : 0 < c) (hC : c < C) (hs : 0 < s)
    {ν : Laws} (hν : Sampling c C ν) : ¬ Prediction c C s ν := by
  obtain ⟨A,B,k,h,he⟩ := Blocks.theorem_one_i (θ := 1/2) hc hC (by norm_num) le_rfl hs
  exact fun H => (failure h he hν).2.2.2.2 (H A B h.valid)

theorem dyadic (hs : 0 < s) :
    ¬ Target.DyadicLaw s ∧ ¬ Modes.DyadicMixture s ∧
    ¬ Prediction 1 2 s (uniform 1 2) ∧
    ∀ ν, Sampling 1 2 ν → ¬ Prediction 1 2 s ν :=
  ⟨Target.dyadic_law_false hs, Modes.dyadic_mixture_false hs,
    prediction_false zero_lt_one one_lt_two hs (uniform_sampling zero_lt_one one_lt_two),
    fun _ => prediction_false zero_lt_one one_lt_two hs⟩

end PrimeFactorWindows.Workbook
