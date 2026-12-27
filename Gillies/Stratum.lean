module

public import Gillies.Cutoff
public import Gillies.Blocks

@[expose] public section

/-!
# Sharp stratum identity for the necessity argument

Choose a positive Poisson rate freely. A single endpoint test has a missing
tail common to all budget-constrained models and the actual counts. Its
predicted tail is exactly the mass of the selected stratum times a fixed
positive Poisson probability.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical
noncomputable section

namespace PrimeFactorWindows.Stratum

open Cutoff

def region (U : Rule) (a b : ℝ) (n : ℕ) : Set ℕ :=
  {p | b ≤ beta U n p ∧ 2 * (p : ℝ) < Normalized.power a p}

open scoped Classical in
def leftEnd (U : Rule) (a b : ℝ) : Rule := fun n p =>
  if p ∈ region U a b n then Normalized.power a p else Real.sqrt p

open scoped Classical in
def rightEnd (U : Rule) (a b : ℝ) : Rule := fun n p =>
  if p ∈ region U a b n then Normalized.power b p else 2 * p

theorem admissible {μ : Laws} {U : Rule} (h : Sampling μ U)
    {a b : ℝ} (hab : a < b) : Cutoff.Admissible μ U (leftEnd U a b) (rightEnd U a b) := by
  classical
  constructor
  · intro n
    filter_upwards [h.ceiling n] with p hg
    obtain ⟨hp, h2, hM, _⟩ := good_logs hg
    by_cases he : p ∈ region U a b n
    · simp only [leftEnd, rightEnd, ite_eq_left he]
      have hA := h2.trans he.2
      have hAB : Normalized.power a p < Normalized.power b p :=
        Real.rpow_lt_rpow_of_exponent_lt hM hab
      have hB := he.2.trans hAB
      refine ⟨hA, hAB, ?_, hB.le⟩
      rw [← coord_le_iff hM (zero_lt_one.trans (hA.trans hAB))
        (zero_lt_one.trans (h2.trans_le hg.2.2.1)), coord_power hM]
      exact he.1
    · simp only [leftEnd, rightEnd, ite_eq_right he]
      exact ⟨Real.lt_sqrt_of_sq_lt (by simpa using hp),
        (Real.sqrt_lt_self_iff.mpr hp).trans (by linarith), hg.2.2.1, le_rfl⟩
  · intro t
    have h₁ := (Normalized.ratio_growth hab).eventually
      (eventually_gt_atTop t)
    have h₂ : Tendsto (fun p : ℕ => Real.sqrt p) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hg : ∀ᶠ p : ℕ in atTop, ∀ n, t < rightEnd U a b n p / leftEnd U a b n p := by
      filter_upwards [h₁, h₂.eventually (eventually_gt_atTop t), eventually_gt_atTop 0]
        with p h₁p h₂p hp
      intro n
      simp only [rightEnd, leftEnd]
      split
      · exact h₁p
      · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
        refine h₂p.trans_le ((le_div_iff₀ (Real.sqrt_pos.mpr hp')).2 ?_)
        rw [Real.mul_self_sqrt hp'.le]
        linarith
    have hh := h.escapes.transfer hg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => measureReal_nonneg)
    intro n
    exact measureReal_mono (fun p hp h' => (h' n).not_ge hp)

variable {μ : Laws} {U : Rule} {P : Response} {a b : ℝ} {s : NNReal}

theorem cutoff_gt (ha : 0 < a) (hu : a ≤ 1 / 2) :
    1 < Normalized.cutoff a := by
  have he : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hh : 2 ≤ ⌊1 / a⌋₊ := Nat.le_floor (by simpa using he)
  unfold Normalized.cutoff
  omega

theorem mass_zero (h : Sampling μ U) (hbnd : Bounds U P)
    (ha : 0 < a) (hu : a ≤ 1 / 2) (b : ℝ) (n : ℕ) :
    (observation μ P (leftEnd U a b) (rightEnd U a b) n : Measure ℕ).real
      (Set.Ici (Normalized.cutoff a)) = 0 := by
  rw [observation, mix_real]
  apply integral_eq_zero_of_ae
  filter_upwards [h.ceiling n] with p hg
  by_cases he : p ∈ region U a b n
  · simp only [leftEnd, rightEnd, ite_eq_left he]
    exact hbnd.high n p hg a b ha he.2 _ le_rfl
  simp only [leftEnd, rightEnd, ite_eq_right he]
  exact hbnd.low n p hg _ (cutoff_gt ha hu)

theorem conditional_rate {p n : ℕ} (hg : Good p (U n p))
    (hr : Real.log (b / a) = s) :
    level p (leftEnd U a b n p) (rightEnd U a b n p) =
      if p ∈ region U a b n then s else 0 := by
  obtain ⟨hp, h2, hM, _⟩ := good_logs hg
  by_cases he : p ∈ region U a b n
  · simp only [leftEnd, rightEnd, ite_eq_left he]
    rw [level, gilliesMean, max_eq_left he.2.le, Normalized.power, Normalized.power,
      Real.log_rpow (zero_lt_one.trans hM), Real.log_rpow (zero_lt_one.trans hM),
      mul_div_mul_right _ _ (Real.log_pos hM).ne', hr, Real.toNNReal_coe]
  have hs : Real.sqrt p ≤ 2 * (p : ℝ) :=
    (Real.sqrt_lt_self_iff.mpr hp).le.trans (by linarith)
  simp only [leftEnd, rightEnd, ite_eq_right he]
  rw [level, gilliesMean, max_eq_right hs, div_self (Real.log_pos h2).ne', Real.log_one]
  simp

/-- An equality of probabilities, including the contribution at rate zero. -/
theorem forecast_formula (h : Sampling μ U) (hr : Real.log (b / a) = s) (n : ℕ)
    (E : Set ℕ) (h0 : 0 ∉ E) :
    (observation μ target (leftEnd U a b) (rightEnd U a b) n : Measure ℕ).real E =
      (μ n : Measure ℕ).real (region U a b n) * (poissonMeasure s).real E := by
  have hm := (Set.to_countable (region U a b n)).measurableSet
  rw [observation, mix_real, ← smul_eq_mul, ← integral_indicator_const _ hm]
  apply integral_congr_ae
  filter_upwards [h.ceiling n] with p hg
  rw [target, Measure.coe_toProbabilityMeasure, conditional_rate hg hr]
  by_cases he : p ∈ region U a b n
  · rw [ite_eq_left he, Set.indicator_of_mem he]
  rw [ite_eq_right he, Set.indicator_of_notMem he, MeshProof.poisson_zero]
  simp [measureReal_def, h0]

theorem stratum_mass (h : Sampling μ U) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n => (μ n : Measure ℕ).real {p | b ≤ beta U n p} -
      (μ n : Measure ℕ).real (region U a b n)) atTop (𝓝 0) := by
  have hlin := h.escapes.transfer (Normalized.above_linear ha)
  unfold Normalized.HighProbability at hlin
  apply squeeze_zero _ _ hlin
  · intro n
    exact sub_nonneg.mpr (measureReal_mono (fun _ hp => hp.1))
  intro n
  rw [sub_le_iff_le_add, add_comm]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro p hp
  by_cases he : 2 * (p : ℝ) < Normalized.power a p
  · exact Or.inl ⟨hp,he⟩
  exact Or.inr he

/-- The selected tail witnesses the obstruction at a freely prescribed
positive rate on the high stratum. -/
theorem identity (h : Sampling μ U) (hb : 0 < b) (hu : b ≤ 1 / 2)
    (hs : 0 < s) :
    let a := b * Real.exp (-(s : ℝ))
    let A := leftEnd U a b
    let B := rightEnd U a b
    let E := Set.Ici (Normalized.cutoff a)
    Cutoff.Admissible μ U A B ∧
    0 < (poissonMeasure s).real E ∧
    Tendsto (fun n => (μ n : Measure ℕ).real {p | b ≤ beta U n p} -
      (μ n : Measure ℕ).real (region U a b n)) atTop (𝓝 0) ∧
    ∀ n, (observation μ target A B n : Measure ℕ).real E =
      (μ n : Measure ℕ).real (region U a b n) * (poissonMeasure s).real E ∧
    ∀ P, Bounds U P → (observation μ P A B n : Measure ℕ).real E = 0 ∧
      (μ n : Measure ℕ).real (region U a b n) * (poissonMeasure s).real E ≤
        error μ P A B n := by
  obtain ⟨ha,hab,hr⟩ := Blocks.exp_params hs hb
  intro a A B E
  have h0 : 0 ∉ E := (zero_lt_one.trans (cutoff_gt ha (hab.le.trans hu))).not_ge
  have hpos : 0 < (poissonMeasure s).real E :=
    (poissonMeasure_real_singleton_pos (Normalized.cutoff a) hs).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
  refine ⟨admissible h hab, hpos, stratum_mass h ha b, fun n => ?_⟩
  have he := forecast_formula h hr n E h0
  refine ⟨he, fun P hP => ?_⟩
  have hz := mass_zero h hP ha (hab.le.trans hu) b n
  refine ⟨hz, ?_⟩
  have hh := Normalized.event_difference_le (observation μ P A B n)
    (observation μ target A B n) E
  change (observation μ target A B n : Measure ℕ).real E = _ at he
  change (observation μ P A B n : Measure ℕ).real E = 0 at hz
  rw [he, hz, sub_zero] at hh
  exact hh

theorem vanishes (h : Sampling μ U) (hP : Bounds U P) (hb : 0 < b) (hu : b ≤ 1/2)
    (hs : 0 < s)
    (ht : Tendsto (error μ P (leftEnd U (b * Real.exp (-(s : ℝ))) b)
      (rightEnd U (b * Real.exp (-(s : ℝ))) b)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n : Measure ℕ).real {p | b ≤ beta U n p}) atTop (𝓝 0) := by
  let a := b * Real.exp (-(s : ℝ))
  let t := (poissonMeasure s).real (Set.Ici (Normalized.cutoff a))
  obtain ⟨_,hpos,hd,hi⟩ := identity h hb hu hs
  have hm : Tendsto (fun n => (μ n : Measure ℕ).real (region U a b n)) atTop (𝓝 0) := by
    have hh := ht.div_const t
    rw [zero_div] at hh
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => (le_div_iff₀ hpos).mpr ((hi n).2 P hP).2) hh
  simpa only [a, sub_add_cancel, add_zero] using hd.add hm

/-- The same threshold serves every s. At each s, one rule defeats every
budget-constrained point model and also the arithmetic response. -/
theorem obstruction (h : Sampling μ U) (hf : ¬ SmallCeiling μ U) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ ∀ s : NNReal, 0 < s →
      let a := b * Real.exp (-(s : ℝ))
      let A := leftEnd U a b
      let B := rightEnd U a b
      Cutoff.Admissible μ U A B ∧
      (∀ Q : Model U, ¬ Tendsto (error μ (fromModel Q) A B) atTop (𝓝 0)) ∧
      ¬ Tendsto (error μ arithmetic A B) atTop (𝓝 0) := by
  unfold SmallCeiling at hf
  obtain ⟨b,he⟩ := not_forall.mp hf
  obtain ⟨hb,hn⟩ := not_imp.mp he
  have hu : b ≤ 1 / 2 := by
    by_contra! hgt
    apply hn
    refine tendsto_const_nhds.congr (fun n => ?_)
    have hz : (μ n : Measure ℕ) {p | b ≤ beta U n p} = 0 := by
      have hh : ∀ᵐ p ∂(μ n : Measure ℕ), ¬ b ≤ beta U n p :=
        (h.ceiling n).mono fun _ hg => ((ceiling_range hg).2.2.trans_lt hgt).not_ge
      simpa only [ae_iff, not_not] using hh
    rw [measureReal_def, hz, ENNReal.toReal_zero]
  exact ⟨b,hb,hu,fun _ hs => ⟨(identity h hb hu hs).1,
    fun Q ht => hn (vanishes h (model_bounds Q) hb hu hs ht),
    fun ht => hn (vanishes h (arithmetic_bounds U) hb hu hs ht)⟩⟩

end PrimeFactorWindows.Stratum
