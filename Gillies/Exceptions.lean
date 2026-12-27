module

public import Gillies.Modes
public import Gillies.Grouped
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-!
# Exceptional exponents in Theorem 1(ii)

Changing the count on a set of small probability, or discarding that set
and renormalizing, changes the resulting law in total variation by at most
the probability of the discarded set. The exceptional set may vary by stage.
The remaining results extend the random-rate estimate and the grouped-count
obstruction to arbitrary probability distributions.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Normalized

/-- Condition the sample on the complement of D. If nothing remains, use
the original law. For negligible exceptional sets this fallback is eventually
unnecessary. -/
def discard (μ : ProbabilityMeasure ℕ) (D : Set ℕ) : ProbabilityMeasure ℕ :=
  if h : (μ : Measure ℕ) Dᶜ ≠ 0 then ⟨cond (μ : Measure ℕ) Dᶜ, cond_isProbabilityMeasure h⟩
  else μ

theorem discard_eq (μ : ProbabilityMeasure ℕ) (D : Set ℕ)
    (h : (μ : Measure ℕ) Dᶜ ≠ 0) :
    (discard μ D : Measure ℕ) = cond (μ : Measure ℕ) Dᶜ := by
  erw [discard, dite_eq_left h]
  rfl

theorem discard_mass (μ : ProbabilityMeasure ℕ) (D E : Set ℕ) :
    (discard μ D : Measure ℕ).real E * (1 - (μ : Measure ℕ).real D) =
      (μ : Measure ℕ).real (Dᶜ ∩ E) := by
  rw [← probReal_compl_eq_one_sub (Set.to_countable D).measurableSet]
  by_cases h : (μ : Measure ℕ) Dᶜ ≠ 0
  · rw [discard_eq μ D h, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
      cond_mul_eq_inter (Set.to_countable Dᶜ).measurableSet, measureReal_def]
  · have he := measure_mono_null (Set.inter_subset_left (t := E)) (not_ne_iff.mp h)
    simp only [measureReal_def, not_ne_iff.mp h, he, ENNReal.toReal_zero, mul_zero]

theorem discard_event_le (μ : ProbabilityMeasure ℕ) {D E F : Set ℕ} (h : Dᶜ ∩ E ⊆ F) :
    (discard μ D : Measure ℕ).real E ≤ (μ : Measure ℕ).real F + (μ : Measure ℕ).real D := by
  have ha := (discard_mass μ D E).trans_le (measureReal_mono h)
  have hb : (discard μ D : Measure ℕ).real E ≤ 1 := measureReal_le_one
  have hd : 0 ≤ (μ : Measure ℕ).real D := measureReal_nonneg
  nlinarith

/-- Even simultaneous changes to the count on discarded exponents cost
at most the removed mass. -/
theorem discard_tv_le (μ : ProbabilityMeasure ℕ) (D : Set ℕ) {Y Z : ℕ → ℕ}
    (h : ∀ p, p ∉ D → Y p = Z p) :
    totalVariation ((discard μ D).map Y) (μ.map Z) ≤ (μ : Measure ℕ).real D := by
  have upper (E : Set ℕ) :
      (((discard μ D).map Y : Measure ℕ).real E) ≤
        (μ.map Z : Measure ℕ).real E + (μ : Measure ℕ).real D := by
    change ((discard μ D : Measure ℕ).map Y).real E ≤
      ((μ : Measure ℕ).map Z).real E + _
    rw [map_measureReal_apply (measurable_of_countable Y) (Set.to_countable E).measurableSet,
      map_measureReal_apply (measurable_of_countable Z) (Set.to_countable E).measurableSet]
    have hsub : Dᶜ ∩ Y ⁻¹' E ⊆ Z ⁻¹' E := by
      intro p hp
      exact show Z p ∈ E from h p hp.1 ▸ (show Y p ∈ E from hp.2)
    exact discard_event_le μ hsub
  apply Minimax.tv_le
  intro E
  have hc := upper Eᶜ
  rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
    probReal_compl_eq_one_sub (Set.to_countable E).measurableSet] at hc
  exact abs_le.mpr ⟨by linarith, by linarith [upper E]⟩

theorem change_tv_le (μ : ProbabilityMeasure ℕ) (D : Set ℕ) {Y Z : ℕ → ℕ}
    (h : ∀ p, p ∉ D → Y p = Z p) :
    totalVariation (μ.map Y) (μ.map Z) ≤ (μ : Measure ℕ).real D :=
  Minimax.tv_le (Cutoff.MeshProof.coupling (μ : Measure ℕ) Y Z
    (measurable_of_countable Y) (measurable_of_countable Z) D h)

variable {μ : ℕ → ProbabilityMeasure ℕ} {D : ℕ → Set ℕ} {s : NNReal} {a b θ : ℝ}

theorem eventually_retained
    (hD : Tendsto (fun j => (μ j : Measure ℕ).real (D j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, (μ j : Measure ℕ) (D j)ᶜ ≠ 0 := by
  filter_upwards [hD.eventually_lt_const zero_lt_one] with j hj
  have hp := sub_pos.mpr hj
  rw [← probReal_compl_eq_one_sub (Set.to_countable (D j)).measurableSet] at hp
  exact fun hz => hp.ne' (by simp [measureReal_def, hz])

theorem Escapes.discarded (hμ : Escapes μ)
    (hD : Tendsto (fun j => (μ j : Measure ℕ).real (D j)) atTop (𝓝 0)) :
    Escapes (fun j => discard (μ j) (D j)) := by
  intro N
  have hh := (hμ N).add hD
  rw [zero_add] at hh
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun j => discard_event_le (μ j) (D := D j) (E := Set.Iio N) Set.inter_subset_right) hh

/-- The probability convention makes total variation bounded, so the
strict-threshold lower bound also gives a literal real liminf bound. -/
theorem tv_liminf_of_eventually {P Q : ℕ → ProbabilityMeasure ℕ} {d : ℝ}
    (h : ∀ c : ℝ, c < d → ∀ᶠ n in atTop, c < totalVariation (P n) (Q n)) :
    d ≤ liminf (fun n => totalVariation (P n) (Q n)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  apply le_liminf_of_le _ ((h c hc).mono (fun _ h' => h'.le))
  exact isCoboundedUnder_ge_of_le atTop (x := 1) fun _ =>
    Minimax.tv_le (AllRules.prob_diff _ _)

theorem Separation.liminf {P : ℕ → ProbabilityMeasure ℕ} {k : ℕ}
    (h : Separation P s k) :
    (poissonMeasure s).real (Set.Ici k) ≤
      Filter.liminf (fun n => totalVariation (P n) (poissonMeasure s).toProbabilityMeasure) atTop :=
  tv_liminf_of_eventually (Q := fun _ => (poissonMeasure s).toProbabilityMeasure) h.tv_lower

theorem Separation.singleton {P : ℕ → ProbabilityMeasure ℕ} {k : ℕ}
    (h : Separation P s k) {i : ℕ} (hi : k ≤ i) :
    Tendsto (fun j => (P j : Measure ℕ).real {i}) atTop (𝓝 0) :=
  squeeze_zero (fun _ => measureReal_nonneg)
    (fun _ => measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr hi)))
    h.tail_vanishes

theorem Separation.singleton_failure {P : ℕ → ProbabilityMeasure ℕ} {k : ℕ}
    (h : Separation P s k) (hs : 0 < s) :
    ¬ Tendsto (fun j => (P j : Measure ℕ).real {k}) atTop
      (𝓝 ((poissonMeasure s).real {k})) :=
  fun hc => (poissonMeasure_real_singleton_pos k hs).ne'
    (tendsto_nhds_unique hc (h.singleton le_rfl))

private theorem transfer_separation {P Q : ℕ → ProbabilityMeasure ℕ} {k : ℕ}
    (hs : 0 < s) (h : Separation Q s k)
    (hD : Tendsto (fun j => (μ j : Measure ℕ).real (D j)) atTop (𝓝 0))
    (htv : ∀ j, totalVariation (P j) (Q j) ≤ (μ j : Measure ℕ).real (D j)) :
    Separation P s k := by
  apply separation_of_tail hs
  have hh := h.tail_vanishes.add hD
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hh
  have h1 := (le_abs_self _).trans ((Minimax.event_le (P j) (Q j) (Set.Ici k)).trans (htv j))
  linarith

/-- The count on a negligible exceptional set can be redefined arbitrarily.
Alternatively one can remove the set from the sample and renormalize. -/
theorem negligible_exceptions (hc : Conclusion a b θ s) (hs : 0 < s) (hμ : Escapes μ)
    (hD : Tendsto (fun j => (μ j : Measure ℕ).real (D j)) atTop (𝓝 0))
    {Y : ℕ → ℕ → ℕ} (hY : ∀ j p, p ∉ D j → Y j p = count a b p) :
    Separation (fun j => (μ j).map (Y j)) s (cutoff a) ∧
    Separation (fun j => (discard (μ j) (D j)).map (Y j)) s (cutoff a) := by
  have h := (hc.sampling μ hμ).2.2.2.2
  exact ⟨transfer_separation hs h hD (fun j => change_tv_le (μ j) (D j) (hY j)),
    transfer_separation hs h hD (fun j => discard_tv_le (μ j) (D j) (hY j))⟩

/-- Theorem 1(ii), with either convention for all small exponents, allowing
the arbitrary replacement values even to depend on the sampling stage. -/
theorem bounded_exceptions (hs : 0 < s) (hb : 0 < b) (hbθ : b < θ) (hθ : θ ≤ 1 / 2)
    (hμ : Escapes μ) (N : ℕ) (Y : ℕ → ℕ → ℕ)
    (hY : ∀ j p, N ≤ p → Y j p = count (b * Real.exp (-(s : ℝ))) b p) :
    let a := b * Real.exp (-(s : ℝ))
    Separation (fun j => (μ j).map (Y j)) s (cutoff a) ∧
      Separation (fun j => (discard (μ j) (Set.Iio N)).map (Y j)) s (cutoff a) :=
  negligible_exceptions (D := fun _ => Set.Iio N) (for_any_b hs hb hbθ hθ) hs hμ
    (hμ N) (fun j p hp => hY j p (le_of_not_gt hp))

/-- If all exponents below two are discarded, the discarded sample has
the exact tail obstruction as soon as the conditioning event is non-null. -/
theorem discarded_missing_tail (ha : 0 < a) (hs : 0 < s) (hμ : Escapes μ)
    {N : ℕ} (hN : 2 ≤ N) {Y : ℕ → ℕ → ℕ} (hY : ∀ j p, N ≤ p → Y j p = count a b p) :
    MissingTail (fun j => (discard (μ j) (Set.Iio N)).map (Y j)) s (cutoff a) := by
  apply missing_tail hs
  filter_upwards [(hμ N).eventually_lt_const zero_lt_one] with j hj
  change ((discard (μ j) (Set.Iio N) : Measure ℕ).map (Y j)).real (Set.Ici (cutoff a)) = 0
  rw [map_measureReal_apply (measurable_of_countable (Y j)) measurableSet_Ici]
  have he : (Set.Iio N)ᶜ ∩ Y j ⁻¹' Set.Ici (cutoff a) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hpN := le_of_not_gt (show ¬ p < N from hp.1)
    have hh : cutoff a ≤ Y j p := hp.2
    rw [hY j p hpN] at hh
    exact (count_lt_cutoff ha b (hN.trans hpN)).not_ge hh
  have h := discard_mass (μ j) (Set.Iio N) (Y j ⁻¹' Set.Ici (cutoff a))
  rw [he, measureReal_empty] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_pos.mpr hj).ne'

end PrimeFactorWindows.Normalized

namespace PrimeFactorWindows.Refits

theorem calibrated_liminf {P Q : Laws} {k : ℕ} {s : NNReal}
    (ht : Tendsto (fun n => tail (P n) k) atTop (𝓝 0)) (hm : ∀ n, Mixed (Q n))
    (hv : Tendsto (fun n => void (Q n)) atTop (𝓝 (Real.exp (-(s : ℝ))))) :
    tail (pois s) k ≤ liminf (fun n => totalVariation (P n) (Q n)) atTop := by
  apply Normalized.tv_liminf_of_eventually
  apply calibrated_gap ht hm
  rwa [void_pois]

/-- The probability of any event, including an infinite tail, is continuous
in the Poisson rate. -/
theorem continuous_event (E : Set ℕ) :
    Continuous (fun x : NNReal => (poissonMeasure x).real E) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  change _ ≤ dist (x : ℝ) (y : ℝ)
  rw [Real.dist_eq]
  exact Cutoff.MeshProof.poisson_lipschitz x y E

theorem measurable_event (E : Set ℕ) : Measurable (fun x : NNReal => poissonMeasure x E) := by
  have he : (fun x : NNReal => poissonMeasure x E) =
      fun x : NNReal => ENNReal.ofReal ((poissonMeasure x).real E) := by
    funext x
    exact (ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure x) E)).symm
  rw [he]
  exact (continuous_event E).measurable.ennreal_ofReal

theorem measurable_poisson : Measurable poissonMeasure :=
  Measure.measurable_of_measurable_coe _ fun E _ => measurable_event E

/-- Draw the rate from an arbitrary probability distribution, possibly
continuous or without finite moments, and then draw the Poisson count. -/
def randomPoisson (μ : ProbabilityMeasure NNReal) : Law :=
  ⟨(μ : Measure NNReal).bind poissonMeasure, ⟨by
    rw [Measure.bind_apply MeasurableSet.univ measurable_poisson.aemeasurable]
    simp⟩⟩

theorem randomPoisson_real (μ : ProbabilityMeasure NNReal) (E : Set ℕ) :
    (randomPoisson μ : Measure ℕ).real E =
      ∫ x, (poissonMeasure x).real E ∂(μ : Measure NNReal) := by
  change (((μ : Measure NNReal).bind poissonMeasure) E).toReal = _
  rw [Measure.bind_apply (Set.to_countable E).measurableSet measurable_poisson.aemeasurable]
  exact (integral_toReal (measurable_event E).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

/-- Equivalence with the singleton definition used in the supporting-line
and calibration theorems. -/
theorem mixed_iff_randomPoisson {Q : Law} :
    Mixed Q ↔ ∃ μ : ProbabilityMeasure NNReal, Q = randomPoisson μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton ?_)⟩
    intro i
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [← measureReal_def, ← measureReal_def, hμ, randomPoisson_real]
  · rintro ⟨μ, rfl⟩
    exact ⟨μ, fun i => randomPoisson_real μ {i}⟩

/-- Exceptional rates contribute at most their probability to the total
variation estimate. No discreteness assumption on their law is needed. -/
theorem random_rate_bound (μ : ProbabilityMeasure NNReal) (s : NNReal) {ε : ℝ}
    (hε : 0 < ε) :
    totalVariation (randomPoisson μ) (pois s) ≤
      ε + (μ : Measure NNReal).real {x | ε ≤ |(x : ℝ) - s|} := by
  let D := {x : NNReal | ε ≤ |(x : ℝ) - s|}
  have hD : MeasurableSet D := measurableSet_le measurable_const
    ((NNReal.continuous_coe.sub (continuous_const (y := (s : ℝ)))).abs.measurable)
  let f := fun x => ε + D.indicator (fun _ => (1 : ℝ)) x
  have hf : Integrable f (μ : Measure NNReal) :=
    (integrable_const _).add ((integrable_const _).indicator hD)
  have he : ∫ x, f x ∂(μ : Measure NNReal) = ε + (μ : Measure NNReal).real D := by
    rw [show f = fun x => ε + D.indicator (fun _ => (1 : ℝ)) x from rfl,
      integral_add (integrable_const _) ((integrable_const _).indicator hD),
      integral_const, integral_indicator_const _ hD]
    simp
  refine Minimax.tv_le fun E => ?_
  have hi : Integrable (fun x => (poissonMeasure x).real E) (μ : Measure NNReal) := by
    apply (integrable_const (1 : ℝ)).mono' (continuous_event E).aestronglyMeasurable
    exact ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hc : (pois s : Measure ℕ).real E =
      ∫ _ : NNReal, (poissonMeasure s).real E ∂(μ : Measure NNReal) := by simp [pois]
  rw [randomPoisson_real, hc, ← integral_sub hi (integrable_const _), ← he]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi.sub (integrable_const _)).abs hf fun x => ?_)
  by_cases hx : x ∈ D
  · rw [show f x = ε + 1 by simp [f, hx]]
    exact (AllRules.prob_diff (pois x) (pois s) E).trans (by linarith)
  · rw [show f x = ε by simp [f, hx]]
    exact (Cutoff.MeshProof.poisson_lipschitz x s E).trans (le_of_not_ge hx)

theorem random_rate_limit {μ : ℕ → ProbabilityMeasure NNReal} {s : NNReal}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (μ n : Measure NNReal).real {x | ε ≤ |(x : ℝ) - s|}) atTop (𝓝 0)) :
    Modes.TV (fun n => randomPoisson (μ n)) (pois s) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (Modes.tv_nonneg _ _), ?_⟩
  intro ε hε
  have hh := half_pos hε
  filter_upwards [(h _ hh).eventually_lt_const hh] with n hn
  exact lt_of_le_of_lt (random_rate_bound (μ n) s hh) (by linarith)

end PrimeFactorWindows.Refits

namespace PrimeFactorWindows.Grouped

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Grouping and testing a measurable count on any probability space. -/
def groupedError (μ : ProbabilityMeasure Ω) (Y : Ω → ℕ) (s : NNReal) :=
  totalVariation (group (μ.map Y)) (group (poissonMeasure s).toProbabilityMeasure)

theorem grouped_mean (μ : ProbabilityMeasure Ω) {Y : Ω → ℕ} (hY : Measurable Y) :
    (cells (μ.map Y)).mean = ∫ ω, ((min (Y ω) 2 : ℕ) : ℝ) ∂(μ : Measure Ω) := by
  classical
  let D (j : ℕ) := Y ⁻¹' {j}
  have hm (j : ℕ) : MeasurableSet (D j) := hY (measurableSet_singleton j)
  have he (ω : Ω) : ((min (Y ω) 2 : ℕ) : ℝ) =
      2 - (D 0).indicator (fun _ => (2 : ℝ)) ω - (D 1).indicator (fun _ => (1 : ℝ)) ω := by
    rcases (show Y ω = 0 ∨ Y ω = 1 ∨ 2 ≤ Y ω by omega) with hz | ho | ht
    · simp [D, Set.indicator, hz]
    · norm_num [D, Set.indicator, ho]
    · simp [D, Set.indicator, show Y ω ≠ 0 by omega, show Y ω ≠ 1 by omega, min_eq_right ht]
  have hi (j : ℕ) (a : ℝ) :
      Integrable ((D j).indicator fun _ => a) (μ : Measure Ω) :=
    (integrable_const _).indicator (hm j)
  have hh : Integrable (fun ω => 2 - (D 0).indicator (fun _ => (2 : ℝ)) ω) (μ : Measure Ω) :=
    (integrable_const (2 : ℝ)).sub (hi 0 2)
  simp_rw [he]
  rw [integral_sub hh (hi 1 1),
    integral_sub (integrable_const _) (hi 0 2), integral_const,
    integral_indicator_const _ (hm 0), integral_indicator_const _ (hm 1),
    Cells.mean, cells, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply hY (measurableSet_singleton _),
    map_measureReal_apply hY (measurableSet_singleton _)]
  simp [smul_eq_mul, D, mul_comm]

theorem model_mean (s : NNReal) :
    (model s).mean = 2 - (2 + (s : ℝ)) * Real.exp (-(s : ℝ)) := by
  simp [model, cells, Cells.mean, poissonMeasure_real_singleton]
  ring

private theorem grouped_integrable (μ : ProbabilityMeasure Ω) {Y : Ω → ℕ}
    (hY : Measurable Y) :
    Integrable (fun ω => ((min (Y ω) 2 : ℕ) : ℝ)) (μ : Measure Ω) := by
  apply (integrable_const (2 : ℝ)).mono'
    ((measurable_of_countable (fun n : ℕ => ((min n 2 : ℕ) : ℝ))).comp hY).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [Function.comp_apply]
  exact_mod_cast min_le_right (Y ω) 2

/-- The three-category obstruction under the abstract constraints alone,
even for an arbitrary probability space and almost sure constraints. -/
theorem arbitrary_space_bound (μ : ProbabilityMeasure Ω) {U V W : Ω → ℕ}
    (hu : Measurable U) (hv : Measurable V) (hw : Measurable W)
    (h : ∀ᵐ ω ∂(μ : Measure Ω), W ω = U ω + V ω ∧ W ω ≤ 2) :
    gap ≤ max (max (groupedError μ U (rate 5 6)) (groupedError μ V (rate 5 6)))
      (groupedError μ W (rate 25 36)) := by
  have he : (cells (μ.map W)).mean = (cells (μ.map U)).mean + (cells (μ.map V)).mean := by
    rw [grouped_mean μ hw, grouped_mean μ hu, grouped_mean μ hv,
      ← integral_add (grouped_integrable μ hu) (grouped_integrable μ hv)]
    apply integral_congr_ae
    filter_upwards [h] with ω hω
    exact_mod_cast (show min (W ω) 2 = min (U ω) 2 + min (V ω) 2 by omega)
  let d := max (max (groupedError μ U (rate 5 6)) (groupedError μ V (rate 5 6)))
    (groupedError μ W (rate 25 36))
  have hl (Y : Ω → ℕ) (s : NNReal) (hy : groupedError μ Y s ≤ d) :
      |(cells (μ.map Y)).mean - (model s).mean| ≤ 2 * d := by
    rw [groupedError, grouped_tv] at hy
    exact (mean_error _ _).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  have ha := (abs_le.mp (hl U (rate 5 6) ((le_max_left _ _).trans (le_max_left _ _)))).1
  have hb := (abs_le.mp (hl V (rate 5 6) ((le_max_right _ _).trans (le_max_left _ _)))).1
  have hc := (abs_le.mp (hl W (rate 25 36) (le_max_right _ _))).2
  change gap ≤ d
  linarith only [he, ha, hb, hc, mean_identity]

/-- The strict margins used to verify nonnegativity in the six-row table. -/
theorem table_margins :
    1 / 6 < t ∧ gap < 1 / 108 ∧
    1 / 108 < (5 / 6) * t ^ 2 / 2 ∧ (5 / 6) * t ^ 2 / 2 ≤ 1 - (1 + t) * (5 / 6) := by
  have ht : 1 / 6 < t := by
    have hh := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1 / 5)
    rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hh
    unfold t
    linarith
  have hh := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t by linarith)
  rw [show Real.exp t = 6 / 5 by unfold t; rw [Real.exp_log (by norm_num)]] at hh
  refine ⟨ht, ?_, ?_, ?_⟩
  · unfold gap
    linarith
  · nlinarith
  · linarith

/-- Each short law shifts the gap from the last cell into zero. The
combined law shifts the same mass in the opposite direction. -/
theorem table_moves :
    let short := model (rate 5 6)
    let long := model (rate 25 36)
    let P := observed (Finset.range 6) tableWeight tableU
    let Q := observed (Finset.range 6) tableWeight tableV
    let R := observed (Finset.range 6) tableWeight tableW
    Q = P ∧ P.p0 = short.p0 + gap ∧ P.p1 = short.p1 ∧ P.p2 = short.p2 - gap ∧
      R.p0 = long.p0 - gap ∧ R.p1 = long.p1 ∧ R.p2 = long.p2 + gap := by
  dsimp only
  rw [short_model, long_model]
  simp [Cells.p2, observed, eventMass, Finset.sum_range_succ, tableWeight, tableW,
    tableU, tableV, gap]
  repeat' first | constructor | ring

/-- A common probability law attaining all three equalities in the bound. -/
theorem arbitrary_space_attainment :
    ∃ μ : ProbabilityMeasure ℕ,
      (∀ᵐ i ∂(μ : Measure ℕ), tableW i = tableU i + tableV i ∧ tableW i ≤ 2) ∧
      groupedError μ tableU (rate 5 6) = gap ∧ groupedError μ tableV (rate 5 6) = gap ∧
      groupedError μ tableW (rate 25 36) = gap := by
  let μ := weightedLaw table_weights id
  have hm (X : ℕ → ℕ) : μ.map X = weightedLaw table_weights X := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro E hE
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [← measureReal_def, ← measureReal_def, ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply (measurable_of_countable X) hE, weightedLaw_real]
    rw [weightedLaw_real]
    rfl
  refine ⟨μ, ?_, ?_⟩
  · have hs : ∀ᵐ i ∂(μ : Measure ℕ), i ∈ Finset.range 6 := by
      rw [ae_iff, ← measureReal_eq_zero_iff, show μ = weightedLaw table_weights id from rfl,
        weightedLaw_real]
      exact Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_range.mp hi).not_ge]
    exact hs.mono fun i hi => ⟨rfl, table_cap i hi⟩
  · simp only [groupedError, grouped_tv, hm, cells_weightedLaw]
    exact table_errors

end PrimeFactorWindows.Grouped
