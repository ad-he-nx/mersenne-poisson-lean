module

public import Gillies.Workbook

@[expose] public section

/-!
# Quantitative robustness to exceptional exponents

Let δ be the probability of the exponents on which the strict count cap
or the exact predicted rate may fail. If T is the Poisson tail at the
first missing count, the observed tail is at most δ and the forecast
tail is at least (1-δ)T. Values on the exceptional exponents may be
changed arbitrarily. This applies to both common and normalized windows.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Workbook

def average (μ : Law) (r : ℕ → NNReal) := Cutoff.mix μ (fun p => Refits.pois (r p))

variable {s : NNReal} {k : ℕ}

theorem exceptional_bound (μ : Law) (D : Set ℕ) (Y : ℕ → ℕ) (r : ℕ → NNReal)
    (h : ∀ p, p ∉ D → Y p < k ∧ r p = s) :
    let T := (poissonMeasure s).real (Set.Ici k)
    let δ := (μ : Measure ℕ).real D
    (μ.map Y : Measure ℕ).real (Set.Ici k) ≤ δ ∧
    (1 - δ) * T ≤ (average μ r : Measure ℕ).real (Set.Ici k) ∧
    T - (1 + T) * δ ≤ totalVariation (μ.map Y) (average μ r) := by
  intro T δ
  have ha : (μ.map Y : Measure ℕ).real (Set.Ici k) ≤ δ := by
    rw [ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply (measurable_of_countable _) measurableSet_Ici]
    refine measureReal_mono (fun p hp => ?_)
    by_contra hn
    exact (h p hn).1.not_ge hp
  have hb : (1 - δ) * T ≤ (average μ r : Measure ℕ).real (Set.Ici k) := by
    have hm := (Set.to_countable D).measurableSet
    rw [average, Cutoff.mix_real, show 1 - δ = (μ : Measure ℕ).real Dᶜ from
      (probReal_compl_eq_one_sub hm).symm, ← smul_eq_mul, ← integral_indicator_const T hm.compl]
    apply integral_mono ((integrable_const _).indicator hm.compl) (Cutoff.integ_prob _ _ _)
    intro p
    by_cases hp : p ∈ Dᶜ
    · simp only [Set.indicator_of_mem hp, (h p hp).2]
      exact le_rfl
    rw [Set.indicator_of_notMem hp]
    exact measureReal_nonneg
  have ht := Normalized.event_difference_le (μ.map Y) (average μ r) (Set.Ici k)
  exact ⟨ha,hb,by nlinarith⟩

/-- TV separation against the actual averaged forecast. The tail mass is
retained as the full lower bound on the limit inferior. -/
theorem exceptional_limit (hs : 0 < s) {ν : Laws} {D : ℕ → Set ℕ}
    (hD : Tendsto (fun n => (ν n : Measure ℕ).real (D n)) atTop (𝓝 0))
    {Y : ℕ → ℕ → ℕ} {r : ℕ → ℕ → NNReal}
    (h : ∀ᶠ n in atTop, ∀ p, p ∉ D n → Y n p < k ∧ r n p = s) :
    Normalized.Separation (fun n => (ν n).map (Y n)) s k ∧
    Modes.TV (Modes.mixture ν r) (Refits.pois s) ∧
    (∀ c : ℝ, c < (poissonMeasure s).real (Set.Ici k) → ∀ᶠ n in atTop,
      c < totalVariation ((ν n).map (Y n)) (Modes.mixture ν r n)) ∧
    ¬ Tendsto (fun n => totalVariation ((ν n).map (Y n)) (Modes.mixture ν r n))
      atTop (𝓝 0) := by
  have hsep : Normalized.Separation (fun n => (ν n).map (Y n)) s k := by
    apply Normalized.separation_of_tail hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (h.mono fun n hn => (exceptional_bound (ν n) (D n) (Y n) (r n) hn).1)
  have ht : Modes.TV (Modes.mixture ν r) (Refits.pois s) := by
    apply Modes.mixed_limit
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [h] with n hn
    refine measureReal_mono ?_
    intro p hp
    by_contra he
    change ε ≤ |(r n p : ℝ) - s| at hp
    rw [(hn p he).2, sub_self, abs_zero] at hp
    exact hε.not_ge hp
  refine ⟨hsep,ht,?_,fun hv => hsep.not_weak ((Modes.limit_iff ht).mpr hv).weak⟩
  let T := (poissonMeasure s).real (Set.Ici k)
  have hlim : Tendsto (fun n => T - (1 + T) * (ν n : Measure ℕ).real (D n)) atTop (𝓝 T) := by
    simpa using (tendsto_const_nhds (x := T)).sub (hD.const_mul (1 + T))
  intro c hc
  filter_upwards [h, hlim.eventually_const_lt hc] with n hn h₁
  exact h₁.trans_le (exceptional_bound (ν n) (D n) (Y n) (r n) hn).2.2

/-- For a common pair of endpoints, leakage of o(1) probability outside
the block does not remove the obstruction. The conclusion allows arbitrary
observations and rates outside the block. -/
theorem almost_supported {c C θ : ℝ} {A B : ℕ → ℝ} {ν : Laws}
    (h : Blocks.Result c C θ s A B k) (he : Blocks.Exact c C s A B)
    (hν : Tendsto (fun X => (ν X : Measure ℕ).real
      {p | p ∉ Blocks.sample c C X}) atTop (𝓝 0))
    {Y : ℕ → ℕ → ℕ} {r : ℕ → ℕ → NNReal}
    (hY : ∀ X, ∀ p ∈ Blocks.sample c C X, Y X p = realCount (A X) (B X) p)
    (hr : ∀ X, ∀ p ∈ Blocks.sample c C X, r X p = Cutoff.level p (A X) (B X)) :
    ∀ t : ℝ, t < (poissonMeasure s).real (Set.Ici k) → ∀ᶠ X in atTop,
      t < totalVariation ((ν X).map (Y X)) (Modes.mixture ν r X) := by
  refine (exceptional_limit (Y := Y) (r := r) (k := k) h.valid.positive_rate hν ?_).2.2.1
  filter_upwards [h.cap, he] with X hc hm p hp
  have hp' : p ∈ Blocks.sample c C X := by simpa using hp
  rw [hY X p hp', hr X p hp', Cutoff.level, hm p hp', Real.toNNReal_coe]
  exact ⟨hc p hp', rfl⟩

/-- No common scale X is needed for powers of Mₚ. The normalized window is
chosen before the laws ν. It is the same rule for every escaping sample. -/
theorem escaping {b θ : ℝ} (hs : 0 < s) (hb : 0 < b) (hbθ : b < θ) (hθ : θ ≤ 1 / 2) :
    let a := b * Real.exp (-(s : ℝ))
    let Y := Normalized.count a b
    let r := fun (_ : ℕ) p => Cutoff.level p (Normalized.power a p) (Normalized.power b p)
    Normalized.Conclusion a b θ s ∧
    ∀ ν : Laws, Normalized.Escapes ν →
      Modes.TV (Modes.mixture ν r) (Refits.pois s) ∧
      (∀ t : ℝ, t < (poissonMeasure s).real (Set.Ici (Normalized.cutoff a)) → ∀ᶠ n in atTop,
        t < totalVariation ((ν n).map Y) (Modes.mixture ν r n)) ∧
      ¬ Tendsto (fun n => totalVariation ((ν n).map Y) (Modes.mixture ν r n))
        atTop (𝓝 0) := by
  intro a Y r
  have hc := Normalized.for_any_b hs hb hbθ hθ
  refine ⟨hc, fun ν hν => ?_⟩
  let D := {p : ℕ | ¬ (1 < p ∧ Normalized.Valid a b θ s p)}
  have hd : Tendsto (fun n => (ν n : Measure ℕ).real D) atTop (𝓝 0) :=
    hν.transfer ((eventually_gt_atTop 1).and hc.valid)
  refine (exceptional_limit (Y := fun _ => Y) (r := r) (k := Normalized.cutoff a)
    hs (D := fun _ => D) hd ?_).2
  refine Eventually.of_forall fun n p hp => ?_
  have h : 1 < p ∧ Normalized.Valid a b θ s p := not_not.mp hp
  refine ⟨hc.cap p h.1, ?_⟩
  rw [show r n p = (gilliesMean p (Normalized.power a p) (Normalized.power b p)).toNNReal
        from rfl, h.2.2.2.2.2.2, Real.toNNReal_coe]

end PrimeFactorWindows.Workbook
