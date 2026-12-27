module

public import Gillies.Cutoff

@[expose] public section

/-!
# Windows chosen after inspecting the prime factors

A closed interval with a prescribed positive Gillies mean can be moved to
exclude the count one. The choice is allowed to depend on the configuration
of points. This test is distinct from a prescribed pair of endpoints common
to all exponents of a block.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (log exp)
open scoped Topology

namespace PrimeFactorWindows.Selector

noncomputable section

private theorem larger {x γ : ℝ} (hx : 1 < x) (hγ : 1 < γ) : x < x ^ γ := by
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hx hγ

/-- If the closed window starting at a point contains only that point, then
moving its left end a sufficiently small distance to the right gives an empty
window. Finiteness suffices, even without any lower bound on the point spacing. -/
private theorem right_gap {ι : Type*} (S : Finset ι) (v : ι → ℝ) {i : ι} (hi : i ∈ S)
    {γ : ℝ} (hγ : 1 < γ) (hvi : 1 < v i)
    (h : (S.filter (fun j => v i ≤ v j ∧ v j ≤ v i ^ γ)).card = 1) :
    ∀ᶠ A in 𝓝[>] (v i), (S.filter (fun j => A ≤ v j ∧ v j ≤ A ^ γ)).card = 0 := by
  have hc : Tendsto (fun x : ℝ => x ^ γ) (𝓝[>] (v i)) (𝓝 (v i ^ γ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (Real.continuousAt_rpow_const _ _ (Or.inr (zero_lt_one.trans hγ).le)).tendsto
  have hn : ∀ᶠ A in 𝓝[>] (v i), ∀ j ∈ S, ¬ (A ≤ v j ∧ v j ≤ A ^ γ) := by
    apply (eventually_all_finset S).mpr
    intro j hj
    rcases le_or_gt (v j) (v i) with hji | hij
    · have hA : ∀ᶠ A in 𝓝[>] (v i), v i < A := self_mem_nhdsWithin
      exact hA.mono fun _ h' h'' => (hji.trans_lt h').not_ge h''.1
    have hg : v i ^ γ < v j := by
      by_contra! hle
      have he := Finset.card_le_one_iff.mp h.le
        (Finset.mem_filter.mpr ⟨hi, le_rfl, (larger hvi hγ).le⟩)
        (Finset.mem_filter.mpr ⟨hj, hij.le, hle⟩)
      exact hij.ne (congrArg v he)
    exact (hc.eventually_lt_const hg).mono fun _ h' h'' => h'.not_ge h''.2
  filter_upwards [hn] with A hA
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  exact hA j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2

/-- Any ceiling strictly above the second iterate of the endpoint map works.
If the first tested window contains a point, the second may start at that
point or just to its right. -/
theorem finite_selection {ι : Type*} (S : Finset ι) (v : ι → ℝ) {γ L U : ℝ}
    (hγ : 1 < γ) (hl : 1 < L) (hu : (L ^ γ) ^ γ < U) :
    ∃ A : ℝ, L ≤ A ∧ A ^ γ < U ∧
      (S.filter (fun j => A ≤ v j ∧ v j ≤ A ^ γ)).card ≠ 1 := by
  by_cases h : (S.filter (fun j => L ≤ v j ∧ v j ≤ L ^ γ)).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (h ▸ one_pos :
      0 < (S.filter (fun j => L ≤ v j ∧ v j ≤ L ^ γ)).card)
    obtain ⟨hi, hli, hiu⟩ := Finset.mem_filter.mp hi
    have hvi := hl.trans_le hli
    have hγ' := zero_lt_one.trans hγ
    have hiU := (Real.rpow_le_rpow (zero_lt_one.trans hvi).le hiu hγ'.le).trans_lt hu
    by_cases h' : (S.filter (fun j => v i ≤ v j ∧ v j ≤ v i ^ γ)).card = 1
    · have hc : Tendsto (fun x : ℝ => x ^ γ) (𝓝[>] (v i)) (𝓝 (v i ^ γ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (Real.continuousAt_rpow_const _ _ (Or.inr hγ'.le)).tendsto
      have hA : ∀ᶠ A in 𝓝[>] (v i), v i < A := self_mem_nhdsWithin
      obtain ⟨A, hAi, hAU, hzero⟩ := (hA.and ((hc.eventually_lt_const hiU).and
        (right_gap S v hi hγ hvi h'))).exists
      exact ⟨A, hli.trans hAi.le, hAU, hzero.trans_ne zero_ne_one⟩
    exact ⟨v i, hli, hiU, h'⟩
  exact ⟨L, le_rfl, (larger (hl.trans (larger hl hγ)) hγ).trans hu, h⟩

theorem choose_window_below (s : NNReal) (hs : 0 < s) (p : ℕ) (L U : ℝ)
    (hl : 1 < L) (hp : 2 * (p : ℝ) ≤ L)
    (hu : (L ^ exp (s : ℝ)) ^ exp (s : ℝ) < U) :
    ∃ A B : ℝ, L ≤ A ∧ A < B ∧ B < U ∧ L ^ (exp (s : ℝ) - 1) ≤ B / A ∧
      gilliesMean p A B = s ∧ realCount A B p ≠ 1 := by
  have hγ := Real.one_lt_exp_iff.mpr (NNReal.coe_pos.mpr hs)
  obtain ⟨A, hLA, hAU, hA⟩ := finite_selection (mersenne p).primeFactors
    (fun q => (q : ℝ)) hγ hl hu
  have ha := hl.trans_le hLA
  have ha₀ := zero_lt_one.trans ha
  refine ⟨A, A ^ exp (s : ℝ), hLA, larger ha hγ, hAU, ?_, ?_, hA⟩
  · have hh := Real.rpow_le_rpow (zero_lt_one.trans hl).le hLA (sub_nonneg.mpr hγ.le)
    rwa [Real.rpow_sub ha₀, Real.rpow_one] at hh
  · rw [gilliesMean, max_eq_left (hp.trans hLA), Real.log_rpow ha₀,
      mul_div_cancel_right₀ _ (Real.log_pos ha).ne', Real.log_exp]

theorem choose_window (s : NNReal) (hs : 0 < s) (p : ℕ) (L : ℝ)
    (hl : 1 < L) (hp : 2 * (p : ℝ) ≤ L) :
    ∃ A B : ℝ, L ≤ A ∧ A < B ∧ B ≤ (2 * L ^ exp (s : ℝ)) ^ exp (s : ℝ) ∧
      L ^ (exp (s : ℝ) - 1) ≤ B / A ∧ gilliesMean p A B = s ∧ realCount A B p ≠ 1 := by
  have h₀ := Real.rpow_pos_of_pos (zero_lt_one.trans hl) (exp (s : ℝ))
  have hu := Real.rpow_lt_rpow h₀.le (show L ^ exp (s : ℝ) < 2 * L ^ exp (s : ℝ) by
    linarith) (Real.exp_pos (s : ℝ))
  obtain ⟨A, B, hA, hAB, hB, h⟩ := choose_window_below s hs p L _ hl hp hu
  exact ⟨A, B, hA, hAB, hB.le, h⟩

/-- For arbitrary finite point sets the strict ceiling condition is sharp.
At equality a single point at the common endpoint belongs to every permitted
closed interval. This necessity statement is about arbitrary point sets. -/
theorem finite_selection_iff {γ L U : ℝ} (hγ : 1 < γ) (hl : 1 < L) :
    (∀ S : Finset ℝ, ∃ A : ℝ, L ≤ A ∧ A ^ γ ≤ U ∧
      (S.filter (fun x => A ≤ x ∧ x ≤ A ^ γ)).card ≠ 1) ↔ (L ^ γ) ^ γ < U := by
  constructor
  · intro h
    obtain ⟨A, hA, hB, hn⟩ := h {L ^ γ}
    by_contra! hU
    have hγ' := zero_lt_one.trans hγ
    have hL := zero_lt_one.trans hl
    have hx : A ≤ L ^ γ := by
      by_contra! hx
      exact (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hL γ).le hx hγ').not_ge (hB.trans hU)
    have hy := Real.rpow_le_rpow hL.le hA hγ'.le
    apply hn
    refine Finset.card_eq_one.mpr ⟨L ^ γ, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, hx, hy⟩⟩
  · intro hu S
    obtain ⟨A, hA, hB, h⟩ := finite_selection S id hγ hl hu
    exact ⟨A, hA, hB.le, h⟩

/-! ## Polynomial endpoints chosen once for all exponent laws -/

/-- The harmless lower cutoff 4 also specifies endpoints for p = 0, 1. -/
def base (p : ℕ) : ℝ := max 4 ((p : ℝ) ^ 2)

theorem base_eq {p : ℕ} (hp : 2 ≤ p) : base p = (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact max_eq_right (by nlinarith)

theorem base_bounds (p : ℕ) : 1 < base p ∧ 2 * (p : ℝ) ≤ base p := by
  have h4 : 4 ≤ base p := le_max_left _ _
  refine ⟨by linarith, ?_⟩
  rcases le_total (p : ℝ) 2 with h | h
  · linarith
  exact le_trans (show 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith) (le_max_right _ _)

/-- The deterministic properties hold for every exponent. -/
structure Rule (s : NNReal) (A B : ℕ → ℝ) : Prop where
  positive : 0 < s
  lower : ∀ p, base p ≤ A p
  ordered : ∀ p, A p < B p
  upper : ∀ p, B p ≤ (2 * base p ^ exp (s : ℝ)) ^ exp (s : ℝ)
  ratio_le : ∀ p, base p ^ (exp (s : ℝ) - 1) ≤ B p / A p
  mean : ∀ p, gilliesMean p (A p) (B p) = s
  avoids : ∀ p, realCount (A p) (B p) p ≠ 1

theorem polynomial (s : NNReal) (hs : 0 < s) : ∃ A B, Rule s A B := by
  choose A B h using fun p => choose_window s hs p (base p) (base_bounds p).1 (base_bounds p).2
  exact ⟨A, B, hs, fun p => (h p).1, fun p => (h p).2.1, fun p => (h p).2.2.1,
    fun p => (h p).2.2.2.1, fun p => (h p).2.2.2.2.1, fun p => (h p).2.2.2.2.2⟩

namespace Rule

variable {s : NNReal} {A B : ℕ → ℝ} (h : Rule s A B)

include h

theorem lower_bounds (p : ℕ) :
    1 < A p ∧ 2 * (p : ℝ) ≤ A p ∧ A p < B p :=
  ⟨(base_bounds p).1.trans_le (h.lower p), (base_bounds p).2.trans (h.lower p), h.ordered p⟩

theorem polynomial_bounds {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 ≤ A p ∧ A p < B p ∧ B p ≤ (2 * ((p : ℝ) ^ 2) ^ exp (s : ℝ)) ^ exp (s : ℝ) := by
  rw [← base_eq hp]
  exact ⟨h.lower p, h.ordered p, h.upper p⟩

theorem ratio : Tendsto (fun p => B p / A p) atTop atTop := by
  have h₀ : Tendsto base atTop atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    exact (eventually_ge_atTop 2).mono fun _ hp => (base_eq hp).symm
  have hγ := Real.one_lt_exp_iff.mpr (NNReal.coe_pos.mpr h.positive)
  exact tendsto_atTop_mono h.ratio_le ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp h₀)

private theorem log_bound {p : ℕ} (hp : 2 ≤ p) :
    log (B p) ≤ exp (s : ℝ) * (1 + 2 * exp (s : ℝ)) * log p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : 0 < (p : ℝ) := by linarith
  have hB := zero_lt_one.trans ((h.lower_bounds p).1.trans (h.ordered p))
  apply (Real.log_le_log hB (h.polynomial_bounds hp).2.2).trans
  rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp'
  linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (s : ℝ)).le]

theorem sublinear : Tendsto (fun p => log (B p) / (p : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun p : ℕ => log (p : ℝ) / p) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, add_zero, one_mul] using H
  have hc := ht.const_mul (exp (s : ℝ) * (1 + 2 * exp (s : ℝ)))
  rw [mul_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
  · exact Eventually.of_forall fun p => div_nonneg
      (Real.log_nonneg ((h.lower_bounds p).1.trans (h.ordered p)).le) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 2] with p hp
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.log_bound hp) (Nat.cast_nonneg _)

theorem below {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ p in atTop, B p < Normalized.power θ p := by
  let c := exp (s : ℝ) * (1 + 2 * exp (s : ℝ))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [Normalized.above_linear (div_pos hθ hc), eventually_ge_atTop 2] with p hp hp2
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hM : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr (show 0 < p by omega)
  have hB := zero_lt_one.trans ((h.lower_bounds p).1.trans (h.ordered p))
  have hl := Real.log_lt_log hp₀ (show (p : ℝ) < Normalized.power (θ / c) p by linarith)
  apply (Real.log_lt_log_iff hB (Real.rpow_pos_of_pos hM _)).mp
  rw [Normalized.power, Real.log_rpow hM] at hl
  rw [Real.log_rpow hM]
  calc
    log (B p) ≤ c * log p := h.log_bound hp2
    _ < c * (θ / c * log (mersenne p)) := mul_lt_mul_of_pos_left hl hc
    _ = _ := by field_simp

theorem subpower {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun p => B p / Normalized.power θ p) atTop (𝓝 0) := by
  have hh : θ / 2 < θ := by linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Normalized.ratio_decay hh)
  · exact Eventually.of_forall fun p => div_nonneg
      (zero_lt_one.trans ((h.lower_bounds p).1.trans (h.ordered p))).le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  filter_upwards [h.below (half_pos hθ)] with p hp
  exact div_le_div_of_nonneg_right hp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem below_sqrt : ∀ᶠ p in atTop, B p < Real.sqrt (mersenne p) := by
  simpa only [Real.sqrt_eq_rpow, Normalized.power] using h.below (by norm_num : (0 : ℝ) < 1 / 2)

end Rule

/-! ## A missing atom under sampling -/

def count (A B : ℕ → ℝ) (p : ℕ) : ℕ := realCount (A p) (B p) p

structure Separation (ν : ℕ → ProbabilityMeasure ℕ) (s : NNReal) : Prop where
  zero : ∀ n, (ν n : Measure ℕ).real {1} = 0
  positive : 0 < exp (-(s : ℝ)) * s
  gap : ∀ n, exp (-(s : ℝ)) * s ≤ totalVariation (ν n) (poissonMeasure s).toProbabilityMeasure
  not_weak : ¬ Tendsto ν atTop (𝓝 (poissonMeasure s).toProbabilityMeasure)

theorem separation {ν : ℕ → ProbabilityMeasure ℕ} {s : NNReal} (hs : 0 < s)
    (hz : ∀ n, (ν n : Measure ℕ).real {1} = 0) : Separation ν s := by
  have hp := mul_pos (Real.exp_pos (-(s : ℝ))) (NNReal.coe_pos.mpr hs)
  have he : (poissonMeasure s).real {1} = exp (-(s : ℝ)) * s := by
    rw [poissonMeasure_real_singleton]
    simp
  refine ⟨hz, hp, ?_, ?_⟩
  · intro n
    have H := Normalized.event_difference_le (ν n) (poissonMeasure s).toProbabilityMeasure {1}
    rwa [Measure.coe_toProbabilityMeasure, hz, sub_zero, he] at H
  · intro hw
    have ht : Tendsto (fun n => (ν n : Measure ℕ).real {1}) atTop
        (𝓝 ((poissonMeasure s).real {1})) :=
      (NNReal.continuous_coe.tendsto _).comp
        (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hw (isClopen_discrete _))
    simp_rw [hz, he] at ht
    exact hp.ne (tendsto_nhds_unique tendsto_const_nhds ht)

namespace Rule

variable {s : NNReal} {A B : ℕ → ℝ} (h : Rule s A B)

include h

/-- The gap itself holds at every stage, regardless of how the exponents are
sampled or weighted. -/
theorem separates (μ : ℕ → ProbabilityMeasure ℕ) :
    Separation (fun n => (μ n).map (count A B)) s := by
  apply separation h.positive
  intro n
  change ((μ n : Measure ℕ).map (count A B)).real {1} = 0
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (count A B) ⁻¹' ({1} : Set ℕ) = ∅ := by
    ext p
    simp [count, h.avoids p]
  rw [he, measureReal_empty]

theorem empirical (S : ℕ → Finset ℕ) :
    Separation (fun n => empiricalLaw (S n) (count A B)) s := by
  apply separation h.positive
  intro n
  by_cases hn : (S n).Nonempty
  · rw [empiricalLaw_singleton hn]
    have he : (S n).filter (fun p => count A B p = 1) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
        h.avoids p (Finset.mem_filter.mp hp).2
    simp [he]
  · simp [empiricalLaw, hn, measureReal_def]

/-- At each fixed tolerance the polynomial bounds and all asymptotic window
conditions hold simultaneously. -/
def Valid (s : NNReal) (A B : ℕ → ℝ) (t ε : ℝ) (p : ℕ) : Prop :=
  1 < A p ∧ 2 * (p : ℝ) ≤ A p ∧ (p : ℝ) ^ 2 ≤ A p ∧ A p < B p ∧
  B p ≤ (2 * ((p : ℝ) ^ 2) ^ exp (s : ℝ)) ^ exp (s : ℝ) ∧ B p < Real.sqrt (mersenne p) ∧
  t < (p : ℝ) ∧ t < (mersenne p : ℝ) ∧ t < B p / A p ∧ |log (B p) / (p : ℝ)| < ε ∧
  gilliesMean p (A p) (B p) = s ∧ count A B p ≠ 1

theorem eventual_valid (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, Valid s A B t ε p := by
  filter_upwards [eventually_ge_atTop 2, h.below_sqrt, h.ratio.eventually_gt_atTop t,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop t,
    Normalized.mersenne_atTop.eventually_gt_atTop t, Metric.tendsto_nhds.mp h.sublinear ε hε]
    with p hp hb hr ht hM hl
  obtain ⟨hl₁, hl₂, _⟩ := h.lower_bounds p
  obtain ⟨ha, hab, hu⟩ := h.polynomial_bounds hp
  rw [Real.dist_eq, sub_zero] at hl
  exact ⟨hl₁, hl₂, ha, hab, hu, hb, ht, hM, hr, hl, h.mean p, h.avoids p⟩

theorem escaping {μ : ℕ → ProbabilityMeasure ℕ} (hμ : Normalized.Escapes μ) :
    (∀ t ε : ℝ, 0 < ε → Normalized.HighProbability μ (Valid s A B t ε)) ∧
      Separation (fun n => (μ n).map (count A B)) s :=
  ⟨fun t _ hε => hμ.transfer (h.eventual_valid t hε), h.separates μ⟩

/-- The same choice, restricted to each dyadic block of prime exponents,
satisfies the window conditions uniformly and gives a fixed discrepancy. -/
theorem dyadic :
    Tendsto (fun X => (primeBlock 1 2 1 X).card) atTop atTop ∧
    (∀ t ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ primeBlock 1 2 1 X,
      p.Prime ∧ Valid s A B t ε p) ∧
    Separation (fun X => empiricalLaw (primeBlock 1 2 1 X) (count A B)) s := by
  refine ⟨block_card_tendsto (by decide) (by decide) le_rfl, ?_, h.empirical _⟩
  intro t ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventual_valid t hε)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop N] with X hX hXN p hp
  obtain ⟨hprime, hXp, _⟩ := Small.block_bounds hX hp
  exact ⟨hprime, hN p (hXN.trans hXp.le)⟩

end Rule

end
end PrimeFactorWindows.Selector
