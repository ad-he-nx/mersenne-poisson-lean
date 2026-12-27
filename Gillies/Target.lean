module

public import Gillies.Blocks

@[expose] public section

/-!
The full-range test fixes the sample before quantifying over common
endpoint rules. The prediction concerns the limiting probability of
each individual count.

This file depends only on the arithmetic, elementary asymptotics, and the
probability bridge. None of the auxiliary restricted-range results, nor
any hypotheses about the existence of special prime strings, are used.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Target

def fraction (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) (k X : ℕ) : ℝ :=
  (((S X).filter fun p => realCount (A X) (B X) p = k).card : ℝ) / (S X).card

/-- This is equation (2) for the specified sampling scheme and endpoints. -/
def Pointwise (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) (s : NNReal) : Prop :=
  ∀ k : ℕ, Tendsto (fraction S A B k) atTop
    (𝓝 (Real.exp (-(s : ℝ)) * (s : ℝ)^k / k.factorial))

/-- The extra restrictions on this universal assertion make it logically
weaker: the model only needs to work at the chosen exact rate and below
the designated power, with a vanishing ratio to that power. -/
def Prediction (c C θ : ℝ) (s : NNReal) : Prop :=
  ∀ A B : ℕ → ℝ, FullAdmissible (Blocks.sample c C) A B s →
    Blocks.Exact c C s A B →
    (∀ᶠ X in atTop, ∀ p ∈ Blocks.sample c C X, B X < (mersenne p : ℝ) ^ θ) →
    Blocks.Below (Blocks.sample c C) B θ →
    Pointwise (Blocks.sample c C) A B s

theorem pointwise_of_weak {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal}
    (hg : Tendsto (fun X => (S X).card) atTop atTop)
    (hw : Tendsto (fun X => empiricalLaw (S X) (realCount (A X) (B X))) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure)) :
    Pointwise S A B s := by
  intro k
  have ht : Tendsto (fun X =>
      (empiricalLaw (S X) (realCount (A X) (B X)) : Measure ℕ).real {k}) atTop
      (𝓝 ((poissonMeasure s).real {k})) :=
    (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hw (isClopen_discrete _))
  have he : (poissonMeasure s).real {k} = Real.exp (-(s : ℝ)) * (s : ℝ)^k / k.factorial := by
    rw [poissonMeasure_real_singleton]
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with X h
  exact empiricalLaw_singleton (Finset.card_pos.mp h) _ _

theorem fraction_zero {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {k : ℕ}
    (hc : ∀ᶠ X in atTop, ∀ p ∈ S X, realCount (A X) (B X) p < k) :
    ∀ᶠ X in atTop, fraction S A B k X = 0 := by
  filter_upwards [hc] with X h
  have he : (S X).filter (fun p => realCount (A X) (B X) p = k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p hp => (h p hp).ne
  rw [fraction, he]
  simp

theorem fails_at_k {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal} {k : ℕ}
    (hs : 0 < s) (hc : ∀ᶠ X in atTop, ∀ p ∈ S X, realCount (A X) (B X) p < k) :
    ¬ Pointwise S A B s := by
  intro H
  have h0 : Tendsto (fraction S A B k) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm (fraction_zero hc))
  have hr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hpos : 0 < Real.exp (-(s : ℝ)) * (s : ℝ)^k / k.factorial := by positivity
  exact hpos.ne (tendsto_nhds_unique h0 (H k))

/-- For every specified interval of dilations, every positive rate and
every positive power cutoff, even the singleton prediction fails. -/
theorem prediction_false {c C θ : ℝ} {s : NNReal} (hc : 0 < c) (hC : c < C)
    (hθ : 0 < θ) (hh : θ ≤ 1 / 2) (hs : 0 < s) : ¬ Prediction c C θ s := by
  intro H
  obtain ⟨A,B,k,h,he⟩ := Blocks.theorem_one_i hc hC hθ hh hs
  exact fails_at_k hs h.cap (H A B h.valid he h.cutoff h.negligible)


/-- The uniform law on all primes X < p ≤ 2X. No choice of a
subsequence or weighting of the exponents is permitted in this claim. -/
def DyadicLaw (s : NNReal) : Prop :=
  ∀ A B : ℕ → ℝ, FullAdmissible (primeBlock 1 2 1) A B s →
    Pointwise (primeBlock 1 2 1) A B s

theorem dyadic_law_false {s : NNReal} (hs : 0 < s) : ¬ DyadicLaw s := by
  intro H
  apply prediction_false (c := 1) (C := 2) (θ := 1/2) zero_lt_one one_lt_two
    (by norm_num) le_rfl hs
  have he : Blocks.sample 1 2 = primeBlock 1 2 1 := funext Blocks.dyadic
  intro A B hv _ _ _
  rw [he] at hv ⊢
  exact H A B hv

/-- The full-range prediction for all primes in a complete block and
one common window. The conclusion holds at every fixed positive s. -/
theorem full_range {c C : ℝ} {s : NNReal} (hc : 0 < c) (hC : c < C) (hs : 0 < s) :
    ∃ (A B : ℕ → ℝ) (k : ℕ),
      FullAdmissible (Blocks.sample c C) A B s ∧ Blocks.Exact c C s A B ∧
      (∀ᶠ X in atTop, fraction (Blocks.sample c C) A B k X = 0) ∧
      0 < (poissonMeasure s).real {k} ∧
      ¬ Pointwise (Blocks.sample c C) A B s ∧
      MissingTail (fun X => empiricalLaw (Blocks.sample c C X) (realCount (A X) (B X))) s k ∧
      ∀ μ : ℕ → ProbabilityMeasure ℕ,
        (∀ᶠ X in atTop, IsWeightedCountLaw (Blocks.sample c C X) (realCount (A X) (B X)) (μ X)) →
        MissingTail μ s k := by
  obtain ⟨A,B,k,h,he⟩ := Blocks.theorem_one_i (θ := 1/2) hc hC (by norm_num) le_rfl hs
  exact ⟨A,B,k,h.valid,he,fraction_zero h.cap,poissonMeasure_real_singleton_pos k hs,
    fails_at_k hs h.cap,h.empirical,h.weighted⟩

def A₀ (m : ℕ) : ℝ := endpoint 25 m
def B₀ (m : ℕ) : ℝ := endpoint 36 m
def S₀ := primeBlock 72 75 1
def s₀ := rate 25 36

theorem initial_geometry {p m : ℕ} (hm : 0 < m) (hp : p ∈ S₀ m) :
    2 * p < endpoint 25 m ∧ endpoint 25 m < endpoint 36 m ∧
    endpoint 36 m ^ 2 < mersenne p ∧ mersenne p < endpoint 25 m ^ 3 := by
  obtain ⟨h₁,h₂,h₃⟩ := block_geometry (a := 25) (b := 36) (c := 72) (d := 75) (offset := 1)
    (by decide) hm (by decide) (by decide) hp
  obtain ⟨h₄,h₅,_,h₆⟩ := window_geometry h₁ h₂ h₃
  refine ⟨?_,h₄,h₅,h₆⟩
  have : p ≤ 75 * m := by omega
  apply lt_of_lt_of_le _ (sq_le_two_pow (m := 25 * m) (by omega))
  nlinarith [Nat.mul_le_mul_right m hm]

theorem initial_valid : FullAdmissible S₀ A₀ B₀ s₀ := by
  refine ⟨second_weak_counterexample.1, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with m hm p hp
    obtain ⟨hl,hu,_⟩ := initial_geometry hm hp
    unfold B₀
    exact_mod_cast (hl.trans hu).le
  · intro t
    filter_upwards [(Blocks.linear (by norm_num : (0 : ℝ) < 72)).eventually_ge_atTop t]
      with m h p hp
    have hu : 72 * m + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact h.trans_lt (by exact_mod_cast (show 72 * m < p by omega))

theorem initial_cap {m p : ℕ} (hm : 0 < m) (hp : p ∈ S₀ m) :
    realCount (A₀ m) (B₀ m) p < 3 := by
  rw [A₀, B₀, realCount_natCast]
  exact Nat.lt_succ_of_le (second_cap hm hp le_rfl)

/-- The explicit witness from page 1, all window hypotheses included. -/
theorem opening_example :
    FullAdmissible S₀ A₀ B₀ s₀ ∧
    (∀ᶠ m in atTop, ∀ p ∈ S₀ m, gilliesMean p (A₀ m) (B₀ m) = (s₀ : ℝ)) ∧
    (∀ᶠ m in atTop, fraction S₀ A₀ B₀ 3 m = 0) ∧
    (3 : ℝ)/500 < (poissonMeasure s₀).real (Set.Ici 3) ∧
    ¬ Pointwise S₀ A₀ B₀ s₀ ∧
    ¬ Tendsto (fun m => empiricalLaw (S₀ m) (realCount (A₀ m) (B₀ m))) atTop
      (𝓝 (poissonMeasure s₀).toProbabilityMeasure) := by
  have hc : ∀ᶠ m in atTop, ∀ p ∈ S₀ m, realCount (A₀ m) (B₀ m) p < 3 :=
    (eventually_gt_atTop 0).mono fun _ hm _ hp => initial_cap hm hp
  refine ⟨initial_valid, ?_, fraction_zero hc, second_tail_gt,
    fails_at_k initial_valid.positive_rate hc, second_weak_counterexample.2⟩
  filter_upwards [second_block.1.windows] with m h p hp
  rw [A₀, B₀, gilliesMean_natCast]
  exact (h p hp).2.2.2.2

end PrimeFactorWindows.Target
