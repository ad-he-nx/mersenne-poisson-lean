module

public import Gillies.Minimax
public import Gillies.Cutoff
public import Gillies.Target
public import Gillies.JumpCorollaries

@[expose] public section

/-!
# Changing the Poisson parameter across the sample

For a mixture of Poisson laws, its probability at zero gives a sharp
lower bound on every upper tail. This covers arbitrary mixing measures
without assuming integrability of the rate. The only possible mixed
Poisson approximation to asymptotically bounded counts is a collapsing
one. Only finitely many individual probabilities need to be tested.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Refits
open Minimax

abbrev Law := ProbabilityMeasure ℕ
abbrev Laws := ℕ → Law

def void (P : Law) := (P : Measure ℕ).real {0}
def tail (P : Law) (k : ℕ) := (P : Measure ℕ).real (Set.Iic k)ᶜ
def pois (s : NNReal) := (poissonMeasure s).toProbabilityMeasure
def slope (k : ℕ) (s : NNReal) : ℝ := (s : ℝ) ^ k / k.factorial

/-- No moment or boundedness requirement on the random parameter. -/
def Mixed (Q : Law) : Prop :=
  ∃ μ : ProbabilityMeasure NNReal, ∀ i : ℕ,
    (Q : Measure ℕ).real {i} = ∫ s, (poissonMeasure s).real {i} ∂(μ : Measure NNReal)

theorem pure (s : NNReal) : Mixed (pois s) := by
  refine ⟨(Measure.dirac s).toProbabilityMeasure, fun i => ?_⟩
  simp [pois]

theorem mixed_over_exponents (μ : ProbabilityMeasure ℕ) (r : ℕ → NNReal) :
    Mixed (Cutoff.mix μ fun p => pois (r p)) := by
  have hr := measurable_of_countable r
  let _ : IsProbabilityMeasure ((μ : Measure ℕ).map r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  refine ⟨((μ : Measure ℕ).map r).toProbabilityMeasure, fun i => ?_⟩
  rw [Cutoff.mix_real, Measure.coe_toProbabilityMeasure,
    integral_map hr.aemeasurable (continuous_poisson_atom i).aestronglyMeasurable]
  rfl

theorem void_pois (s : NNReal) : void (pois s) = Real.exp (-(s : ℝ)) := by
  simp [void, pois, poissonMeasure_real_singleton]

theorem tail_pos (k : ℕ) {s : NNReal} (hs : 0 < s) : 0 < tail (pois s) k :=
  (poissonMeasure_real_singleton_pos (k+1) hs).trans_le
    (measureReal_mono (Set.singleton_subset_iff.mpr (by simp)))

def score (k : ℕ) (s : NNReal) (x : ℝ) :=
  1 - cdf k x + slope k s * Real.exp (-x)

theorem score_eq (k : ℕ) (s x : NNReal) :
    score k s x = tail (pois x) k + slope k s * void (pois x) := by
  rw [void_pois, tail, probReal_compl_eq_one_sub measurableSet_Iic]
  simp [score, cdf, law, pois]

private theorem continuous_score (k : ℕ) (s : NNReal) :
    ContinuousOn (score k s) (Set.Ici 0) := by
  have hc : ContinuousOn (cdf k) (Set.Ici 0) := by
    refine ContinuousOn.congr (f := fun x => ∑ j ∈ Finset.range (k+1), mass j x)
      (Continuous.continuousOn ?_) (fun x hx => cdf_eq_sum k hx)
    unfold mass
    fun_prop
  exact (continuousOn_const.sub hc).add
    (continuousOn_const.mul (Real.continuous_exp.comp continuous_neg).continuousOn)

private theorem score_deriv (k : ℕ) (s : NNReal) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (score k s) (Real.exp (-x) * (x^k / k.factorial - slope k s)) x := by
  convert ((cdf_deriv k hx).const_sub 1).add
    ((hasDerivAt_id' x).neg.exp.const_mul (slope k s)) using 1
  · rfl
  unfold mass
  simp
  ring

/-- The supporting line at s is valid globally, including a zero rate. -/
theorem score_minimum (k : ℕ) (s x : NNReal) : score k s s ≤ score k s x := by
  rcases le_total (x : ℝ) (s : ℝ) with h|h
  · have H : AntitoneOn (score k s) (Set.Icc (x : ℝ) (s : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((continuous_score k s).mono fun _ hz => x.2.trans hz.1) ?_ ?_ <;> rw [interior_Icc]
      · exact fun _ hz => (score_deriv k s (x.2.trans_lt hz.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        have h0 := x.2.trans_lt ht.1
        rw [(score_deriv k s h0).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ h0.le ht.2.le k) (by positivity)))
    exact H (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have H : MonotoneOn (score k s) (Set.Icc (s : ℝ) (x : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((continuous_score k s).mono fun _ hz => s.2.trans hz.1) ?_ ?_ <;> rw [interior_Icc]
      · exact fun _ hz => (score_deriv k s (s.2.trans_lt hz.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(score_deriv k s (s.2.trans_lt ht.1)).deriv]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ s.2 ht.1.le k) (by positivity)))
    exact H (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

theorem prefix_sum (P : Law) (k : ℕ) :
    (P : Measure ℕ).real (Set.Iic k) = ∑ i ∈ Finset.range (k+1), (P : Measure ℕ).real {i} := by
  have he : (↑(Finset.range (k+1)) : Set ℕ) = Set.Iic k := by ext; simp
  rw [← he, ← sum_measureReal_singleton]

theorem tail_prefix (P : Law) (k : ℕ) :
    tail P k = 1 - ∑ i ∈ Finset.range (k+1), (P : Measure ℕ).real {i} := by
  rw [tail, probReal_compl_eq_one_sub measurableSet_Iic, prefix_sum]

theorem atom_integrable (μ : ProbabilityMeasure NNReal) (i : ℕ) :
    Integrable (fun s => (poissonMeasure s).real {i}) (μ : Measure NNReal) := by
  exact (integrable_const (1 : ℝ)).mono' (continuous_poisson_atom i).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem tail_integrable (μ : ProbabilityMeasure NNReal) (k : ℕ) :
    Integrable (fun s => tail (pois s) k) (μ : Measure NNReal) := by
  simp only [tail_prefix, pois, Measure.coe_toProbabilityMeasure]
  exact (integrable_const _).sub (integrable_finsetSum _ (fun i _ => atom_integrable μ i))

/-- The probability at zero gives a sharp lower bound for each upper tail.
The mixing distribution may have unbounded support and no finite moments. -/
theorem supporting_line {Q : Law} (h : Mixed Q) (k : ℕ) (s : NNReal) :
    tail (pois s) k + slope k s * void (pois s) ≤ tail Q k + slope k s * void Q := by
  obtain ⟨μ,hμ⟩ := h
  have ht : tail Q k = ∫ x, tail (pois x) k ∂(μ : Measure NNReal) := by
    simp only [tail_prefix, pois, Measure.coe_toProbabilityMeasure, hμ]
    rw [integral_sub (integrable_const _)
      (integrable_finsetSum _ fun i _ => atom_integrable μ i),
      integral_finsetSum _ (fun i _ => atom_integrable μ i)]
    simp
  have hv : void Q = ∫ x, void (pois x) ∂(μ : Measure NNReal) := hμ 0
  have hi : Integrable (fun x => void (pois x)) (μ : Measure NNReal) := atom_integrable μ 0
  rw [ht, hv, ← integral_const_mul, ← integral_add (tail_integrable μ k) (hi.const_mul _)]
  have hc (z : ℝ) : (∫ _ : NNReal, z ∂(μ : Measure NNReal)) = z := by simp
  conv_lhs => rw [← hc (tail (pois s) k + slope k s * void (pois s))]
  refine integral_mono (integrable_const _) ((tail_integrable μ k).add (hi.const_mul _)) ?_
  intro x
  simpa only [score_eq] using score_minimum k s x

theorem calibrated {Q : Law} (h : Mixed Q) (k : ℕ) {s : NNReal}
    (hv : void Q ≤ void (pois s)) : tail (pois s) k ≤ tail Q k := by
  have h0 : 0 ≤ slope k s := by unfold slope; positivity
  linarith [supporting_line h k s, mul_le_mul_of_nonneg_left hv h0]

theorem small_tail {Q : Laws} (h : ∀ n, Mixed (Q n)) {k : ℕ}
    (ht : Tendsto (fun n => tail (Q n) k) atTop (𝓝 0)) :
    Tendsto (fun n => void (Q n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, fun _ ha =>
    Eventually.of_forall fun _ => lt_of_le_of_lt measureReal_le_one ha⟩
  intro a ha
  let s : NNReal := ⟨(1-a)/2, by linarith⟩
  have hs : 0 < s := show (0 : ℝ) < (1-a)/2 by linarith
  have hlt : a < void (pois s) := by
    rw [void_pois]
    exact lt_of_lt_of_le (show a < 1 - (s : ℝ) by change a < 1 - (1-a)/2; linarith)
      (Real.one_sub_le_exp_neg _)
  filter_upwards [ht.eventually_lt_const (tail_pos k hs)] with n hn
  exact hlt.trans (lt_of_not_ge fun hf => hn.not_ge (calibrated (h n) k hf))

def Agreement (P Q : Laws) (k : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ k → Tendsto (fun n =>
    (P n : Measure ℕ).real {i} - (Q n : Measure ℕ).real {i}) atTop (𝓝 0)

def Collapses (P : Laws) : Prop := Tendsto (fun n => void (P n)) atTop (𝓝 1)

def Approximation (P Q : Laws) : Prop :=
  Tendsto (fun n => totalVariation (P n) (Q n)) atTop (𝓝 0)

variable {P Q : Laws} {k : ℕ}

theorem Agreement.transfers_tail (h : Agreement P Q k)
    (ht : Tendsto (fun n => tail (P n) k) atTop (𝓝 0)) :
    Tendsto (fun n => tail (Q n) k) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (f := fun i n =>
    (P n : Measure ℕ).real {i} - (Q n : Measure ℕ).real {i})
    (a := fun _ => (0 : ℝ)) (Finset.range (k+1))
    (fun i hi => h i (by simpa using hi))
  rw [Finset.sum_const_zero] at H
  have hv := ht.add H
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards with n
  simp only [tail_prefix, Finset.sum_sub_distrib]
  ring

theorem Agreement.collapses (h : Agreement P Q k)
    (ht : Tendsto (fun n => tail (P n) k) atTop (𝓝 0))
    (hm : ∀ n, Mixed (Q n)) : Collapses P ∧ Collapses Q := by
  have hQ := small_tail hm (h.transfers_tail ht)
  refine ⟨?_, hQ⟩
  have hP := (h 0 (Nat.zero_le _)).add hQ
  rw [zero_add] at hP
  apply hP.congr'
  filter_upwards with n
  simp [void]

theorem Collapses.off_zero (h : Collapses P) :
    Tendsto (fun n => (P n : Measure ℕ).real {0}ᶜ) atTop (𝓝 0) := by
  have hv := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at hv
  apply hv.congr'
  filter_upwards with n
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
  rfl

theorem Approximation.agrees (h : Approximation P Q) (k : ℕ) : Agreement P Q k := by
  intro i _
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => event_le (P n) (Q n) {i}) h

/-- Under an asymptotic cap, finitely many atom tests suffice, even for
arbitrary changing continuous mixtures with no moment hypotheses. -/
theorem classification (ht : Tendsto (fun n => tail (P n) k) atTop (𝓝 0))
    (hm : ∀ n, Mixed (Q n)) :
    (Approximation P Q ↔ Agreement P Q k) ∧
    (Agreement P Q k ↔ Collapses P ∧ Collapses Q) := by
  have hc : Collapses P ∧ Collapses Q → Approximation P Q := fun ⟨a,b⟩ =>
    Jump.tv_tends_zero a.off_zero b.off_zero
  exact ⟨⟨fun h => h.agrees k, fun h => hc (h.collapses ht hm)⟩,
    ⟨fun h => h.collapses ht hm, fun h => (hc h).agrees k⟩⟩

/-- Sharp lower bound when the fitted zero probability is asymptotically
correct. It requires no control of the fitted parameter away from zero. -/
theorem calibrated_gap (ht : Tendsto (fun n => tail (P n) k) atTop (𝓝 0))
    (hm : ∀ n, Mixed (Q n)) {s : NNReal}
    (hv : Tendsto (fun n => void (Q n)) atTop (𝓝 (void (pois s)))) :
    ∀ c : ℝ, c < tail (pois s) k → ∀ᶠ n in atTop, c < totalVariation (P n) (Q n) := by
  intro c hc
  have h := (ht.add (hv.const_mul (slope k s)))
  rw [zero_add] at h
  filter_upwards [h.eventually_lt_const
    (show slope k s * void (pois s) < tail (pois s) k + slope k s * void (pois s) - c by
      linarith)] with n hn
  have he : tail (Q n) k - tail (P n) k ≤ totalVariation (P n) (Q n) :=
    Normalized.event_difference_le _ _ _
  linarith [supporting_line (hm n) k s]

/-- Apply the exact missing-tail event from the full-range construction. -/
theorem missing_tail_gap {s : NNReal} (ht : MissingTail P s (k+1))
    (hm : ∀ n, Mixed (Q n))
    (hv : Tendsto (fun n => void (Q n)) atTop (𝓝 (Real.exp (-(s : ℝ))))) :
    ∀ c : ℝ, c < (poissonMeasure s).real (Set.Ici (k+1)) →
      ∀ᶠ n in atTop, c < totalVariation (P n) (Q n) := by
  have he : (Set.Iic k)ᶜ = Set.Ici (k+1) := by ext; simp
  rw [← he]
  exact calibrated_gap (k := k) (s := s) (by simpa only [tail,he] using ht.tail_vanishes)
    hm (by rwa [void_pois])

/-- For the opening example, a mixture matching the prescribed void
probability 25/36 asymptotically must still miss by more than 3/500. -/
theorem opening_gap
    (hw : ∀ᶠ n in atTop, IsWeightedCountLaw (Target.S₀ n)
      (realCount (Target.A₀ n) (Target.B₀ n)) (P n))
    (hm : ∀ n, Mixed (Q n))
    (hv : Tendsto (fun n => void (Q n)) atTop (𝓝 (25/36))) :
    ∀ᶠ n in atTop, (3:ℝ)/500 < totalVariation (P n) (Q n) := by
  have ht : MissingTail P Target.s₀ (2+1) := by
    apply missing_tail Target.initial_valid.positive_rate
    filter_upwards [hw, eventually_gt_atTop 0] with n hn hn0
    exact weighted_tail_zero hn (fun _ hp => Target.initial_cap hn0 hp)
  have he : Real.exp (-(Target.s₀ : ℝ)) = 25/36 := by
    rw [Target.s₀, rate, Real.coe_toNNReal _ (Real.log_pos (by norm_num)).le,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  exact missing_tail_gap ht hm (he.symm ▸ hv) _ Target.opening_example.2.2.2.1

end PrimeFactorWindows.Refits
