module

public import Gillies.Blocks

@[expose] public section

/-!
A positive Poisson limit gives positive mass to arbitrarily high fixed
counts. Hence log B must be sublinear, even for irregular common endpoints
and samples merely bounded above by CX.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Blocks

def Realizes (S : ℕ → Finset ℕ) (A B : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ X in atTop, ∃ p ∈ S X, k ≤ realCount (A X) (B X) p

theorem realizes_of_convergence {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℕ}
    {s : NNReal} (hs : 0 < s) (hlim : Tendsto μ atTop (𝓝 (poissonMeasure s).toProbabilityMeasure))
    (hsupp : ∀ k : ℕ, ∀ᶠ X in atTop, (∀ p ∈ S X, realCount (A X) (B X) p < k) →
      (μ X : Measure ℕ).real (Set.Ici k) = 0) : Realizes S A B := by
  intro k
  have ht : Tendsto (fun X => (μ X : Measure ℕ).real (Set.Ici k)) atTop
      (𝓝 ((poissonMeasure s).real (Set.Ici k))) :=
    (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim (isClopen_discrete _))
  have hp : 0 < (poissonMeasure s).real (Set.Ici k) :=
    (poissonMeasure_real_singleton_pos k hs).trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
  filter_upwards [ht.eventually_const_lt hp, hsupp k] with X h h'
  by_contra! hno
  exact h.ne' (h' hno)

theorem log_lower_of_mean {A B s : ℝ} {p : ℕ}
    (hA : 1 < A) (hAB : A < B) (h : gilliesMean p A B ≤ s) :
    Real.log B ≤ Real.exp s * Real.log (max A (2 * p)) := by
  have hl := Real.log_pos (hA.trans_le (le_max_left A (2 * p)))
  have hb := Real.log_pos (hA.trans hAB)
  apply (div_le_iff₀ hl).mp
  simpa only [gilliesMean, Real.exp_log (div_pos hb hl)] using Real.exp_le_exp.mpr h

/-- Only the upper bound on the sizes of the sampled exponents is needed. -/
theorem sublinear_of_realizes {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal} {C : ℝ}
    (hC : 0 < C) (hsize : ∀ᶠ X in atTop, ∀ p ∈ S X, (p : ℝ) ≤ C * X)
    (hv : FullAdmissible S A B s) (hr : Realizes S A B) :
    Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := Real.exp ((s : ℝ) + 1)
  have hd : 0 < d := Real.exp_pos _
  let a := ε / (d * Real.log 2)
  have ha : 0 < a := div_pos hε (mul_pos hd log_two_pos)
  filter_upwards [hr ⌈C / a⌉₊, hsize, hv.windows, hv.means_converge 1 zero_lt_one,
    above ha hC, eventually_gt_atTop 0] with X h hx hw hm h2 hX
  obtain ⟨p, hp, hk⟩ := h
  obtain ⟨hpr, hA, hAB, _⟩ := hw p hp
  have hp' := hx p hp
  have hsmall : A X < lower a X := by
    by_contra! hbig
    have hh := (cap_pow ha hp').trans_le (pow_le_pow_left₀ (by unfold lower; positivity)
        hbig ⌈C / a⌉₊)
    exact hk.not_gt (realCount_lt_of_pow hpr.pos hA hh)
  have hmax := max_lt hsmall (show 2 * (p : ℝ) < lower a X by linarith)
  have hlog := Real.log_lt_log
    (zero_lt_one.trans (hA.trans_le (le_max_left _ _))) hmax
  have hb : Real.log (B X) ≤ d * Real.log (max (A X) (2 * p)) := by
    apply log_lower_of_mean hA hAB
    linarith [(abs_lt.mp (hm p hp)).2]
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (Real.log_pos (hA.trans hAB)) (by positivity)),
    div_lt_iff₀ (by positivity : 0 < (X : ℝ))]
  apply (hb.trans_lt (mul_lt_mul_of_pos_left hlog hd)).trans_eq
  rw [lower, Real.log_rpow (by norm_num)]
  dsimp [a]
  have := log_two_pos
  field_simp


theorem necessary_weighted {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure ℕ}
    {s : NNReal} {C : ℝ} (hC : 0 < C) (hsize : ∀ᶠ X in atTop, ∀ p ∈ S X, (p : ℝ) ≤ C * X)
    (hv : FullAdmissible S A B s)
    (hlaws : ∀ᶠ X in atTop, IsWeightedCountLaw (S X) (realCount (A X) (B X)) (μ X))
    (hlim : Tendsto μ atTop (𝓝 (poissonMeasure s).toProbabilityMeasure)) :
    Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0) := by
  apply sublinear_of_realizes hC hsize hv
  apply realizes_of_convergence hv.positive_rate hlim
  intro k
  filter_upwards [hlaws] with X hl
  exact weighted_tail_zero hl

theorem necessary_empirical {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal} {C : ℝ}
    (hC : 0 < C) (hsize : ∀ᶠ X in atTop, ∀ p ∈ S X, (p : ℝ) ≤ C * X)
    (hv : FullAdmissible S A B s)
    (hlim : Tendsto (fun X => empiricalLaw (S X) (realCount (A X) (B X))) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure)) :
    Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0) := by
  apply sublinear_of_realizes hC hsize hv
  apply realizes_of_convergence hv.positive_rate hlim
  intro k
  filter_upwards [hv.sample_grows.eventually_gt_atTop 0] with X h
  exact empirical_tail_zero (Finset.card_pos.mp h)

end PrimeFactorWindows.Blocks
