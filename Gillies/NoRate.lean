module

public import Gillies.Slow
public import Gillies.FixedEvent

@[expose] public section

/-!
For regular subpower windows, one fixed event suffices to refute every
constant multiple of the requested rate along a subsequence. The event may
depend on the sequence of laws. It may also be chosen simultaneously for
any specified countable collection of weight sequences.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Slow
open PrimeFactorWindows.Polynomial

def MissesRate (μ : ℕ → ProbabilityMeasure ℕ) (s : NNReal) (e : ℕ → ℝ) (E : Set ℕ) : Prop :=
  ∀ C : ℝ, ∃ᶠ X in atTop, C * |e X| < |(μ X : Measure ℕ).real E - (poissonMeasure s).real E|

variable {s : NNReal} {e : ℕ → ℝ} {h : ℕ → ℕ} {A B : ℕ → ℝ} {k : ℕ → ℕ}

theorem Obstruction.fixed {μ : ℕ → ProbabilityMeasure ℕ} (w : Obstruction s e h A B k)
    (hd : Defies μ s e k) : ∃ E, MissesRate μ s e E := by
  exact FixedEvent.fixed_event (ν := (poissonMeasure s).toProbabilityMeasure)
    w.moving hd.atom_zero w.dominates

theorem Obstruction.countable {ι : Type*} [Countable ι] (w : Obstruction s e h A B k)
    (μ : ι → ℕ → ProbabilityMeasure ℕ)
    (hlaws : ∀ i, ∀ᶠ X in atTop,
      IsWeightedCountLaw (block X) (realCount (A X) (B X)) (μ i X)) :
    ∃ E, ∀ i, MissesRate (μ i) s e E := by
  exact FixedEvent.simultaneous (ν := fun _ : ι => (poissonMeasure s).toProbabilityMeasure)
    (e := fun _ => e) (k := fun _ => k) (fun _ => w.moving)
    (fun i => (w.weighted (hlaws i)).atom_zero) (fun _ => w.dominates)

/-- The endpoints and test count are chosen before the weights. The last
assertion uses one fixed event for ordinary unweighted prime sampling. -/
theorem theorem_seven {s : NNReal} {e : ℕ → ℝ} {h : ℕ → ℕ}
    (hs : 0 < s) (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto h atTop atTop) :
    ∃ (A B : ℕ → ℝ) (k : ℕ → ℕ),
      Obstruction s e h A B k ∧
      (∀ μ : ℕ → ProbabilityMeasure ℕ,
        (∀ᶠ X in atTop, IsWeightedCountLaw (block X) (realCount (A X) (B X)) (μ X)) →
        Defies μ s e k ∧ ∃ E, MissesRate μ s e E) ∧
      Defies (fun X => empiricalLaw (block X) (realCount (A X) (B X))) s e k ∧
      ∃ E, MissesRate (fun X => empiricalLaw (block X) (realCount (A X) (B X))) s e E := by
  obtain ⟨A,B,k,w⟩ := no_universal_rate hs he hh
  exact ⟨A,B,k,w,fun _ hl => ⟨w.weighted hl, w.fixed (w.weighted hl)⟩,
    w.empirical, w.fixed w.empirical⟩

end PrimeFactorWindows.Slow
