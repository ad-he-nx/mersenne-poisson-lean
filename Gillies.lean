module

public import Gillies.ArithmeticConfig
public import Gillies.Concentration
public import Gillies.Concrete
public import Gillies.Continuous
public import Gillies.CoupledModel
public import Gillies.ExactJoint
public import Gillies.Examples
public import Gillies.ExceptionalMass
public import Gillies.FinalCriteria
public import Gillies.GroupedBoundary
public import Gillies.InfiniteBudget
public import Gillies.IntervalTest
public import Gillies.Joint
public import Gillies.ManyStrings
public import Gillies.Modes
public import Gillies.NoRate
public import Gillies.Prescribed
public import Gillies.PrimeAverages
public import Gillies.Refits
public import Gillies.Residues
public import Gillies.ShortProof
public import Gillies.SlowRatios
public import Gillies.Stratum
public import Gillies.StringConsequences
public import Gillies.Subblocks
public import Gillies.Target
public import Gillies.Void
public import Gillies.VoidRate

@[expose] public section

/-!
# Prime factors in Mersenne windows

The universal full-range prediction fails, even for the fixed uniform
dyadic sampling scheme and an arbitrary prescribed positive limiting
parameter. For each fixed dilation block and each fixed positive power
cutoff through 1/2, it still fails with an exact eventual parameter and
with a vanishing ratio to the cutoff. See `Target.full_range` for the
quantitative result with every weighting of the same block.

`GilliesShort.counterexample` is a standalone proof of the explicit
example. The smaller-range results have their own distinct quantifiers.
-/

namespace PrimeFactorWindows

theorem gillies_resolution :
    (¬ FullRangeLaw) ∧
    (∀ s : NNReal, 0 < s → ¬ Target.DyadicLaw s) ∧
    (∀ (c C θ : ℝ) (s : NNReal), 0 < c → c < C → 0 < θ → θ ≤ 1 / 2 →
      0 < s → ¬ Target.Prediction c C θ s) := by
  refine ⟨?_, fun _ hs => Target.dyadic_law_false hs,
    fun _ _ _ _ hc hC hθ hh hs => Target.prediction_false hc hC hθ hh hs⟩
  intro h
  exact Target.opening_example.2.2.2.2.2 (h _ _ _ _ Target.initial_valid)

/-- The assertion for complete prime intervals is false for each positive
mean. A common window and a fixed count witness the failure simultaneously
for all sampling weights in every fixed dilation block. The final clause
handles exponent laws escaping finite sets with the normalized window rule. -/
theorem full_range_counterexample (s : NNReal) (hs : 0 < s) :
    (¬ Workbook.IntervalLaw s) ∧
    (¬ Target.DyadicLaw s) ∧
    (¬ Modes.DyadicMixture s) ∧
    (∀ ν, Workbook.Sampling 1 2 ν → ¬ Workbook.Prediction 1 2 s ν) ∧
    (∀ (c C θ : ℝ), 0 < c → c < C → 0 < θ → θ ≤ 1 / 2 →
      ∃ (A B : ℕ → ℝ) (k : ℕ), Workbook.Resolution c C θ s A B k) ∧
    (∀ (b θ : ℝ), 0 < b → b < θ → θ ≤ 1 / 2 →
      Normalized.Conclusion (b * Real.exp (-(s : ℝ))) b θ s) :=
  ⟨Workbook.interval_law_false hs, Target.dyadic_law_false hs,
    Modes.dyadic_mixture_false hs, (Workbook.dyadic hs).2.2.2,
    fun _ _ _ hc hC hθ hh => Workbook.end_to_end hc hC hθ hh hs,
    fun _ _ hb hbθ hθ => Normalized.for_any_b hs hb hbθ hθ⟩

end PrimeFactorWindows
