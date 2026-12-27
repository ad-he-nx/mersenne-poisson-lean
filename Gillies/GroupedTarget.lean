module

public import Gillies.Cutoff

@[expose] public section

/-!
# Exact probabilities for three categories on a fixed normalized interval

The two probabilities specify the cells 0 and ≥ 2. Their complement determines
the probability of exactly one point.
-/

open MeasureTheory

namespace PrimeFactorWindows.Cutoff

def ExactGrouped {l β : ℝ} (μ : ProbabilityMeasure (Config l β)) : Prop :=
  ∀ a b : ℝ, l ≤ a → a < b → b ≤ β →
    (μ : Measure (Config l β)).real {C | read a b C = 0} = a / b ∧
    (μ : Measure (Config l β)).real {C | 2 ≤ read a b C} =
      1 - (1 + Real.log (b / a)) * (a / b)

end PrimeFactorWindows.Cutoff
