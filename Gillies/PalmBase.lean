module

public import Gillies.Laws
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The uniform square and its quarter-turn -/

open MeasureTheory

namespace PrimeFactorWindows.Palm

noncomputable section

def square : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))

def rot (z : ℝ × ℝ) : ℝ × ℝ := (z.2, 1 - z.1)

def gap (z : ℝ × ℝ) : ℝ := -Real.log z.1

instance square_probability : IsProbabilityMeasure square := by
  constructor
  rw [square, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Ioo]

end
end PrimeFactorWindows.Palm
