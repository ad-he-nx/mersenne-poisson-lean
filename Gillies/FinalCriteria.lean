module

public import Gillies.Classification
public import Gillies.Union
public import Gillies.MaxTest

@[expose] public section

/-!
Criterion for the interpretation that allows every rule, including rules
which inspect the factors. One bit of adaptation suffices in the necessity
proof. The assertion for prescribed common endpoints is treated separately
in Gillies.Target.
-/
open MeasureTheory
namespace PrimeFactorWindows.AllRules
open Cutoff

theorem zeros_of_universal {μ : Laws} {U : Rule} (hu : Universal μ U arithmetic) :
    Zeros μ U := by
  intro A B hw
  exact event_of_tv (P := observation μ arithmetic A B) (Q := observation μ target A B)
    (hu A B hw) {0}

theorem zeros_iff {μ : Laws} {U : Rule} (h : Sampling μ U) :
    Zeros μ U ↔ Tiny μ U ∧ Rare μ U := by
  constructor
  · intro hz
    have ht := tiny_of_zeros h hz
    exact ⟨ht, rare_of_maximal_zero h ht (hz _ _ (maximal h))⟩
  · exact fun h0 => zeros_of_universal ((universal_iff h).mpr h0)

/-- The three equivalent statements of Theorem 10. -/
theorem theorem_ten {μ : Laws} {U : Rule} (h : Sampling μ U) :
    (Universal μ U arithmetic ↔ Zeros μ U) ∧
    (Zeros μ U ↔ Tiny μ U ∧ Rare μ U) :=
  ⟨(universal_iff h).trans (zeros_iff h).symm, zeros_iff h⟩

end PrimeFactorWindows.AllRules
