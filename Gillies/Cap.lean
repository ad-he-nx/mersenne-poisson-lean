module

public import Gillies.Base

@[expose] public section

/-!
Product bound for real thresholds, and its consequences for count laws.
The event of interest may be chosen at any index k.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows

theorem realCount_pow_le {p : ℕ} {A B : ℝ} (hp : 0 < p) (hA : 0 ≤ A) :
    A ^ realCount A B p ≤ (mersenne p : ℝ) := by
  let S := (mersenne p).primeFactors.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B
  have hsub : S ⊆ (mersenne p).primeFactors := Finset.filter_subset _ _
  have hdvd : (∏ q ∈ S, q) ∣ mersenne p :=
    (Finset.prod_dvd_prod_of_subset S _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hpos : 0 < mersenne p := by
    have := Nat.one_lt_pow hp.ne' (by decide : 1 < 2)
    unfold mersenne
    omega
  change A ^ S.card ≤ _
  calc
    _ = ∏ _q ∈ S, A := (Finset.prod_const _).symm
    _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => hA)
        fun q hq => (Finset.mem_filter.mp hq).2.1
    _ ≤ (mersenne p : ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hpos hdvd

theorem realCount_lt_of_pow {p k : ℕ} {A B : ℝ} (hp : 0 < p) (hA : 1 < A)
    (hpow : (mersenne p : ℝ) < A ^ k) : realCount A B p < k := by
  by_contra! h
  exact hpow.not_ge ((pow_le_pow_right₀ hA.le h).trans (realCount_pow_le hp (by linarith)))

end PrimeFactorWindows
