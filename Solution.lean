module

public import SieveLimit

@[expose] public section

open Filter Set ProbabilityTheory MeasureTheory PrimeFactorWindows
open scoped Topology NNReal
open PrimeFactorWindows.Extensions hiding rate

namespace Gillies

/-- Hypothesis D in Section 5. Every zero of a Dirichlet L-function
in the open critical strip has real part one half. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / ((2 : ℕ) : ℝ)

/-- Theorem 1. Both growing blocks meet the endpoint conditions and violate the Poisson prediction. -/
theorem two_blocks :
    Witness (primeBlock 31 32 0) (endpoint 11) (endpoint 15) (rate 11 15) ∧
    Witness (primeBlock 72 75 1) (endpoint 25) (endpoint 36) (rate 25 36) :=
  ⟨first_block, second_block⟩

/-- Theorem 1. Distance bound in the first block for any probability weights. -/
theorem first_distance {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 31 32 0 m) w) :
    (1 : ℝ) / 300 < tv (primeBlock 31 32 0 m) w (countAt (endpoint 11 m) (endpoint 15 m)) (rate 11 15) :=
  first_tv_for_all_weights hm hw

/-- Theorem 1. Distance bound in the second block for any probability weights. -/
theorem second_distance {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (3 : ℝ) / 500 < tv (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) :=
  second_tv_for_all_weights hm hw

/-- Equation (2). The errors for zero and one cannot all be small. -/
theorem six_errors {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (∀ ε : ℝ, SixErrorsWithin m w ε → (1 - 5 * Real.log (6 / 5)) / 162 ≤ ε) ∧
    ¬ SixErrorsWithin m w (1/2000) :=
  ⟨fun _ h => second_six_error_lower_bound hm hw h, second_six_probability_errors hm hw⟩

/-- Theorem 1. Weak convergence fails for arbitrary weights on the first block. -/
theorem first_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (h : ∀ᶠ m in atTop, ∃ w, Weights (primeBlock 31 32 0 m) w ∧
      (μ m : Measure ℕ) = atomicMeasure (primeBlock 31 32 0 m) w
        (countAt (endpoint 11 m) (endpoint 15 m))) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 11 15)).toProbabilityMeasure) := by
  apply first_weighted_no_weak_limit
  filter_upwards [h] with m hm
  obtain ⟨w, hw, he⟩ := hm
  exact ⟨w, hw, Subtype.ext he⟩

/-- Theorem 1. Weak convergence fails for arbitrary weights on the second block. -/
theorem second_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (h : ∀ᶠ m in atTop, ∃ w, Weights (primeBlock 72 75 1 m) w ∧
      (μ m : Measure ℕ) = atomicMeasure (primeBlock 72 75 1 m) w
        (countAt (endpoint 25 m) (endpoint 36 m))) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 25 36)).toProbabilityMeasure) := by
  apply second_weighted_no_weak_limit
  filter_upwards [h] with m hm
  obtain ⟨w, hw, he⟩ := hm
  exact ⟨w, hw, Subtype.ext he⟩

/-- Theorem 2 under rational abc, before and after conditioning. -/
theorem mass_separation (h : AbcExtension.RationalAbc) {β : ℝ} (hβ : 0 < β) (hh : β < 1/2) :
    Separates β 0 (generalTest β) :=
  M130_conditioned h hβ hh

/-- Theorem 2 under rational abc at β = 2/5, for every threshold below 1/2304. -/
theorem mass_at_two_fifths (h : AbcExtension.RationalAbc) {t : ℝ} (ht : t < 1/2304) : Separates (2/5) t numericalTest :=
  M130_explicit_threshold h ht

/-- Theorem 2. Both numerical lower bounds for the model hold unconditionally. -/
theorem model_lower_bounds (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).1) atTop ∧
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).2) atTop :=
  M130_numerical_liminf p hp

/-- Theorem 3. Joint total variation convergence for sieve candidates under Dirichlet GRH. -/
theorem sieve_poisson_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : DirichletGRH) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) :
    Tendsto (fun x : ℝ => (∑' v : ι → ℕ, |jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) v -
      ∏ i,(poissonMeasure (b i-a i).toNNReal).real {v i}|)/2) atTop (𝓝 0) :=
  M239_DirichletGRH_totalVariation h a b ha hab hd

/-- Proposition 4. Initial exclusion length and the largest gap between reduced residues. -/
theorem maximum_gap {Q : ℕ} (hQ : 0 < Q) (ho : Odd Q) :
    sSup (exclusionSet Q hQ) = sSup (gapSet Q hQ)/2-1 :=
  M239_maximum_gap hQ ho

end Gillies
