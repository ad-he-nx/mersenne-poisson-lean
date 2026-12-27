module

public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace Gillies

/-- Distinct prime divisors of 2^p − 1 in the closed interval [A,B]. -/
def count (A B : ℝ) (p : ℕ) : ℕ :=
  ((mersenne p).primeFactors.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B).card

def mean (p : ℕ) (A B : ℝ) : ℝ :=
  Real.log (Real.log B / Real.log (max A (2 * (p : ℝ))))

def block (c C : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.range (⌊C * X⌋₊ + 1)).filter fun p : ℕ =>
    p.Prime ∧ c * X < (p : ℝ) ∧ (p : ℝ) ≤ C * X

def tv (μ ν : ProbabilityMeasure ℕ) : ℝ :=
  sSup (Set.range fun E : Set ℕ => |(μ : Measure ℕ).real E - (ν : Measure ℕ).real E|)

def endpoint (a : ℝ) (X : ℕ) : ℝ := (2 : ℝ) ^ (a * X)

def power (a : ℝ) (p : ℕ) : ℝ := (mersenne p : ℝ) ^ a

def sample (r : ℝ) (u : ℕ) : Finset ℕ := Nat.primesLE ⌊r * u⌋₊ \ Nat.primesLE u

def upper (r : ℝ) (u : ℕ) : ℝ :=
  ((⌊(3/r) ^ ⌈Real.logb (3/r) (2 * r * u)⌉₊⌋₊ + 1 : ℕ) : ℝ)

def observed (r : ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ sample r u, (count (Real.sqrt u) (upper r u) p : ℝ)

def predicted (r : ℝ) (u : ℕ) : ℝ :=
  ∑ p ∈ sample r u, mean p (Real.sqrt u) (upper r u)

def actualMean (r : ℝ) (u : ℕ) : ℝ := observed r u / (sample r u).card

def predictedMean (r : ℝ) (u : ℕ) : ℝ := predicted r u / (sample r u).card

def relativeError (r : ℝ) (u : ℕ) : ℝ := |actualMean r u / predictedMean r u - 1|

def bound (r : ℝ) : ℝ :=
  let h := (r - 1) * Real.log (3 / r)
  h / (2 * (r - 1 - Real.log r) + h)

/-- The dyadic example in the abstract. -/
theorem dyadic_window :
    ∀ᶠ X in atTop, ∀ p ∈ block 1 2 X,
      let A := endpoint (1/4) X
      let B := endpoint (1/2) X
      2 * (p : ℝ) < A ∧ 1 < A ∧ A < B ∧ B < Real.sqrt (mersenne p) ∧
      mean p A B = Real.log 2 ∧ count A B p < 8 := by
  sorry

/-- Theorem 1(i). The endpoints and the missing count are fixed before the weights. -/
theorem common_windows {c C θ b : ℝ} {s : NNReal} (hc : 0 < c) (hC : c < C)
    (hθ : 0 < θ) (hh : θ ≤ 1/2) (hs : 0 < s) (hb : 0 < b) (hbc : b < c * θ) :
    let a := b * Real.exp (-(s : ℝ))
    let A := endpoint a
    let B := endpoint b
    let k := ⌈C / a⌉₊
    Tendsto (fun X => (block c C X).card) atTop atTop ∧
    Tendsto (fun X => B X / A X) atTop atTop ∧
    (∀ᶠ X in atTop, ∀ p ∈ block c C X, 1 < A X ∧ A X < B X ∧
      B X < Real.sqrt (mersenne p) ∧ 2 * (p : ℝ) ≤ B X ∧
      B X < power θ p ∧ mean p (A X) (B X) = s ∧ count (A X) (B X) p < k) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ block c C X, B X / power θ p < ε) ∧
    0 < (poissonMeasure s).real {k} ∧ 0 < (poissonMeasure s).real (Set.Ici k) ∧
    ∀ᶠ (X : ℕ) in atTop, ∀ μ : ProbabilityMeasure ℕ,
      (∀ᵐ (p : ℕ) ∂(μ : Measure ℕ), p.Prime ∧ c * X < (p : ℝ) ∧ (p : ℝ) ≤ C * X) →
      let ν := μ.map (count (A X) (B X))
      (ν : Measure ℕ).real {k} = 0 ∧ (ν : Measure ℕ).real (Set.Ici k) = 0 ∧
      (poissonMeasure s).real (Set.Ici k) ≤ tv ν (poissonMeasure s).toProbabilityMeasure := by
  sorry

/-- Theorem 1(ii). The exponent tends to infinity in probability. -/
theorem exponent_windows {θ b : ℝ} {s : NNReal} (hs : 0 < s)
    (hb : 0 < b) (hbθ : b < θ) (hh : θ ≤ 1/2) :
    let a := b * Real.exp (-(s : ℝ))
    let k := ⌊1 / a⌋₊ + 1
    let D := fun p => count (power a p) (power b p) p
    (∀ᶠ p in atTop, 1 < power a p ∧ 2 * (p : ℝ) < power a p ∧ power a p < power b p ∧
      power b p < power θ p ∧ power b p < Real.sqrt (mersenne p) ∧
      mean p (power a p) (power b p) = (s : ℝ)) ∧
    Tendsto (fun p => power b p / power a p) atTop atTop ∧
    Tendsto (fun p => power b p / power θ p) atTop (𝓝 0) ∧
    (∀ p : ℕ, 1 < p → D p < k) ∧
    ∀ μ : ℕ → ProbabilityMeasure ℕ,
      (∀ N : ℕ, Tendsto (fun j => (μ j : Measure ℕ).real (Set.Iio N)) atTop (𝓝 0)) →
      let ν := fun j => (μ j).map D
      0 < (poissonMeasure s).real (Set.Ici k) ∧
      Tendsto (fun j => (ν j : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0) ∧
      (∀ c : ℝ, c < (poissonMeasure s).real (Set.Ici k) →
        ∀ᶠ j in atTop, c < tv (ν j) (poissonMeasure s).toProbabilityMeasure) ∧
      ¬ Tendsto ν atTop (𝓝 (poissonMeasure s).toProbabilityMeasure) := by
  sorry

/-- Theorem 4. Both means vanish, with persistent relative error. -/
theorem relative_error {r : ℝ} (hr : 1 < r) (hr3 : r < 3) :
    Tendsto (fun u => (sample r u).card) atTop atTop ∧
    Tendsto (fun u : ℕ => upper r u / Real.sqrt u) atTop atTop ∧
    (∀ t ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ p ∈ sample r u,
      p.Prime ∧ t < p ∧ t < (mersenne p : ℝ) ∧
      1 < Real.sqrt u ∧ Real.sqrt u < upper r u ∧ 2 * p < upper r u ∧
      upper r u < Real.sqrt (mersenne p) ∧ t < upper r u / Real.sqrt u ∧
      Real.log (upper r u) ≤ 2 * Real.log p ∧ Real.log (upper r u) < ε * p ∧
      0 < mean p (Real.sqrt u) (upper r u) ∧ mean p (Real.sqrt u) (upper r u) < ε) ∧
    Tendsto (predicted r) atTop atTop ∧ Tendsto (predictedMean r) atTop (𝓝 0) ∧
    Tendsto (actualMean r) atTop (𝓝 0) ∧ 0 < bound r ∧
    (bound r : EReal) ≤ limsup (fun u => (relativeError r u : EReal)) atTop := by
  sorry

/-- The numerical consequence for r = 2 in the abstract. -/
theorem dyadic_relative_error : ∃ᶠ u in atTop, 0.397 < relativeError 2 u := by
  sorry

/-- The lower bound in Theorem 4 tends to one as r decreases to one. -/
theorem bound_limit : Tendsto bound (𝓝[>] 1) (𝓝 1) := by
  sorry

end Gillies
