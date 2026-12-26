module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.UniformSpace.Uniformizable
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Limits of Gillies’ Poisson model for prime factors of Mersenne numbers

Sections 1 and 2 concern distinct prime divisors. Section 4 compares their
logarithmic mass with a Poisson process. Section 5 concerns sieve candidates.
Only the statements that explicitly assume abc or GRH are conditional.
-/

@[expose] public section

open Filter ProbabilityTheory MeasureTheory
open scoped Topology

namespace PrimeFactorWindows

/-- Distinct prime divisors of n in the closed interval [a,b]. -/
def window (n a b : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => a ≤ q ∧ q ≤ b
/-- Proportion of the sample with exactly k such divisors. -/
noncomputable def frequency (k : ℕ) (sample : Finset ℕ) (value : ℕ → ℕ) (a b : ℕ) : ℝ :=
  ((sample.filter fun i => (window (value i) a b).card = k).card : ℝ) / sample.card
/-- An offset of 0 includes the lower endpoint. An offset of 1 excludes it. -/
def primeBlock (c d offset m : ℕ) : Finset ℕ :=
  (Finset.Icc (c * m + offset) (d * m)).filter Nat.Prime
/-- The common endpoint 2^(am) for the block indexed by m. -/
def endpoint (a m : ℕ) : ℕ := 2 ^ (a * m)
/-- Mean proposed by Gillies, using the larger of a and 2p as lower cutoff. -/
noncomputable def predictedMean (p a b : ℕ) : ℝ :=
  Real.log (Real.log (b : ℝ) / Real.log ((max a (2 * p) : ℕ) : ℝ))
/-- The constant Poisson parameter log(b/a) for the given endpoints. -/
noncomputable def rate (a b : ℕ) : NNReal := Real.toNNReal (Real.log ((b : ℝ) / a))
/-- The window ratio grows uniformly in the integer-threshold sense. The exponent
sample is uniform over its members and grows in cardinality. -/
structure Admissible (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal) : Prop where
  positive_rate : 0 < r
  sample_grows : Tendsto (fun m => (s m).card) atTop atTop
  ratio_grows : ∀ t : ℕ, ∀ᶠ m in atTop, t * A m ≤ B m
  mersennes_grow : ∀ t : ℕ, ∀ᶠ m in atTop, ∀ p ∈ s m, t ≤ mersenne p
  windows : ∀ᶠ m in atTop, ∀ p ∈ s m, Nat.Prime p ∧ 1 < A m ∧ A m < B m ∧
    B m ^ 2 < mersenne p ∧ predictedMean p (A m) (B m) = (r : ℝ)
/-- Admissible samples on which the predicted probability of three fails. -/
def Witness (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal) : Prop :=
  Admissible s A B r ∧ ¬ Tendsto (fun m => frequency 3 (s m) mersenne (A m) (B m))
    atTop (𝓝 ((poissonMeasure r).real {3}))
/-- Event mass under the pushforward of finite weights on the prime exponents. -/
noncomputable def eventMass (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (E : Set ℕ) : ℝ := by
  classical exact ∑ p ∈ s, if X p ∈ E then w p else 0
/-- A probability weighting of the finite block. -/
structure Weights (s : Finset ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ p ∈ s, 0 ≤ w p
  total : ∑ p ∈ s, w p = 1
/-- Total variation distance is the supremum of absolute differences over events. -/
noncomputable def tv (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (r : NNReal) : ℝ :=
  sSup (Set.range fun E : Set ℕ => |eventMass s w X E - (poissonMeasure r).real E|)
/-- Number of distinct prime divisors of 2^p − 1 between A and B. -/
def countAt (A B p : ℕ) : ℕ := (window (mersenne p) A B).card
/-- Both probabilities at zero and one are within ε of the Poisson values. -/
def WithinZeroOne (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (r : NNReal) (ε : ℝ) : Prop :=
  |eventMass s w X {0} - (poissonMeasure r).real {0}| ≤ ε ∧
  |eventMass s w X {1} - (poissonMeasure r).real {1}| ≤ ε
/-- All six errors for the split at 2^(30m) are at most ε. -/
def SixErrorsWithin (m : ℕ) (w : ℕ → ℝ) (ε : ℝ) : Prop :=
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 30 m)) (rate 5 6) ε ∧
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 30 m) (endpoint 36 m)) (rate 5 6) ε ∧
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) ε
/-- The same predicted mean for real endpoints, with the cutoff at twice the exponent. -/
noncomputable def gilliesMean (p : ℕ) (A B : ℝ) : ℝ :=
  Real.log (Real.log B / Real.log (max A (2 * (p : ℝ))))
/-- Pushforward measure for the count under weights w on the sample s. -/
noncomputable def atomicMeasure (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) : Measure ℕ :=
  ∑ p ∈ s, ENNReal.ofReal (w p) • Measure.dirac (X p)

namespace AbcExtension
open UniqueFactorizationMonoid
/-- The arithmetic radical is formed in the naturals before casting to the reals. -/
noncomputable abbrev natRadical (n : ℕ) : ℕ := radical n
/-- Rational abc for positive coprime summands. -/
def RationalAbc : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ,
  0 < a → 0 < b → a.Coprime b → a + b = c →
  (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)
/-- Distinct prime factors of n up to n^β. -/
noncomputable def smallPrimes (n : ℕ) (β : ℝ) : Finset ℕ :=
  n.primeFactors.filter fun q : ℕ => (q : ℝ) ≤ (n : ℝ) ^ β
/-- Product of the prime factors retained by the size cutoff. -/
noncomputable def smallProduct (n : ℕ) (β : ℝ) : ℕ := ∏ q ∈ smallPrimes n β, q
/-- The logarithm of this product divided by log n. -/
noncomputable def truncatedMass (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (smallProduct n β : ℝ) / Real.log (n : ℝ)
end AbcExtension
end PrimeFactorWindows

open Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace PrimeFactorWindows.Extensions

/-- Lebesgue measure on the interval (a,b] in log coordinates. -/
def intensity (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)
/-- Length of the interval. -/
def rate (a b : ℝ) : ℝ≥0 := (b-a).toNNReal
/-- Poisson weight before integration over n locations. -/
def coeff (v : ℝ≥0) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(v : ℝ)) / n.factorial)
/-- Product measure on n ordered locations. -/
def points (a b : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => intensity a b)
/-- Total mass after returning from logarithmic coordinates. -/
def jumpSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, Real.exp (x i)
/-- Law of the sum for the unit-rate Poisson process in log coordinates. -/
def band (a b : ℝ) : Measure ℝ := Measure.sum fun n : ℕ =>
  coeff (rate a b) n • (points a b n).map jumpSum
/-- Expectations before and after conditioning on mass at most one. -/
def expectations (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ × ℝ :=
  (∫ x, f x ∂μ, ∫ x, f x ∂cond μ (Iic 1))
/-- Piecewise linear test equal to one on [b,c] and zero outside [a,d]. -/
def bump (a b c d x : ℝ) : ℝ := max 0 (min 1 (min ((x-a)/(b-a)) ((d-x)/(d-c))))
/-- The separating test for the full range of β in Theorem 2. -/
def generalTest (β : ℝ) : ℝ → ℝ := bump (1-7*β/8) (1-3*β/4) (1-3*β/8) (1-β/4)
/-- Test used for the numerical bound at β = 2/5. -/
def numericalTest : ℝ → ℝ := bump (5/8) (2/3) (17/20) (9/10)
/-- The normalized logarithm of the lower cutoff 2n. -/
def lowerCut (n : ℕ) : ℝ := Real.log (2*(n:ℝ)) / Real.log (mersenne n : ℝ)
/-- Poisson comparison law between the lower cutoff and β. -/
def comparison (n : ℕ) (β : ℝ) : Measure ℝ := band (Real.log (lowerCut n)) (Real.log β)
/-- Eventual vanishing on the arithmetic mass with both model lower limits above c. -/
def Separates (β c : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f x ∈ Icc 0 1) ∧
  (∀ᶠ n : ℕ in atTop, f (AbcExtension.truncatedMass (mersenne n) β) = 0) ∧
  ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
    c < liminf (fun j => (expectations (comparison (p j) β) f).1) atTop ∧
    c < liminf (fun j => (expectations (comparison (p j) β) f).2) atTop
/-- Odd primes at most z. -/
def oddSieve (z : ℕ) := (Nat.primesLE z).erase 2
/-- Product Q of these primes. -/
def oddWheel (z : ℕ) := ∏ p ∈ oddSieve z,p
/-- Proportion of units modulo the product of the primes in s. -/
def primeDensity (s : Finset ℕ) : ℝ := ∏ q ∈ s, (1-1/(q:ℝ))
/-- Reciprocal of the corresponding unit density. -/
def indexScale (z : ℕ) : ℝ := (primeDensity (oddSieve z))⁻¹
/-- All primes up to x. -/
def primePrefix (x : ℝ) : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
/-- The primes in (x,y]. -/
def primeWindow (x y : ℝ) : Finset ℕ := primePrefix y \ primePrefix x
/-- Sieve cutoff in Section 5. -/
def outerCut (x : ℝ) : ℕ := ⌊Real.log x / Real.sqrt (Real.log (Real.log x))⌋₊
/-- Length H of the prime sampling interval. -/
def shortLength (x : ℝ) : ℝ := Real.sqrt x * oddWheel (outerCut x) * (Real.log x)^4
/-- Prime exponents in (x,x+H]. -/
def primeSample (x : ℝ) : Finset ℕ := primeWindow x (x+shortLength x)
/-- The probability of a joint count vector under uniform sampling from S. -/
def jointFrequency {ι : Type*} [Fintype ι] (S : Finset ℕ) (Z : ι → ℕ → ℕ) (q : ι → ℕ) : ℝ :=
  ((S.filter (fun p => ∀ i,Z i p=q i)).card:ℝ)/S.card
/-- The indices retained by the sieve in (4), as counted in Theorem 3. -/
def retainedIndices (z p : ℕ) (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊2*b*indexScale z⌋₊).filter (fun k =>
    (k%4=0 ∨ (k+p)%4=0) ∧ Nat.Coprime (2*k*p+1) (oddWheel z) ∧
      ((oddWheel z).totient/(oddWheel z:ℝ))*(k:ℝ)/2 ∈ Ioc a b)

/-! ## Gaps between reduced residues -/

lemma survivor_exists (Q c : ℕ) (hQ : 0 < Q) :
    ∃ k : ℕ, 0 < k ∧ Nat.Coprime (2*k*c+1) Q := by
  refine ⟨Q,hQ,?_⟩
  rw [show 2*Q*c+1 = 1+Q*(2*c) by ring]
  exact ((Nat.coprime_add_mul_left_right Q 1 (2*c)).mpr (Nat.coprime_one_right Q)).symm
/-- First positive index passing the sieve for class c. -/
def firstSurvivor (Q c : ℕ) (hQ : 0 < Q) : ℕ := Nat.find (survivor_exists Q c hQ)
lemma gap_exists (Q t : ℕ) (hQ : 0 < Q) (ht : Nat.Coprime t (2*Q)) :
    ∃ g : ℕ, 0 < g ∧ Nat.Coprime (t+g) (2*Q) := by
  refine ⟨2*Q,by positivity,?_⟩
  simpa using ((Nat.coprime_add_mul_left_right (2*Q) t 1).mpr ht.symm).symm
/-- The gap to the next integer coprime to 2Q. The definition includes wraparound. -/
def wheelGap (Q t : ℕ) (hQ : 0 < Q) (ht : Nat.Coprime t (2*Q)) : ℕ := Nat.find (gap_exists Q t hQ ht)
/-- Initial exclusion lengths over the reduced residue classes. -/
def exclusionSet (Q : ℕ) (hQ : 0 < Q) : Set ℕ := {k | ∃ c : ℕ, Nat.Coprime c Q ∧ k = firstSurvivor Q c hQ - 1}
/-- Lengths of gaps between consecutive integers coprime to 2Q. -/
def gapSet (Q : ℕ) (hQ : 0 < Q) : Set ℕ := {g | ∃ t : ℕ, ∃ ht : Nat.Coprime t (2*Q), g = wheelGap Q t hQ ht}

end PrimeFactorWindows.Extensions
end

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
    Witness (primeBlock 72 75 1) (endpoint 25) (endpoint 36) (rate 25 36) := by
  sorry

/-- Theorem 1. Distance bound in the first block for any probability weights. -/
theorem first_distance {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 31 32 0 m) w) :
    (1 : ℝ) / 300 < tv (primeBlock 31 32 0 m) w (countAt (endpoint 11 m) (endpoint 15 m)) (rate 11 15) := by
  sorry

/-- Theorem 1. Distance bound in the second block for any probability weights. -/
theorem second_distance {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (3 : ℝ) / 500 < tv (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) := by
  sorry

/-- Equation (2). The errors for zero and one cannot all be small. -/
theorem six_errors {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (∀ ε : ℝ, SixErrorsWithin m w ε → (1 - 5 * Real.log (6 / 5)) / 162 ≤ ε) ∧
    ¬ SixErrorsWithin m w (1/2000) := by
  sorry

/-- Theorem 1. Weak convergence fails for arbitrary weights on the first block. -/
theorem first_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (h : ∀ᶠ m in atTop, ∃ w, Weights (primeBlock 31 32 0 m) w ∧
      (μ m : Measure ℕ) = atomicMeasure (primeBlock 31 32 0 m) w
        (countAt (endpoint 11 m) (endpoint 15 m))) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 11 15)).toProbabilityMeasure) := by
  sorry

/-- Theorem 1. Weak convergence fails for arbitrary weights on the second block. -/
theorem second_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (h : ∀ᶠ m in atTop, ∃ w, Weights (primeBlock 72 75 1 m) w ∧
      (μ m : Measure ℕ) = atomicMeasure (primeBlock 72 75 1 m) w
        (countAt (endpoint 25 m) (endpoint 36 m))) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 25 36)).toProbabilityMeasure) := by
  sorry

/-- Theorem 2 under rational abc, before and after conditioning. -/
theorem mass_separation (h : AbcExtension.RationalAbc) {β : ℝ} (hβ : 0 < β) (hh : β < 1/2) :
    Separates β 0 (generalTest β) := by
  sorry

/-- Theorem 2 under rational abc at β = 2/5, for every threshold below 1/2304. -/
theorem mass_at_two_fifths (h : AbcExtension.RationalAbc) {t : ℝ} (ht : t < 1/2304) : Separates (2/5) t numericalTest := by
  sorry

/-- Theorem 2. Both numerical lower bounds for the model hold unconditionally. -/
theorem model_lower_bounds (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).1) atTop ∧
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).2) atTop := by
  sorry

/-- Theorem 3. Joint total variation convergence for sieve candidates under Dirichlet GRH. -/
theorem sieve_poisson_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : DirichletGRH) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) :
    Tendsto (fun x : ℝ => (∑' v : ι → ℕ, |jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) v -
      ∏ i,(poissonMeasure (b i-a i).toNNReal).real {v i}|)/2) atTop (𝓝 0) := by
  sorry

/-- Proposition 4. Initial exclusion length and the largest gap between reduced residues. -/
theorem maximum_gap {Q : ℕ} (hQ : 0 < Q) (ho : Odd Q) :
    sSup (exclusionSet Q hQ) = sSup (gapSet Q hQ)/2-1 := by
  sorry

end Gillies
