module

public import Gillies.Workbook

@[expose] public section

/-!
# The interval-only test and a direct reading of the count

Use a growing interval of prime exponents and a single common window.
The observation can be read literally as the cardinality of a set of
distinct prime divisors. No individual choice of a prime exponent or an
arbitrary subset of the primes is used in the test.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Workbook

def interval (L R : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (L X) (R X)).filter Nat.Prime

def divisors (p : ℕ) (a b : ℝ) : Set ℕ :=
  {q : ℕ | q.Prime ∧ q ∣ 2 ^ p - 1 ∧ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b}

theorem count_eq {p : ℕ} (hp : p.Prime) (a b : ℝ) :
    realCount a b p = (divisors p a b).ncard := by
  let F := (mersenne p).primeFactors.filter fun q : ℕ => a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b
  have he : (↑F : Set ℕ) = divisors p a b := by
    ext q
    simp only [F, Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors,
      divisors, Set.mem_ofPred_eq, and_assoc]
    rw [and_iff_right (mersenne_pos.mpr hp.pos).ne']
    rfl
  rw [← he, Set.ncard_coe_finset]
  rfl

theorem interval_eq : interval id (fun X => 2 * X) = Blocks.sample 1 2 := by
  funext X
  rw [Blocks.dyadic]
  ext p
  simp [interval, primeBlock]

def frequency (L R : ℕ → ℕ) (A B : ℕ → ℝ) (j X : ℕ) : ℝ :=
  (((interval L R X).filter fun p => (divisors p (A X) (B X)).ncard = j).card : ℝ) /
    (interval L R X).card

theorem frequency_eq (L R : ℕ → ℕ) (A B : ℕ → ℝ) (j : ℕ) :
    frequency L R A B j = Target.fraction (interval L R) A B j := by
  funext X
  have he : ((interval L R X).filter fun p => (divisors p (A X) (B X)).ncard = j) =
      ((interval L R X).filter fun p => realCount (A X) (B X) p = j) := by
    apply Finset.filter_congr
    intro p hp
    rw [count_eq (p := p) (Finset.mem_filter.mp hp).2]
  rw [frequency, he]
  rfl

/-- The probability assertion over complete intervals, with the universal
quantifiers on the endpoints and no reference to a candidate counterexample. -/
def IntervalLaw (s : NNReal) : Prop :=
  ∀ (L R : ℕ → ℕ) (A B : ℕ → ℝ),
    Tendsto L atTop atTop → (∀ᶠ X in atTop, L X < R X) →
    Tendsto (fun X => (interval L R X).card) atTop atTop →
    Tendsto (fun X => B X / A X) atTop atTop →
    (∀ᶠ X in atTop, ∀ p ∈ interval L R X,
      1 < A X ∧ A X < B X ∧ B X < Real.sqrt (2 ^ p - 1 : ℝ) ∧ 2 * (p : ℝ) ≤ B X) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ interval L R X,
      |Real.log (Real.log (B X) / Real.log (max (A X) (2 * (p : ℝ)))) - s| < ε) →
    ∀ j : ℕ, Tendsto (frequency L R A B j) atTop
      (𝓝 (Real.exp (-(s : ℝ)) * (s : ℝ) ^ j / j.factorial))

theorem mersenne_coe (p : ℕ) : (mersenne p : ℝ) = 2 ^ p - 1 := by
  have he : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
  linarith

theorem interval_law_false {s : NNReal} (hs : 0 < s) : ¬ IntervalLaw s := by
  intro H
  apply Target.dyadic_law_false hs
  intro A B h
  have he : interval id (fun X => 2 * X) = primeBlock 1 2 1 :=
    interval_eq.trans (funext Blocks.dyadic)
  rw [← he] at h ⊢
  have hX : ∀ᶠ X : ℕ in atTop, id X < 2 * X :=
    (eventually_gt_atTop 0).mono fun X hX => by simp; omega
  have hw : ∀ᶠ X in atTop, ∀ p ∈ interval id (fun X => 2 * X) X,
      1 < A X ∧ A X < B X ∧ B X < Real.sqrt (2 ^ p - 1 : ℝ) ∧ 2 * (p : ℝ) ≤ B X := by
    filter_upwards [h.windows, h.lower] with X hw hl p hp
    rw [← mersenne_coe]
    exact ⟨(hw p hp).2.1, (hw p hp).2.2.1, (hw p hp).2.2.2, hl p hp⟩
  intro j
  rw [← frequency_eq]
  exact H id (fun X => 2 * X) A B tendsto_id hX h.sample_grows h.ratio_grows hw
    h.means_converge j

end PrimeFactorWindows.Workbook
