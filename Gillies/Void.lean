module

public import Gillies.Polynomial
public import Gillies.Minimax

@[expose] public section

/-!
For polynomial upper endpoints and positive limiting mean, prove the
explicit zero-count bound before optimizing over all events.
-/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Polynomial
open Minimax

def four (X : ℕ) := 4 * (X : ℝ)
def six (X : ℕ) := 6 * (X : ℝ)

theorem four_bounds :
    ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) ≤ four X ∧ four X ≤ (X : ℝ) ^ 2 :=
  square_bounds.mono fun _ h => ⟨le_rfl, h.1⟩

/-- Admissibility for every choice in the closed interval, allowing the
lower endpoint to vary arbitrarily with X. -/
theorem strip_valid {s : NNReal} {A : ℕ → ℝ} (hs : 0 < s)
    (ha : ∀ᶠ X in atTop, A X ∈ Set.Icc (four X) (six X)) :
    FullAdmissible block A (high s four) s ∧
    Tendsto (fun X => Real.log (high s four X) / (X : ℝ)) atTop (𝓝 0) := by
  refine ⟨valid hs four_bounds ?_ ?_, sublinear s four_bounds⟩
  · filter_upwards [ha] with X h
    refine ⟨h.1, h.2.trans ?_⟩
    unfold six four
    linarith [Nat.cast_nonneg (α := ℝ) X]
  · intro ε hε
    filter_upwards [ha, uniform_rate (s := (s : ℝ)) ε hε, eventually_ge_atTop 2]
      with X h hr hX p hp
    have hu := (Small.block_bounds hX hp).2.2.le
    rw [high, four, gilliesMean_eq (s : ℝ) hX hu h.1]
    exact hr _ h

theorem exp_difference {X : ℕ} (hX : 2 ≤ X) (s : ℝ) :
    Real.exp (-rateAt s X (six X)) - Real.exp (-rateAt s X (four X)) =
      Real.exp (-s) * Real.log (3/2) / Real.log (4 * X) := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 := Real.log_pos (show 1 < 4 * (X : ℝ) by linarith)
  have h6 := Real.log_pos (show 1 < 6 * (X : ℝ) by linarith)
  have hlog : Real.log (6 * (X : ℝ)) = Real.log (3/2) + Real.log (4 * X) := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ)/2 ≠ 0) (by linarith : 4 * (X : ℝ) ≠ 0)]
    congr 1
    ring
  rw [rateAt, rateAt, four, six, div_self h4.ne', Real.log_one, sub_zero, neg_sub,
      sub_eq_add_neg _ s, Real.exp_add, Real.exp_log (div_pos h6 h4), hlog]
  field_simp
  ring

theorem two_errors (a b y : ℝ) :
    (b - a) / 2 ≤ max |y-a| |y-b| := by
  have h := le_max_left |y-a| |y-b|
  have h' := le_max_right |y-a| |y-b|
  linarith [le_abs_self (y-a), neg_le_abs (y-b)]

def voidError {X : ℕ} (s : ℝ) {w : ℕ → ℝ} (hw : Weights (block X) w) (A : ℝ) : ℝ :=
  |(weightedLaw hw (realCount A ((four X) ^ Real.exp s)) : Measure ℕ).real {0} -
    Real.exp (-rateAt s X A)|

/-- This lower bound only needs the singleton event {0} and the endpoint
choices 4X and 6X. The same weights can be chosen arbitrarily for each X. -/
theorem void_bound {X : ℕ} (hX : 2 ≤ X) (s : ℝ) {w : ℕ → ℝ} (hw : Weights (block X) w) :
    Real.exp (-s) * Real.log (3/2) / (2 * Real.log (4 * X)) ≤
      max (voidError s hw (four X)) (voidError s hw (six X)) := by
  have h46 : 4 * (X : ℝ) ≤ 6 * X := by linarith [Nat.cast_nonneg (α := ℝ) X]
  have hw' : Weights (primeBlock 1 2 1 X) w := hw
  have hh := weighted_eq hX hw' (A := six X) (Set.right_mem_Icc.mpr h46)
    ((four X) ^ Real.exp s)
  unfold voidError
  erw [hh]
  refine le_trans ?_ (two_errors _ _ _)
  rw [exp_difference hX]
  exact le_of_eq (by ring)


/-- In the linear upper-endpoint experiment, the corresponding relative
bound is sharp for two different predictions of one observed number. -/
theorem relative_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (b - a) / (b + a) ≤ max |y / a - 1| |y / b - 1| := by
  let e := max |y / a - 1| |y / b - 1|
  have h1 : y / a - 1 ≤ e := (le_abs_self _).trans (le_max_left _ _)
  have h2 : -(y / b - 1) ≤ e := (neg_le_abs _).trans (le_max_right _ _)
  have h3 := (div_le_iff₀ ha).mp (show y / a ≤ e + 1 by linarith)
  have h4 := (le_div_iff₀ hb).mp (show 1 - e ≤ y / b by linarith)
  apply (div_le_iff₀ (add_pos hb ha)).mpr
  change _ ≤ e * _
  linarith

theorem relative_best {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsLeast (Set.range fun y : ℝ => max |y / a - 1| |y / b - 1|) ((b - a) / (b + a)) := by
  have hb := ha.trans_le hab
  have hpos := add_pos hb ha
  have he := div_nonneg (sub_nonneg.mpr hab) hpos.le
  refine ⟨⟨2 * a * b / (b + a), ?_⟩, ?_⟩
  · have h1 : 2 * a * b / (b + a) / a - 1 = (b - a) / (b + a) := by
      field_simp
      ring
    have h2 : 2 * a * b / (b + a) / b - 1 = -((b - a) / (b + a)) := by
      field_simp
      ring
    dsimp only
    rw [h1, h2, abs_neg, abs_of_nonneg he, max_self]
  · rintro _ ⟨y, rfl⟩
    exact relative_pair ha hb y

open PrimeFactorWindows.Small in
theorem two_linear {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ} (hw : Weights (primeBlock 1 2 1 X) w) :
    (prediction X w (6 * X) - prediction X w (4 * X)) /
      (prediction X w (6 * X) + prediction X w (4 * X)) ≤ max
      |observation X w (4 * X) / prediction X w (4 * X) - 1|
      |observation X w (6 * X) / prediction X w (6 * X) - 1| := by
  have h46 : 4 * (X : ℝ) ≤ 6 * X := by linarith [Nat.cast_nonneg (α := ℝ) X]
  rw [observation_eq hX w le_rfl h46, observation_eq hX w h46 le_rfl]
  exact relative_pair (prediction_pos hX hw le_rfl) (prediction_pos hX hw h46) _

end PrimeFactorWindows.Polynomial
