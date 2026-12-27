module

public import Gillies.PalmBase

@[expose] public section

/-! # A deterministic budget for a periodic sequence of ratios

Successive first coordinates of the quarter-turn of (u,v) cycle through
u, v, 1-u, 1-v. We bound all finite sums of prefix products, including
the empty product. Multiplication by a starting size at most 1/3 therefore
produces a sequence with total mass at most one.
-/

namespace PrimeFactorWindows.Budget

noncomputable section

def partialSum (z : ℝ × ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (∏ j ∈ Finset.range i, (Palm.rot^[j] z).1)

theorem partialSum_zero (z : ℝ × ℝ) : partialSum z 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ (z : ℝ × ℝ) (N : ℕ) :
    partialSum z (N + 1) = 1 + z.1 * partialSum (Palm.rot z) N := by
  unfold partialSum
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_range_succ',
    Function.iterate_succ_apply, Function.iterate_zero_apply, ← Finset.sum_mul]
  ring

theorem partialSum_four (z : ℝ × ℝ) (N : ℕ) :
    partialSum z (N + 4) =
      1 + z.1 * (1 + z.2 * (1 + (1 - z.1) * (1 + (1 - z.2) * partialSum z N))) := by
  rw [partialSum_succ, partialSum_succ, partialSum_succ, partialSum_succ]
  simp [Palm.rot]

/-- The gap to three is a sum of three nonnegative terms. -/
theorem four_bound {u v s : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hs : s ≤ 3) : 1 + u * (1 + v * (1 + (1 - u) * (1 + (1 - v) * s))) ≤ 3 := by
  have ha := sub_nonneg.mpr hu'
  have hb := sub_nonneg.mpr hv'
  have hc := sub_nonneg.mpr hs
  rw [← sub_nonneg]
  calc
    0 ≤ (1-u) * (2 * (1-u) + u*v) + u * (1-v) * (u + 3 * (1-u) * (1-v)) +
        u * v * (1-u) * (1-v) * (3-s) := by positivity
    _ = _ := by ring

/-- The closed-square version includes limiting configurations on the boundary. -/
theorem budget_closed {z : ℝ × ℝ}
    (hz : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) (N : ℕ) : partialSum z N ≤ 3 := by
  obtain ⟨hu, hu', hv, hv'⟩ := hz
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < 4
    · interval_cases N <;>
        simp only [partialSum_succ, partialSum_zero, Palm.rot, mul_zero, add_zero, mul_one]
        <;> nlinarith
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
      rw [partialSum_four]
      exact four_bound hu hu' hv hv' (ih M (by omega))

theorem budget {z : ℝ × ℝ} (hz : 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, (∏ j ∈ Finset.range i, (Palm.rot^[j] z).1) ≤ 3 :=
  budget_closed (z := z) ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩ N

theorem prefix_product {z : ℝ × ℝ} {x : ℕ → ℝ}
    (hx : ∀ i, x (i + 1) = x i * (Palm.rot^[i] z).1) (i : ℕ) :
    x i = x 0 * ∏ j ∈ Finset.range i, (Palm.rot^[j] z).1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [hx i, ih, Finset.prod_range_succ, mul_assoc]

theorem budget_of_rec {z : ℝ × ℝ} (hz : 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1)
    {x : ℕ → ℝ} (hx : ∀ i, x (i + 1) = x i * (Palm.rot^[i] z).1)
    (h0 : 0 ≤ x 0) (hthird : x 0 ≤ 1 / 3) (N : ℕ) :
    ∑ i ∈ Finset.range N, x i ≤ 1 := by
  calc
    _ = x 0 * ∑ i ∈ Finset.range N, (∏ j ∈ Finset.range i, (Palm.rot^[j] z).1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => prefix_product hx i
    _ ≤ x 0 * 3 := mul_le_mul_of_nonneg_left (budget hz N) h0
    _ ≤ 1 := by linarith

end

end PrimeFactorWindows.Budget
