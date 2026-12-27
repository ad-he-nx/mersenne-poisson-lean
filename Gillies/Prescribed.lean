module

public import Gillies.Polynomial
public import Gillies.FloorTail
public import Gillies.Modes

@[expose] public section

/-! For the prescribed window [X²,X⁴] in the closing question, the
product bound diverges. No conclusion about convergence of the actual
void probability is assumed or drawn here. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Polynomial

theorem product_growth {A : ℕ → ℝ} (ha : ∀ᶠ X in atTop, 1 < A X)
    (hl : Tendsto (fun X => Real.log (A X) / (X : ℝ)) atTop (𝓝 0)) (k : ℕ) :
    ∀ᶠ X in atTop, ∀ p ∈ block X, k ≤ ⌊Real.log (mersenne p) / Real.log (A X)⌋₊ := by
  have ht := power_bound (by positivity : 0 < 1 / ((k : ℝ) + 1))
    (ha.mono fun _ h => zero_lt_one.trans h) hl
  filter_upwards [ht, ha, eventually_ge_atTop 2] with X hb hX hx p hp
  have hm : 0 < (mersenne p : ℝ) := by
    exact_mod_cast mersenne_pos.mpr (Small.block_bounds hx hp).1.pos
  have h := Real.log_lt_log (zero_lt_one.trans hX) (hb p hp)
  rw [Real.log_rpow hm, one_div, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)] at h
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos hX)]
  linarith [Real.log_pos hX]

theorem common_product_growth {A : ℕ → ℝ} (ha : ∀ᶠ X in atTop, 1 < A X)
    (hl : Tendsto (fun X => Real.log (A X) / (X : ℝ)) atTop (𝓝 0)) :
    Tendsto (Blocks.commonFloor 1 2 A) atTop atTop := by
  have hn : Tendsto (fun X => (block X).card) atTop atTop :=
    block_card_tendsto (by decide) (by decide) (by decide)
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [product_growth ha hl k, hn.eventually_gt_atTop 0] with X hX h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp h
  rw [Blocks.commonFloor, Blocks.dyadic]
  exact (hX p hp).trans (Finset.le_sup (f := fun q =>
    ⌊Real.log (mersenne q) / Real.log (A X)⌋₊) hp)

theorem tail_limit (P : ProbabilityMeasure ℕ) :
    Tendsto (fun k => (P : Measure ℕ).real (Set.Ici k)) atTop (𝓝 0) := by
  have ht := (Modes.series P).tendsto_sum_nat
  have hh := ht.const_sub 1
  rw [sub_self] at hh
  apply hh.congr
  intro n
  have he : Set.Ici n = (↑(Finset.range n) : Set ℕ)ᶜ := by
    ext i
    simp
  rw [he,probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
    sum_measureReal_singleton]

theorem excluded_tail_vanishes {A : ℕ → ℝ} (ha : ∀ᶠ X in atTop, 1 < A X)
    (hl : Tendsto (fun X => Real.log (A X) / (X : ℝ)) atTop (𝓝 0)) (s : NNReal) :
    Tendsto (Blocks.excludedTail 1 2 s A) atTop (𝓝 0) := by
  have hh : Tendsto (fun X => Blocks.commonFloor 1 2 A X + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (common_product_growth ha hl)
  exact (tail_limit (poissonMeasure s).toProbabilityMeasure).comp hh

/-- All the stated facts about the prescribed window, including the
Poisson prediction of one half and the growth of the product bound. -/
theorem prescribed_square :
    let s := (Real.log 2).toNNReal
    FullAdmissible block (fun X => (X : ℝ)^2) (fun X => (X : ℝ)^4) s ∧
    Tendsto (fun X : ℕ => Real.log ((X : ℝ)^4) / X) atTop (𝓝 0) ∧
    (∀ᶠ X in atTop, ∀ p ∈ block X,
      gilliesMean p ((X : ℝ)^2) ((X : ℝ)^4) = Real.log 2) ∧
    (poissonMeasure s).real {0} = 1/2 ∧
    (∀ k : ℕ, ∀ᶠ X in atTop, ∀ p ∈ block X,
      k ≤ ⌊Real.log (mersenne p) / Real.log ((X : ℝ)^2)⌋₊) ∧
    Tendsto (Blocks.commonFloor 1 2 square) atTop atTop ∧
    Tendsto (Blocks.excludedTail 1 2 s square) atTop (𝓝 0) := by
  let s := (Real.log 2).toNNReal
  have hs : 0 < s := Real.toNNReal_pos.mpr (Real.log_pos one_lt_two)
  have he : (s : ℝ) = Real.log 2 := Real.coe_toNNReal _ (Real.log_pos one_lt_two).le
  have hh : high s square = fun X : ℕ => (X : ℝ)^4 := by
    funext X
    rw [high,square,he,Real.exp_log (by norm_num),Real.rpow_two,← pow_mul]
  have hB := sublinear s square_bounds
  rw [hh] at hB
  have hA : Tendsto (fun X => Real.log (square X) / (X : ℝ)) atTop (𝓝 0) := by
    simpa [high] using sublinear 0 square_bounds
  have ha : ∀ᶠ X in atTop, 1 < square X := by
    filter_upwards [square_bounds,eventually_ge_atTop 1] with X hX hx
    have hu : (1:ℝ) ≤ X := by exact_mod_cast hx
    linarith [hX.1]
  refine ⟨hh ▸ square_valid hs, hB, ?_, ?_, product_growth ha hA,
    common_product_growth ha hA, excluded_tail_vanishes ha hA s⟩
  · have hm := square_exact s
    rw [hh,he] at hm
    exact hm
  · change (poissonMeasure s).real {0} = 1/2
    rw [poissonMeasure_real_singleton,he,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num

end PrimeFactorWindows.Polynomial
