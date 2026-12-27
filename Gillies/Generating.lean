module

public import Gillies.Base

@[expose] public section

/-!
# Uniqueness of finite-dimensional probability generating functions

A bounded nonnegative weight can be included while extracting one coefficient.
After removing the constant term, dividing by t gives the shifted series. Its
values stay between zero and one for 0 < t ≤ 1, so the two constant terms
must agree. Repeating this in every coordinate recovers all singleton masses.
-/

open MeasureTheory

namespace PrimeFactorWindows.Cloud

noncomputable section

/-- The contribution left at degree n after removing the first k coefficients
and dividing by t^k, with its polynomial value at zero. -/
private def shiftedPower (k n : ℕ) (t : ℝ) : ℝ :=
  if k ≤ n then t ^ (n - k) else 0

private theorem shiftedPower_bounds (k n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shiftedPower k n t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shiftedPower
  split
  · exact ⟨pow_nonneg ht.1 _, pow_le_one₀ ht.1 ht.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem shiftedPower_step (k n : ℕ) (t : ℝ) :
    shiftedPower k n t = (if n = k then 1 else 0) + t * shiftedPower (k+1) n t := by
  rcases lt_trichotomy n k with h | h | h
  · simp [shiftedPower, h.ne, h.not_ge, show ¬k+1 ≤ n by omega]
  · subst n
    simp [shiftedPower]
  · simp only [shiftedPower, ite_eq_left h.le, ite_eq_left (show k+1 ≤ n from h), ite_eq_right h.ne',
      zero_add]
    rw [show n-k = (n-(k+1))+1 by omega, pow_succ']

section Coefficients

variable {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

private theorem bounded_integrable (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) : Integrable g μ := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]
    exact (hg x).2

private def remainder (μ : Measure α) (N : α → ℕ) (f : α → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, shiftedPower k (N x) t * f x ∂μ

private theorem remainder_bounds (μ : Measure α) [IsProbabilityMeasure μ]
    (N : α → ℕ) {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    remainder μ N f k t ∈ Set.Icc (0 : ℝ) 1 := by
  have hb (x : α) : shiftedPower k (N x) t * f x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (shiftedPower_bounds k _ ht).1 (hf x).1,
      (mul_le_of_le_one_left (hf x).1 (shiftedPower_bounds k _ ht).2).trans (hf x).2⟩
  refine ⟨integral_nonneg (fun x => (hb x).1), ?_⟩
  have hi := integral_mono (bounded_integrable μ hb) (integrable_const (1 : ℝ))
    (fun x => (hb x).2)
  rw [integral_const, probReal_univ, one_smul] at hi
  exact hi

private theorem remainder_step (μ : Measure α) [IsProbabilityMeasure μ]
    (N : α → ℕ) {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    remainder μ N f k t = (∫ x, (if N x = k then 1 else 0) * f x ∂μ) +
      t * remainder μ N f (k+1) t := by
  have hi : Integrable (fun x => (if N x = k then 1 else 0) * f x) μ := by
    apply bounded_integrable
    intro x
    split
    · simpa using hf x
    · simp
  have hj : Integrable (fun x => shiftedPower (k+1) (N x) t * f x) μ := by
    apply bounded_integrable
    intro x
    exact ⟨mul_nonneg (shiftedPower_bounds _ _ ht).1 (hf x).1,
      (mul_le_of_le_one_left (hf x).1 (shiftedPower_bounds _ _ ht).2).trans (hf x).2⟩
  unfold remainder
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul t)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [shiftedPower_step k, add_mul, mul_assoc]

/-- Two constant terms agreeing up to a bounded remainder times t for every
positive t ≤ 1 must coincide. -/
private theorem constant_eq {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Ioc (0 : ℝ) 1, u t ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, v t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, a + t * u t = b + t * v t) : a = b := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  let t := min (|a-b| / 2) 1
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩
  have hu' := hu t ht
  have hv' := hv t ht
  have he : |a-b| ≤ t := by
    have e := h t ht
    have h₁ := mul_nonneg ht.1.le hu'.1
    have h₂ := mul_nonneg ht.1.le hv'.1
    have h₃ := mul_le_of_le_one_right ht.1.le hu'.2
    have h₄ := mul_le_of_le_one_right ht.1.le hv'.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (half_lt_self hp).not_ge (he.trans (min_le_left _ _))

/-- Extract a coefficient with the same bounded additional factor on each side.
Only equality on positive t ≤ 1 is needed. -/
private theorem coefficient_eq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N : α → ℕ) {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∫ x, t ^ N x * f x ∂μ) = ∫ x, t ^ N x * f x ∂ν) (k : ℕ) :
    (∫ x, (if N x = k then 1 else 0) * f x ∂μ) =
      ∫ x, (if N x = k then 1 else 0) * f x ∂ν := by
  have step (j : ℕ)
      (hj : ∀ t ∈ Set.Ioc (0 : ℝ) 1, remainder μ N f j t = remainder ν N f j t) :
      (∫ x, (if N x = j then 1 else 0) * f x ∂μ) =
        ∫ x, (if N x = j then 1 else 0) * f x ∂ν := by
    apply constant_eq (u := remainder μ N f (j+1)) (v := remainder ν N f (j+1))
    · exact fun _ ht => remainder_bounds μ N hf _ ⟨ht.1.le, ht.2⟩
    · exact fun _ ht => remainder_bounds ν N hf _ ⟨ht.1.le, ht.2⟩
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [← remainder_step μ N hf j ht', ← remainder_step ν N hf j ht']
    exact hj t ht
  apply step
  induction k with
  | zero =>
    intro t ht
    simpa only [remainder, shiftedPower, Nat.zero_le, ite_true, Nat.sub_zero] using h t ht
  | succ k ih =>
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have he := ih t ht
    rw [remainder_step μ N hf k ht', remainder_step ν N hf k ht', step k ih] at he
    exact mul_left_cancel₀ ht.1.ne' (add_left_cancel he)

end Coefficients

section Coordinates

variable {ι : Type} [DecidableEq ι]

/-- On the coordinates in S use atom indicators. Retain the generating
function variable at every remaining coordinate. -/
private def factor (S : Finset ι) (v : ι → ℕ) (z : ι → ℝ) (x : ι → ℕ) (i : ι) : ℝ :=
  if i ∈ S then (if x i = v i then 1 else 0) else z i ^ x i

private theorem factor_bounds (S : Finset ι) (v : ι → ℕ) {z : ι → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (x : ι → ℕ) (i : ι) :
    factor S v z x i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold factor
  split
  · split <;> simp
  · exact ⟨pow_nonneg (hz i).1 _, pow_le_one₀ (hz i).1 (hz i).2⟩

variable [Fintype ι]

private theorem split_variable {S : Finset ι} {i : ι} (hi : i ∉ S)
    (v : ι → ℕ) (z : ι → ℝ) (x : ι → ℕ) (t : ℝ) :
    (∏ j, factor S v (Function.update z i t) x j) =
      t ^ x i * ∏ j ∈ Finset.univ.erase i, factor S v z x j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [factor, hi]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [factor, Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem split_indicator (S : Finset ι) (i : ι)
    (v : ι → ℕ) (z : ι → ℝ) (x : ι → ℕ) :
    (∏ j, factor (insert i S) v z x j) =
      (if x i = v i then 1 else 0) * ∏ j ∈ Finset.univ.erase i, factor S v z x j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [factor]
  apply Finset.prod_congr rfl
  intro j hj
  simp [factor, (Finset.mem_erase.mp hj).1]

private theorem partial_eq (μ ν : Measure (ι → ℕ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, ∏ i, z i ^ x i ∂μ) = ∫ x, ∏ i, z i ^ x i ∂ν)
    (v : ι → ℕ) (S : Finset ι) :
    ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, ∏ i, factor S v z x i ∂μ) = ∫ x, ∏ i, factor S v z x i ∂ν := by
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    simpa [factor] using h z hz
  | @insert i S hi ih =>
    intro z hz
    let f := fun x : ι → ℕ => ∏ j ∈ Finset.univ.erase i, factor S v z x j
    have hf (x : ι → ℕ) : f x ∈ Set.Icc (0 : ℝ) 1 := by
      have hb := factor_bounds S v hz x
      exact ⟨Finset.prod_nonneg (fun j _ => (hb j).1),
        Finset.prod_le_one₀ (fun j _ => (hb j).1) (fun j _ => (hb j).2)⟩
    simp_rw [split_indicator S i]
    apply coefficient_eq μ ν (fun x => x i) hf _ (v i)
    intro t ht
    have hz' : ∀ j, Function.update z i t j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨ht.1.le, ht.2⟩
      · rw [Function.update_of_ne hj]
        exact hz j
    have H := ih _ hz'
    simp_rw [split_variable hi] at H
    exact H

private theorem product_indicator (v : ι → ℕ) (z : ι → ℝ) :
    (fun x => ∏ i, factor Finset.univ v z x i) =
      ({v} : Set (ι → ℕ)).indicator (1 : (ι → ℕ) → ℝ) := by
  funext x
  simp only [factor, Finset.mem_univ, ite_true, Finset.prod_boole, Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, forall_const, funext_iff]

end Coordinates

/-- On any finite set of coordinates, equality of probability generating
functions throughout the real unit cube determines the whole joint law. -/
theorem pgf_unique {ι : Type} [Fintype ι] (μ ν : Measure (ι → ℕ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ z : ι → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, ∏ i, z i ^ x i ∂μ) = ∫ x, ∏ i, z i ^ x i ∂ν) : μ = ν := by
  classical
  apply Measure.ext_of_singleton
  intro v
  have H := partial_eq μ ν h v Finset.univ (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  rw [product_indicator v, integral_indicator_one (measurableSet_singleton v),
    integral_indicator_one (measurableSet_singleton v)] at H
  exact (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top ν _)).mp H

end
end PrimeFactorWindows.Cloud
