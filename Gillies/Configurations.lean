module

public import Gillies.Suspension
public import Gillies.Budget
public import Gillies.GroupedTarget

@[expose] public section

/-!
Truncate the logarithmic process at a deterministic finite horizon, send
time t to β exp(-t), and check the budget and closed-interval observations.
-/
open MeasureTheory
noncomputable section
namespace PrimeFactorWindows.Suspension
open Palm Cutoff

def value (β : ℝ) (y : State) (i : ℕ) := β * Real.exp (-time y i)

theorem value_strict {β : ℝ} (hb : 0 < β) {y : State} (hy : y ∈ region) :
    StrictAnti (value β y) := fun _ _ h => mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (neg_lt_neg (time_strict hy.1 h))) hb

theorem value_le {β : ℝ} (hb : 0 < β) {y : State} (hy : y ∈ region) (i : ℕ) :
    value β y i ≤ β := by
  have ht := hy.2.1.trans ((time_strict hy.1).monotone (Nat.zero_le i))
  exact mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem rot_id (y : State) (i : ℕ) : rot (next^[i] y).1 = rot^[i] (rot y.1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem value_rec {y : State} (hy : y ∈ region) (β : ℝ) (i : ℕ) :
    value β y (i+1) = value β y i * (rot^[i] (rot y.1)).1 := by
  rw [value, value, time_succ, neg_add, Real.exp_add, ← rot_id, gap, neg_neg,
    Real.exp_log (next_good hy.1 i).rot'.1, mul_assoc]

theorem value_sum {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3)
    {y : State} (hy : y ∈ region) (N : ℕ) :
    ∑ i ∈ Finset.range N, value β y i ≤ 1 := by
  exact Budget.budget_of_rec (z := rot y.1) hy.1.rot' (value_rec hy β)
    (by unfold value; positivity) ((value_le hb hy 0).trans hu) N

def horizon (l β : ℝ) := 3 * (⌈Real.log (β/l)⌉₊ + 1)

def indices (l β : ℝ) (y : State) := (Finset.range (horizon l β)).filter
  (fun i => l ≤ value β y i)

theorem value_iff {β a : ℝ} (hb : 0 < β) (ha : 0 < a) (y : State) (i : ℕ) :
    a ≤ value β y i ↔ time y i ≤ Real.log (β / a) := by
  rw [value, ← Real.log_le_log_iff ha (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_exp, Real.log_div hb.ne' ha.ne']
  constructor <;> intro <;> linarith

theorem in_range {l β : ℝ} (hl : 0 < l) (hb : 0 < β) {y : State} (hy : y ∈ region)
    (i : ℕ) (hi : l ≤ value β y i) : i < horizon l β := by
  by_contra! h
  have hu := (value_iff hb hl y i).mp hi
  have hh := time_bound hy.1 (⌈Real.log (β/l)⌉₊ + 1)
  have hlo := hh.trans ((time_strict hy.1).monotone h)
  rw [Nat.cast_add, Nat.cast_one] at hlo
  linarith [hy.2.1, Nat.le_ceil (Real.log (β/l))]


open scoped Classical

def selected (l β : ℝ) (y : State) : Finset ℝ :=
  if y ∈ region then (indices l β y).image (value β y) else ∅

theorem selected_budget (l : ℝ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) (y : State) :
    ∑ x ∈ selected l β y, x ≤ 1 := by
  by_cases hy : y ∈ region
  · rw [selected, ite_eq_left hy, Finset.sum_image (value_strict hb hy).injective.injOn]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by unfold value; positivity)).trans (value_sum hb hu hy _)
  · simp [selected, hy]

def config (l : ℝ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) (y : State) : Config l β where
  points := selected l β y
  window := by
    intro x hx
    by_cases hy : y ∈ region
    · rw [selected, ite_eq_left hy] at hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(Finset.mem_filter.mp hi).2, value_le hb hy i⟩
    · simp [selected, hy] at hx
  budget := selected_budget l hb hu y

def hits (l β a b : ℝ) (y : State) := (Finset.range (horizon l β)).filter
  (fun i => l ≤ value β y i ∧ a ≤ value β y i ∧ value β y i ≤ b)

theorem read_hits (l : ℝ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) (a b : ℝ) (y : State) :
    read a b (config l hb hu y) = if y ∈ region then (hits l β a b y).card else 0 := by
  by_cases hy : y ∈ region
  · change ((selected l β y).filter _).card = _
    rw [selected, ite_eq_left hy, Finset.filter_image, Finset.card_image_of_injective _
      (value_strict hb hy).injective, ite_eq_left hy, hits, indices, Finset.filter_filter]
  · simp [Cutoff.read, config, selected, hy]

theorem measurable_value (β : ℝ) (i : ℕ) : Measurable fun y => value β y i := by
  have hn : Measurable next := by unfold next gap rot; fun_prop
  have hi := hn.iterate i
  unfold value time
  fun_prop

theorem measurable_config (l : ℝ) {β : ℝ} (hb : 0 < β) (hu : β ≤ 1 / 3) :
    Measurable (config l hb hu) := by
  rw [measurable_iff_comap_le, configMeasurable, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  apply Measurable.of_eval
  intro xy
  simp only [Function.comp_apply, read_hits, hits, Finset.card_filter]
  apply Measurable.ite measurable_region _ measurable_const
  apply Finset.measurable_fun_sum
  intro i _
  have hi := measurable_value β i
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_const hi).inter
    ((measurableSet_le measurable_const hi).inter (measurableSet_le hi measurable_const))


theorem mem_hits {l β a b : ℝ} (hl : 0 < l) (ha : l ≤ a) (hab : a < b) (hb : b ≤ β)
    {y : State} (hy : y ∈ region) (i : ℕ) :
    i ∈ hits l β a b y ↔
      Real.log (β / b) ≤ time y i ∧ time y i ≤ Real.log (β / b) + Real.log (b / a) := by
  have ha0 := hl.trans_le ha
  have hb0 := ha0.trans hab
  have hu := hb0.trans_le hb
  have h : value β y i ≤ b ↔ Real.log (β / b) ≤ time y i := by
    rw [value, ← Real.log_le_log_iff (by positivity) hb0, Real.log_mul hu.ne' (by positivity),
      Real.log_exp, Real.log_div hu.ne' hb0.ne']
    constructor <;> intro <;> linarith
  have he : Real.log (β / b) + Real.log (b / a) = Real.log (β / a) := by
    rw [Real.log_div hu.ne' hb0.ne', Real.log_div hb0.ne' ha0.ne', Real.log_div hu.ne' ha0.ne']
    ring
  rw [hits, Finset.mem_filter, Finset.mem_range, he, ← h, ← value_iff hu ha0]
  exact ⟨fun h => ⟨h.2.2.2, h.2.2.1⟩,
    fun h => ⟨in_range hl hu hy i (ha.trans h.2), ha.trans h.2, h.2, h.1⟩⟩

/-- At the first point after t, decide both grouped events by looking at
that point and the subsequent gap, including both closed endpoints. -/
theorem first_two {y : State} (hy : y ∈ region) {t L : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hn : arrive t n y ∈ region) {D : Finset ℕ}
    (hD : ∀ i, i ∈ D ↔ t ≤ time y i ∧ time y i ≤ t + L) :
    (D.card = 0 ↔ L < (arrive t n y).2) ∧
    (2 ≤ D.card ↔ (arrive t n y).2 + gap (rot (arrive t n y).1) ≤ L) := by
  obtain ⟨hn1, hn2⟩ := (arrival_iff ht hy n).mp hn
  have hmon := (time_strict hy.1).monotone
  have hmin (i : ℕ) (hi : i ∈ D) : n ≤ i :=
    le_of_not_gt fun h => ((hD i).mp hi).1.not_gt (hn2 i h)
  change (D.card = 0 ↔ L < time y n + -t) ∧
    (2 ≤ D.card ↔ time y n + -t + gap (rot (next^[n] y).1) ≤ L)
  constructor
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      by_contra! h'
      exact h n ((hD n).mpr ⟨hn1, by linarith⟩)
    · intro h i hi
      linarith [((hD i).mp hi).2, hmon (hmin i hi)]
  · have hh := time_succ y n
    change 1 < D.card ↔ _
    rw [Finset.one_lt_card]
    constructor
    · rintro ⟨i,hi,j,hj,hij⟩
      have hni := hmin i hi
      have hnj := hmin j hj
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hmon (show n+1 ≤ j by omega), ((hD _).mp hj).2]
      · linarith [hmon (show n+1 ≤ i by omega), ((hD _).mp hi).2]
    · intro h
      have hh' : time y (n+1) ≤ t + L := by linarith
      have hm := hmon (Nat.le_succ n)
      exact ⟨n,(hD _).mpr ⟨hn1, hm.trans hh'⟩, n+1, (hD _).mpr ⟨hn1.trans hm, hh'⟩, by omega⟩

end PrimeFactorWindows.Suspension
