module

public import Gillies.PalmBase

@[expose] public section

/-!
A stationary sequence of points in logarithmic coordinates. The state
(z,w) records the current gap and the residual time to the next point.
The fundamental region has 0 ≤ w < gap z. The base transformation is
a quarter-turn of the unit square. Three successive gaps have sum ≥ 1,
which gives a deterministic finite truncation on any bounded interval.
-/

open Filter MeasureTheory
noncomputable section
namespace PrimeFactorWindows.Suspension
open Palm

abbrev Base := ℝ × ℝ
abbrev State := Base × ℝ

def Good (x : Base) : Prop := 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 ∧ x.2 < 1

def rev (x : Base) : Base := (1-x.2, x.1)

theorem Good.rot' {x : Base} (hx : Good x) : Good (rot x) := by
  exact ⟨hx.2.2.1, hx.2.2.2, sub_pos.mpr hx.2.1, sub_lt_self _ hx.1⟩

theorem Good.rev' {x : Base} (hx : Good x) : Good (rev x) := by
  exact ⟨sub_pos.mpr hx.2.2.2, sub_lt_self _ hx.2.2.1, hx.1, hx.2.1⟩

theorem Good.pos {x : Base} (hx : Good x) : 0 < gap x :=
  neg_pos.mpr (Real.log_neg hx.1 hx.2.1)

theorem Good.pair {x : Base} (hx : Good x) : 1 ≤ gap x + gap (rot (rot x)) := by
  change 1 ≤ -Real.log x.1 + -Real.log (1-x.1)
  linarith [Real.log_le_sub_one_of_pos hx.1, Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2.1)]

def region : Set State := {y | Good y.1 ∧ 0 ≤ y.2 ∧ y.2 < gap y.1}

def next (y : State) : State := (rot y.1, y.2 + gap (rot y.1))

def prev (y : State) : State := (rev y.1, y.2 - gap y.1)

def translate (a : ℝ) (y : State) : State := (y.1, y.2 + a)

theorem prev_next : Function.LeftInverse prev next := by
  rintro ⟨⟨u,v⟩,w⟩
  simp [next, prev, rot, rev]

theorem next_prev : Function.LeftInverse next prev := by
  rintro ⟨⟨u,v⟩,w⟩
  simp [next, prev, rot, rev]

theorem next_good {y : State} (hy : Good y.1) (n : ℕ) : Good (next^[n] y).1 := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.rot'

theorem prev_good {y : State} (hy : Good y.1) (n : ℕ) : Good (prev^[n] y).1 := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.rev'


def time (y : State) (n : ℕ) : ℝ := (next^[n] y).2

@[simp] theorem time_zero (y : State) : time y 0 = y.2 := rfl
theorem time_succ (y : State) (n : ℕ) :
    time y (n+1) = time y n + gap (rot (next^[n] y).1) := by
  rw [time, Function.iterate_succ_apply']
  rfl

theorem time_strict {y : State} (hy : Good y.1) : StrictMono (time y) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [time_succ]
  exact lt_add_of_pos_right _ (next_good hy n).rot'.pos

theorem time_three {y : State} (hy : Good y.1) : y.2 + 1 ≤ (next^[3] y).2 := by
  change y.2 + 1 ≤ y.2 + gap (rot y.1) + gap (rot (rot y.1)) + gap (rot (rot (rot y.1)))
  linarith [hy.rot'.pair, hy.rot'.rot'.pos]

theorem prev_three {y : State} (hy : Good y.1) : (prev^[3] y).2 + 1 ≤ y.2 := by
  have ht := time_three (y := prev^[3] y) (prev_good hy 3)
  rwa [next_prev.iterate 3 y] at ht

theorem time_bound {y : State} (hy : Good y.1) (k : ℕ) :
    y.2 + (k : ℝ) ≤ time y (3*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (3*k) 3, time, Function.iterate_add_apply, Nat.cast_succ]
    have h := time_three (y := next^[3*k] y) (next_good hy _)
    unfold time at ih
    linarith

theorem prev_bound {y : State} (hy : Good y.1) (k : ℕ) :
    (prev^[3*k] y).2 + (k : ℝ) ≤ y.2 := by
  have ht := time_bound (y := prev^[3*k] y) (prev_good hy _) k
  rwa [time, next_prev.iterate (3*k) y] at ht


def arrive (t : ℝ) (n : ℕ) (y : State) := translate (-t) (next^[n] y)

def origin (t : ℝ) (n : ℕ) (y : State) := prev^[n] (translate t y)

theorem origin_arrive (t : ℝ) (n : ℕ) (y : State) : origin t n (arrive t n y) = y := by
  have he (x : State) : translate t (translate (-t) x) = x := by simp [translate]
  rw [origin, arrive, he]
  exact prev_next.iterate n y

theorem arrive_origin (t : ℝ) (n : ℕ) (y : State) : arrive t n (origin t n y) = y := by
  rw [arrive, origin, next_prev.iterate n (translate t y)]
  simp [translate]

theorem arrival_iff {t : ℝ} (ht : 0 ≤ t) {y : State} (hy : y ∈ region) (n : ℕ) :
    arrive t n y ∈ region ↔ t ≤ time y n ∧ ∀ m < n, time y m < t := by
  have hg := next_good hy.1 n
  change Good (next^[n] y).1 ∧ 0 ≤ time y n + -t ∧
    time y n + -t < gap (next^[n] y).1 ↔ _
  rw [and_iff_right hg, ← sub_eq_add_neg, sub_nonneg]
  apply and_congr_right
  intro _
  cases n with
  | zero =>
    simp only [time_zero, Function.iterate_zero_apply, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, iff_true]
    linarith [hy.2.2]
  | succ n =>
    rw [time_succ, Function.iterate_succ_apply']
    change time y n + gap (rot (next^[n] y).1) - t < gap (rot (next^[n] y).1) ↔ _
    exact ⟨fun h m hm => ((time_strict hy.1).monotone (Nat.le_of_lt_succ hm)).trans_lt
      (by linarith), fun h => by linarith [h n (Nat.lt_succ_self n)]⟩

theorem arrival_exists {t : ℝ} (ht : 0 ≤ t) {y : State} (hy : y ∈ region) :
    ∃ n : ℕ, arrive t n y ∈ region := by
  have he : ∃ n, t ≤ time y n := by
    obtain ⟨k,hk⟩ := exists_nat_ge t
    exact ⟨3*k, hk.trans ((le_add_of_nonneg_left hy.2.1).trans (time_bound hy.1 k))⟩
  exact ⟨Nat.find he, (arrival_iff ht hy _).mpr
    ⟨Nat.find_spec he, fun _ hm => lt_of_not_ge (Nat.find_min he hm)⟩⟩

theorem arrival_unique {t : ℝ} (ht : 0 ≤ t) {y : State} (hy : y ∈ region) {m n : ℕ}
    (hm : arrive t m y ∈ region) (hn : arrive t n y ∈ region) : m = n := by
  obtain ⟨ha,hb⟩ := (arrival_iff ht hy m).mp hm
  obtain ⟨hc,hd⟩ := (arrival_iff ht hy n).mp hn
  exact le_antisymm (le_of_not_gt fun h => hc.not_gt (hb _ h))
    (le_of_not_gt fun h => ha.not_gt (hd _ h))


theorem origin_iff {t : ℝ} {y : State} (hy : y ∈ region) (n : ℕ) :
    origin t n y ∈ region ↔ 0 ≤ (origin t n y).2 ∧ (origin t (n+1) y).2 < 0 := by
  have hg := prev_good (y := translate t y) hy.1 n
  change Good (origin t n y).1 ∧ 0 ≤ (origin t n y).2 ∧
    (origin t n y).2 < gap (origin t n y).1 ↔ _
  rw [and_iff_right (show Good (origin t n y).1 from hg)]
  have he : origin t (n+1) y = prev (origin t n y) := Function.iterate_succ_apply' _ _ _
  rw [he, prev, sub_neg]

theorem origin_exists {t : ℝ} (ht : 0 ≤ t) {y : State} (hy : y ∈ region) :
    ∃ n : ℕ, origin t n y ∈ region := by
  have he : ∃ n : ℕ, (origin t n y).2 < 0 := by
    obtain ⟨k,hk⟩ := exists_nat_gt (translate t y).2
    have hh := prev_bound (y := translate t y) hy.1 k
    exact ⟨3*k, by unfold origin; linarith⟩
  have hs := Nat.find_spec he
  cases hN : Nat.find he with
  | zero =>
    rw [hN] at hs
    exact False.elim (hs.not_ge (show 0 ≤ y.2 + t from add_nonneg hy.2.1 ht))
  | succ n =>
    refine ⟨n, (origin_iff hy n).mpr ⟨?_, by rwa [hN] at hs⟩⟩
    exact le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))

theorem origin_unique {t : ℝ} {y : State} (hy : y ∈ region) {m n : ℕ}
    (hm : origin t m y ∈ region) (hn : origin t n y ∈ region) : m = n := by
  have ha : StrictAnti (fun i => (origin t i y).2) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have hg := prev_good (y := translate t y) hy.1 i
    unfold origin
    rw [Function.iterate_succ_apply']
    exact sub_lt_self _ hg.pos
  obtain ⟨hm0,hm1⟩ := (origin_iff hy m).mp hm
  obtain ⟨hn0,hn1⟩ := (origin_iff hy n).mp hn
  exact le_antisymm (le_of_not_gt fun h => hm0.not_gt ((ha.antitone h).trans_lt hn1))
    (le_of_not_gt fun h => hn0.not_gt ((ha.antitone h).trans_lt hm1))

def ambient := square.prod (volume : Measure ℝ)

theorem measurable_region : MeasurableSet region := by
  unfold region Good gap
  measurability

theorem measurable_origin (t : ℝ) (n : ℕ) : Measurable (origin t n) := by
  have hp : Measurable prev := by unfold prev rev gap; fun_prop
  exact (hp.iterate _).comp (show Measurable (translate t) by unfold translate; fun_prop)

theorem preserves (hr : MeasurePreserving rot square square) (t : ℝ) (n : ℕ) :
    MeasurePreserving (arrive t n) ambient ambient := by
  have hn : MeasurePreserving next ambient ambient := by
    exact hr.skew_product (g := fun z w => w + gap (rot z))
      (by unfold Function.uncurry gap rot; fun_prop)
      (ae_of_all _ fun z => (measurePreserving_add_right volume _).map_eq)
  have ha : MeasurePreserving (translate (-t)) ambient ambient := by
    exact (MeasurePreserving.id square).skew_product (g := fun _ w => w + -t)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun _ => (measurePreserving_add_right volume _).map_eq)
  exact ha.comp (hn.iterate n)


/-- Translating the observation time by t and selecting the first subsequent
point preserves the residual-time distribution. The proof partitions both
source and target into countably many disjoint pieces. On each piece the
map is an iterate of a skew translation. -/
theorem stationary (hr : MeasurePreserving rot square square) {t : ℝ} (ht : 0 ≤ t)
    {H : Set State} (hH : MeasurableSet H) (hsub : H ⊆ region) :
    ambient {y | y ∈ region ∧ ∃ n : ℕ, arrive t n y ∈ H} = ambient H := by
  let S := fun n => region ∩ (arrive t n ⁻¹' H)
  let T := fun n => H ∩ (origin t n ⁻¹' region)
  have hs : ∀ n, MeasurableSet (S n) := fun n =>
    measurable_region.inter (hH.preimage (preserves hr t n).measurable)
  have hu : ∀ n, MeasurableSet (T n) := fun n =>
    hH.inter (measurable_region.preimage (measurable_origin t n))
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro m n hne
    exact Set.disjoint_left.mpr fun _ hm hn =>
      hne (arrival_unique ht hm.1 (hsub hm.2) (hsub hn.2))
  have hd' : Pairwise (Function.onFun Disjoint T) := by
    intro m n hne
    exact Set.disjoint_left.mpr fun _ hm hn =>
      hne (origin_unique (hsub hm.1) hm.2 hn.2)
  have h1 : {y | y ∈ region ∧ ∃ n : ℕ, arrive t n y ∈ H} = ⋃ n, S n := by
    ext y
    simp [S, Set.mem_iUnion]
  have h2 : H = ⋃ n, T n := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,h⟩ := origin_exists ht (hsub hy)
      exact Set.mem_iUnion.mpr ⟨n,hy,h⟩
    · intro hy
      obtain ⟨_,h⟩ := Set.mem_iUnion.mp hy
      exact h.1
  have he (n : ℕ) : ambient (S n) = ambient (T n) := by
    have hh : S n = arrive t n ⁻¹' T n := by
      ext y
      simp only [S, T, Set.mem_inter_iff, Set.mem_preimage, origin_arrive, and_comm]
    rw [hh]
    exact (preserves hr t n).measure_preimage (hu n).nullMeasurableSet
  calc
    _ = ∑' n, ambient (S n) := by rw [h1, measure_iUnion hd hs]
    _ = ∑' n, ambient (T n) := tsum_congr he
    _ = ambient H := (measure_iUnion hd' hu).symm.trans (congrArg ambient h2.symm)

end PrimeFactorWindows.Suspension
