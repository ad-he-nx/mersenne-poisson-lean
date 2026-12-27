module

public import Gillies.Base

@[expose] public section

/-!
# Sharp obstruction for the three reported categories

The grouped count is min k 2. Total variation is the supremum of probability
errors over events. The lower bound applies to every weighted finite sample
with U + V = W ≤ 2. The extremal six-point law attains it under these
constraints alone, without any claim of arithmetic attainability.
-/

open Filter MeasureTheory ProbabilityTheory

namespace PrimeFactorWindows.Grouped
noncomputable section

/-- The first two probabilities determine the remaining cell. -/
structure Cells where
  p0 : ℝ
  p1 : ℝ

def Cells.p2 (P : Cells) : ℝ := 1 - P.p0 - P.p1
def Cells.mean (P : Cells) : ℝ := 2 - 2 * P.p0 - P.p1

def Cells.dist (P Q : Cells) : ℝ :=
  max (max |P.p0 - Q.p0| |P.p1 - Q.p1|) |P.p2 - Q.p2|

def cells (μ : ProbabilityMeasure ℕ) : Cells :=
  ⟨(μ : Measure ℕ).real {0}, (μ : Measure ℕ).real {1}⟩

def group (μ : ProbabilityMeasure ℕ) : ProbabilityMeasure ℕ :=
  μ.map (fun k => min k 2)

def model (r : NNReal) : Cells := cells (poissonMeasure r).toProbabilityMeasure

def observed (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) : Cells :=
  ⟨eventMass s w X {0}, eventMass s w X {1}⟩

theorem cells_weightedLaw {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w) (X : ℕ → ℕ) :
    cells (weightedLaw hw X) = observed s w X := by
  simp only [cells, observed, weightedLaw_real]

open scoped Classical in
private theorem grouped_event (μ : ProbabilityMeasure ℕ) (E : Set ℕ) :
    (group μ : Measure ℕ).real E =
      (if 0 ∈ E then (cells μ).p0 else 0) +
      (if 1 ∈ E then (cells μ).p1 else 0) +
      (if 2 ∈ E then (cells μ).p2 else 0) := by
  let A : Set ℕ := if 0 ∈ E then {0} else ∅
  let B : Set ℕ := if 1 ∈ E then {1} else ∅
  let C : Set ℕ := if 2 ∈ E then ({0} ∪ {1} : Set ℕ)ᶜ else ∅
  have pre : (fun k : ℕ => min k 2) ⁻¹' E = A ∪ B ∪ C := by
    ext k
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · simp [A, B, C]
    · simp [A, B, C]
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [A, B, C, h0, h1, min_eq_right hk]
  have ab : Disjoint A B := by
    dsimp [A, B]
    split_ifs <;> simp
  have abc : Disjoint (A ∪ B) C := by
    apply Set.disjoint_left.mpr
    intro k hk hc
    simp [A, B, C] at hk hc
    grind
  rw [group, measureReal_def]
  change (((μ : Measure ℕ).map (fun k => min k 2)) E).toReal = _
  rw [Measure.map_apply (measurable_of_countable _) (Set.to_countable E).measurableSet,
    pre, ← measureReal_def, measureReal_union abc (Set.to_countable C).measurableSet,
    measureReal_union ab (Set.to_countable B).measurableSet]
  have tail : (μ : Measure ℕ).real ({0} ∪ {1} : Set ℕ)ᶜ = (cells μ).p2 := by
    rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet,
      measureReal_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1)]
    dsimp [Cells.p2, cells]
    ring
  simp only [A, B, C, apply_ite (Measure.real (μ : Measure ℕ)), tail, measureReal_empty]
  rfl

private theorem dist_bounds (P Q : Cells) :
    |P.p0 - Q.p0| ≤ P.dist Q ∧ |P.p1 - Q.p1| ≤ P.dist Q ∧ |P.p2 - Q.p2| ≤ P.dist Q :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩

open scoped Classical in
private theorem event_error (P Q : Cells) (E : Set ℕ) :
    |((if 0 ∈ E then P.p0 else 0) + (if 1 ∈ E then P.p1 else 0) +
        (if 2 ∈ E then P.p2 else 0)) -
      ((if 0 ∈ E then Q.p0 else 0) + (if 1 ∈ E then Q.p1 else 0) +
        (if 2 ∈ E then Q.p2 else 0))| ≤ P.dist Q := by
  obtain ⟨h0, h1, h2⟩ := dist_bounds P Q
  obtain ⟨a, b⟩ := abs_le.mp h0
  obtain ⟨c, d⟩ := abs_le.mp h1
  obtain ⟨e, f⟩ := abs_le.mp h2
  unfold Cells.p2 at e f ⊢
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b,c,d,e,f]

/-- Every event on three categories is a singleton, its complement,
the empty set, or the universal set. -/
theorem grouped_tv (μ ν : ProbabilityMeasure ℕ) :
    totalVariation (group μ) (group ν) = (cells μ).dist (cells ν) := by
  classical
  let f := fun E : Set ℕ => |(group μ : Measure ℕ).real E - (group ν : Measure ℕ).real E|
  have hu : ∀ E, f E ≤ (cells μ).dist (cells ν) := by
    intro E
    dsimp [f]
    rw [grouped_event, grouped_event]
    exact event_error _ _ E
  change sSup (Set.range f) = _
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨E, rfl⟩
    exact hu E
  · have hb : BddAbove (Set.range f) := by
      refine ⟨(cells μ).dist (cells ν), ?_⟩
      rintro _ ⟨E, rfl⟩
      exact hu E
    have hl (k : ℕ) : f {k} ≤ sSup (Set.range f) := le_csSup hb (Set.mem_range_self _)
    refine max_le (max_le ?_ ?_) ?_
    · have h := hl 0
      simp only [f, grouped_event] at h ⊢
      simpa using h
    · have h := hl 1
      simp only [f, grouped_event] at h ⊢
      simpa using h
    · have h := hl 2
      simp only [f, grouped_event] at h ⊢
      simpa using h

def t : ℝ := Real.log (6 / 5)

/-- The exact minimax discrepancy. -/
def gap : ℝ := (1 - 5 * t) / 108

theorem gap_pos : 0 < gap := by
  unfold gap t
  linarith only [log_six_fifths_upper]

private theorem t_lower : 1 / 6 ≤ t := by
  have h := log_lower (q := (6 : ℝ) / 5) (x := 6 / 5) 1 (by norm_num) (by norm_num)
  norm_num at h
  unfold t
  linarith

theorem short_model : model (rate 5 6) = ⟨5 / 6, t * (5 / 6)⟩ := by
  simp only [model, cells, Measure.coe_toProbabilityMeasure, mass_formula (a := 5) (b := 6)
    (by decide) (by decide)]
  congr 1 <;> norm_num [t, Nat.factorial]
  ring

theorem long_model : model (rate 25 36) = ⟨(5 / 6)^2, 2 * t * (5 / 6)^2⟩ := by
  have he : Real.log ((36 : ℝ) / 25) = 2 * t := by
    calc
      _ = Real.log (((6 : ℝ) / 5)^2) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num [t]
  simp only [model, cells, Measure.coe_toProbabilityMeasure, mass_formula (a := 25) (b := 36)
    (by decide) (by decide)]
  congr 1 <;> norm_num [Nat.factorial]
  rw [he]
  ring

theorem mean_identity :
    2 * (model (rate 5 6)).mean - (model (rate 25 36)).mean = 6 * gap := by
  rw [short_model, long_model]
  dsimp [Cells.mean, gap]
  ring

theorem mean_error (P Q : Cells) : |P.mean - Q.mean| ≤ 2 * P.dist Q := by
  obtain ⟨h0, _, h2⟩ := dist_bounds P Q
  obtain ⟨a, b⟩ := abs_le.mp h0
  obtain ⟨c, d⟩ := abs_le.mp h2
  unfold Cells.p2 at c d
  unfold Cells.mean
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d]

def maxError (s : Finset ℕ) (w : ℕ → ℝ) (U V W : ℕ → ℕ) : ℝ :=
  max (max ((observed s w U).dist (model (rate 5 6)))
    ((observed s w V).dist (model (rate 5 6))))
    ((observed s w W).dist (model (rate 25 36)))

theorem universal_bound {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    {U V W : ℕ → ℕ} (hadd : ∀ p ∈ s, W p = U p + V p) (hcap : ∀ p ∈ s, W p ≤ 2) :
    gap ≤ maxError s w U V W := by
  have hmean : (observed s w W).mean = (observed s w U).mean + (observed s w V).mean := by
    have hU : ∀ p ∈ s, U p ≤ 2 := by
      intro p hp
      have ha := hadd p hp
      have hc := hcap p hp
      omega
    have hV : ∀ p ∈ s, V p ≤ 2 := by
      intro p hp
      have ha := hadd p hp
      have hc := hcap p hp
      omega
    change 2 - 2 * eventMass s w W {0} - eventMass s w W {1} =
      (2 - 2 * eventMass s w U {0} - eventMass s w U {1}) +
      (2 - 2 * eventMass s w V {0} - eventMass s w V {1})
    rw [← cap_average hw hcap, ← cap_average hw hU, ← cap_average hw hV]
    exact average_add hadd
  have hu : (observed s w U).dist (model (rate 5 6)) ≤ maxError s w U V W :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hv : (observed s w V).dist (model (rate 5 6)) ≤ maxError s w U V W :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hz : (observed s w W).dist (model (rate 25 36)) ≤ maxError s w U V W :=
    le_max_right _ _
  have a := (abs_le.mp (mean_error (observed s w U) (model (rate 5 6)))).1
  have b := (abs_le.mp (mean_error (observed s w V) (model (rate 5 6)))).1
  have c := (abs_le.mp (mean_error (observed s w W) (model (rate 25 36)))).2
  linarith only [hmean, hu, hv, hz, a, b, c, mean_identity]

def leftCount (m : ℕ) := countAt (endpoint 25 m) (endpoint 30 m)
def rightCount (m : ℕ) := countAt (endpoint 30 m) (endpoint 36 m)
def fullCount (m : ℕ) := countAt (endpoint 25 m) (endpoint 36 m)

theorem block_bound {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    gap ≤ maxError (primeBlock 72 75 1 m) w (leftCount m) (rightCount m) (fullCount m) := by
  have hAC : endpoint 25 m ≤ endpoint 30 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hCB : endpoint 30 m ≤ endpoint 36 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : ¬ (endpoint 30 m).Prime := by
    have hdiv : 2 ∣ endpoint 30 m := dvd_pow_self 2 (by omega : 30 * m ≠ 0)
    have hfour : 4 ≤ endpoint 30 m :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 30 * m by omega)
    intro hp
    have h := (Nat.dvd_prime hp).mp hdiv
    omega
  exact universal_bound hw (fun p _ => split_count (p := p) hAC hCB hC)
    (fun p hp => second_cap hm hp le_rfl)

/-- Theorem 2 for the actual count laws, with arbitrary prime-exponent weights. -/
theorem grouped_separation {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    gap ≤ max (max
      (totalVariation (group (weightedLaw hw (leftCount m)))
        (group (poissonMeasure (rate 25 30)).toProbabilityMeasure))
      (totalVariation (group (weightedLaw hw (rightCount m)))
        (group (poissonMeasure (rate 30 36)).toProbabilityMeasure)))
      (totalVariation (group (weightedLaw hw (fullCount m)))
        (group (poissonMeasure (rate 25 36)).toProbabilityMeasure)) := by
  simp only [grouped_tv, cells_weightedLaw, adjacent_rates.1, adjacent_rates.2]
  exact block_bound hm hw

/-! ## Exact sharpness under the abstract constraints -/

/-- Rows 0 to 5 are respectively (0,0), (1,1), (1,0), (0,1), (2,0), (0,2). -/
def tableU : ℕ → ℕ
  | 1 | 2 => 1
  | 4 => 2
  | _ => 0

def tableV : ℕ → ℕ
  | 1 | 3 => 1
  | 5 => 2
  | _ => 0

def tableW (i : ℕ) := tableU i + tableV i

def tableWeight : ℕ → ℝ
  | 0 => (5 / 6)^2 - gap
  | 1 => t * (5 / 6 - (5 / 6)^2)
  | 2 | 3 => t * (5 / 6)^2
  | 4 | 5 => 1 - (1 + t) * (5 / 6) - gap
  | _ => 0

private theorem t_upper : t ≤ 49 / 268 := log_six_fifths_upper

theorem table_weights : Weights (Finset.range 6) tableWeight := by
  constructor
  · intro i hi
    have hu := Finset.mem_range.mp hi
    interval_cases i <;> simp only [tableWeight, gap] <;> linarith only [t_lower, t_upper]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, tableWeight, gap]
    ring

theorem table_cap : ∀ i ∈ Finset.range 6, tableW i ≤ 2 := by
  intro i hi
  have hu := Finset.mem_range.mp hi
  interval_cases i <;> decide

private theorem table_marginals :
    observed (Finset.range 6) tableWeight tableU = ⟨5 / 6 + gap, t * (5 / 6)⟩ ∧
    observed (Finset.range 6) tableWeight tableV = ⟨5 / 6 + gap, t * (5 / 6)⟩ ∧
    observed (Finset.range 6) tableWeight tableW = ⟨(5 / 6)^2 - gap, 2 * t * (5 / 6)^2⟩ := by
  simp [observed, eventMass, Finset.sum_range_succ, tableWeight, tableW, tableU, tableV, gap]
  repeat' first | constructor | ring

private theorem dist_shift (a b c : ℝ) :
    (Cells.mk (a + c) b).dist ⟨a,b⟩ = |c| := by
  have h : 1 - (a + c) - b - (1 - a - b) = -c := by ring
  simp [Cells.dist, Cells.p2, h, abs_nonneg]

theorem table_errors :
    (observed (Finset.range 6) tableWeight tableU).dist (model (rate 5 6)) = gap ∧
    (observed (Finset.range 6) tableWeight tableV).dist (model (rate 5 6)) = gap ∧
    (observed (Finset.range 6) tableWeight tableW).dist (model (rate 25 36)) = gap := by
  obtain ⟨hu, hv, hw⟩ := table_marginals
  rw [hu, hv, hw, short_model, long_model, sub_eq_add_neg, dist_shift, dist_shift,
    abs_neg, abs_of_pos gap_pos]
  exact ⟨rfl, rfl, rfl⟩

/-- The gap is attained and is a lower bound over *all* finite weighted
experiments with nonnegative integral counts and U + V = W ≤ 2. -/
theorem sharp_bound :
    IsLeast {d : ℝ | ∃ (s : Finset ℕ) (w : ℕ → ℝ) (U V W : ℕ → ℕ),
      Weights s w ∧ (∀ p ∈ s, W p = U p + V p) ∧ (∀ p ∈ s, W p ≤ 2) ∧
      maxError s w U V W = d} gap := by
  constructor
  · refine ⟨Finset.range 6, tableWeight, tableU, tableV, tableW, table_weights,
      fun _ _ => rfl, table_cap, ?_⟩
    obtain ⟨hu, hv, hw⟩ := table_errors
    rw [maxError, hu, hv, hw, max_self, max_self]
  · rintro _ ⟨s,w,U,V,W,hw,hadd,hcap,rfl⟩
    exact universal_bound hw hadd hcap

/-! ## Pearson's statistic on uniform prime samples -/

/-- Pearson's statistic for a sample of size N. -/
def pearson (N : ℕ) (P Q : Cells) : ℝ :=
  N * ((P.p0 - Q.p0)^2 / Q.p0 + (P.p1 - Q.p1)^2 / Q.p1 + (P.p2 - Q.p2)^2 / Q.p2)

def Cells.Positive (Q : Cells) : Prop := 0 < Q.p0 ∧ 0 < Q.p1 ∧ 0 < Q.p2

private theorem positive_short : (model (rate 5 6)).Positive := by
  rw [short_model]
  dsimp [Cells.Positive, Cells.p2]
  constructor
  · norm_num
  constructor <;> linarith only [t_lower, t_upper]

private theorem positive_long : (model (rate 25 36)).Positive := by
  rw [long_model]
  dsimp [Cells.Positive, Cells.p2]
  constructor
  · norm_num
  constructor <;> linarith only [t_lower, t_upper]

private theorem dist_le_l1 (P Q : Cells) :
    2 * P.dist Q ≤ |P.p0 - Q.p0| + |P.p1 - Q.p1| + |P.p2 - Q.p2| := by
  have tri (x y z : ℝ) (h : x + y + z = 0) : |x| ≤ |y| + |z| := by
    rw [show x = -(y + z) by linarith, abs_neg]
    exact abs_add_le _ _
  have hx := tri (P.p0 - Q.p0) (P.p1 - Q.p1) (P.p2 - Q.p2) (by unfold Cells.p2; ring)
  have hy := tri (P.p1 - Q.p1) (P.p2 - Q.p2) (P.p0 - Q.p0) (by unfold Cells.p2; ring)
  have hz := tri (P.p2 - Q.p2) (P.p0 - Q.p0) (P.p1 - Q.p1) (by unfold Cells.p2; ring)
  rw [Cells.dist, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem cell_square (x u : ℝ) {q : ℝ} (hq : 0 < q) :
    2 * u * |x| - u^2 * q ≤ x^2 / q := by
  rw [le_div_iff₀ hq]
  have h := sq_nonneg (|x| - u * q)
  rw [sub_sq, sq_abs] at h
  linarith only [h]

theorem pearson_lower (N : ℕ) (P Q : Cells) (hq : Q.Positive) :
    (N : ℝ) * (4 * P.dist Q ^ 2) ≤ pearson N P Q := by
  have hn := (abs_nonneg _).trans (dist_bounds P Q).1
  have h := mul_le_mul_of_nonneg_left (dist_le_l1 P Q)
    (show 0 ≤ 4 * P.dist Q by positivity)
  have a := cell_square (P.p0 - Q.p0) (2 * P.dist Q) hq.1
  have b := cell_square (P.p1 - Q.p1) (2 * P.dist Q) hq.2.1
  have c := cell_square (P.p2 - Q.p2) (2 * P.dist Q) hq.2.2
  have e : (2 * P.dist Q)^2 * Q.p0 + (2 * P.dist Q)^2 * Q.p1 +
      (2 * P.dist Q)^2 * Q.p2 = (2 * P.dist Q)^2 := by
    unfold Cells.p2
    ring
  unfold pearson
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  linarith only [a,b,c,e,h]

def proportions (s : Finset ℕ) (X : ℕ → ℕ) : Cells :=
  ⟨((s.filter fun p => X p = 0).card : ℝ) / s.card,
    ((s.filter fun p => X p = 1).card : ℝ) / s.card⟩

private theorem uniform_observed (s : Finset ℕ) (X : ℕ → ℕ) :
    observed s (fun _ => (s.card : ℝ)⁻¹) X = proportions s X := by
  have h (k : ℕ) : eventMass s (fun _ => (s.card : ℝ)⁻¹) X {k} =
      ((s.filter fun p => X p = k).card : ℝ) / s.card := by
    classical
    simp only [eventMass, Set.mem_singleton_iff, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [observed, h, h]
  rfl

def maxPearson (m : ℕ) : ℝ :=
  let s := primeBlock 72 75 1 m
  max (max (pearson s.card (proportions s (leftCount m)) (model (rate 5 6)))
    (pearson s.card (proportions s (rightCount m)) (model (rate 5 6))))
    (pearson s.card (proportions s (fullCount m)) (model (rate 25 36)))

theorem maxPearson_bound {m : ℕ} (hm : 0 < m) (hs : (primeBlock 72 75 1 m).Nonempty) :
    ((primeBlock 72 75 1 m).card : ℝ) * (4 * gap^2) ≤ maxPearson m := by
  let s := primeBlock 72 75 1 m
  have hw : Weights s (fun _ => (s.card : ℝ)⁻¹) := by
    have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    constructor
    · intros
      positivity
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]
  have h := block_bound hm hw
  change gap ≤ maxError s (fun _ => (s.card : ℝ)⁻¹) (leftCount m) (rightCount m) (fullCount m) at h
  simp only [maxError, uniform_observed, le_max_iff] at h
  have step {P Q : Cells} (hq : Q.Positive) (hd : gap ≤ P.dist Q) :
      (s.card : ℝ) * (4 * gap^2) ≤ pearson s.card P Q := by
    apply le_trans _ (pearson_lower _ _ _ hq)
    have hg := gap_pos.le
    gcongr
  dsimp only [maxPearson]
  rcases h with (hl | hr) | hf
  · exact (step positive_short hl).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (step positive_short hr).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (step positive_long hf).trans (le_max_right _ _)

/-- The maximum of the three Pearson statistics diverges as m grows. -/
theorem pearson_diverges : Tendsto maxPearson atTop atTop := by
  have hc := block_card_tendsto (c := 72) (d := 75) (offset := 1)
    (by decide) (by decide) (by decide)
  have hreal : Tendsto (fun m => ((primeBlock 72 75 1 m).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc
  have hpos : 0 < 4 * gap ^ 2 := by
    have := gap_pos
    positivity
  apply tendsto_atTop_mono' atTop _ (hreal.atTop_mul_const hpos)
  filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.1 hc) 1] with m hm hcard
  exact maxPearson_bound hm (Finset.card_pos.mp hcard)

end
end PrimeFactorWindows.Grouped
