module

public import Gillies.Laws

@[expose] public section

/-!
# A fixed event witnessing failure of an error bound

An event in ℕ is encoded by a point of the Cantor space ℕ → Bool. A
discrepancy on singleton events escaping to infinity forces failure of the
same asymptotic error bound for a dense Gδ set of fixed events.
-/

open Filter MeasureTheory
open scoped Topology

namespace PrimeFactorWindows.FixedEvent

noncomputable section

def event (x : ℕ → Bool) : Set ℕ := {n | x n = true}

def mass (P : ProbabilityMeasure ℕ) (x : ℕ → Bool) : ℝ :=
  (P : Measure ℕ).real (event x)

theorem mass_series (P : ProbabilityMeasure ℕ) (x : ℕ → Bool) :
    mass P x = ∑' n, if x n = true then (P : Measure ℕ).real {n} else 0 := by
  rw [mass, measureReal_def, ← Measure.tsum_indicator_apply_singleton _
    (event x) (Set.to_countable _).measurableSet, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro n
    by_cases h : x n = true <;> simp [event, h, measureReal_def]
  · intro n
    classical
    rw [Set.indicator_apply]
    split <;> finiteness

theorem mass_continuous (P : ProbabilityMeasure ℕ) : Continuous (mass P) := by
  have hs : Summable (fun n : ℕ => (P : Measure ℕ).real {n}) := by
    have H := (P : Measure ℕ).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at H
    exact ENNReal.summable_toReal (f := fun n => (P : Measure ℕ) {n}) (by rw [H]; simp)
  rw [funext (mass_series P)]
  refine continuous_tsum ?_ hs ?_
  · intro n
    have hc : Continuous (fun b : Bool => if b = true then (P : Measure ℕ).real {n} else 0) :=
      continuous_of_discreteTopology
    exact hc.comp (continuous_apply n)
  · intro n x
    split
    · exact (Real.norm_of_nonneg measureReal_nonneg).le
    · rw [norm_zero]
      exact measureReal_nonneg

theorem mass_update (P : ProbabilityMeasure ℕ) (x : ℕ → Bool) (k : ℕ) :
    mass P (Function.update x k true) =
      mass P (Function.update x k false) + (P : Measure ℕ).real {k} := by
  have he : event (Function.update x k true) = event (Function.update x k false) ∪ {k} := by
    ext i
    by_cases hi : i = k
    · simp [event, hi]
    · simp [event, hi]
  have hd : Disjoint (event (Function.update x k false)) {k} := by simp [event]
  unfold mass
  rw [he, measureReal_union hd (measurableSet_singleton k)]

/-- Toggling one coordinate changes the signed event error by precisely
the signed error on the corresponding singleton. -/
theorem toggle (P Q : ProbabilityMeasure ℕ) (x : ℕ → Bool) (k : ℕ) {t : ℝ}
    (ht : 2 * t < |(P : Measure ℕ).real {k} - (Q : Measure ℕ).real {k}|) :
    ∃ b : Bool, t < |mass P (Function.update x k b) - mass Q (Function.update x k b)| := by
  by_contra! h
  have hf := abs_le.mp (h false)
  have hc := h true
  rw [mass_update P, mass_update Q] at hc
  obtain ⟨hl, hh⟩ := abs_le.mp hc
  apply not_le_of_gt ht
  exact abs_le.mpr ⟨by linarith [hf.2], by linarith [hf.1]⟩

def trial (μ : ℕ → ProbabilityMeasure ℕ) (ν : ProbabilityMeasure ℕ) (e : ℕ → ℝ)
    (n : ℕ) : Set (ℕ → Bool) :=
  ⋃ X : ℕ, ⋃ _ : n ≤ X, {x | n * |e X| < |mass (μ X) x - mass ν x|}

theorem trial_open (μ : ℕ → ProbabilityMeasure ℕ) (ν : ProbabilityMeasure ℕ)
    (e : ℕ → ℝ) (n : ℕ) : IsOpen (trial μ ν e n) :=
  isOpen_iUnion fun X => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const ((mass_continuous (μ X)).sub (mass_continuous ν)).abs

theorem trial_dense {μ : ℕ → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ}
    {e : ℕ → ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hgap : ∀ C : ℝ, ∃ᶠ X in atTop,
      C * |e X| < |(μ X : Measure ℕ).real {k X} - (ν : Measure ℕ).real {k X}|)
    (n : ℕ) : Dense (trial μ ν e n) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨X, ⟨hX, hI⟩, h⟩ := frequently_iff.mp (hgap (2 * n))
    ((eventually_ge_atTop n).and (hk.eventually_gt_atTop (I.sup id)))
  have hn : ∀ i ∈ I, i ≠ k X := fun i hi =>
    ne_of_lt ((Finset.le_sup (f := id) hi).trans_lt hI)
  rw [mul_assoc] at h
  obtain ⟨b, hb⟩ := toggle (μ X) ν x (k X) h
  refine ⟨Function.update x (k X) b, hsub ?_, Set.mem_iUnion.mpr ⟨X, Set.mem_iUnion.mpr ⟨hX, hb⟩⟩⟩
  intro i hi
  rw [Function.update_of_ne (hn i hi)]
  exact (hV i hi).2

def witnesses (μ : ℕ → ProbabilityMeasure ℕ) (ν : ProbabilityMeasure ℕ) (e : ℕ → ℝ) :
    Set (ℕ → Bool) :=
  {x | ∀ C : ℝ, ∃ᶠ X in atTop, C * |e X| < |mass (μ X) x - mass ν x|}

theorem witnesses_eq (μ : ℕ → ProbabilityMeasure ℕ) (ν : ProbabilityMeasure ℕ)
    (e : ℕ → ℝ) : witnesses μ ν e = ⋂ n, trial μ ν e n := by
  ext x
  simp only [witnesses, Set.mem_ofPred, Set.mem_iInter, trial, Set.mem_iUnion, frequently_atTop]
  constructor
  · intro h n
    obtain ⟨X, hX, hx⟩ := h n n
    exact ⟨X, hX, hx⟩
  · intro h C m
    obtain ⟨a, ha⟩ := exists_nat_ge C
    obtain ⟨X, hX, hx⟩ := h (max a m)
    have hC : C ≤ (max a m : ℕ) := ha.trans (Nat.cast_le.mpr (le_max_left a m))
    exact ⟨X, (le_max_right a m).trans hX,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) hx⟩

/-- Only frequent discrepancies on escaping coordinates are needed. -/
theorem dense_Gδ_of_gap {μ : ℕ → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ}
    {e : ℕ → ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hgap : ∀ C : ℝ, ∃ᶠ X in atTop,
      C * |e X| < |(μ X : Measure ℕ).real {k X} - (ν : Measure ℕ).real {k X}|) :
    Dense (witnesses μ ν e) ∧ IsGδ (witnesses μ ν e) := by
  rw [witnesses_eq]
  exact ⟨dense_iInter_of_isOpen_nat (trial_open μ ν e) (trial_dense hk hgap),
    IsGδ.iInter_of_isOpen (trial_open μ ν e)⟩

/-- The missing singleton criterion gives a dense Gδ set of fixed events. -/
theorem dense_Gδ {μ : ℕ → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ}
    {e : ℕ → ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hzero : ∀ᶠ X in atTop, (μ X : Measure ℕ).real {k X} = 0)
    (hrate : ∀ C : ℝ, ∀ᶠ X in atTop, C * |e X| < (ν : Measure ℕ).real {k X}) :
    Dense (witnesses μ ν e) ∧ IsGδ (witnesses μ ν e) := by
  apply dense_Gδ_of_gap hk
  intro C
  apply Eventually.frequently
  filter_upwards [hzero, hrate C] with X hz h
  rw [hz, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
  exact h

/-- One fixed event defeats every constant multiplier of the proposed rate. -/
theorem fixed_event {μ : ℕ → ProbabilityMeasure ℕ} {ν : ProbabilityMeasure ℕ}
    {e : ℕ → ℝ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hzero : ∀ᶠ X in atTop, (μ X : Measure ℕ).real {k X} = 0)
    (hrate : ∀ C : ℝ, ∀ᶠ X in atTop, C * |e X| < (ν : Measure ℕ).real {k X}) :
    ∃ E : Set ℕ, ∀ C : ℝ, ∃ᶠ X in atTop, C * |e X| <
      |(μ X : Measure ℕ).real E - (ν : Measure ℕ).real E| := by
  obtain ⟨x, hx⟩ := (dense_Gδ hk hzero hrate).1.nonempty
  exact ⟨event x, hx⟩

/-- A single event can be chosen simultaneously for countably many
sequences of observed laws, targets, escaping indices, and proposed rates. -/
theorem simultaneous {ι : Type*} [Countable ι]
    {μ : ι → ℕ → ProbabilityMeasure ℕ} {ν : ι → ProbabilityMeasure ℕ}
    {e : ι → ℕ → ℝ} {k : ι → ℕ → ℕ} (hk : ∀ i, Tendsto (k i) atTop atTop)
    (hzero : ∀ i, ∀ᶠ X in atTop, (μ i X : Measure ℕ).real {k i X} = 0)
    (hrate : ∀ i, ∀ C : ℝ, ∀ᶠ X in atTop, C * |e i X| < (ν i : Measure ℕ).real {k i X}) :
    ∃ E : Set ℕ, ∀ i, ∀ C : ℝ, ∃ᶠ X in atTop, C * |e i X| <
      |(μ i X : Measure ℕ).real E - (ν i : Measure ℕ).real E| := by
  have H := fun i => dense_Gδ (hk i) (hzero i) (hrate i)
  have hd : Dense (⋂ i, witnesses (μ i) (ν i) (e i)) :=
    dense_iInter_of_Gδ (fun i => (H i).2) (fun i => (H i).1)
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨event x, fun i => Set.mem_iInter.mp hx i⟩

end
end PrimeFactorWindows.FixedEvent
