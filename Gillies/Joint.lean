module

public import Gillies.JointGeometry
public import Gillies.JointLaw

@[expose] public section

/-!
# A joint obstruction with common endpoints in the smaller range

There are 4n disjoint intervals fixed in advance with exactly the same
positive parameter. Even after grouping, their product prediction has
total variation distance tending to one from the observed vector, uniformly
over all weights. This stronger joint test makes no assertion of failure for
a fixed number of windows.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Joint

def sample (n : ℕ) := primeBlock 1 2 1 (X n)

def record (n p : ℕ) : Word (4*n) :=
  fun i => cell (realCount (L n i) (L n (i.val + 1)) p)

def patterns (n : ℕ) := (sample n).image (record n)

theorem patterns_card (n : ℕ) : (patterns n).card ≤ X n :=
  Finset.card_image_le.trans (sample_card_le_X n)

theorem squared_bound (n : ℕ) :
    ((independent (4*n) : Measure (Word (4*n))).real (↑(patterns n))) ^ 2 ≤
      ((512:ℝ)/625)^n := by
  rw [← sum_measureReal_singleton]
  simp only [word_probability]
  refine (mass_sq_le w (patterns n)).trans ?_
  have hcard : ((patterns n).card : ℝ) ≤ (X n : ℝ) := by exact_mod_cast patterns_card n
  have hw : 0 ≤ ∑ a : Fin 3, w a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (X n : ℝ) * (2/5:ℝ)^(4*n) := mul_le_mul hcard
      (pow_le_pow_left₀ hw sum_squares _) (pow_nonneg hw _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [X, Nat.cast_pow, Nat.cast_ofNat, pow_mul, pow_mul _ 4 n, ← mul_pow]
      norm_num

def supported (n : ℕ) (μ : ProbabilityMeasure ℕ) : Prop :=
  (μ : Measure ℕ).real (↑(sample n)) = 1

def observed (n : ℕ) (μ : ProbabilityMeasure ℕ) := μ.map (record n)

theorem probability_one {n : ℕ} {μ : ProbabilityMeasure ℕ} (h : supported n μ) :
    (observed n μ : Measure (Word (4*n))).real (↑(patterns n)) = 1 := by
  change ((μ : Measure ℕ).map (record n)).real _ = _
  rw [map_measureReal_apply (measurable_of_countable _) (Finset.measurableSet _)]
  refine le_antisymm measureReal_le_one ?_
  rw [← show (μ : Measure ℕ).real (↑(sample n)) = 1 from h]
  refine measureReal_mono ?_
  intro p hp
  exact Finset.mem_image_of_mem _ hp

theorem lower_bound {n : ℕ} {μ : ProbabilityMeasure ℕ} (h : supported n μ) :
    1 - Real.sqrt (((512:ℝ)/625)^n) ≤ tv (observed n μ) (independent (4*n)) := by
  apply le_trans _ (tv_lower _ _ (↑(patterns n)))
  rw [probability_one h]
  exact sub_le_sub_left (le_trans (le_abs_self _) (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (squared_bound n))) 1

theorem weighted {μ : ℕ → ProbabilityMeasure ℕ} (h : ∀ᶠ n in atTop, supported n (μ n)) :
    Tendsto (fun n => tv (observed n (μ n)) (independent (4*n))) atTop (𝓝 1) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 512/625) (by norm_num)).sqrt
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [Real.sqrt_zero, sub_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (h.mono fun _ hn => lower_bound hn) (Eventually.of_forall fun _ => tv_upper _ _)

def uniform (n : ℕ) : ProbabilityMeasure ℕ := empiricalLaw (sample n) id

theorem uniform_supported : ∀ᶠ n in atTop, supported n (uniform n) := by
  filter_upwards [sample_growth.eventually_gt_atTop 0] with n hn
  have hp : (sample n).Nonempty := Finset.card_pos.mp hn
  have hcard : ((sample n).card : ENNReal) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hp).ne'
  rw [supported, uniform, empiricalLaw, dite_eq_left hp, measureReal_def]
  change (((Measure.uniformOfFinset (sample n)).map id) ↑(sample n)).toReal = 1
  rw [Measure.map_id]
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self hcard (ENNReal.natCast_ne_top _)]

theorem joint_failure :
    Tendsto (fun n => tv (observed n (uniform n)) (independent (4*n))) atTop (𝓝 1) :=
  weighted uniform_supported

end PrimeFactorWindows.Joint
