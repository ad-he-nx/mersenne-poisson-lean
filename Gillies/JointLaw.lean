module

public import Gillies.JointBound

@[expose] public section

/-!
The predicted joint law for independent Poisson windows of rate log 2,
after recording only 0, 1, and at least 2. Independence is an extra
hypothesis here. It plays no role in the single-window disproof.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Joint

abbrev Word (d : ℕ) := Fin d → Fin 3

def cell (j : ℕ) : Fin 3 := ⟨min j 2, by omega⟩

def s : NNReal := ⟨Real.log 2, (Real.log_pos one_lt_two).le⟩

def marginal : ProbabilityMeasure (Fin 3) := (poissonMeasure s).toProbabilityMeasure.map cell

def w (i : Fin 3) : ℝ := (marginal : Measure (Fin 3)).real {i}

def independent (d : ℕ) : ProbabilityMeasure (Word d) :=
  (Measure.pi (fun _ : Fin d => (marginal : Measure (Fin 3)))).toProbabilityMeasure

theorem first_atom (i : Fin 3) (hi : i.val < 2) :
    w i = (poissonMeasure s).real {i.val} := by
  change ((poissonMeasure s).map cell).real {i} = _
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext j
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, cell]
  omega

theorem w_zero : w 0 = 1/2 := by
  rw [first_atom 0 (by decide), poissonMeasure_real_singleton, Real.exp_neg]
  rw [show (s : ℝ) = Real.log 2 from rfl, Real.exp_log (by norm_num)]
  norm_num

theorem w_one : w 1 = Real.log 2 / 2 := by
  rw [first_atom 1 (by decide), poissonMeasure_real_singleton, Real.exp_neg]
  rw [show (s : ℝ) = Real.log 2 from rfl, Real.exp_log (by norm_num)]
  norm_num
  ring

theorem w_two : w 2 = (1 - Real.log 2) / 2 := by
  have he : ∑ i : Fin 3, w i = 1 := by
    unfold w
    rw [sum_measureReal_singleton]
    simp
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at he
  change w 0 + (w 1 + w 2) = 1 at he
  linarith [w_zero, w_one]

theorem sum_squares : (∑ i : Fin 3, w i ^ 2) ≤ 2/5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change w 0 ^ 2 + (w 1 ^ 2 + w 2 ^ 2) ≤ _
  rw [w_zero, w_one, w_two]
  have hlo : (69 : ℝ)/100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

theorem word_probability {d : ℕ} (v : Word d) :
    (independent d : Measure (Word d)).real {v} = mass w v := by
  simp only [independent, measureReal_def, Measure.coe_toProbabilityMeasure,
    Measure.pi_singleton, ENNReal.toReal_prod, mass, w]

def tv {d : ℕ} (P Q : ProbabilityMeasure (Word d)) : ℝ :=
  sSup (Set.range fun E : Set (Word d) => |(P : Measure _).real E - (Q : Measure _).real E|)

theorem distance_at_most_one {d : ℕ} (P Q : ProbabilityMeasure (Word d)) (E : Set (Word d)) :
    |(P : Measure _).real E - (Q : Measure _).real E| ≤ 1 := by
  have hp0 : 0 ≤ (P : Measure _).real E := measureReal_nonneg
  have hp1 : (P : Measure _).real E ≤ 1 := measureReal_le_one
  have hq0 : 0 ≤ (Q : Measure _).real E := measureReal_nonneg
  have hq1 : (Q : Measure _).real E ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_upper {d : ℕ} (P Q : ProbabilityMeasure (Word d)) : tv P Q ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E,rfl⟩
  exact distance_at_most_one _ _ _

theorem tv_lower {d : ℕ} (P Q : ProbabilityMeasure (Word d)) (E : Set (Word d)) :
    (P : Measure _).real E - (Q : Measure _).real E ≤ tv P Q := by
  refine (le_abs_self _).trans (le_csSup ?_ (Set.mem_range_self E))
  use 1
  rintro _ ⟨F,rfl⟩
  exact distance_at_most_one _ _ _

end PrimeFactorWindows.Joint

