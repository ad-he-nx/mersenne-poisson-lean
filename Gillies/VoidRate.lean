module

public import Gillies.Void

@[expose] public section

/-!
# Uniform windows and the zero-count rate in Theorem 6

The target at each endpoint is its own finite-scale Poisson law. The two
zero-count errors already obstruct a uniform little-o estimate. Their lower
bound uses the exact logarithmic rate, including its factor of one half.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Polynomial

open Minimax

private theorem four_le_six (X : ℕ) : four X ≤ six X := by
  unfold four six
  linarith [Nat.cast_nonneg (α := ℝ) X]

theorem strip_positive {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X in atTop, ∀ A ∈ Set.Icc (four X) (six X), 0 < rateAt s X A := by
  filter_upwards [uniform_rate (s := s) s hs] with X h A hA
  linarith [(abs_lt.mp (h A hA)).1]

/-- Simultaneous quantifiers for all real lower endpoints, with the upper
endpoint fixed throughout the block. The ratio exceeds any prescribed R. -/
theorem strip_uniform {s : NNReal} (hs : 0 < s) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ A ∈ Set.Icc (four X) (six X), ∀ p ∈ block X,
      p.Prime ∧ 1 < A ∧ 2 * (p : ℝ) < A ∧ A < high s four X ∧
        high s four X < Real.sqrt (mersenne p) ∧ R < high s four X / A ∧
        gilliesMean p A (high s four X) = rateAt s X A ∧
        0 < rateAt s X A ∧ |rateAt s X A - (s : ℝ)| < ε := by
  have h := (strip_valid (A := six) hs
    (Eventually.of_forall fun X => Set.right_mem_Icc.mpr (four_le_six X))).1
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  filter_upwards [eventually_ge_atTop 2, h.windows, h.ratio_grows.eventually_gt_atTop R,
    strip_positive hs', uniform_rate (s := (s : ℝ)) ε hε] with X hX hw hr hv hu A hA p hp
  have hpx := (Small.block_bounds hX hp).2.2
  have hp' : (p : ℝ) < 2 * X := by exact_mod_cast hpx
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 : 4 * (X : ℝ) ≤ A := hA.1
  have ha : 1 < A := by linarith
  obtain ⟨hprime, _, hab, hb⟩ := hw p hp
  have hb' := zero_lt_one.trans (ha.trans (hA.2.trans_lt hab))
  exact ⟨hprime, ha, by linarith, hA.2.trans_lt hab, hb,
    hr.trans_le (div_le_div_of_nonneg_left hb'.le (zero_lt_one.trans ha) hA.2),
    gilliesMean_eq (s : ℝ) hX hpx.le h4, hv A hA, hu A hA⟩

/-- Zero probability at the actual finite-scale rate. -/
theorem void_ratio {s A : ℝ} {X : ℕ} (hX : 2 ≤ X) (hA : four X ≤ A)
    (hr : 0 ≤ rateAt s X A) :
    (law (rateAt s X A) : Measure ℕ).real {0} =
      Real.log A / Real.log ((four X) ^ Real.exp s) := by
  have h4 : 1 < four X := by unfold four; exact_mod_cast (show 1 < 4 * X by omega)
  have hlo := Real.log_pos h4
  have hhi := Real.log_pos (h4.trans_le hA)
  rw [law_atom 0 hr, mass, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    Real.log_rpow (zero_lt_one.trans h4), rateAt, neg_sub, Real.exp_sub]
  change Real.exp (Real.log (Real.log A / Real.log (four X))) / _ = _
  rw [Real.exp_log (div_pos hhi hlo)]
  ring

/-- Error measured by the singleton event in the two probability laws. -/
def voidEventError {X : ℕ} (s : ℝ) {w : ℕ → ℝ} (hw : Weights (block X) w) (A : ℝ) : ℝ :=
  |(weightedLaw hw (realCount A ((four X) ^ Real.exp s)) : Measure ℕ).real {0} -
    (law (rateAt s X A) : Measure ℕ).real {0}|

theorem voidEventError_eq {X : ℕ} {s A : ℝ} {w : ℕ → ℝ} (hw : Weights (block X) w)
    (hr : 0 ≤ rateAt s X A) : voidEventError s hw A = voidError s hw A := by
  simp only [voidEventError, voidError, law_atom 0 hr, mass, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one]

/-- The displayed zero-event bound, uniformly over the common weights. -/
theorem void_event_bound {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X in atTop, ∀ (w : ℕ → ℝ) (hw : Weights (block X) w),
      Real.exp (-s) * Real.log (3/2) / (2 * Real.log (4 * X)) ≤
        max (voidEventError s hw (four X)) (voidEventError s hw (six X)) := by
  filter_upwards [eventually_ge_atTop 2, strip_positive hs] with X hX hp w hw
  rw [voidEventError_eq hw (hp _ (Set.left_mem_Icc.mpr (four_le_six X))).le,
    voidEventError_eq hw (hp _ (Set.right_mem_Icc.mpr (four_le_six X))).le]
  exact void_bound hX s hw

private theorem rescaled_log {d : ℝ} (hd : 0 < d) :
    Tendsto (fun X : ℕ => Real.log X / Real.log (d * X)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := Real.log d)).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' := (ht.add_const 1).inv₀ (by norm_num)
  rw [zero_add, inv_one] at ht'
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  change (Real.log d / Real.log X + 1)⁻¹ = _
  rw [Real.log_mul hd.ne' (zero_lt_one.trans hx).ne',
    ← div_add_same (Real.log_pos hx).ne', inv_div]

theorem void_constant_limit (s : ℝ) :
    Tendsto (fun X : ℕ =>
      Real.log X * (Real.exp (-s) * Real.log (3/2) / (2 * Real.log (4 * X)))) atTop
      (𝓝 (Real.exp (-s) * Real.log (3/2) / 2)) := by
  have ht := (rescaled_log (by norm_num : (0 : ℝ) < 4)).const_mul
    (Real.exp (-s) * Real.log (3/2) / 2)
  rw [mul_one] at ht
  exact ht.congr' (Eventually.of_forall fun X => by ring)

theorem void_scaled_lower {s : ℝ} (hs : 0 < s) {c : ℝ}
    (hc : c < Real.exp (-s) * Real.log (3/2) / 2) :
    ∀ᶠ X in atTop, ∀ (w : ℕ → ℝ) (hw : Weights (block X) w),
      c < Real.log X * max (voidEventError s hw (four X)) (voidEventError s hw (six X)) := by
  filter_upwards [eventually_ge_atTop 2, void_event_bound hs,
    (void_constant_limit s).eventually_const_lt hc] with X hX h h' w hw
  exact h'.trans_le (mul_le_mul_of_nonneg_left (h w hw)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))

/-- Even a bound on the two zero errors for some choice of weights at
each scale cannot be little-o of 1/log X. -/
theorem no_faster_void_error {s : ℝ} (hs : 0 < s) {error : ℕ → ℝ}
    (h : ∀ᶠ X in atTop, ∃ (w : ℕ → ℝ) (hw : Weights (block X) w),
      max (voidEventError s hw (four X)) (voidEventError s hw (six X)) ≤ error X) :
    ¬ Asymptotics.IsLittleO atTop error (fun X : ℕ => 1 / Real.log X) := by
  intro he
  have hne : ∀ᶠ X : ℕ in atTop, 1 / Real.log X = 0 → error X = 0 := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hl := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
    exact fun hz => ((one_div_pos.mpr hl).ne' hz).elim
  have ht := (Asymptotics.isLittleO_iff_tendsto' hne).mp he
  have hup : Real.exp (-s) * Real.log (3/2) / 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto (void_constant_limit s) ht
    filter_upwards [eventually_ge_atTop 2, h, void_event_bound hs] with X hX he' hb
    obtain ⟨w, hw, hwe⟩ := he'
    rw [one_div, div_inv_eq_mul, mul_comm (error X)]
    exact mul_le_mul_of_nonneg_left ((hb w hw).trans hwe)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 3/2)
  exact hup.not_gt (by positivity)

/-- The endpoint mixture also attains the best possible error if only the
zero event is observed. The upper bound holds for every rate in the strip. -/
theorem void_optimal {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop,
      let r := Real.exp (-s) * Real.log (3/2) / (2 * Real.log (4 * X))
      let P := mix (law (s - delta X)) (law s)
      (∀ Q : ProbabilityMeasure ℕ, r ≤
        max |(Q : Measure ℕ).real {0} - (law (rateAt s X (four X)) : Measure ℕ).real {0}|
            |(Q : Measure ℕ).real {0} - (law (rateAt s X (six X)) : Measure ℕ).real {0}|) ∧
      ∀ A ∈ Set.Icc (four X) (six X),
        |(P : Measure ℕ).real {0} - (law (rateAt s X A) : Measure ℕ).real {0}| ≤ r := by
  filter_upwards [eventually_ge_atTop 2, strip_positive hs] with X hX hp
  have h4 := Real.log_pos (by exact_mod_cast (show 1 < 4 * X by omega) : 1 < 4 * (X : ℝ))
  have he : rateAt s X (four X) = s := by
    rw [rateAt, four, div_self h4.ne', Real.log_one, sub_zero]
  have he' : rateAt s X (six X) = s - delta X := rfl
  have h6 : 0 < s - delta X := hp _ (Set.right_mem_Icc.mpr (four_le_six X))
  have hz (v : ℝ) (hv : 0 < v) : (law v : Measure ℕ).real {0} = Real.exp (-v) := by
    simp [law_atom 0 hv.le, mass]
  have hdiff := exp_difference hX s
  rw [he, he'] at hdiff
  have hd : (Real.exp (-(s - delta X)) - Real.exp (-s)) / 2 =
      Real.exp (-s) * Real.log (3/2) / (2 * Real.log (4 * X)) := by
    rw [hdiff]
    ring
  dsimp only
  constructor
  · intro Q
    rw [he, he', hz _ hs, hz _ h6, ← hd]
    exact two_errors _ _ _
  · intro A hA
    obtain ⟨hl, hu⟩ := (rates_bounds s hX).2.2 (Set.mem_image_of_mem (rateAt s X) hA)
    rw [mix_real, hz _ hs, hz _ h6, hz _ (hp A hA), ← hd]
    have hlo := Real.exp_le_exp.mpr (neg_le_neg hl)
    have hhi := Real.exp_le_exp.mpr (neg_le_neg hu)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end PrimeFactorWindows.Polynomial

namespace PrimeFactorWindows.Minimax

open PrimeFactorWindows.Polynomial

theorem delta_mul_log_le {X : ℕ} (hX : 2 ≤ X) :
    delta X * Real.log (4 * X) ≤ Real.log (3 / 2) := by
  have h4 := Real.log_pos (by exact_mod_cast (show 1 < 4 * X by omega) : 1 < 4 * (X : ℝ))
  have h6 := Real.log_pos (by exact_mod_cast (show 1 < 6 * X by omega) : 1 < 6 * (X : ℝ))
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  refine (mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos h6 h4)) h4.le).trans_eq ?_
  rw [sub_mul, div_mul_cancel₀ _ h4.ne', one_mul, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- Squeeze the log-log increment between bounds with denominators
log(6X) and log(4X). -/
theorem delta_scaled :
    Tendsto (fun X : ℕ => Real.log X * delta X) atTop (𝓝 (Real.log (3/2))) := by
  have ht (d : ℝ) (hd : 0 < d) :
      Tendsto (fun X : ℕ => Real.log X * (Real.log (3/2) / Real.log (d * X))) atTop
        (𝓝 (Real.log (3/2))) := by
    have hh := (rescaled_log hd).const_mul (Real.log (3/2))
    rw [mul_one] at hh
    exact hh.congr' (Eventually.of_forall fun _ => by ring)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht 6 (by norm_num)) (ht 4 (by norm_num))
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have h6 := Real.log_pos (by exact_mod_cast (show 1 < 6 * X by omega) : 1 < 6 * (X : ℝ))
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h6).mpr (Small.step_mul_log_ge hX))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have h4 := Real.log_pos (by exact_mod_cast (show 1 < 4 * X by omega) : 1 < 4 * (X : ℝ))
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h4).mpr (delta_mul_log_le hX))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))

theorem delta_equivalent :
    Asymptotics.IsEquivalent atTop delta (fun X : ℕ => Real.log (3/2) / Real.log X) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := delta_scaled.div_const (Real.log (3/2))
    rw [div_self hl.ne'] at ht
    apply ht.congr'
    filter_upwards with X
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm]
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hx := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
    exact (div_pos hl hx).ne'

end PrimeFactorWindows.Minimax
