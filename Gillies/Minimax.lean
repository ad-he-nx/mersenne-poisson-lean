module

public import Gillies.Small

@[expose] public section

/-!
# Sharp minimax Poisson approximation on one rate interval

If k ≤ a ≤ v ≤ b ≤ k+1, the maximizing event for the total variation
between either pair of Poisson laws is {0,...,k}. The equal mixture of the
endpoint laws therefore minimizes the worst error over any family of rates
containing a and b and contained in [a,b]. The final specialization treats
the whole interval of lower endpoints from 4X to 6X.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace PrimeFactorWindows.Minimax
noncomputable section

def law (s : ℝ) : ProbabilityMeasure ℕ := (poissonMeasure s.toNNReal).toProbabilityMeasure

def cdf (k : ℕ) (s : ℝ) : ℝ := (law s : Measure ℕ).real (Set.Iic k)

def radius (k : ℕ) (a b : ℝ) : ℝ := (cdf k a - cdf k b) / 2

def mass (j : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ j / j.factorial

theorem law_atom (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (law x : Measure ℕ).real {j} = mass j x := by
  rw [law, Measure.coe_toProbabilityMeasure, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ hx, mass]

theorem mass_pos (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 < mass j x := by
  unfold mass
  positivity

private theorem mass_zero_deriv (x : ℝ) : HasDerivAt (mass 0) (-mass 0 x) x := by
  unfold mass
  simpa using (hasDerivAt_id' x).neg.exp

private theorem mass_succ_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (mass (j + 1)) (mass j x - mass (j + 1) x) x := by
  have hd := ((hasDerivAt_id' x).neg.exp.fun_mul ((hasDerivAt_id' x).fun_pow (j + 1))).div_const
    ((j + 1).factorial : ℝ)
  convert hd using 1
  · rfl
  simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, Pi.neg_apply]
  have h : (0 : ℝ) < j.factorial := by positivity
  field_simp
  ring

private theorem mass_diff (j : ℕ) : Differentiable ℝ (mass j) := by
  intro x
  cases j with
  | zero => exact (mass_zero_deriv x).differentiableAt
  | succ j => exact (mass_succ_deriv j x).differentiableAt

private theorem mass_deriv_mul (j : ℕ) (x : ℝ) :
    x * deriv (mass j) x = ((j : ℝ) - x) * mass j x := by
  cases j with
  | zero =>
    rw [(mass_zero_deriv x).deriv]
    simp
  | succ j =>
    rw [(mass_succ_deriv j x).deriv]
    simp only [mass, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have h : (0 : ℝ) < j.factorial := by positivity
    field_simp

theorem mass_decreases {a b : ℝ} {j : ℕ} (hja : (j : ℝ) ≤ a) (hab : a ≤ b) :
    mass j b ≤ mass j a := by
  have h : AntitoneOn (mass j) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (mass_diff j).continuous.continuousOn (mass_diff j).differentiableOn ?_
    rw [interior_Icc]
    intro x hx
    have hjx := hja.trans_lt hx.1
    have hx0 := (Nat.cast_nonneg j).trans_lt hjx
    apply nonpos_of_mul_nonpos_right _ hx0
    rw [mass_deriv_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hjx.le) (mass_pos j hx0).le
  exact h (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

theorem mass_increases {a b : ℝ} {j : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hbj : b ≤ j) :
    mass j a ≤ mass j b := by
  have h : MonotoneOn (mass j) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (mass_diff j).continuous.continuousOn (mass_diff j).differentiableOn ?_
    rw [interior_Icc]
    intro x hx
    have hx0 := ha.trans_lt hx.1
    apply nonneg_of_mul_nonneg_right _ hx0
    rw [mass_deriv_mul]
    exact mul_nonneg (sub_nonneg.mpr (hx.2.le.trans hbj)) (mass_pos j hx0).le
  exact h (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

theorem cdf_eq_sum (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cdf k x = ∑ j ∈ Finset.range (k+1), mass j x := by
  have he : (↑(Finset.range (k+1)) : Set ℕ) = Set.Iic k := by
    ext j
    simp
  rw [cdf, ← he, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun j _ => law_atom j hx

theorem cdf_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf k) (-mass k x) x := by
  have hsum : HasDerivAt (fun v => ∑ j ∈ Finset.range (k+1), mass j v) (-mass k x) x := by
    induction k with
    | zero => simpa using mass_zero_deriv x
    | succ k ih =>
      simp only [Finset.sum_range_succ _ (k+1)]
      convert ih.add (mass_succ_deriv k x) using 1
      ring
  apply hsum.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact cdf_eq_sum k hy.le

/-! ## The maximizing event in total variation -/

private theorem atom_order {P Q : ProbabilityMeasure ℕ} {E : Set ℕ}
    (h : ∀ j ∈ E, (P : Measure ℕ).real {j} ≤ (Q : Measure ℕ).real {j}) :
    (P : Measure ℕ).real E ≤ (Q : Measure ℕ).real E := by
  classical
  rw [measureReal_def, measureReal_def]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
  have he := (Set.to_countable E).measurableSet
  rw [← Measure.tsum_indicator_apply_singleton _ E he,
      ← Measure.tsum_indicator_apply_singleton _ E he]
  apply tsum_le_tsum
  intro j
  by_cases hj : j ∈ E
  · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h j hj)
  · simp [hj]

private theorem prob_error_le_one (P Q : ProbabilityMeasure ℕ) (E : Set ℕ) :
    |(P : Measure ℕ).real E - (Q : Measure ℕ).real E| ≤ 1 := by
  have hp0 : 0 ≤ (P : Measure ℕ).real E := measureReal_nonneg
  have hq0 : 0 ≤ (Q : Measure ℕ).real E := measureReal_nonneg
  have hp1 : (P : Measure ℕ).real E ≤ 1 := by simp
  have hq1 : (Q : Measure ℕ).real E ≤ 1 := by simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem event_le (P Q : ProbabilityMeasure ℕ) (E : Set ℕ) :
    |(P : Measure ℕ).real E - (Q : Measure ℕ).real E| ≤ totalVariation P Q := by
  apply le_csSup _ (Set.mem_range_self E)
  use 1
  rintro _ ⟨F, rfl⟩
  exact prob_error_le_one P Q F

theorem tv_le {P Q : ProbabilityMeasure ℕ} {d : ℝ}
    (h : ∀ E : Set ℕ, |(P : Measure ℕ).real E - (Q : Measure ℕ).real E| ≤ d) :
    totalVariation P Q ≤ d := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨F, rfl⟩
  exact h F

private theorem signed_event_le {P Q : ProbabilityMeasure ℕ} {L : Set ℕ}
    (hL : ∀ j ∈ L, (Q : Measure ℕ).real {j} ≤ (P : Measure ℕ).real {j})
    (hR : ∀ j ∉ L, (P : Measure ℕ).real {j} ≤ (Q : Measure ℕ).real {j})
    (E : Set ℕ) :
    (P : Measure ℕ).real E - (Q : Measure ℕ).real E ≤
    (P : Measure ℕ).real L - (Q : Measure ℕ).real L := by
  have hel := atom_order (P := P) (Q := Q) (E := E \ L) (fun j hj => hR j hj.2)
  have hle := atom_order (P := Q) (Q := P) (E := L \ E) (fun j hj => hL j hj.1)
  have he := (Set.to_countable E).measurableSet
  have hl := (Set.to_countable L).measurableSet
  rw [← measureReal_inter_add_sdiff (μ := (P : Measure ℕ)) (s := E) hl,
    ← measureReal_inter_add_sdiff (μ := (Q : Measure ℕ)) (s := E) hl,
    ← measureReal_inter_add_sdiff (μ := (P : Measure ℕ)) (s := L) he,
    ← measureReal_inter_add_sdiff (μ := (Q : Measure ℕ)) (s := L) he, Set.inter_comm E L]
  linarith only [hel,hle]

theorem tv_of_crossing {P Q : ProbabilityMeasure ℕ} {L : Set ℕ}
    (hL : ∀ j ∈ L, (Q : Measure ℕ).real {j} ≤ (P : Measure ℕ).real {j})
    (hR : ∀ j ∉ L, (P : Measure ℕ).real {j} ≤ (Q : Measure ℕ).real {j}) :
    totalVariation P Q = (P : Measure ℕ).real L - (Q : Measure ℕ).real L := by
  apply le_antisymm
  · apply tv_le
    intro E
    apply abs_le.mpr
    refine ⟨?_, signed_event_le hL hR E⟩
    have hc := signed_event_le hL hR Eᶜ
    rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
        probReal_compl_eq_one_sub (Set.to_countable E).measurableSet] at hc
    linarith only [hc]
  · exact (le_abs_self _).trans (event_le P Q L)

/-- Between consecutive integral rates, the CDF at the fixed integer
k realizes the entire total variation distance. -/
theorem poisson_tv {k : ℕ} {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ (k : ℝ) + 1) :
    totalVariation (law a) (law b) = cdf k a - cdf k b := by
  have ha0 := (Nat.cast_nonneg k).trans ha
  have hb0 := ha0.trans hab
  apply tv_of_crossing (L := Set.Iic k)
  · intro j hj
    rw [law_atom _ ha0, law_atom _ hb0]
    exact mass_decreases ((Nat.cast_le.mpr (Set.mem_Iic.mp hj)).trans ha) hab
  · intro j hj
    rw [law_atom _ ha0, law_atom _ hb0]
    have hjk : k+1 ≤ j := Nat.succ_le_of_lt (lt_of_not_ge (mt Set.mem_Iic.mpr hj))
    exact mass_increases ha0 hab (hb.trans (by exact_mod_cast hjk))

/-! ## The optimal common law for an entire interval of rates -/

/-- The midpoint in probability space, an equal mixture of the two laws. -/
def mix (P Q : ProbabilityMeasure ℕ) : ProbabilityMeasure ℕ :=
  ⟨(1 / 2 : ℝ≥0∞) • ((P : Measure ℕ) + (Q : Measure ℕ)), by
    constructor
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      mul_add, mul_one, ENNReal.add_halves]⟩

theorem mix_real (P Q : ProbabilityMeasure ℕ) (E : Set ℕ) :
    (mix P Q : Measure ℕ).real E = ((P : Measure ℕ).real E + (Q : Measure ℕ).real E) / 2 := by
  change ((1 / 2 : ℝ≥0∞) • ((P : Measure ℕ) + (Q : Measure ℕ))).real E = _
  rw [measureReal_ennreal_smul_apply, measureReal_add_apply]
  norm_num
  ring

def worst (V : Set ℝ) (P : ProbabilityMeasure ℕ) : ℝ :=
  sSup ((fun v => totalVariation P (law v)) '' V)

theorem tv_le_worst {V : Set ℝ} {v : ℝ} (hv : v ∈ V) (P : ProbabilityMeasure ℕ) :
    totalVariation P (law v) ≤ worst V P := by
  apply le_csSup _ (Set.mem_image_of_mem _ hv)
  use 1
  rintro _ ⟨u, _, rfl⟩
  exact tv_le (prob_error_le_one P (law u))

/-- The two extreme rates enforce the lower bound against *any* law. -/
theorem radius_le_worst (k : ℕ) {V : Set ℝ} {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (P : ProbabilityMeasure ℕ) : radius k a b ≤ worst V P := by
  have h₁ := (abs_le.mp ((event_le P (law a) (Set.Iic k)).trans (tv_le_worst ha P))).1
  have h₂ := (abs_le.mp ((event_le P (law b) (Set.Iic k)).trans (tv_le_worst hb P))).2
  unfold radius cdf
  linarith only [h₁,h₂]

theorem mix_tv_le {k : ℕ} {a b v : ℝ} (ha : (k : ℝ) ≤ a) (hb : b ≤ (k : ℝ) + 1)
    (hv : v ∈ Set.Icc a b) :
    totalVariation (mix (law a) (law b)) (law v) ≤ radius k a b := by
  apply tv_le
  intro E
  have hx := event_le (law a) (law v) E
  have hy := event_le (law v) (law b) E
  rw [poisson_tv ha hv.1 (hv.2.trans hb)] at hx
  rw [poisson_tv (ha.trans hv.1) hv.2 hb] at hy
  rw [mix_real, radius]
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  obtain ⟨yl, yu⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> linarith only [xl,xu,yl,yu]

theorem mix_optimal {k : ℕ} {a b : ℝ} {V : Set ℝ} (ha : (k : ℝ) ≤ a)
    (hb : b ≤ (k : ℝ) + 1) (haV : a ∈ V) (hbV : b ∈ V) (hV : V ⊆ Set.Icc a b) :
    worst V (mix (law a) (law b)) = radius k a b := by
  apply le_antisymm _ (radius_le_worst k haV hbV _)
  have hne : V.Nonempty := ⟨a, haV⟩
  apply csSup_le (hne.image _)
  rintro _ ⟨v,hv,rfl⟩
  exact mix_tv_le ha hb (hV hv)

/-- The minimax radius is an attained minimum, even for the continuum of
all rates between the endpoints. No density hypothesis on V is needed. -/
theorem minimax {k : ℕ} {a b : ℝ} {V : Set ℝ} (ha : (k : ℝ) ≤ a)
    (hb : b ≤ (k : ℝ) + 1) (haV : a ∈ V) (hbV : b ∈ V) (hV : V ⊆ Set.Icc a b) :
    IsLeast (Set.range (worst V)) (radius k a b) := by
  constructor
  · exact ⟨_, mix_optimal ha hb haV hbV hV⟩
  · rintro _ ⟨P, rfl⟩
    exact radius_le_worst k haV hbV P

theorem minimax_interval {k : ℕ} {a b : ℝ} (ha : (k : ℝ) ≤ a)
    (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1) :
    (⨅ P : ProbabilityMeasure ℕ, worst (Set.Icc a b) P) = radius k a b :=
  (minimax ha hb (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) (Set.Subset.refl _)).csInf_eq

/-! ## Polynomial upper endpoint, lower endpoint varying from 4X to 6X -/

def delta (X : ℕ) : ℝ := Real.log (Real.log (6 * (X : ℝ)) / Real.log (4 * X))

def rateAt (s : ℝ) (X : ℕ) (A : ℝ) : ℝ := s - Real.log (Real.log A / Real.log (4 * X))

def rates (s : ℝ) (X : ℕ) : Set ℝ :=
  rateAt s X '' Set.Icc (4 * (X : ℝ)) (6 * X)

def cut (s : ℝ) : ℕ := ⌈s⌉₊ - 1

theorem cut_bounds {s : ℝ} (hs : 0 < s) : (cut s : ℝ) < s ∧ s ≤ (cut s : ℝ) + 1 := by
  have hc : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have he : cut s + 1 = ⌈s⌉₊ := by unfold cut; omega
  constructor
  · exact Nat.lt_ceil.mp (by omega)
  · have h := Nat.le_ceil s
    rw [← he, Nat.cast_add, Nat.cast_one] at h
    exact h

theorem gilliesMean_eq {X p : ℕ} {A : ℝ} (s : ℝ) (hX : 2 ≤ X) (hp : p ≤ 2 * X)
    (hA : 4 * (X : ℝ) ≤ A) :
    gilliesMean p A ((4 * (X : ℝ)) ^ Real.exp s) = rateAt s X A := by
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hp' : (p : ℝ) ≤ 2 * X := by exact_mod_cast hp
  have h4 : 1 < 4 * (X : ℝ) := by linarith
  have h4p := Real.log_pos h4
  have hAp := Real.log_pos (h4.trans_le hA)
  rw [gilliesMean, max_eq_left (show 2 * (p : ℝ) ≤ A by linarith),
    Real.log_rpow (by linarith : 0 < 4 * (X : ℝ)),
    Real.log_div (by positivity) hAp.ne', Real.log_mul (Real.exp_pos _).ne' h4p.ne',
    Real.log_exp, rateAt, Real.log_div hAp.ne' h4p.ne']
  ring

theorem rates_bounds (s : ℝ) {X : ℕ} (hX : 2 ≤ X) :
    s - delta X ∈ rates s X ∧ s ∈ rates s X ∧
    rates s X ⊆ Set.Icc (s - delta X) s := by
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 : 1 < 4 * (X : ℝ) := by linarith
  have h46 : 4 * (X : ℝ) ≤ 6 * X := by linarith
  have h4p := Real.log_pos h4
  refine ⟨⟨6 * X, Set.right_mem_Icc.mpr h46, rfl⟩,
    ⟨4 * X, Set.left_mem_Icc.mpr h46, ?_⟩, ?_⟩
  · rw [rateAt, div_self h4p.ne', Real.log_one, sub_zero]
  · rintro _ ⟨A, hA, rfl⟩
    have hlo := Real.log_le_log (zero_lt_one.trans h4) hA.1
    have h1 := (one_le_div h4p).mpr hlo
    have h2 := div_le_div_of_nonneg_right
      (Real.log_le_log ((zero_lt_one.trans h4).trans_le hA.1) hA.2) h4p.le
    exact ⟨sub_le_sub_left (Real.log_le_log (zero_lt_one.trans_le h1) h2) s,
      sub_le_self s (Real.log_nonneg h1)⟩

/-- The same competing law is used for all lower endpoints. -/
theorem polynomial_lower {X : ℕ} (hX : 2 ≤ X) (s : ℝ) (P : ProbabilityMeasure ℕ) :
    radius (cut s) (s - delta X) s ≤ worst (rates s X) P := by
  obtain ⟨ha, hb, _⟩ := rates_bounds s hX
  exact radius_le_worst _ ha hb P

/-- Express s - δ as a smooth function of 1/log X. -/
private def shifted (s z : ℝ) : ℝ :=
  s - Real.log ((1 + Real.log 6 * z) / (1 + Real.log 4 * z))

private theorem shifted_zero (s : ℝ) : shifted s 0 = s := by simp [shifted]

private theorem shifted_deriv (s : ℝ) :
    HasDerivAt (shifted s) (-Real.log (3 / 2)) 0 := by
  have h6 := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log 6)).const_add 1
  have h4 := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log 4)).const_add 1
  have h := ((h6.div h4 (by simp)).log (by simp)).const_sub s
  have he : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
    rw [← Real.log_div (by norm_num : (6 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    norm_num
  rw [he]
  unfold shifted
  simpa [Pi.div_def] using h

private theorem shifted_eq (s : ℝ) {X : ℕ} (hX : 2 ≤ X) :
    shifted s (Real.log X)⁻¹ = s - delta X := by
  have hX' : 1 < (X : ℝ) := by exact_mod_cast hX
  have hX0 := zero_lt_one.trans hX'
  have hl := Real.log_pos hX'
  have frac (x : ℝ) : 1 + x * (Real.log X)⁻¹ = (x + Real.log X) / Real.log X := by
    field_simp
    ring
  rw [shifted, delta, Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hX0.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hX0.ne', frac, frac, div_div_div_cancel_right₀ hl.ne']

private theorem inv_log_tendsto :
    Tendsto (fun X : ℕ => (Real.log X)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem rate_limit (s : ℝ) : Tendsto (fun X : ℕ => s - delta X) atTop (𝓝 s) := by
  have h := (shifted_deriv s).continuousAt.tendsto.comp inv_log_tendsto
  rw [shifted_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact shifted_eq s hX

theorem polynomial_minimax {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop,
      IsLeast (Set.range (worst (rates s X))) (radius (cut s) (s - delta X) s) ∧
      worst (rates s X) (mix (law (s - delta X)) (law s)) = radius (cut s) (s - delta X) s := by
  obtain ⟨hlo,hhi⟩ := cut_bounds hs
  filter_upwards [eventually_ge_atTop 2, (rate_limit s).eventually_const_lt hlo] with X hX ha
  obtain ⟨h1,h2,h3⟩ := rates_bounds s hX
  exact ⟨minimax ha.le hhi h1 h2 h3, mix_optimal ha.le hhi h1 h2 h3⟩

/-! ## Exact first-order asymptotics -/

private theorem radius_deriv (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun z => radius k (shifted s z) s) (Real.log (3 / 2) * mass k s / 2) 0 := by
  have hc := (cdf_deriv k hs).comp_of_eq 0 (shifted_deriv s) (shifted_zero s).symm
  have hd := (hc.sub_const (cdf k s)).div_const 2
  rw [show Real.log (3 / 2) * mass k s / 2 = -mass k s * -Real.log (3 / 2) / 2 by ring]
  exact hd

theorem radius_limit (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℕ => Real.log X * radius k (s - delta X) s) atTop
      (𝓝 (Real.log (3 / 2) * mass k s / 2)) := by
  have hz : Tendsto (fun X : ℕ => (Real.log X)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨inv_log_tendsto, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with X hX
    exact inv_ne_zero (Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))).ne'
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (radius_deriv k hs)).comp hz
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  simp only [Function.comp_apply, inv_inv, zero_add, shifted_zero, shifted_eq s hX,
    smul_eq_mul, radius, sub_self, zero_div, sub_zero]

theorem minimax_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℕ => Real.log X * (⨅ P : ProbabilityMeasure ℕ, worst (rates s X) P))
      atTop (𝓝 (Real.log (3 / 2) * mass (cut s) s / 2)) := by
  apply (radius_limit (cut s) hs).congr'
  filter_upwards [polynomial_minimax hs] with X hX
  exact congrArg (Real.log X * ·) hX.1.csInf_eq.symm

/-- Theorem 6. The infimum over arbitrary common count laws has the
displayed asymptotic equivalent, including when s is an integer. -/
theorem minimax_equivalent {s : ℝ} (hs : 0 < s) :
    Asymptotics.IsEquivalent atTop
      (fun X : ℕ => ⨅ P : ProbabilityMeasure ℕ, worst (rates s X) P)
      (fun X : ℕ => Real.log (3 / 2) / (2 * Real.log X) * mass (cut s) s) := by
  have hp := mass_pos (cut s) hs
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  have hc : 0 < Real.log (3 / 2) * mass (cut s) s / 2 := by positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := (minimax_limit hs).div_const (Real.log (3 / 2) * mass (cut s) s / 2)
    rw [div_self hc.ne'] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hx := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
    rw [Pi.div_apply]
    field_simp
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hx := Real.log_pos (by exact_mod_cast hX : 1 < (X : ℝ))
    exact ne_of_gt (by positivity)

/-! ## The actual common law on all prime exponents of the dyadic block -/

/-- The set formulation of the worst error is exactly the supremum over
the real lower endpoints in the paper. -/
theorem worst_eq_iSup (s : ℝ) (X : ℕ) (P : ProbabilityMeasure ℕ) :
    worst (rates s X) P =
      ⨆ A : Set.Icc (4 * (X : ℝ)) (6 * X),
        totalVariation P (law (rateAt s X A)) := by
  unfold worst rates iSup
  rw [Set.image_image]
  congr 1
  ext d
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨⟨A,hA⟩, rfl⟩
  · rintro ⟨⟨A,hA⟩,rfl⟩
    exact ⟨A,hA,rfl⟩

/-- No prime divisor in the closed interval [4X,6X] can enter or leave
the window, regardless of the upper endpoint. -/
theorem count_eq {X p : ℕ} (hX : 2 ≤ X) (hp : p ∈ primeBlock 1 2 1 X)
    {A : ℝ} (hA : A ∈ Set.Icc (4 * (X : ℝ)) (6 * X)) (B : ℝ) :
    realCount A B p = realCount (4 * X) B p := by
  unfold realCount
  congr 1
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hAq, hqB⟩
    exact ⟨hq, hA.1.trans hAq, hqB⟩
  · rintro ⟨hq, h4q, hqB⟩
    refine ⟨hq, ?_, hqB⟩
    by_contra! h
    have hu := (h.trans_le hA.2).le
    exact Small.dyadic_gap hX hp hq (by exact_mod_cast h4q) (by exact_mod_cast hu)

theorem weighted_eq {X : ℕ} (hX : 2 ≤ X) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w)
    {A : ℝ} (hA : A ∈ Set.Icc (4 * (X : ℝ)) (6 * X)) (B : ℝ) :
    weightedLaw hw (realCount A B) = weightedLaw hw (realCount (4 * X) B) := by
  apply Subtype.ext
  change atomicMeasure (primeBlock 1 2 1 X) w (realCount A B) =
    atomicMeasure (primeBlock 1 2 1 X) w (realCount (4 * X) B)
  unfold atomicMeasure
  apply Finset.sum_congr rfl
  intro p hp
  rw [count_eq hX hp hA B]

def observedWorst {X : ℕ} (s : ℝ) {w : ℕ → ℝ} (hw : Weights (primeBlock 1 2 1 X) w) : ℝ :=
  ⨆ A : Set.Icc (4 * (X : ℝ)) (6 * X),
    totalVariation (weightedLaw hw (realCount A ((4 * (X : ℝ)) ^ Real.exp s)))
      (law (rateAt s X A))

theorem observedWorst_eq {X : ℕ} (hX : 2 ≤ X) (s : ℝ) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) :
    observedWorst s hw = worst (rates s X)
      (weightedLaw hw (realCount (4 * (X : ℝ)) ((4 * (X : ℝ)) ^ Real.exp s))) := by
  rw [observedWorst, worst_eq_iSup]
  apply iSup_congr
  intro A
  rw [weighted_eq hX hw A.property]

/-- Every sample has at least the minimax error. This conclusion needs no
assumption about the frequency of individual prime divisors. -/
theorem observed_lower {X : ℕ} (hX : 2 ≤ X) (s : ℝ) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 1 2 1 X) w) :
    radius (cut s) (s - delta X) s ≤ observedWorst s hw := by
  rw [observedWorst_eq hX]
  exact polynomial_lower hX s _

theorem observed_scaled_lower {s : ℝ} (hs : 0 < s) {c : ℝ}
    (hc : c < Real.log (3 / 2) * mass (cut s) s / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ (w : ℕ → ℝ) (hw : Weights (primeBlock 1 2 1 X) w),
      c < Real.log X * observedWorst s hw := by
  filter_upwards [eventually_ge_atTop 2, (radius_limit (cut s) hs).eventually_const_lt hc]
    with X hX h
  intro w hw
  exact h.trans_le (mul_le_mul_of_nonneg_left (observed_lower hX s hw)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))

theorem uniform_rate {s : ℝ} (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ A ∈ Set.Icc (4 * (X : ℝ)) (6 * X),
      |rateAt s X A - s| < ε := by
  filter_upwards [eventually_ge_atTop 2, (rate_limit s).eventually_const_lt (sub_lt_self s hε)]
    with X hX h
  intro A hA
  obtain ⟨hl,hu⟩ := (rates_bounds s hX).2.2 (Set.mem_image_of_mem (rateAt s X) hA)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A vanishing error times log X is impossible for any sequence of
common exponent weights, even if a different competitor is chosen at each X. -/
theorem no_faster_error {s : ℝ} (hs : 0 < s) {error : ℕ → ℝ}
    (h : ∀ᶠ X : ℕ in atTop, ∃ P : ProbabilityMeasure ℕ, worst (rates s X) P ≤ error X) :
    ¬ Tendsto (fun X : ℕ => Real.log X * error X) atTop (𝓝 0) := by
  intro he
  have hc : Real.log (3 / 2) * mass (cut s) s / 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto (radius_limit (cut s) hs) he
    filter_upwards [h, eventually_ge_atTop 2] with X hP hX
    obtain ⟨P,hP⟩ := hP
    exact mul_le_mul_of_nonneg_left ((polynomial_lower hX s P).trans hP)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have hp := mass_pos (cut s) hs
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
  exact hc.not_gt (by positivity)

/-- The minimax identity, attaining mixture, actual arithmetic lower bound,
and sharp asymptotic equivalent, all for the same family of windows. -/
theorem theorem6 {s : ℝ} (hs : 0 < s) :
    (∀ᶠ X : ℕ in atTop,
      (⨅ P : ProbabilityMeasure ℕ, worst (rates s X) P) = radius (cut s) (s - delta X) s ∧
      worst (rates s X) (mix (law (s - delta X)) (law s)) = radius (cut s) (s - delta X) s ∧
      ∀ (w : ℕ → ℝ) (hw : Weights (primeBlock 1 2 1 X) w),
        radius (cut s) (s - delta X) s ≤ observedWorst s hw) ∧
    Asymptotics.IsEquivalent atTop
      (fun X : ℕ => ⨅ P : ProbabilityMeasure ℕ, worst (rates s X) P)
      (fun X : ℕ => Real.log (3 / 2) / (2 * Real.log X) * mass (cut s) s) := by
  refine ⟨?_, minimax_equivalent hs⟩
  filter_upwards [eventually_ge_atTop 2, polynomial_minimax hs] with X hX h
  exact ⟨h.1.csInf_eq, h.2, fun _ hw => observed_lower hX s hw⟩

end
end PrimeFactorWindows.Minimax
