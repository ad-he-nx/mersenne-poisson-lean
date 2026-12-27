module

public import Gillies.Examples
public import Gillies.Modes
public import Gillies.Necessary

@[expose] public section

/-!
# The largest Poisson tail excluded by the common product bound

The extremum concerns only the tail bound obtained from the common floor.
The actual law may have larger discrepancies.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Blocks

variable {c C θ : ℝ} {s : NNReal} {A B : ℕ → ℝ} {X p : ℕ}

/-- The product inequality bounds each count by the floor for its exponent,
and hence by the maximum over the block. -/
theorem count_le_commonFloor (hA : 1 < A X) (hp : p ∈ sample c C X) (b : ℝ) :
    realCount (A X) b p ≤ commonFloor c C A X := by
  refine le_trans (b := ⌊Real.log (mersenne p) / Real.log (A X)⌋₊) ?_
    (Finset.le_sup (f := fun q => ⌊Real.log (mersenne q) / Real.log (A X)⌋₊) hp)
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos hA), ← Real.log_pow]
  exact Real.log_le_log (pow_pos (zero_lt_one.trans hA) _)
    (realCount_pow_le (mem.mp hp).1.pos (zero_lt_one.trans hA).le)

/-- Poisson probability above the common floor. -/
def excludedTail (c C : ℝ) (s : NNReal) (A : ℕ → ℝ) (X : ℕ) : ℝ :=
  (poissonMeasure s).real (Set.Ici (commonFloor c C A X + 1))

theorem excludedTail_gap (hA : 1 < A X) {b : ℝ} {P : ProbabilityMeasure ℕ}
    (hP : IsWeightedCountLaw (sample c C X) (realCount (A X) b) P) (s : NNReal) :
    excludedTail c C s A X ≤ totalVariation P (poissonMeasure s).toProbabilityMeasure := by
  apply tv_of_missing_tail
  apply weighted_tail_zero hP
  exact fun _ hp => Nat.lt_succ_of_le (count_le_commonFloor hA hp b)

theorem excludedTail_le (hc : 0 < c) (hC : c < C) (hθ : 0 < θ)
    (hv : FullAdmissible (sample c C) A B s)
    (hcut : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) :
    ∀ᶠ X in atTop, excludedTail c C s A X ≤
      (poissonMeasure s).real (Set.Ici (firstExcluded c C θ s)) := by
  filter_upwards [lower_bound hc hC hθ hv hcut] with X h
  exact measureReal_mono (Set.Ici_subset_Ici.mpr (by omega))

theorem excludedTail_attained (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2)
    (hs : 0 < s) :
    let A := lower (c * θ * Real.exp (-(s : ℝ)))
    let B := upper (edge c θ)
    let k := firstExcluded c C θ s
    Result c C θ s A B k ∧
      ∀ᶠ X in atTop, excludedTail c C s A X = (poissonMeasure s).real (Set.Ici k) := by
  obtain ⟨hr, hfloor⟩ := sharp_floor hc hC hθ hh hs
  refine ⟨hr, ?_⟩
  filter_upwards [hfloor] with X h
  rw [excludedTail, h, Nat.sub_add_cancel (first_pos hc hC hθ s)]

/-- All possible limits of the excluded probabilities under the proposition's
hypotheses, without imposing any convergence rate on the common endpoints. -/
def limitingFloorTails (c C θ : ℝ) (s : NNReal) : Set ℝ :=
  {t | ∃ A B : ℕ → ℝ, FullAdmissible (sample c C) A B s ∧
    (∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) ∧
    Tendsto (excludedTail c C s A) atTop (𝓝 t)}

/-- The final sharpness assertion of the common-floor proposition. -/
theorem optimal_floor_tail (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2)
    (hs : 0 < s) :
    IsGreatest (limitingFloorTails c C θ s)
      ((poissonMeasure s).real (Set.Ici (firstExcluded c C θ s))) := by
  constructor
  · obtain ⟨hr, ht⟩ := excludedTail_attained hc hC hθ hh hs
    exact ⟨_, _, hr.valid, hr.cutoff, tendsto_const_nhds.congr' (EventuallyEq.symm ht)⟩
  · rintro t ⟨A, B, hv, hcut, ht⟩
    exact le_of_tendsto ht (excludedTail_le hc hC hθ hv hcut)

/-- Explicit convergence formula for the attaining upper endpoint. -/
theorem edge_mean (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (s : NNReal) :
    let A := lower (c * θ * Real.exp (-(s : ℝ)))
    let B := upper (edge c θ)
    ∀ᶠ X in atTop, ∀ p ∈ sample c C X,
      gilliesMean p (A X) (B X) = s + Real.log (1 - 1 / (c * Real.sqrt X)) := by
  have ha := mul_pos (mul_pos hc hθ) (Real.exp_pos (-(s : ℝ)))
  have ht := ((Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc)
  filter_upwards [above ha (hc.trans hC), eventually_gt_atTop 0, ht.eventually_gt_atTop 1]
    with X h hX hlarge p hp
  have hlin : 2 * (p : ℝ) < lower (c * θ * Real.exp (-(s : ℝ))) X := by
    linarith [(mem.mp hp).2.2]
  change 1 < c * Real.sqrt X at hlarge
  have hz : 0 < 1 - 1 / (c * Real.sqrt X) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hlarge)).mpr hlarge)
  have he : edge c θ X / X / (c * θ * Real.exp (-(s : ℝ))) =
      Real.exp (s : ℝ) * (1 - 1 / (c * Real.sqrt X)) := by
    rw [edge, Real.exp_neg]
    field_simp
    rw [mul_sub, Real.mul_self_sqrt (Nat.cast_nonneg X)]
    ring
  rw [mean_eq ha hX hlin, he, Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]

/-- A direct uniform bound on the relative size of a power endpoint. -/
theorem upper_ratio_le (hθ : 0 < θ) (f : ℕ → ℝ) (hp : p ∈ sample c C X) :
    upper f X / (mersenne p : ℝ) ^ θ ≤ (2 : ℝ) ^ (f X - θ * (c * X - 1)) := by
  obtain ⟨hprime, hl, _⟩ := mem.mp hp
  have hp0 : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr hprime.pos
  have hb := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sub_le_sub_right hl.le 1) log_two_pos.le).trans
      (log_bounds hprime.pos).1) hθ.le
  unfold upper
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow hp0, Real.log_rpow (by norm_num)]
  linarith

theorem edge_ratio_le (hθ : 0 < θ) (hp : p ∈ sample c C X) :
    upper (edge c θ) X / (mersenne p : ℝ) ^ θ ≤ (2 : ℝ) ^ (θ * (1 - Real.sqrt X)) := by
  refine (upper_ratio_le hθ (edge c θ) hp).trans_eq ?_
  unfold edge
  congr 1
  ring

theorem lower_ratio_le (hθ : 0 < θ) (b : ℝ) (hp : p ∈ sample c C X) :
    lower b X / (mersenne p : ℝ) ^ θ ≤ (2 : ℝ) ^ ((b - c * θ) * X + θ) := by
  refine (upper_ratio_le hθ (fun n : ℕ => b * n) hp).trans_eq ?_
  congr 1
  ring

/-- The same ceiling on the excluded probability holds for the limit
superior, even when the common floor oscillates. -/
theorem excludedTail_limsup (hc : 0 < c) (hC : c < C) (hθ : 0 < θ)
    (hv : FullAdmissible (sample c C) A B s)
    (hcut : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) :
    limsup (excludedTail c C s A) atTop ≤
      (poissonMeasure s).real (Set.Ici (firstExcluded c C θ s)) := by
  apply limsup_le_of_le _ (excludedTail_le hc hC hθ hv hcut)
  exact isCoboundedUnder_le_of_le atTop (x := 0) fun _ => measureReal_nonneg

/-- The sublinear logarithm is necessary already under the paper's
singleton tests, for all common endpoint sequences. -/
theorem necessary_pointwise
    (hc : 0 < c) (hC : c < C) (hv : FullAdmissible (sample c C) A B s)
    (hl : Target.Pointwise (sample c C) A B s) :
    Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0) :=
  necessary_empirical (hc.trans hC) (Eventually.of_forall fun _ _ hp => (mem.mp hp).2.2)
    hv ((Modes.pointwise_iff hv.sample_grows).mp hl).weak

theorem necessary_atoms (hc : 0 < c) (hC : c < C)
    (hv : FullAdmissible (sample c C) A B s) {μ : ℕ → ProbabilityMeasure ℕ}
    (hw : ∀ᶠ X in atTop, IsWeightedCountLaw (sample c C X) (realCount (A X) (B X)) (μ X))
    (hl : Modes.Atoms μ (Refits.pois s)) :
    Tendsto (fun X => Real.log (B X) / (X : ℝ)) atTop (𝓝 0) :=
  necessary_weighted (hc.trans hC) (Eventually.of_forall fun _ _ hp => (mem.mp hp).2.2)
    hv hw hl.tv.weak

/-- The condition B/√Mₚ → 0 can hold uniformly even when log B / X
is a positive constant. The same examples work at every positive rate. -/
theorem strict_comparison {b : ℝ}
    (hc : 0 < c) (hC : c < C) (hs : 0 < s) (hb : 0 < b) (hb' : b < c / 2) :
    let a := b * Real.exp (-(s : ℝ))
    Result c C (1/2) s (lower a) (lower b) ⌈C / a⌉₊ ∧
    Exact c C s (lower a) (lower b) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ sample c C X,
      lower b X / Real.sqrt (mersenne p) < ε) ∧
    (∀ᶠ X in atTop, Real.log (lower b X) / X = b * Real.log 2) ∧
    ¬ Tendsto (fun X => Real.log (lower b X) / X) atTop (𝓝 0) := by
  obtain ⟨hr, he⟩ := for_any_b hc hC (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hs hb
    (by linarith)
  have hl : ∀ᶠ X in atTop, Real.log (lower b X) / X = b * Real.log 2 := by
    filter_upwards [eventually_gt_atTop 0] with X hX
    rw [lower, Real.log_rpow (by norm_num)]
    field_simp
  refine ⟨hr, he, ?_, hl, ?_⟩
  · intro ε hε
    filter_upwards [hr.negligible ε hε] with X h p hp
    rw [Real.sqrt_eq_rpow]
    exact h p hp
  · intro h
    exact (mul_pos hb log_two_pos).ne'
      (tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hl)) h)

end PrimeFactorWindows.Blocks

namespace PrimeFactorWindows.Examples

theorem opening_three :
    (poissonMeasure (rate 25 36)).real {3} =
      25 / 36 * Real.log (36 / 25) ^ 3 / 6 := by
  rw [mass_formula (by decide) (by decide)]
  norm_num [Nat.factorial]

/-- Exact probability of the missing tail in the opening block. -/
theorem opening_tail :
    let s := Real.log (36 / 25)
    (poissonMeasure (rate 25 36)).real (Set.Ici 3) =
      1 - 25 / 36 * (1 + s + s ^ 2 / 2) := by
  have he : Set.Ici (3 : ℕ) = (Set.Iic 2)ᶜ := by
    ext i
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic]
    omega
  rw [he]
  change Refits.tail (Refits.pois (rate 25 36)) 2 = _
  rw [Refits.tail_prefix]
  simp only [Refits.pois, Measure.coe_toProbabilityMeasure,
    mass_formula (a := 25) (b := 36) (by decide) (by decide)]
  norm_num [Finset.sum_range_succ, Nat.factorial]
  ring

/-- A rational enclosure certifying the six-decimal rounding in Section 1. -/
theorem opening_tail_decimal :
    |(poissonMeasure (rate 25 36)).real (Set.Ici 3) - 0.006163| < 0.0000005 := by
  let s := Real.log (36 / 25)
  have hlo : 0.36464310 < s ∧ s < 0.36464313 := by
    have hl := Real.sum_range_sub_log_div_le (by norm_num : |(1 : ℝ) / 11| < 1) 4
    have hs : s = 2 * Real.log (6 / 5) := by
      rw [show s = Real.log (((6 : ℝ) / 5)^2) by unfold s; norm_num, Real.log_pow]
      norm_num
    norm_num [Finset.sum_range_succ] at hl
    obtain ⟨h₁, h₂⟩ := abs_le.mp hl
    constructor <;> linarith
  rw [opening_tail]
  change |1 - 25 / 36 * (1 + s + s ^ 2 / 2) - 0.006163| < 0.0000005
  have h₁ := pow_le_pow_left₀ (by norm_num) hlo.1.le 2
  have h₂ := pow_le_pow_left₀ (by linarith [hlo.1] : 0 ≤ s) hlo.2.le 2
  exact abs_lt.mpr ⟨by linarith [hlo.2], by linarith [hlo.1]⟩

private theorem composite_endpoint {a m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) :
    ¬ (endpoint a m).Prime := by
  have he : 2 ≤ a * m := ha.trans (Nat.le_mul_of_pos_right _ hm)
  have hdiv : 2 ∣ endpoint a m := dvd_pow_self 2 (by omega : a * m ≠ 0)
  have hfour : 4 ≤ endpoint a m := Nat.pow_le_pow_right (by decide : 0 < 2) he
  intro hp
  have h := (Nat.dvd_prime hp).mp hdiv
  omega

/-- The historical open interval gives exactly the same count as the closed
interval for every positive dilation, since its endpoints are composite. -/
theorem historical_open {m : ℕ} (hm : 0 < m) (p : ℕ) :
    ((mersenne p).primeFactors.filter fun q => endpoint 24 m < q ∧ q < endpoint 34 m).card =
      realCount (dilated 24 m) (dilated 34 m) p := by
  rw [dilated, dilated, realCount_natCast]
  unfold countAt window
  congr 1
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, hlo, hhi⟩
    exact ⟨hq, hlo.le, hhi.le⟩
  · rintro ⟨hq, hlo, hhi⟩
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hl : endpoint 24 m ≠ q := by
      rintro rfl
      exact composite_endpoint (by decide) hm hprime
    have hu : q ≠ endpoint 34 m := by
      rintro rfl
      exact composite_endpoint (by decide) hm hprime
    exact ⟨hq, hlo.lt_of_ne hl, hhi.lt_of_ne hu⟩

end PrimeFactorWindows.Examples

namespace PrimeFactorWindows.Blocks

variable {c C θ : ℝ} {s : NNReal} {A B : ℕ → ℝ}

/-- The values assigned to empty blocks are immaterial, since the block
size tends to infinity. -/
def firstPrime (c C : ℝ) (X : ℕ) : ℕ :=
  if h : (sample c C X).Nonempty then (sample c C X).min' h else 0

def lastPrime (c C : ℝ) (X : ℕ) : ℕ :=
  if h : (sample c C X).Nonempty then (sample c C X).max' h else 0

theorem extreme_mem (hc : 0 < c) (hC : c < C) :
    ∀ᶠ X in atTop, firstPrime c C X ∈ sample c C X ∧ lastPrime c C X ∈ sample c C X := by
  filter_upwards [(grows hc hC).eventually_gt_atTop 0] with X hX
  have hn := Finset.card_pos.mp hX
  rw [firstPrime, lastPrime, dite_eq_left hn, dite_eq_left hn]
  exact ⟨Finset.min'_mem _ _, Finset.max'_mem _ _⟩

/-- Prime number theorem input in terms of the first and last prime of
each complete proportional block. -/
theorem extreme_limits (hc : 0 < c) (hC : c < C) :
    Tendsto (fun X => (firstPrime c C X : ℝ) / X) atTop (𝓝 c) ∧
    Tendsto (fun X => (lastPrime c C X : ℝ) / X) atTop (𝓝 C) := by
  have hs (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ X in atTop, |(firstPrime c C X : ℝ) / X - c| < ε ∧
        |(lastPrime c C X : ℝ) / X - C| < ε := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.mpr hC) (half_pos hε))
    have hg : c + δ < C := by linarith [(lt_min_iff.mp hδ').1]
    have he : δ < ε / 2 := (lt_min_iff.mp hδ').2
    filter_upwards [extreme_mem hc hC, side_primes hc hδ hg, eventually_gt_atTop 0]
      with X hm hh hX
    obtain ⟨p, hp, q, hq, hp', hq'⟩ := hh
    have hn : (sample c C X).Nonempty := ⟨p,hp⟩
    have hx : 0 < (X : ℝ) := by positivity
    have hfirst : firstPrime c C X ≤ p := by
      rw [firstPrime, dite_eq_left hn]
      exact Finset.min'_le _ _ hp
    have hlast : q ≤ lastPrime c C X := by
      rw [lastPrime, dite_eq_left hn]
      exact Finset.le_max' _ _ hq
    have hf := (lt_div_iff₀ hx).mpr (mem.mp hm.1).2.1
    have hl := (div_le_iff₀ hx).mpr (mem.mp hm.2).2.2
    have hf' := (div_le_iff₀ hx).mpr
      ((Nat.cast_le.mpr hfirst).trans hp')
    have hl' : C - 2*δ ≤ (lastPrime c C X : ℝ) / X := by
      apply (le_div_iff₀ hx).mpr
      exact hq'.trans ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hlast))
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [Real.dist_eq]
    exact (hs ε hε).mono fun _ h => h.1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [Real.dist_eq]
    exact (hs ε hε).mono fun _ h => h.2

/-- The unrounded lower limit used in the paper. We take the liminf
in the extended reals since the quotient need not be bounded above. -/
theorem extreme_liminf (hc : 0 < c) (hC : c < C) (hθ : 0 < θ)
    (hv : FullAdmissible (sample c C) A B s)
    (hcut : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) :
    ((C * Real.exp (s : ℝ) / (c * θ) : ℝ) : EReal) ≤
      liminf (fun X => ((Real.log (mersenne (lastPrime c C X)) / Real.log (A X) : ℝ) : EReal))
        atTop := by
  let r (X : ℕ) := gilliesMean (firstPrime c C X) (A X) (B X)
  have hr : Tendsto r atTop (𝓝 (s : ℝ)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [extreme_mem hc hC, hv.means_converge ε hε] with X hm hm'
    rw [Real.dist_eq]
    exact hm' _ hm.1
  obtain ⟨hl, hu⟩ := extreme_limits hc hC
  have ht : Tendsto (fun X => ((lastPrime c C X : ℝ) - 1) / X) atTop (𝓝 C) := by
    have hh := hu.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [sub_zero, sub_div] using hh
  have hf := (ht.mul ((Real.continuous_exp.tendsto _).comp hr)).div (hl.mul_const θ) (mul_pos hc hθ).ne'
  apply (EReal.tendsto_coe.mpr hf).liminf_eq.symm.le.trans
  refine liminf_le_liminf ?_
  filter_upwards [extreme_mem hc hC, hv.windows, hcut, eventually_gt_atTop 0]
    with X hm hw hcu hX
  let p := firstPrime c C X
  let q := lastPrime c C X
  obtain ⟨hprime, hA, hAB, _⟩ := hw _ hm.1
  have hq := (mem.mp hm.2).1.pos
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hq0 : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
  have hb : Real.log (A X) ≤ Real.exp (-r X) * (θ * ((p : ℝ) * Real.log 2)) :=
    upper_from_mean hA hAB hprime (hcu _ hm.1) hθ le_rfl
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at hb
  apply EReal.coe_le_coe_iff.mpr
  change ((q : ℝ) - 1) / X * Real.exp (r X) / ((p : ℝ) / X * θ) ≤ _
  rw [show ((q : ℝ) - 1) / X * Real.exp (r X) / ((p : ℝ) / X * θ) =
    ((q : ℝ) - 1) * Real.exp (r X) / (p * θ) by field_simp]
  apply (div_le_div_iff₀ (mul_pos hp0 hθ) (Real.log_pos hA)).mpr
  calc
    _ = ((q : ℝ) - 1) * (Real.exp (r X) * Real.log (A X)) := by ring
    _ ≤ ((q : ℝ) - 1) * (θ * ((p : ℝ) * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hb hq0
    _ = (((q : ℝ) - 1) * Real.log 2) * (p * θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (log_bounds hq).1 (mul_pos hp0 hθ).le

end PrimeFactorWindows.Blocks
