module

public import Gillies.Jump

@[expose] public section

/-!
# Fixed upper multipliers

On each sample X < p ≤ 2X the actual counts for dX, 4 ≤ d ≤ 6, are the
same indicators. The predicted mean for a given d is equivalent to an
asymptotic for the cumulative number of prime pairs in one residue class.
A dyadic contraction handles the passage from differences to the cumulative
count without any assumption about independence or equidistribution.
-/

open Filter Asymptotics
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Fixed
noncomputable section

/-! ## A dyadic convergence lemma -/

/-- A vanishing forcing term and an eventual contraction at both children
of each index force convergence along all integers. -/
theorem dyadic_convergence {F : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ 1 →
      |F (2*n+i) - a| ≤ 3/4 * |F n - a| + ε) :
    Tendsto F atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/8) (by positivity))
  let M := (∑ i ∈ Finset.range (2*N+2), |F i - a|) + ε
  have hm : ε ≤ M := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have bound : ∀ n : ℕ, |F n - a| ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 2*N+2
      · have hb := Finset.single_le_sum (f := fun i => |F i - a|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn)
        exact hb.trans (le_add_of_nonneg_right hε.le)
      · have hb := hN (n/2) (by omega) (n%2) (by omega)
        rw [show 2*(n/2)+n%2 = n by omega] at hb
        linarith [ih (n/2) (by omega)]
  have iter (k : ℕ) :
      ∀ᶠ n : ℕ in atTop, |F n - a| ≤ (3/4)^k * M + ε/2 := by
    induction k with
    | zero =>
      apply Eventually.of_forall
      intro n
      simp only [pow_zero, one_mul]
      exact (bound n).trans (le_add_of_nonneg_right (by positivity))
    | succ k ih =>
      obtain ⟨K,hK⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop (2*N+2*K)] with n hn
      have hb := hN (n/2) (by omega) (n%2) (by omega)
      rw [show 2*(n/2)+n%2 = n by omega] at hb
      rw [pow_succ]
      linarith only [hb, hK (n/2) (by omega)]
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).mul_const M
  rw [zero_mul] at hp
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds (by positivity : 0 < ε/2))).exists
  filter_upwards [iter k] with n hn
  rw [Real.dist_eq]
  linarith

/-! ## The cumulative prime-pair count -/

def pairs (n : ℕ) : Finset ℕ :=
  (Nat.primesLE n).filter (fun p => (2*p+1).Prime ∧ p % 4 = 3)

def Y (n : ℕ) : ℝ := (pairs n).card

def Yreal (x : ℝ) : ℝ := Y ⌊x⌋₊

theorem mem_pairs {n p : ℕ} :
    p ∈ pairs n ↔ p.Prime ∧ p ≤ n ∧ (2*p+1).Prime ∧ p % 4 = 3 := by
  simp only [pairs, Finset.mem_filter, Nat.mem_primesLE]
  tauto

theorem pairs_mono : Monotone pairs := by
  intro m n hm p hp
  obtain ⟨hP,hpm,hq,hc⟩ := mem_pairs.mp hp
  exact mem_pairs.mpr ⟨hP,hpm.trans hm,hq,hc⟩

theorem Y_mono : Monotone Y :=
  fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (pairs_mono h))

theorem Y_change (n i : ℕ) (hi : i ≤ 1) : |Y (n+i) - Y n| ≤ 1 := by
  have hsub : pairs (n+i) ⊆ insert (n+1) (pairs n) := by
    intro p hp
    obtain ⟨hP,hpn,hq,hc⟩ := mem_pairs.mp hp
    rw [Finset.mem_insert, mem_pairs]
    by_cases h : p = n+1
    · exact .inl h
    · exact .inr ⟨hP,by omega,hq,hc⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr (Y_mono (Nat.le_add_right n i))), sub_le_iff_le_add]
  unfold Y
  rw [add_comm (1 : ℝ)]
  exact_mod_cast hcard

private theorem pair_divides {p : ℕ} (hmod : p % 4 = 3) (hq : (2*p+1).Prime) :
    2*p+1 ∈ (mersenne p).primeFactors := by
  let q := 2*p+1
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by unfold q; omega
  have hsq : IsSquare (2 : ZMod q) :=
    (ZMod.exists_sq_eq_two_iff hq2).mpr (by unfold q; omega)
  obtain ⟨x,hx⟩ := hsq
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by unfold q; omega)
  have hx0 : x ≠ 0 := by
    intro h
    exact htwo (by rw [hx,h,mul_zero])
  have hpow : (2 : ZMod q)^p = 1 := by
    rw [hx, ← sq, ← pow_mul, show 2*p = q-1 by unfold q; omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hd : q ∣ mersenne p := by
    rw [← ZMod.natCast_eq_zero_iff]
    unfold mersenne
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^p from Nat.succ_le_of_lt (by positivity)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hpow, sub_self]
  have hpos : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) (by omega)
  exact Nat.mem_primeFactors.mpr ⟨hq,hd,by unfold mersenne; omega⟩

theorem indicator_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    2*p+1 ∈ (mersenne p).primeFactors ↔ (2*p+1).Prime ∧ p % 4 = 3 := by
  constructor
  · intro h
    have hq := Nat.prime_of_mem_primeFactors h
    obtain ⟨k,hk,he,hm⟩ := Small.divisor_constraints hp hp2 hq (Nat.dvd_of_mem_primeFactors h)
    have hkp : 2 * k * p = 2 * p := by omega
    have hke : 2 * k = 2 := Nat.eq_of_mul_eq_mul_right hp.pos hkp
    exact ⟨hq, by omega⟩
  · exact fun h => pair_divides h.2 h.1

/-! ## Exact identification on every dyadic block -/

def observed (u : ℕ) (B : ℝ) : ℝ :=
  ∑ p ∈ Jump.sample 2 u, (realCount (Real.sqrt u) B p : ℝ)

def meanRatio (u : ℕ) (B : ℝ) : ℝ :=
  (observed u B / (Jump.sample 2 u).card) /
    (Jump.prediction 2 u B / (Jump.sample 2 u).card)

def matchesMean (d : ℝ) : Prop :=
  Tendsto (fun u : ℕ => meanRatio u (d * u)) atTop (𝓝 1)

def K (d : ℝ) := 1 + log (d / 8)

theorem sample_eq (u : ℕ) : Jump.sample 2 u = primeBlock 1 2 1 u := by
  ext p
  rw [Jump.mem_sample (by norm_num), primeBlock, Finset.mem_filter, Finset.mem_Icc]
  have hi : (p : ℝ) ≤ 2 * u ↔ p ≤ 2 * u := by norm_cast
  rw [hi, one_mul]
  grind

theorem observed_eq {u : ℕ} (hu : 2 ≤ u) {B : ℝ} (hl : 4 * (u : ℝ) ≤ B)
    (hh : B ≤ 6 * u) : observed u B = Y (2*u) - Y u := by
  have he : (Jump.sample 2 u).filter (fun p => (2*p+1).Prime ∧ p % 4 = 3) =
      pairs (2*u) \ pairs u := by
    ext p
    rw [Finset.mem_filter, Jump.mem_sample (by norm_num), Finset.mem_sdiff,
      mem_pairs, mem_pairs, show (p : ℝ) ≤ 2 * u ↔ p ≤ 2 * u by norm_cast]
    grind
  have hsub := pairs_mono (show u ≤ 2*u by omega)
  calc
    observed u B =
        ∑ p ∈ Jump.sample 2 u, if (2*p+1).Prime ∧ p % 4 = 3 then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := (Jump.mem_sample (by norm_num : (1:ℝ)<2)).mp hp
      rw [sample_eq] at hp
      simp only [Small.count_eq_indicator hu hp hl hh, Small.indicator, indicator_iff hp'.1
        (by have := hp'.2.1; omega)]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_boole, he, Finset.card_sdiff_of_subset hsub,
        Nat.cast_sub (Finset.card_le_card hsub), Y, Y]

theorem meanRatio_eq :
    ∀ᶠ u in atTop, ∀ B : ℝ, meanRatio u B = observed u B / Jump.prediction 2 u B := by
  filter_upwards [(Jump.sample_grows (by norm_num : (1:ℝ)<2)).eventually_gt_atTop 0] with u hu
  intro B
  have hn : (0 : ℝ) < (Jump.sample 2 u).card := by exact_mod_cast hu
  rw [meanRatio, div_div_div_cancel_right₀ hn.ne']

theorem K_eq {d : ℝ} (hd : 0 < d) : K d = Jump.coefficient 2 d := by
  have he : log 8 = log 2 + log (2 * 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [K, Real.log_div hd.ne' (by norm_num), he, Jump.coefficient]
  ring

theorem K_pos {d : ℝ} (hd : 4 ≤ d) : 0 < K d := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 4) hd
  have h2 := Jump.c_pos (by norm_num : (1:ℝ)<2)
  rw [K_eq (by linarith : 0 < d), Jump.coefficient]
  unfold Jump.c at h2
  norm_num
  linarith

theorem prediction_limit {d : ℝ} (hd : 4 ≤ d) :
    Tendsto (fun u : ℕ => Jump.prediction 2 u (d*u) * Jump.scale u) atTop (𝓝 (K d)) := by
  have hd0 : 0 < d := by linarith
  rw [K_eq hd0]
  have h : Tendsto (fun u : ℕ => d*u / (u : ℝ)) atTop (𝓝 d) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with u hu
    exact (mul_div_cancel_right₀ d (by positivity : (u:ℝ) ≠ 0)).symm
  apply Jump.prediction_limit (by norm_num : (1:ℝ)<2) hd0 tendsto_id h
  exact Eventually.of_forall fun u => mul_le_mul_of_nonneg_right (by norm_num; exact hd)
    (Nat.cast_nonneg u)

theorem matches_iff_difference {d : ℝ} (hd : 4 ≤ d) (hd6 : d ≤ 6) :
    matchesMean d ↔
      Tendsto (fun u : ℕ => (Y (2*u) - Y u) * Jump.scale u) atTop (𝓝 (K d)) := by
  have h := prediction_limit hd
  have hk := K_pos hd
  have ho : ∀ᶠ u in atTop,
      meanRatio u (d*u) = (Y (2*u) - Y u) / Jump.prediction 2 u (d*u) := by
    filter_upwards [meanRatio_eq, eventually_ge_atTop 2] with u hm hu
    rw [hm, observed_eq hu (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg u))
      (mul_le_mul_of_nonneg_right hd6 (Nat.cast_nonneg u))]
  constructor
  · intro hm
    unfold matchesMean at hm
    have H := hm.mul h
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [ho, h.eventually_const_lt hk] with u hu hp
    have hn := left_ne_zero_of_mul (ne_of_gt hp)
    rw [hu, ← mul_assoc, div_mul_cancel₀ _ hn]
  · intro ht
    have H := ht.div h hk.ne'
    rw [div_self hk.ne'] at H
    apply H.congr'
    filter_upwards [ho, eventually_ge_atTop 2] with u hu hx
    rw [hu, Pi.div_apply, mul_div_mul_right _ _ (Jump.scale_pos hx).ne']

/-! ## From dyadic differences to the asymptotic for Y -/

theorem child_scale_ratio (i : ℕ) :
    Tendsto (fun u : ℕ => Jump.scale (2*u+i) / Jump.scale u) atTop (𝓝 (1/2)) := by
  have hq : Tendsto (fun u : ℕ => (↑(2*u+i) : ℝ) / u) atTop (𝓝 2) := by
    refine Jump.ratio_of_bounded_diff tendsto_id (C := i) ?_
    apply Eventually.of_forall
    intro u
    simp
  have hl := Jump.log_ratio_limit (by norm_num : (0:ℝ)<2) tendsto_id hq
  have h := (hl.pow 2).div hq (by norm_num)
  rw [one_pow] at h
  refine h.congr' ?_
  apply Eventually.of_forall
  intro u
  simp only [Pi.div_apply, id_eq, Jump.scale, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem child_limit {a : ℝ}
    (h : Tendsto (fun u : ℕ => (Y (2*u) - Y u) * Jump.scale u) atTop (𝓝 a))
    {i : ℕ} (hi : i ≤ 1) :
    Tendsto (fun u : ℕ => (Y (2*u+i) - Y u) * Jump.scale u) atTop (𝓝 a) := by
  have hh := h.add Jump.scale_limit
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hh
  · filter_upwards [eventually_ge_atTop 2] with u hu
    exact mul_le_mul_of_nonneg_right (sub_le_sub (Y_mono (Nat.le_add_right (2*u) i)) (le_refl (Y u)))
      (Jump.scale_pos hu).le
  · filter_upwards [eventually_ge_atTop 2] with u hu
    have hg := mul_le_mul_of_nonneg_right (abs_le.mp (Y_change (2*u) i hi)).2
      (Jump.scale_pos hu).le
    linarith

private theorem child_contraction {a : ℝ}
    (h : Tendsto (fun u : ℕ => (Y (2*u) - Y u) * Jump.scale u) atTop (𝓝 a))
    {i : ℕ} (hi : i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, |Y (2*u+i) * Jump.scale (2*u+i) - a| ≤
      3/4 * |Y u * Jump.scale u - a| + ε := by
  have hq := child_scale_ratio i
  have hd := (hq.mul ((child_limit h hi).add_const a)).sub_const a
  rw [show 1/2 * (a+a) - a = 0 by ring] at hd
  filter_upwards [eventually_ge_atTop 2, hq.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ)/2 < 3/4)), Metric.tendsto_nhds.mp hd ε hε] with u hu hqu he
  rw [Real.dist_eq, sub_zero] at he
  let q := Jump.scale (2*u+i) / Jump.scale u
  have hq0 : 0 < q := div_pos (Jump.scale_pos (by omega)) (Jump.scale_pos hu)
  have heq : Y (2*u+i) * Jump.scale (2*u+i) - a =
      q * (Y u * Jump.scale u - a) +
        (q * ((Y (2*u+i) - Y u) * Jump.scale u + a) - a) := by
    dsimp [q]
    have := Jump.scale_pos hu
    field_simp
    ring
  rw [heq]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_pos hq0]
  exact add_le_add (mul_le_mul_of_nonneg_right hqu.le (abs_nonneg _)) he.le

theorem difference_iff_cumulative (a : ℝ) :
    Tendsto (fun u : ℕ => (Y (2*u) - Y u) * Jump.scale u) atTop (𝓝 a) ↔
      Tendsto (fun u : ℕ => Y u * Jump.scale u) atTop (𝓝 a) := by
  constructor
  · intro h
    apply dyadic_convergence
    intro ε hε
    filter_upwards [child_contraction h (by decide : 0 ≤ 1) hε,
      child_contraction h (by decide : 1 ≤ 1) hε] with u h₀ h₁
    intro i hi
    interval_cases i <;> assumption
  · intro h
    have ht : Tendsto (fun u : ℕ => 2*u) atTop atTop :=
      tendsto_atTop_mono (fun u => show u ≤ 2*u by omega) tendsto_id
    have hq := child_scale_ratio 0
    simp only [Nat.add_zero] at hq
    have hl := ((h.comp ht).div hq (by norm_num)).sub h
    rw [show a / (1/2) - a = a by ring] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop 2] with u hu
    have h₁ := Jump.scale_pos hu
    have h₂ := Jump.scale_pos (u := 2*u) (by omega)
    simp only [Function.comp_apply, Pi.div_apply]
    field_simp

/-! ## Real arguments and the fixed-multiplier characterization -/

private theorem floor_log_ratio :
    Tendsto (fun x : ℝ => log (⌊x⌋₊ : ℝ) / log x) atTop (𝓝 1) := by
  have ht := tendsto_nat_floor_div_atTop (R := ℝ)
  have hl := ((ht.log one_ne_zero).div_atTop Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h0 := zero_lt_one.trans hx
  have hfl : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx.le
  rw [Real.log_div hfl.ne' h0.ne', sub_div, div_self (Real.log_pos hx).ne', sub_add_cancel]

theorem real_iff_nat (a : ℝ) :
    Tendsto (fun x : ℝ => Yreal x * (log x ^ 2 / x)) atTop (𝓝 a) ↔
      Tendsto (fun n : ℕ => Y n * Jump.scale n) atTop (𝓝 a) := by
  constructor
  · intro h
    simpa only [Yreal, Function.comp_def, Nat.floor_natCast, Jump.scale] using
      h.comp tendsto_natCast_atTop_atTop
  · intro h
    have H := ((h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul
      (tendsto_nat_floor_div_atTop (R := ℝ))).div (floor_log_ratio.pow 2) (by norm_num)
    rw [one_pow, div_one, mul_one] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ),
      (tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop 2] with x hx hf
    have hx0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    have hf' : 1 < (⌊x⌋₊:ℝ) := by exact_mod_cast hf
    have hf0 := zero_lt_one.trans hf'
    have hfl := Real.log_pos hf'
    simp only [Function.comp_apply, Pi.div_apply, Yreal, Jump.scale]
    field_simp

theorem real_iff_equivalent {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Yreal x * (log x ^ 2 / x)) atTop (𝓝 a) ↔
    IsEquivalent atTop Yreal (fun x : ℝ => a * x / log x ^ 2) := by
  have hn : ∀ᶠ x in atTop, a * x / log x ^ 2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    positivity
  rw [isEquivalent_iff_tendsto_one hn]
  constructor
  · intro h
    have H := h.div_const a
    rw [div_self ha.ne'] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    rw [Pi.div_apply]
    field_simp
  · intro h
    have H := h.mul_const a
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have h0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    rw [Pi.div_apply]
    field_simp

/-- For d in [4,6], Gillies' relative mean asymptotic holds for this
fixed multiplier exactly when the specified arithmetic asymptotic holds. -/
theorem fixed_multiplier_iff {d : ℝ} (hd : d ∈ Set.Icc (4:ℝ) 6) :
    matchesMean d ↔ IsEquivalent atTop Yreal (fun x : ℝ => (1 + log (d/8)) * x / log x ^ 2) := by
  rw [matches_iff_difference hd.1 hd.2, difference_iff_cumulative, ← real_iff_nat,
    real_iff_equivalent (K_pos hd.1)]
  rfl

theorem at_most_one {d e : ℝ} (hd : d ∈ Set.Icc (4:ℝ) 6) (he : e ∈ Set.Icc (4:ℝ) 6)
    (hdm : matchesMean d) (hem : matchesMean e) : d = e := by
  have h := tendsto_nhds_unique ((matches_iff_difference hd.1 hd.2).mp hdm)
    ((matches_iff_difference he.1 he.2).mp hem)
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he.1
  rw [K, K, add_right_inj] at h
  have heq := congrArg Real.exp h
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at heq
  linarith

end
end PrimeFactorWindows.Fixed
