module

public import Gillies.Polynomial

@[expose] public section

/-!
No rate of total variation convergence can hold over the whole class of
subpower endpoints. Both endpoints below are strictly increasing. Their
logarithms have nonincreasing successive increments tending to zero. The
mean is exactly s eventually, with every dyadic prime included. The
obstruction remains valid if the test counts must grow arbitrarily slowly.
-/
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Slow
open PrimeFactorWindows.Polynomial

/-- A nondecreasing diagonal choice. P n X holds for every sufficiently
large X once n is fixed. The selected n still tends to infinity. -/
theorem diagonal {P : ℕ → ℕ → Prop} (hp : ∀ n, ∀ᶠ X in atTop, P n X) :
    ∃ u : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧ ∀ᶠ X in atTop, P (u X) X := by
  classical
  let Q := fun X n : ℕ => ∀ Y ≥ X, P n Y
  let u := fun X : ℕ => Nat.findGreatest (Q X) X
  have he (n : ℕ) : ∀ᶠ X in atTop, Q X n := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hp n)
    exact (eventually_ge_atTop m).mono fun _ h _ h' => hm _ (h.trans h')
  refine ⟨u, ?_, ?_, ?_⟩
  · intro X Y h
    exact Nat.findGreatest_mono (P := Q X) (Q := Q Y)
      (fun _ hx _ ht => hx _ (h.trans ht)) h
  · apply tendsto_atTop.2
    intro n
    filter_upwards [he n, eventually_ge_atTop n] with X h h'
    exact Nat.le_findGreatest (P := Q X) h' h
  · filter_upwards [he 0] with X h
    exact Nat.findGreatest_spec (P := Q X) (Nat.zero_le X) h X le_rfl

def slope (n : ℕ) := 1 / ((n : ℝ) + 1)

def path (u : ℕ → ℕ) (X : ℕ) := ∑ t ∈ Finset.range X, slope (u t)

theorem slope_pos (n : ℕ) : 0 < slope n := by unfold slope; positivity

theorem slope_anti : Antitone slope := by
  intro n m h
  unfold slope
  gcongr

theorem slope_limit : Tendsto slope atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem path_limit {u : ℕ → ℕ} (ht : Tendsto u atTop atTop) :
    Tendsto (fun X => path u X / X) atTop (𝓝 0) := by
  simpa only [path, div_eq_inv_mul, Function.comp_def] using (slope_limit.comp ht).cesaro

theorem path_lower {u : ℕ → ℕ} (hm : Monotone u) (X : ℕ) :
    slope (u X) * (X : ℝ) ≤ path u X := by
  calc
    _ = ∑ _t ∈ Finset.range X, slope (u X) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ ht => slope_anti (hm (Finset.mem_range.mp ht).le)

def ends (u : ℕ → ℕ) (d : ℝ) (X : ℕ) := (2 : ℝ) ^ (d * path u X)

def step (F : ℕ → ℝ) (X : ℕ) := Real.log (F (X+1)) - Real.log (F X)

structure Regular (F : ℕ → ℝ) : Prop where
  increasing : StrictMono F
  concave : Antitone (step F)
  small : Tendsto (step F) atTop (𝓝 0)
  sublinear : Tendsto (fun X => Real.log (F X) / (X : ℝ)) atTop (𝓝 0)
  ratio : Tendsto (fun X => F (X+1) / F X) atTop (𝓝 1)

theorem regular {u : ℕ → ℕ} (hm : Monotone u) (ht : Tendsto u atTop atTop)
    {d : ℝ} (hd : 0 < d) : Regular (ends u d) := by
  have hs : ∀ X, step (ends u d) X = (d * Real.log 2) * slope (u X) := by
    intro X
    rw [step, ends, ends, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
    unfold path
    rw [Finset.sum_range_succ]
    ring
  have hpos := mul_pos hd Blocks.log_two_pos
  have ht' : Tendsto (step (ends u d)) atTop (𝓝 0) := by
    simpa only [funext hs, Function.comp_def, mul_zero] using
      ((slope_limit.comp ht).const_mul (d * Real.log 2))
  refine ⟨?_, ?_, ht', ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro X
    have hl := (mul_pos hpos (slope_pos (u X)))
    rw [← hs, step, sub_pos] at hl
    exact (Real.log_lt_log_iff (by unfold ends; positivity) (by unfold ends; positivity)).mp hl
  · intro X Y h
    rw [hs, hs]
    exact mul_le_mul_of_nonneg_left (slope_anti (hm h)) hpos.le
  · have hh := (path_limit ht).const_mul (d * Real.log 2)
    rw [mul_zero] at hh
    apply hh.congr
    intro X
    rw [ends, Real.log_rpow (by norm_num)]
    ring
  · have hh := (Real.continuous_exp.tendsto 0).comp ht'
    rw [Real.exp_zero] at hh
    apply hh.congr
    intro X
    rw [Function.comp_apply, step, Real.exp_sub, Real.exp_log (by unfold ends; positivity),
      Real.exp_log (by unfold ends; positivity)]


def index (d : ℝ) (n : ℕ) := ⌈2 / (d * slope n)⌉₊ + n

theorem lower_scale {u : ℕ → ℕ} (hm : Monotone u) {d : ℝ} (hd : 0 < d) (X : ℕ) :
    Blocks.lower (d * slope (u X)) X ≤ ends u d X := by
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (path_lower hm X) hd.le

theorem select {s : NNReal} {d : ℝ} {e : ℕ → ℝ} {h : ℕ → ℕ}
    (hs : 0 < s) (hd : 0 < d) (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto h atTop atTop) :
    ∃ u : ℕ → ℕ, Monotone u ∧ Tendsto u atTop atTop ∧ ∀ᶠ X : ℕ in atTop,
      4 * (X : ℝ) < ends u d X ∧ index d (u X) ≤ h X ∧
      (u X : ℝ) * |e X| < (poissonMeasure s).real {index d (u X)} := by
  let P := fun (n X : ℕ) => 4 * (X : ℝ) < Blocks.lower (d * slope n) X ∧
    index d n ≤ h X ∧ (n : ℝ) * |e X| < (poissonMeasure s).real {index d n}
  have hp : ∀ n, ∀ᶠ X in atTop, P n X := by
    intro n
    have hg := Blocks.above (mul_pos hd (slope_pos n)) (by norm_num : (0 : ℝ) < 2)
    have hl := he.abs.const_mul (n : ℝ)
    rw [abs_zero, mul_zero] at hl
    filter_upwards [hg, hh.eventually_ge_atTop (index d n),
      hl.eventually_lt_const (poissonMeasure_real_singleton_pos (index d n) hs)]
      with X hX hi hr
    exact ⟨by linarith, hi, hr⟩
  obtain ⟨u, hm, ht, hu⟩ := diagonal hp
  exact ⟨u, hm, ht, hu.mono fun X hx => ⟨hx.1.trans_le (lower_scale hm hd X), hx.2⟩⟩

theorem cap {u : ℕ → ℕ} (hm : Monotone u) {d : ℝ} (hd : 0 < d)
    {X p : ℕ} (hx : 2 ≤ X) (hp : p ∈ block X) :
    realCount (ends u d X) (ends u 1 X) p < index d (u X) := by
  obtain ⟨hpr, _, hup⟩ := Small.block_bounds hx hp
  have ha := mul_pos hd (slope_pos (u X))
  have hl := lower_scale hm hd X
  have hx' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hone : 1 < Blocks.lower (d * slope (u X)) X :=
    Real.one_lt_rpow one_lt_two (mul_pos ha hx')
  apply realCount_lt_of_pow hpr.pos (hone.trans_le hl)
  have h := Blocks.cap_pow ha (show (p : ℝ) ≤ 2 * X by exact_mod_cast hup.le)
  exact h.trans_le ((pow_le_pow_left₀ (zero_lt_one.trans hone).le hl _).trans
    (pow_le_pow_right₀ (hone.le.trans hl) (Nat.le_add_right _ _)))

theorem ratio {u : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (h1 : d < 1)
    (hl : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) < ends u d X) :
    Tendsto (fun X => ends u 1 X / ends u d X) atTop atTop := by
  have ht := tendsto_atTop_mono' _ (hl.mono (fun _ hx => hx.le))
    (Blocks.linear (by norm_num : (0 : ℝ) < 4))
  have hh := (tendsto_rpow_atTop (sub_pos.mpr ((one_lt_div hd).mpr h1))).comp ht
  apply hh.congr
  intro X
  change (ends u d X) ^ ((1 : ℝ) / d - 1) = _
  rw [Real.rpow_sub (by unfold ends; positivity), Real.rpow_one]
  unfold ends
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show d * path u X * (1 / d) = 1 * path u X by field_simp]


theorem exact_mean {u : ℕ → ℕ} {d : ℝ} {s : NNReal} {X p : ℕ}
    (he : Real.log (1 / d) = (s : ℝ)) (hl : 4 * (X : ℝ) < ends u d X)
    (hx : 2 ≤ X) (hp : p ∈ block X) :
    gilliesMean p (ends u d X) (ends u 1 X) = s := by
  have hup : (p : ℝ) < 2 * X := by exact_mod_cast (Small.block_bounds hx hp).2.2
  have h1 : 2 * (p : ℝ) ≤ ends u d X := by linarith
  have hpath : 0 < path u X := by
    exact Finset.sum_pos (fun t _ => slope_pos (u t))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [gilliesMean, max_eq_left h1, ends, ends,
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num),
    mul_div_mul_right _ _ Blocks.log_two_pos.ne', mul_div_mul_right _ _ hpath.ne']
  exact he

theorem admissible {u : ℕ → ℕ} {d : ℝ} {s : NNReal}
    (hm : Monotone u) (ht : Tendsto u atTop atTop)
    (hs : 0 < s) (hd : 0 < d) (h1 : d < 1) (he : Real.log (1 / d) = (s : ℝ))
    (hl : ∀ᶠ X : ℕ in atTop, 4 * (X : ℝ) < ends u d X) :
    FullAdmissible block (ends u d) (ends u 1) s := by
  have hr := ratio hd h1 hl
  have hu := power_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (Eventually.of_forall (fun X => show 0 < ends u 1 X by unfold ends; positivity))
    (regular hm ht zero_lt_one).sublinear
  have hb : ∀ᶠ X in atTop, 1 < ends u d X ∧ ends u d X < ends u 1 X := by
    filter_upwards [hl, hr.eventually_gt_atTop 1, eventually_ge_atTop 2] with X h h' hx
    have hx' : (2 : ℝ) ≤ X := by exact_mod_cast hx
    have ha : 1 < ends u d X := by linarith
    exact ⟨ha, (one_lt_div (zero_lt_one.trans ha)).mp h'⟩
  have hblock : block = Blocks.sample 1 2 := funext fun X => (Blocks.dyadic X).symm
  refine ⟨⟨hs, block_card_tendsto (by decide : 0 < 1) (by decide : 1 < 2)
    (by decide : 1 ≤ 1), hr, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hblock]
    exact Blocks.numbers zero_lt_one 2
  · filter_upwards [hu, hb, eventually_ge_atTop 2] with X h h' hx p hp
    rw [Real.sqrt_eq_rpow]
    exact ⟨(Small.block_bounds hx hp).1, h'.1, h'.2, h p hp⟩
  · intro ε hε
    filter_upwards [hl, eventually_ge_atTop 2] with X h hx p hp
    simpa [exact_mean he h hx hp]
  · filter_upwards [hl, hb, eventually_ge_atTop 2] with X h h' hx p hp
    have hp' : (p : ℝ) < 2 * X := by exact_mod_cast (Small.block_bounds hx hp).2.2
    linarith [h'.2]
  · rw [hblock]
    exact Blocks.exponents zero_lt_one 2


/-- Against any prescribed rate e, the same regular windows and a common
test count work simultaneously for all choices of sampling weights. -/
structure Obstruction (s : NNReal) (e : ℕ → ℝ) (h : ℕ → ℕ)
    (A B : ℕ → ℝ) (k : ℕ → ℕ) : Prop where
  valid : FullAdmissible block A B s
  lower_regular : Regular A
  upper_regular : Regular B
  exact_rate : ∀ᶠ X in atTop, ∀ p ∈ block X, gilliesMean p (A X) (B X) = s
  moving : Tendsto k atTop atTop
  slow : ∀ᶠ X in atTop, k X ≤ h X
  cap : ∀ᶠ X in atTop, ∀ p ∈ block X, realCount (A X) (B X) p < k X
  dominates : ∀ C : ℝ, ∀ᶠ X in atTop, C * |e X| < (poissonMeasure s).real {k X}

theorem no_universal_rate {s : NNReal} {e : ℕ → ℝ} {h : ℕ → ℕ}
    (hs : 0 < s) (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto h atTop atTop) :
    ∃ (A B : ℕ → ℝ) (k : ℕ → ℕ), Obstruction s e h A B k := by
  let d := Real.exp (-(s : ℝ))
  have hd : 0 < d := Real.exp_pos _
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h1 : d < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs')
  have hl : Real.log (1 / d) = (s : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  obtain ⟨u, hm, ht, hu⟩ := select hs hd he hh
  have hx := hu.mono fun _ h => h.1
  refine ⟨ends u d, ends u 1, fun X => index d (u X),
    admissible hm ht hs hd h1 hl hx, regular hm ht hd, regular hm ht zero_lt_one,
    ?_, ?_, hu.mono (fun _ h => h.2.1), ?_, ?_⟩
  · filter_upwards [hx, eventually_ge_atTop 2] with X h hX p hp
    exact exact_mean hl h hX hp
  · exact tendsto_atTop_mono (fun X => Nat.le_add_left _ _) ht
  · filter_upwards [eventually_ge_atTop 2] with X hX p hp
    exact cap hm hd hX hp
  · intro C
    filter_upwards [hu, (tendsto_natCast_atTop_atTop.comp ht).eventually_ge_atTop C] with X h h'
    exact (mul_le_mul_of_nonneg_right h' (abs_nonneg (e X))).trans_lt h.2.2


structure Defies (μ : ℕ → ProbabilityMeasure ℕ) (s : NNReal) (e : ℕ → ℝ)
    (k : ℕ → ℕ) : Prop where
  atom_zero : ∀ᶠ X in atTop, (μ X : Measure ℕ).real {k X} = 0
  tv : ∀ C : ℝ, ∀ᶠ X in atTop, C * |e X| <
    totalVariation (μ X) (poissonMeasure s).toProbabilityMeasure

variable {s : NNReal} {e : ℕ → ℝ} {h : ℕ → ℕ} {A B : ℕ → ℝ} {k : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure ℕ}

theorem Obstruction.defies (w : Obstruction s e h A B k)
    (hz : ∀ᶠ X in atTop, (μ X : Measure ℕ).real (Set.Ici (k X)) = 0) :
    Defies μ s e k := by
  constructor
  · filter_upwards [hz] with X hx
    exact le_antisymm ((measureReal_mono
      (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))).trans hx.le) measureReal_nonneg
  · intro C
    filter_upwards [hz, w.dominates C] with X hx hc
    exact hc.trans_le ((measureReal_mono
      (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))).trans (tv_of_missing_tail hx s))

theorem Obstruction.weighted (w : Obstruction s e h A B k)
    (hlaws : ∀ᶠ X in atTop, IsWeightedCountLaw (block X) (realCount (A X) (B X)) (μ X)) :
    Defies μ s e k := by
  apply w.defies
  filter_upwards [hlaws, w.cap] with X hl hc
  exact weighted_tail_zero hl hc

theorem Obstruction.empirical (w : Obstruction s e h A B k) :
    Defies (fun X => empiricalLaw (block X) (realCount (A X) (B X))) s e k := by
  apply w.defies
  filter_upwards [w.valid.sample_grows.eventually_gt_atTop 0, w.cap] with X hn hc
  exact empirical_tail_zero (Finset.card_pos.mp hn) hc

end PrimeFactorWindows.Slow
