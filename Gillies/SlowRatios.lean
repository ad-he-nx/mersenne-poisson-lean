module

public import Gillies.NoRate
public import Gillies.Modes

@[expose] public section

/-! Division by a positive tolerance in Theorem 7. The moving tail is
absent for every weighted law at each stage. The one fixed event has an
infinite limsup, also for any specified countable family of laws. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Slow
open PrimeFactorWindows.Polynomial

variable {s : NNReal} {e : ℕ → ℝ} {h : ℕ → ℕ} {A B : ℕ → ℝ} {k : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure ℕ}

/-- The product estimate includes the very first nonempty block. -/
theorem cap_all {u : ℕ → ℕ} (hm : Monotone u) {d : ℝ} (hd : 0 < d)
    {X p : ℕ} (hp : p ∈ block X) :
    realCount (ends u d X) (ends u 1 X) p < index d (u X) := by
  obtain ⟨hlh,hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo,hup⟩ := Finset.mem_Icc.mp hlh
  have ha := mul_pos hd (slope_pos (u X))
  have hl := lower_scale hm hd X
  have hx' : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hone : 1 < Blocks.lower (d * slope (u X)) X :=
    Real.one_lt_rpow one_lt_two (mul_pos ha hx')
  apply realCount_lt_of_pow hpr.pos (hone.trans_le hl)
  have hh := Blocks.cap_pow ha (show (p : ℝ) ≤ 2 * X by exact_mod_cast hup)
  exact hh.trans_le ((pow_le_pow_left₀ (zero_lt_one.trans hone).le hl _).trans
    (pow_le_pow_right₀ (hone.le.trans hl) (Nat.le_add_right _ _)))

/-- The diagonal construction with no exceptions to the count cutoff. -/
theorem obstruction_all (hs : 0 < s) (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto h atTop atTop) :
    ∃ (A B : ℕ → ℝ) (k : ℕ → ℕ), Obstruction s e h A B k ∧
      (∀ X, 0 < k X) ∧ ∀ X, ∀ p ∈ block X, realCount (A X) (B X) p < k X := by
  let d := Real.exp (-(s : ℝ))
  have hd : 0 < d := Real.exp_pos _
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have h1 : d < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs')
  have hl : Real.log (1 / d) = (s : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  obtain ⟨u, hm, ht, hu⟩ := select hs hd he hh
  have hx := hu.mono fun _ hr => hr.1
  have hc : ∀ X, ∀ p ∈ block X, realCount (ends u d X) (ends u 1 X) p < index d (u X) :=
    fun _ _ hp => cap_all hm hd hp
  refine ⟨ends u d, ends u 1, fun X => index d (u X),
    ⟨admissible hm ht hs hd h1 hl hx, regular hm ht hd, regular hm ht zero_lt_one,
     ?_, ?_, hu.mono (fun _ hr => hr.2.1), Eventually.of_forall hc, ?_⟩, ?_, hc⟩
  · filter_upwards [hx, eventually_ge_atTop 2] with X hb hX p hp
    exact exact_mean hl hb hX hp
  · exact tendsto_atTop_mono (fun X => Nat.le_add_left _ _) ht
  · intro C
    filter_upwards [hu, (tendsto_natCast_atTop_atTop.comp ht).eventually_ge_atTop C] with X hr hr'
    exact (mul_le_mul_of_nonneg_right hr' (abs_nonneg (e X))).trans_lt hr.2.2
  · intro X
    exact lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos (by norm_num)
      (mul_pos hd (slope_pos (u X))))) (Nat.le_add_right _ _)

theorem Obstruction.atom_small (w : Obstruction s e h A B k) :
    Tendsto (fun X => (poissonMeasure s).real {k X}) atTop (𝓝 0) :=
  (Modes.series (poissonMeasure s).toProbabilityMeasure).summable.tendsto_atTop_zero.comp w.moving

theorem Obstruction.atom_ratio (w : Obstruction s e h A B k) (hp : ∀ X, 0 < e X) :
    Tendsto (fun X => (poissonMeasure s).real {k X} / e X) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [w.dominates C] with X hx
  rw [abs_of_pos (hp X)] at hx
  exact ((lt_div_iff₀ (hp X)).mpr hx).le

theorem ratio_chain {P : ProbabilityMeasure ℕ} {j : ℕ} {r : ℝ} (hr : 0 < r)
    (hz : (P : Measure ℕ).real (Set.Ici j) = 0) (s : NNReal) :
    (poissonMeasure s).real {j} / r ≤ (poissonMeasure s).real (Set.Ici j) / r ∧
    (poissonMeasure s).real (Set.Ici j) / r ≤
      totalVariation P (poissonMeasure s).toProbabilityMeasure / r := by
  exact ⟨div_le_div_of_nonneg_right (measureReal_mono
    (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))) hr.le,
    div_le_div_of_nonneg_right (tv_of_missing_tail hz s) hr.le⟩

theorem Obstruction.tv_ratio (w : Obstruction s e h A B k) (hp : ∀ X, 0 < e X)
    (hz : ∀ᶠ X in atTop, (μ X : Measure ℕ).real (Set.Ici (k X)) = 0) :
    Tendsto (fun X => totalVariation (μ X) (poissonMeasure s).toProbabilityMeasure / e X)
      atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (w.atom_ratio hp)
  filter_upwards [hz] with X hx
  exact (ratio_chain (hp X) hx s).1.trans (ratio_chain (hp X) hx s).2

/-- An extended-real limsup is used since a real limsup cannot equal infinity. -/
def InfiniteLimsup (μ : ℕ → ProbabilityMeasure ℕ) (s : NNReal) (e : ℕ → ℝ) (E : Set ℕ) : Prop :=
  limsup (fun X => ENNReal.ofReal
    (|(μ X : Measure ℕ).real E - (poissonMeasure s).real E| / e X)) atTop = ⊤

theorem MissesRate.infinite {E : Set ℕ} (hw : MissesRate μ s e E) (hp : ∀ X, 0 < e X) :
    InfiniteLimsup μ s e E := by
  let f := fun X => ENNReal.ofReal (|(μ X : Measure ℕ).real E - (poissonMeasure s).real E| / e X)
  let L := limsup f atTop
  change L = ⊤
  by_contra hl
  have hh : ENNReal.ofReal (L.toReal + 1) ≤ L := by
    apply le_limsup_of_frequently_le'
    refine (hw (L.toReal + 1)).mono ?_
    intro X hx
    rw [abs_of_pos (hp X)] at hx
    exact ENNReal.ofReal_le_ofReal ((lt_div_iff₀ (hp X)).mpr hx).le
  have he := ENNReal.toReal_mono hl hh
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  linarith

theorem Obstruction.simultaneous_limsup {ι : Type*} [Countable ι] (w : Obstruction s e h A B k)
    (hp : ∀ X, 0 < e X) (laws : ι → ℕ → ProbabilityMeasure ℕ)
    (hlaws : ∀ i, ∀ᶠ X in atTop,
      IsWeightedCountLaw (block X) (realCount (A X) (B X)) (laws i X)) :
    ∃ E, ∀ i, InfiniteLimsup (laws i) s e E := by
  obtain ⟨E,hE⟩ := w.countable laws hlaws
  exact ⟨E, fun i => (hE i).infinite hp⟩

theorem Obstruction.weighted_ratios (w : Obstruction s e h A B k) (hp : ∀ X, 0 < e X)
    (hlaws : ∀ᶠ X in atTop, IsWeightedCountLaw (block X) (realCount (A X) (B X)) (μ X)) :
    (∀ᶠ X in atTop, (μ X : Measure ℕ).real (Set.Ici (k X)) = 0 ∧
      (poissonMeasure s).real {k X} / e X ≤
      totalVariation (μ X) (poissonMeasure s).toProbabilityMeasure / e X) ∧
    Tendsto (fun X => totalVariation (μ X) (poissonMeasure s).toProbabilityMeasure / e X)
      atTop atTop ∧ ∃ E, InfiniteLimsup μ s e E := by
  have hz : ∀ᶠ X in atTop, (μ X : Measure ℕ).real (Set.Ici (k X)) = 0 := by
    filter_upwards [hlaws,w.cap] with X hl hc
    exact weighted_tail_zero hl hc
  obtain ⟨E,hE⟩ := w.fixed (w.defies hz)
  refine ⟨?_,w.tv_ratio hp hz,E,hE.infinite hp⟩
  filter_upwards [hz] with X hx
  exact ⟨hx,(ratio_chain (hp X) hx s).1.trans (ratio_chain (hp X) hx s).2⟩

/-- This covers positive tolerances and arbitrary integer upper bounds.
The law at stage X is quantified *after* X in the finite-sample assertion. -/
theorem theorem_seven_ratios {H : ℕ → ℤ} (hs : 0 < s) (hp : ∀ X, 0 < e X)
    (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto H atTop atTop) :
    ∃ (A B : ℕ → ℝ) (k : ℕ → ℕ),
      Obstruction s e (fun X => (H X).toNat) A B k ∧
      (∀ᶠ X in atTop, (k X : ℤ) ≤ H X) ∧
      Tendsto (fun X => (poissonMeasure s).real {k X}) atTop (𝓝 0) ∧
      Tendsto (fun X => (poissonMeasure s).real {k X} / e X) atTop atTop ∧
      (∀ X, ∀ P : ProbabilityMeasure ℕ, IsWeightedCountLaw (block X)
        (realCount (A X) (B X)) P →
        (P : Measure ℕ).real (Set.Ici (k X)) = 0 ∧
        (poissonMeasure s).real {k X} / e X ≤
          totalVariation P (poissonMeasure s).toProbabilityMeasure / e X) ∧
      (∀ μ : ℕ → ProbabilityMeasure ℕ,
        (∀ᶠ X in atTop, IsWeightedCountLaw (block X) (realCount (A X) (B X)) (μ X)) →
        Tendsto (fun X => totalVariation (μ X) (poissonMeasure s).toProbabilityMeasure / e X)
          atTop atTop ∧ ∃ E, InfiniteLimsup μ s e E) ∧
      (let P := fun X => empiricalLaw (block X) (realCount (A X) (B X))
       (∀ X, (P X : Measure ℕ).real (Set.Ici (k X)) = 0 ∧
          (poissonMeasure s).real {k X} / e X ≤
            totalVariation (P X) (poissonMeasure s).toProbabilityMeasure / e X) ∧
       Tendsto (fun X => totalVariation (P X) (poissonMeasure s).toProbabilityMeasure / e X)
         atTop atTop ∧ ∃ E, InfiniteLimsup P s e E) := by
  have hh' : Tendsto (fun X => (H X).toNat) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hh.eventually_ge_atTop (N : ℤ)] with X hx
    omega
  obtain ⟨A,B,k,w,hk,hc⟩ := obstruction_all hs he hh'
  refine ⟨A,B,k,w,?_,w.atom_small,w.atom_ratio hp,?_,fun _ hl => (w.weighted_ratios hp hl).2,?_⟩
  · filter_upwards [w.slow,hh.eventually_ge_atTop 0] with X ha hb
    omega
  · intro X P hP
    have hz := weighted_tail_zero hP (hc X)
    exact ⟨hz,(ratio_chain (hp X) hz s).1.trans (ratio_chain (hp X) hz s).2⟩
  · let P := fun X => empiricalLaw (block X) (realCount (A X) (B X))
    have hz (X : ℕ) : (P X : Measure ℕ).real (Set.Ici (k X)) = 0 := by
      by_cases hn : (block X).Nonempty
      · exact empirical_tail_zero hn (hc X)
      simp [P, empiricalLaw, hn, measureReal_def, Set.indicator, (hk X).not_ge]
    obtain ⟨E,hE⟩ := w.fixed w.empirical
    refine ⟨?_,w.tv_ratio hp (Eventually.of_forall hz),E,hE.infinite hp⟩
    intro X
    exact ⟨hz X,(ratio_chain (hp X) (hz X) s).1.trans (ratio_chain (hp X) (hz X) s).2⟩

end PrimeFactorWindows.Slow
