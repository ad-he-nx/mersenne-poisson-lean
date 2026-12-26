module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Limits of Gillies’ Poisson model for prime factors of Mersenne numbers

The main declaration is PrimeFactorWindows.UP0338. It concerns distinct prime
factors of 2^p - 1, for p sampled uniformly from all primes in a proportional
block. The endpoints are real and common to the block. The Poisson rate may
vary with p and converge uniformly. The limit uses mathlib's topology on
ProbabilityMeasure ℕ. Both finite total variation bounds hold for arbitrary
sampling weights. Total variation is the supremum of absolute event errors.

AbcExtension proves consequences for the logarithmic masses of distinct factors
under an explicit rational abc hypothesis. The main disproof is unconditional.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace PrimeFactorWindows

def window (n a b : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => a ≤ q ∧ q ≤ b

theorem window_card_le_two {n a b : ℕ} (hn : 0 < n) (ha : 0 < a)
    (hcube : n < a ^ 3) : (window n a b).card ≤ 2 := by
  let s := window n a b
  have sub : s ⊆ n.primeFactors := Finset.filter_subset _ _
  have dvd : (∏ q ∈ s, q) ∣ n :=
    (Finset.prod_dvd_prod_of_subset s n.primeFactors id sub).trans (Nat.prod_primeFactors_dvd n)
  have lower : a ^ s.card ≤ ∏ q ∈ s, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun q hq => (Finset.mem_filter.mp hq).2.1
  change s.card ≤ 2
  by_contra! h
  have h3 : 3 ≤ s.card := by omega
  exact (not_le_of_gt hcube) ((Nat.pow_le_pow_right ha h3).trans (lower.trans (Nat.le_of_dvd hn dvd)))

noncomputable def frequency (k : ℕ) (sample : Finset ℕ) (value : ℕ → ℕ) (a b : ℕ) : ℝ :=
  ((sample.filter fun i => (window (value i) a b).card = k).card : ℝ) / sample.card

theorem exactlyThree_eq_zero {sample : Finset ℕ} {value : ℕ → ℕ} {a b : ℕ}
    (ha : 0 < a) (h : ∀ i ∈ sample, 0 < value i ∧ value i < a ^ 3) :
    frequency 3 sample value a b = 0 := by
  have he : (sample.filter fun i => (window (value i) a b).card = 3) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨his, hic⟩ := Finset.mem_filter.mp hi
    have hb := window_card_le_two (b := b) (h i his).1 ha (h i his).2
    omega
  simp [frequency, he]

theorem no_poisson_limit {f : ℕ → ℝ} {r : NNReal} (hr : 0 < r)
    (hf : ∀ᶠ m in atTop, f m = 0) :
    ¬ Tendsto f atTop (𝓝 ((poissonMeasure r).real {3})) := by
  intro h
  have he : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] f := hf.mono fun i hi => hi.symm
  have hz : Tendsto f atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' he
  exact (ne_of_gt (poissonMeasure_real_singleton_pos 3 hr)) (tendsto_nhds_unique h hz)

theorem window_geometry {p u v : ℕ} (huv : u < v) (hsq : 2 * v < p) (hc : p ≤ 3 * u) :
    (2 : ℕ) ^ u < 2 ^ v ∧ (2 ^ v) ^ 2 < mersenne p ∧
      0 < mersenne p ∧ mersenne p < (2 ^ u) ^ 3 := by
  have hpow : (2 : ℕ) ^ (v * 2 + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  have hone : (2 : ℕ) ^ 1 ≤ 2 ^ (v * 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hupper : (2 : ℕ) ^ p ≤ 2 ^ (u * 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (2 : ℕ) ^ u < 2 ^ v := Nat.pow_lt_pow_right (by decide) huv
  rw [pow_succ] at hpow
  norm_num at hone
  simp only [mersenne, ← pow_mul]
  omega

theorem power_window_mean {a b m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    Real.log (Real.log ((2 : ℝ) ^ (b * m)) / Real.log ((2 : ℝ) ^ (a * m))) =
      Real.log ((b : ℝ) / a) := by
  rw [Real.log_pow, Real.log_pow]
  push_cast
  congr 1
  have h₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have ha' : (a : ℝ) ≠ 0 := by positivity
  field_simp

/-- The factor-count law fails already on the singleton {3}. -/
theorem mersenne_frequency_cannot_converge {sample : ℕ → Finset ℕ} {u v : ℕ → ℕ} {r : NNReal}
    (hr : 0 < r) (h : ∀ᶠ m in atTop, ∀ p ∈ sample m,
      u m < v m ∧ 2 * v m < p ∧ p ≤ 3 * u m) :
    ¬ Tendsto (fun m => frequency 3 (sample m) mersenne (2 ^ u m) (2 ^ v m))
        atTop (𝓝 ((poissonMeasure r).real {3})) := by
  apply no_poisson_limit hr
  filter_upwards [h] with m hm
  apply exactlyThree_eq_zero (by positivity)
  intro p hp
  obtain ⟨huv, hsq, hc⟩ := hm p hp
  exact (window_geometry huv hsq hc).2.2

/-- Prime samples with a fixed proportional width contain arbitrarily many primes. -/
private theorem scaled_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, Nat.Prime p ∧ a * m < p ∧ (p : ℝ) ≤ b * m := by
  have he : 0 < (b - a) / a := div_pos (sub_pos.mpr hab) ha
  have ht : Tendsto (fun m : ℕ => a * (m : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Nat.eventually_exists_prime_mem_Ioc he)] with m hm
  obtain ⟨p, hp, hlo, hhi⟩ := hm
  refine ⟨p, hp, hlo, ?_⟩
  have heq : (1 + (b - a) / a) * (a * (m : ℝ)) = b * m := by
    field_simp
    ring
  exact heq ▸ hhi

private theorem many_primes {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, Nat.Prime p ∧ a * m < p ∧ (p : ℝ) ≤ b * m := by
  induction k generalizing b with
  | zero => exact Eventually.of_forall fun _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    let c := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    filter_upwards [ih hac, scaled_prime (ha.trans hac) hcb] with m hs hp
    obtain ⟨s, hs, hps⟩ := hs
    obtain ⟨p, hp, hlo, hhi⟩ := hp
    have hnew : p ∉ s := fun hmem => (not_le_of_gt hlo) (hps p hmem).2.2
    refine ⟨insert p s, by simp [hnew, hs], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp, (mul_le_mul_of_nonneg_right hac.le (Nat.cast_nonneg m)).trans_lt hlo, hhi⟩
    · exact ⟨(hps q hq).1, (hps q hq).2.1, (hps q hq).2.2.trans
        (mul_le_mul_of_nonneg_right hcb.le (Nat.cast_nonneg m))⟩

/-- An offset of 0 includes the lower endpoint. An offset of 1 excludes it. -/
def primeBlock (c d offset m : ℕ) : Finset ℕ :=
  (Finset.Icc (c * m + offset) (d * m)).filter Nat.Prime

theorem block_card_tendsto {c d offset : ℕ} (hc : 0 < c) (hcd : c < d) (ho : offset ≤ 1) :
    Tendsto (fun m => (primeBlock c d offset m).card) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have H := many_primes (a := (c : ℝ)) (b := (d : ℝ)) (by exact_mod_cast hc)
    (by exact_mod_cast hcd) k
  filter_upwards [H] with m hm
  obtain ⟨s, hs, hmem⟩ := hm
  rw [← hs]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hprime, hlo, hhi⟩ := hmem p hp
  have hl : c * m < p := by exact_mod_cast hlo
  have hu : p ≤ d * m := by exact_mod_cast hhi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hu⟩, hprime⟩

def endpoint (a m : ℕ) : ℕ := 2 ^ (a * m)

noncomputable def predictedMean (p a b : ℕ) : ℝ :=
  Real.log (Real.log (b : ℝ) / Real.log ((max a (2 * p) : ℕ) : ℝ))

noncomputable def rate (a b : ℕ) : NNReal := Real.toNNReal (Real.log ((b : ℝ) / a))

/-- The window ratio grows uniformly in the integer-threshold sense. The exponent
sample is uniform over its members and grows in cardinality. -/
structure Admissible (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal) : Prop where
  positive_rate : 0 < r
  sample_grows : Tendsto (fun m => (s m).card) atTop atTop
  ratio_grows : ∀ t : ℕ, ∀ᶠ m in atTop, t * A m ≤ B m
  mersennes_grow : ∀ t : ℕ, ∀ᶠ m in atTop, ∀ p ∈ s m, t ≤ mersenne p
  windows : ∀ᶠ m in atTop, ∀ p ∈ s m, Nat.Prime p ∧ 1 < A m ∧ A m < B m ∧
    B m ^ 2 < mersenne p ∧ predictedMean p (A m) (B m) = (r : ℝ)

def Witness (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal) : Prop :=
  Admissible s A B r ∧ ¬ Tendsto (fun m => frequency 3 (s m) mersenne (A m) (B m))
    atTop (𝓝 ((poissonMeasure r).real {3}))

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right m hm]

private theorem endpoint_ratio {a b : ℕ} (hab : a < b) (t : ℕ) :
    ∀ᶠ m in atTop, t * endpoint a m ≤ endpoint b m := by
  filter_upwards [eventually_ge_atTop t] with m hm
  calc
    t * endpoint a m ≤ 2 ^ m * endpoint a m :=
      Nat.mul_le_mul_right _ (hm.trans (Nat.lt_two_pow_self : m < 2 ^ m).le)
    _ = 2 ^ ((a + 1) * m) := by simp only [endpoint, ← pow_add]; ring_nf
    _ ≤ endpoint b m := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hab)

private theorem block_geometry {c d offset a b m p : ℕ} (hab : a < b) (hm : 0 < m)
    (hs : 2 * b < c ∨ 2 * b = c ∧ offset = 1) (hu : d ≤ 3 * a)
    (hp : p ∈ primeBlock c d offset m) :
    a * m < b * m ∧ 2 * (b * m) < p ∧ p ≤ 3 * (a * m) := by
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  refine ⟨Nat.mul_lt_mul_of_pos_right hab hm, ?_, ?_⟩
  · rw [← Nat.mul_assoc]
    rcases hs with hs | ⟨hs, ho⟩
    · have h := Nat.mul_lt_mul_of_pos_right hs hm
      omega
    · rw [hs]; omega
  · exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right m hu)

theorem block_witness {c d offset a b : ℕ} (hc : 0 < c) (hcd : c < d) (ho : offset ≤ 1)
    (ha : 0 < a) (hab : a < b) (hs : 2 * b < c ∨ 2 * b = c ∧ offset = 1) (hu : d ≤ 3 * a) :
    Witness (primeBlock c d offset) (endpoint a) (endpoint b) (rate a b) := by
  have hlog : 0 < Real.log ((b : ℝ) / a) :=
    Real.log_pos ((one_lt_div (by exact_mod_cast ha : (0 : ℝ) < a)).2 (by exact_mod_cast hab))
  have hr : 0 < rate a b := Real.toNNReal_pos.mpr hlog
  constructor
  · refine ⟨hr, block_card_tendsto hc hcd ho, endpoint_ratio hab, ?_, ?_⟩
    · intro t
      filter_upwards [eventually_ge_atTop t] with m hm
      intro p hp
      have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hcm : m ≤ c * m := by simpa using Nat.mul_le_mul_right m hc
      have hM : p < 2 ^ p := Nat.lt_two_pow_self
      unfold mersenne
      omega
    · filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (2 * d)] with m hm hd
      intro p hp
      have hm0 : 0 < m := by omega
      obtain ⟨h₁, h₂, h₃⟩ := block_geometry hab hm0 hs hu hp
      obtain ⟨hlt, hsquare, _, _⟩ := window_geometry h₁ h₂ h₃
      have upper := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hlinear : 2 * p ≤ endpoint a m := by
        calc
          2 * p ≤ (2 * d) * m := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 upper
          _ ≤ m * m := Nat.mul_le_mul_right m hd
          _ ≤ 2 ^ m := sq_le_two_pow hm
          _ ≤ endpoint a m := Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right m ha)
      have hone : 1 < endpoint a m := by
        simpa [endpoint] using Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.mul_pos ha hm0)
      refine ⟨(Finset.mem_filter.mp hp).2, hone, hlt, hsquare, ?_⟩
      unfold predictedMean
      rw [max_eq_left hlinear]
      simp only [endpoint, Nat.cast_pow, Nat.cast_ofNat,
        rate, Real.coe_toNNReal _ hlog.le]
      exact power_window_mean ha hm0
  · apply mersenne_frequency_cannot_converge hr
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact fun _ hp => block_geometry hab hm hs hu hp

/-- Prime exponents in [31m,32m], with factor bounds 2^(11m) and 2^(15m). -/
theorem first_block : Witness (primeBlock 31 32 0) (endpoint 11) (endpoint 15) (rate 11 15) := by
  apply block_witness <;> norm_num

/-- Prime exponents in (72m,75m], with factor bounds 2^(25m) and 2^(36m). -/
theorem second_block : Witness (primeBlock 72 75 1) (endpoint 25) (endpoint 36) (rate 25 36) := by
  apply block_witness <;> norm_num

/-- For laws on the natural numbers, test convergence at every singleton. -/
def PoissonLimit (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal) : Prop :=
  ∀ k : ℕ, Tendsto (fun m => frequency k (s m) mersenne (A m) (B m))
    atTop (𝓝 ((poissonMeasure r).real {k}))

theorem unrestricted_poisson_law_false :
    ¬ (∀ (s : ℕ → Finset ℕ) (A B : ℕ → ℕ) (r : NNReal), Admissible s A B r → PoissonLimit s A B r) := by
  intro law
  exact first_block.2 (law _ _ _ _ first_block.1 3)

private theorem log_lower {q x : ℝ} (k : ℕ) (hq : 0 < q) (hx : q ^ k ≤ x) :
    (k : ℝ) * (1 - q⁻¹) ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  calc
    (k : ℝ) * (1 - q⁻¹) ≤ k * Real.log q := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    _ = Real.log (q ^ k) := (Real.log_pow q k).symm
    _ ≤ Real.log x := Real.log_le_log (pow_pos hq k) hx

private theorem mass_formula {a b k : ℕ} (ha : 0 < a) (hab : a < b) :
    (poissonMeasure (rate a b)).real {k} =
      ((b : ℝ) / a)⁻¹ * Real.log ((b : ℝ) / a) ^ k / k.factorial := by
  have h : 1 < (b : ℝ) / a := (one_lt_div (by exact_mod_cast ha : (0 : ℝ) < a)).2 (by exact_mod_cast hab)
  rw [poissonMeasure_real_singleton, rate, Real.coe_toNNReal _ (Real.log_pos h).le,
    Real.exp_neg, Real.exp_log (by linarith)]

theorem first_mass_three_gt : (1 : ℝ) / 300 < (poissonMeasure (rate 11 15)).real {3} := by
  have hl := log_lower (q := (53 : ℝ) / 52) (x := 15 / 11) 16 (by norm_num) (by norm_num)
  norm_num at hl
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16 / 53) hl 3
  rw [mass_formula (by decide) (by decide)]
  norm_num [Nat.factorial] at h3 ⊢
  linarith

theorem second_mass_three_four_gt : (3 : ℝ) / 500 <
    (poissonMeasure (rate 25 36)).real {3} + (poissonMeasure (rate 25 36)).real {4} := by
  have hl := log_lower (q := (201 : ℝ) / 200) (x := 36 / 25) 73 (by norm_num) (by norm_num)
  norm_num at hl
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 73 / 201) hl 3
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 73 / 201) hl 4
  rw [mass_formula (k := 3) (by decide) (by decide), mass_formula (k := 4) (by decide) (by decide)]
  norm_num [Nat.factorial] at h3 h4 ⊢
  linarith

theorem second_tail_gt : (3 : ℝ) / 500 < (poissonMeasure (rate 25 36)).real (Set.Ici 3) := by
  let μ := poissonMeasure (rate 25 36)
  have hd : Disjoint ({3} : Set ℕ) {4} := by simp
  have hs : ({3} : Set ℕ) ∪ {4} ⊆ Set.Ici 3 := by
    intro n hn
    rcases hn with h | h
    · have he : n = 3 := h
      simp [he]
    · have he : n = 4 := h
      norm_num [he]
  calc
    (3 : ℝ) / 500 < μ.real {3} + μ.real {4} := second_mass_three_four_gt
    _ = μ.real (({3} : Set ℕ) ∪ {4}) := (MeasureTheory.measureReal_union hd (measurableSet_singleton 4)).symm
    _ ≤ μ.real (Set.Ici 3) := MeasureTheory.measureReal_mono hs

/-- Event mass under the pushforward of finite weights on the prime exponents. -/
noncomputable def eventMass (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (E : Set ℕ) : ℝ := by
  classical exact ∑ p ∈ s, if X p ∈ E then w p else 0

structure Weights (s : Finset ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ p ∈ s, 0 ≤ w p
  total : ∑ p ∈ s, w p = 1

/-- Total variation distance is the supremum of absolute differences over events. -/
noncomputable def tv (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (r : NNReal) : ℝ :=
  sSup (Set.range fun E : Set ℕ => |eventMass s w X E - (poissonMeasure r).real E|)

private theorem event_le_tv {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (r : NNReal) (E : Set ℕ) :
    |eventMass s w X E - (poissonMeasure r).real E| ≤ tv s w X r := by
  classical
  apply le_csSup _ (Set.mem_range_self E)
  use 1
  rintro _ ⟨F, rfl⟩
  have he0 : 0 ≤ eventMass s w X F := Finset.sum_nonneg fun p hp => by
    split_ifs <;> first | exact hw.nonneg p hp | exact le_rfl
  have he1 : eventMass s w X F ≤ 1 := calc
    eventMass s w X F ≤ ∑ p ∈ s, w p := Finset.sum_le_sum fun p hp => by
      split_ifs <;> first | exact le_rfl | exact hw.nonneg p hp
    _ = 1 := hw.total
  have hp0 : 0 ≤ (poissonMeasure r).real F := MeasureTheory.measureReal_nonneg
  have hp1 : (poissonMeasure r).real F ≤ 1 := by
    simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem impossible_event_gap {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (r : NNReal) (E : Set ℕ) (h : ∀ p ∈ s, X p ∉ E) :
    (poissonMeasure r).real E ≤ tv s w X r := by
  classical
  have hz : eventMass s w X E = 0 := Finset.sum_eq_zero fun p hp => by simp [h p hp]
  simpa [hz, abs_of_nonneg MeasureTheory.measureReal_nonneg] using event_le_tv hw X r E

def countAt (A B p : ℕ) : ℕ := (window (mersenne p) A B).card

private theorem first_cap {p m : ℕ} (hm : 0 < m) (hp : p ∈ primeBlock 31 32 0 m) :
    countAt (endpoint 11 m) (endpoint 15 m) p ≤ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := block_geometry (a := 11) (b := 15) (by decide) hm (by decide) (by decide) hp
  obtain ⟨_, _, hpos, hcube⟩ := window_geometry h₁ h₂ h₃
  exact window_card_le_two hpos (by unfold endpoint; positivity) hcube

private theorem second_cap {p m A B : ℕ} (hm : 0 < m) (hp : p ∈ primeBlock 72 75 1 m)
    (hA : endpoint 25 m ≤ A) : countAt A B p ≤ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := block_geometry (a := 25) (b := 36) (by decide) hm (by decide) (by decide) hp
  obtain ⟨_, _, hpos, hcube⟩ := window_geometry h₁ h₂ h₃
  have ha0 : 0 < endpoint 25 m := by unfold endpoint; positivity
  exact window_card_le_two hpos (ha0.trans_le hA) (hcube.trans_le (Nat.pow_le_pow_left hA 3))

theorem first_tv_for_all_weights {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 31 32 0 m) w) :
    (1 : ℝ) / 300 < tv (primeBlock 31 32 0 m) w (countAt (endpoint 11 m) (endpoint 15 m)) (rate 11 15) := by
  apply first_mass_three_gt.trans_le (impossible_event_gap hw _ _ {3} ?_)
  intro p hp h
  have he : countAt (endpoint 11 m) (endpoint 15 m) p = 3 := h
  have hc := first_cap hm hp
  omega

theorem second_tv_for_all_weights {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (3 : ℝ) / 500 < tv (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) := by
  apply second_tail_gt.trans_le (impossible_event_gap hw _ _ (Set.Ici 3) ?_)
  intro p hp h
  exact (not_le_of_gt (show countAt (endpoint 25 m) (endpoint 36 m) p < 3 from
    Nat.lt_succ_of_le (second_cap hm hp le_rfl))) h

private noncomputable def average (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) := ∑ p ∈ s, w p * X p

private theorem cap_average {s : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ} (hw : Weights s w)
    (hc : ∀ p ∈ s, X p ≤ 2) : average s w X = 2 - 2 * eventMass s w X {0} - eventMass s w X {1} := by
  classical
  calc
    average s w X = ∑ p ∈ s, (2 * w p - 2 * (if X p = 0 then w p else 0) - (if X p = 1 then w p else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hb := hc p hp
      have hor : X p = 0 ∨ X p = 1 ∨ X p = 2 := by omega
      rcases hor with h | h | h <;> simp [h] <;> ring
    _ = 2 - 2 * eventMass s w X {0} - eventMass s w X {1} := by
      simp only [eventMass, Set.mem_singleton_iff, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.total, mul_one]

private theorem average_add {s : Finset ℕ} {w : ℕ → ℝ} {X Y Z : ℕ → ℕ}
    (h : ∀ p ∈ s, Z p = X p + Y p) : average s w Z = average s w X + average s w Y := by
  simp only [average, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p hp, Nat.cast_add, mul_add]

private theorem split_count {p A C B : ℕ} (hAC : A ≤ C) (hCB : C ≤ B) (hC : ¬ C.Prime) :
    countAt A B p = countAt A C p + countAt C B p := by
  let n := mersenne p
  have hd : Disjoint (window n A C) (window n C B) := by
    apply Finset.disjoint_left.mpr
    intro q hl hr
    obtain ⟨hq, _, hqC⟩ := Finset.mem_filter.mp hl
    obtain ⟨_, hCq, _⟩ := Finset.mem_filter.mp hr
    exact hC ((le_antisymm hqC hCq) ▸ Nat.prime_of_mem_primeFactors hq)
  have he : window n A B = window n A C ∪ window n C B := by
    ext q
    simp only [window, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h, ha, hb⟩
      rcases le_total q C with hc | hc
      · exact Or.inl ⟨h, ha, hc⟩
      · exact Or.inr ⟨h, hc, hb⟩
    · rintro (⟨h, ha, hc⟩ | ⟨h, hc, hb⟩)
      · exact ⟨h, ha, hc.trans hCB⟩
      · exact ⟨h, hAC.trans hc, hb⟩
  change (window n A B).card = _
  rw [he, Finset.card_union_of_disjoint hd]
  rfl

def WithinZeroOne (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (r : NNReal) (ε : ℝ) : Prop :=
  |eventMass s w X {0} - (poissonMeasure r).real {0}| ≤ ε ∧
  |eventMass s w X {1} - (poissonMeasure r).real {1}| ≤ ε

private theorem approx_mean {s : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ} {r : NNReal} {ε : ℝ}
    (hw : Weights s w) (hc : ∀ p ∈ s, X p ≤ 2) (h : WithinZeroOne s w X r ε) :
    |average s w X - (2 - 2 * (poissonMeasure r).real {0} - (poissonMeasure r).real {1})| ≤ 3 * ε := by
  rw [cap_average hw hc]
  obtain ⟨a, b⟩ := abs_le.mp h.1
  obtain ⟨c, d⟩ := abs_le.mp h.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem log_six_fifths_upper : Real.log ((6 : ℝ) / 5) ≤ 49 / 268 := by
  calc
    _ ≤ Real.log (((269 : ℝ) / 268) ^ 49) := Real.log_le_log (by norm_num) (by norm_num)
    _ = 49 * Real.log (269 / 268) := by rw [Real.log_pow]; norm_num
    _ ≤ 49 * ((269 : ℝ) / 268 - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (by norm_num)
    _ = _ := by norm_num

theorem adjacent_rates : rate 25 30 = rate 5 6 ∧ rate 30 36 = rate 5 6 := by norm_num [rate]

theorem second_six_error_lower_bound {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) {ε : ℝ}
    (h : WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 30 m)) (rate 5 6) ε ∧
       WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 30 m) (endpoint 36 m)) (rate 5 6) ε ∧
       WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) ε) :
    (1 - 5 * Real.log (6 / 5)) / 162 ≤ ε := by
  obtain ⟨hx, hy, hz⟩ := h
  have hAC : endpoint 25 m ≤ endpoint 30 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hCB : endpoint 30 m ≤ endpoint 36 m := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : ¬ (endpoint 30 m).Prime := by
    have hdiv : 2 ∣ endpoint 30 m := dvd_pow_self 2 (by omega : 30 * m ≠ 0)
    have hfour : 4 ≤ endpoint 30 m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 30 * m by omega)
    intro hp
    have h := (Nat.dvd_prime hp).mp hdiv
    omega
  have hadd := average_add (w := w) (s := primeBlock 72 75 1 m) (fun p _ => split_count (p := p) hAC hCB hC)
  have x := approx_mean hw (fun p hp => second_cap hm hp le_rfl) hx
  have y := approx_mean hw (fun p hp => second_cap hm hp hAC) hy
  have z := approx_mean hw (fun p hp => second_cap hm hp le_rfl) hz
  have hlog : Real.log ((36 : ℝ) / 25) = 2 * Real.log (6 / 5) := by
    calc
      _ = Real.log (((6 : ℝ) / 5) ^ 2) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [mass_formula (k := 0) (by decide) (by decide), mass_formula (k := 1) (by decide) (by decide)] at x y z
  norm_num [Nat.factorial] at x y z
  rw [hlog] at z
  obtain ⟨xl, xu⟩ := abs_le.mp x
  obtain ⟨yl, yu⟩ := abs_le.mp y
  obtain ⟨zl, zu⟩ := abs_le.mp z
  linarith only [hadd, xl, xu, yl, yu, zl, zu]

theorem second_six_probability_errors {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    ¬ (WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 30 m)) (rate 5 6) (1 / 2000) ∧
       WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 30 m) (endpoint 36 m)) (rate 5 6) (1 / 2000) ∧
       WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) (1 / 2000)) := by
  intro h
  linarith only [second_six_error_lower_bound hm hw h, log_six_fifths_upper]

/-! ### The full-range claim in mathlib's topology of weak convergence -/

open MeasureTheory

theorem uniformFinset_isProbability {s : Finset ℕ} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  have hcard : (s.card : ENNReal) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simpa using ENNReal.div_self hcard (ENNReal.natCast_ne_top _)

/-- The law of X for a uniform draw from s. The value on an empty sample is
irrelevant to the limit because admissible samples grow in cardinality. -/
noncomputable def empiricalLaw (s : Finset ℕ) (X : ℕ → ℕ) : ProbabilityMeasure ℕ :=
  if h : s.Nonempty then
    ProbabilityMeasure.map (⟨Measure.uniformOfFinset s, uniformFinset_isProbability h⟩ : ProbabilityMeasure ℕ) X
  else (Measure.dirac 0).toProbabilityMeasure

theorem empiricalLaw_singleton {s : Finset ℕ} (hs : s.Nonempty) (X : ℕ → ℕ) (k : ℕ) :
    (empiricalLaw s X : Measure ℕ).real {k} =
      ((s.filter fun p => X p = k).card : ℝ) / s.card := by
  classical
  rw [empiricalLaw, dite_eq_left hs, measureReal_def]
  change (((Measure.uniformOfFinset s).map X) {k}).toReal = _
  rw [Measure.map_apply (measurable_of_countable X) (measurableSet_singleton k),
    Measure.uniformOfFinset_apply]
  simp

/-- Number of distinct prime divisors for arbitrary real endpoints. -/
noncomputable def realCount (A B : ℝ) (p : ℕ) : ℕ :=
  ((mersenne p).primeFactors.filter fun q : ℕ => A ≤ (q : ℝ) ∧ (q : ℝ) ≤ B).card

@[simp] theorem realCount_natCast (A B p : ℕ) :
    realCount A B p = countAt A B p := by simp [realCount, countAt, window]

noncomputable def gilliesMean (p : ℕ) (A B : ℝ) : ℝ :=
  Real.log (Real.log B / Real.log (max A (2 * (p : ℝ))))

@[simp] theorem gilliesMean_natCast (p A B : ℕ) :
    gilliesMean p A B = predictedMean p A B := by
  simp [gilliesMean, predictedMean, Nat.cast_max]

/-- Both growth conditions and the window in Gillies' formulation. The parameter
may depend on p and need only tend uniformly to a positive constant. -/
structure GilliesAdmissible (s : ℕ → Finset ℕ) (A B : ℕ → ℝ) (r : NNReal) : Prop where
  positive_rate : 0 < r
  sample_grows : Tendsto (fun m => (s m).card) atTop atTop
  ratio_grows : Tendsto (fun m => B m / A m) atTop atTop
  mersennes_grow : ∀ t : ℝ, ∀ᶠ m in atTop, ∀ p ∈ s m, t ≤ (mersenne p : ℝ)
  windows : ∀ᶠ m in atTop, ∀ p ∈ s m, p.Prime ∧ 1 < A m ∧ A m < B m ∧
    B m < Real.sqrt (mersenne p)
  means_converge : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ p ∈ s m,
    |gilliesMean p (A m) (B m) - (r : ℝ)| < ε

theorem Admissible.toGillies {s : ℕ → Finset ℕ} {A B : ℕ → ℕ} {r : NNReal}
    (h : Admissible s A B r) (ha : ∀ m, 0 < A m) :
    GilliesAdmissible s (fun m => (A m : ℝ)) (fun m => (B m : ℝ)) r := by
  refine ⟨h.positive_rate, h.sample_grows, ?_, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro t
    obtain ⟨k, hk⟩ := exists_nat_ge t
    filter_upwards [h.ratio_grows k] with m hm
    exact hk.trans ((le_div_iff₀ (by exact_mod_cast ha m : (0 : ℝ) < A m)).2 (by exact_mod_cast hm))
  · intro t
    obtain ⟨k, hk⟩ := exists_nat_ge t
    filter_upwards [h.mersennes_grow k] with m hm
    exact fun p hp => hk.trans (by exact_mod_cast hm p hp)
  · filter_upwards [h.windows] with m hm
    intro p hp
    obtain ⟨hP, hA, hB, hsq, _⟩ := hm p hp
    refine ⟨hP, by exact_mod_cast hA, by exact_mod_cast hB, (Real.lt_sqrt (by positivity)).2 ?_⟩
    exact_mod_cast hsq
  · intro ε hε
    filter_upwards [h.windows] with m hm
    intro p hp
    obtain ⟨_, _, _, _, hμ⟩ := hm p hp
    simpa only [gilliesMean_natCast, hμ, sub_self, abs_zero] using hε

/-- The two empirical witnesses fail weak convergence on ProbabilityMeasure ℕ.
The event {3} is clopen for the discrete topology, so Portmanteau applies. -/
theorem Witness.not_weak_limit {s : ℕ → Finset ℕ} {A B : ℕ → ℕ} {r : NNReal}
    (h : Witness s A B r) :
    ¬ Tendsto (fun m => empiricalLaw (s m) (realCount (A m) (B m))) atTop
        (𝓝 (poissonMeasure r).toProbabilityMeasure) := by
  intro hweak
  have hatom := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak
    (isClopen_discrete ({3} : Set ℕ))
  have hreal := (NNReal.continuous_coe.tendsto _).comp hatom
  apply h.2
  apply hreal.congr'
  filter_upwards [(tendsto_atTop.1 h.1.sample_grows) 1] with m hm
  have hn : (s m).Nonempty := Finset.card_pos.mp hm
  change (empiricalLaw (s m) (realCount (A m) (B m)) : Measure ℕ).real {3} = _
  rw [empiricalLaw_singleton hn]
  simp only [realCount_natCast]
  rfl

/-- It suffices to test the unrestricted factor-count law on uniform samples
of all prime exponents in proportional blocks. Endpoints are real and common
to the block. The distributional conclusion is mathlib's weak convergence. -/
def GilliesFullRange : Prop :=
  ∀ c d offset : ℕ, 0 < c → c < d → offset ≤ 1 →
  ∀ (A B : ℕ → ℝ) (r : NNReal), GilliesAdmissible (primeBlock c d offset) A B r →
    Tendsto (fun m => empiricalLaw (primeBlock c d offset m) (realCount (A m) (B m)))
      atTop (𝓝 (poissonMeasure r).toProbabilityMeasure)

/-- UP0338. The unrestricted Gillies prediction fails for uniform sampling of
prime exponents, already on real intervals with constant positive rate. -/
theorem gillies_full_range_false : ¬ GilliesFullRange := by
  intro hall
  have h := first_block
  apply h.not_weak_limit
  exact hall 31 32 0 (by decide) (by decide) (by decide) _ _ _
    (h.1.toGillies (fun m => by unfold endpoint; positivity))

/-- An independent disproof using the second prime-exponent block. -/
theorem second_weak_counterexample :
    GilliesAdmissible (primeBlock 72 75 1) (fun m => (endpoint 25 m : ℝ))
      (fun m => (endpoint 36 m : ℝ)) (rate 25 36) ∧
    ¬ Tendsto (fun m => empiricalLaw (primeBlock 72 75 1 m)
      (realCount (endpoint 25 m) (endpoint 36 m))) atTop
      (𝓝 (poissonMeasure (rate 25 36)).toProbabilityMeasure) :=
  ⟨second_block.1.toGillies (fun m => by unfold endpoint; positivity), second_block.not_weak_limit⟩

/-! ### Arbitrarily weighted count laws and perturbations of the Poisson rate -/

/-- The probability assigned to each observed count by a finite sample. -/
noncomputable def atomicMeasure (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) : Measure ℕ :=
  ∑ p ∈ s, ENNReal.ofReal (w p) • Measure.dirac (X p)

open scoped Classical in
theorem atomicMeasure_apply (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) (E : Set ℕ) :
    atomicMeasure s w X E = ∑ p ∈ s, if X p ∈ E then ENNReal.ofReal (w p) else 0 := by
  classical
  unfold atomicMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih]
    by_cases h : X p ∈ E <;> simp [Set.indicator, h]

private theorem eventMass_nonneg {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (E : Set ℕ) : 0 ≤ eventMass s w X E := by
  classical
  exact Finset.sum_nonneg fun p hp => by split_ifs <;> first | exact hw.nonneg p hp | exact le_rfl

theorem atomicMeasure_event {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (E : Set ℕ) : atomicMeasure s w X E = ENNReal.ofReal (eventMass s w X E) := by
  classical
  rw [atomicMeasure_apply, eventMass, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro p hp
    by_cases h : X p ∈ E <;> simp [h]
  · intro p hp
    split_ifs <;> first | exact hw.nonneg p hp | exact le_rfl

noncomputable def weightedLaw {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) : ProbabilityMeasure ℕ :=
  ⟨atomicMeasure s w X, ⟨by rw [atomicMeasure_event hw]; simp [eventMass, hw.total]⟩⟩

@[simp] theorem weightedLaw_real {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (E : Set ℕ) : (weightedLaw hw X : Measure ℕ).real E = eventMass s w X E := by
  change (atomicMeasure s w X E).toReal = _
  rw [atomicMeasure_event hw, ENNReal.toReal_ofReal (eventMass_nonneg hw X E)]

/-- Supremum over events, the probability convention for total variation. -/
noncomputable def totalVariation (μ ν : ProbabilityMeasure ℕ) : ℝ :=
  sSup (Set.range fun E : Set ℕ => |(μ : Measure ℕ).real E - (ν : Measure ℕ).real E|)

theorem totalVariation_weightedLaw {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (r : NNReal) :
    totalVariation (weightedLaw hw X) (poissonMeasure r).toProbabilityMeasure = tv s w X r := by
  simp only [totalVariation, weightedLaw_real, Measure.coe_toProbabilityMeasure, tv]

theorem first_law_separation {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 31 32 0 m) w) :
    (1 : ℝ) / 300 < totalVariation (weightedLaw hw (countAt (endpoint 11 m) (endpoint 15 m)))
      (poissonMeasure (rate 11 15)).toProbabilityMeasure := by
  rw [totalVariation_weightedLaw]
  exact first_tv_for_all_weights hm hw

theorem second_law_separation {m : ℕ} (hm : 0 < m) {w : ℕ → ℝ}
    (hw : Weights (primeBlock 72 75 1 m) w) :
    (3 : ℝ) / 500 < totalVariation (weightedLaw hw (countAt (endpoint 25 m) (endpoint 36 m)))
      (poissonMeasure (rate 25 36)).toProbabilityMeasure := by
  rw [totalVariation_weightedLaw]
  exact second_tv_for_all_weights hm hw

private theorem continuous_poisson_atom (k : ℕ) :
    Continuous (fun r : NNReal => (poissonMeasure r).real {k}) := by
  simp only [poissonMeasure_real_singleton]
  fun_prop

/-- Both gaps persist for proposed rates merely converging to the stated ones. -/
theorem first_perturbed_rate {ρ : ℕ → NNReal} (hρ : Tendsto ρ atTop (𝓝 (rate 11 15))) :
    ∀ᶠ m in atTop, ∀ (w : ℕ → ℝ) (hw : Weights (primeBlock 31 32 0 m) w),
      (1 : ℝ) / 300 < totalVariation (weightedLaw hw (countAt (endpoint 11 m) (endpoint 15 m)))
        (poissonMeasure (ρ m)).toProbabilityMeasure := by
  have ht := ((continuous_poisson_atom 3).tendsto _).comp hρ
  filter_upwards [eventually_ge_atTop 1, ht.eventually (lt_mem_nhds first_mass_three_gt)] with m hm hmass
  intro w hw
  rw [totalVariation_weightedLaw]
  apply lt_of_lt_of_le hmass (impossible_event_gap hw _ _ {3} ?_)
  intro p hp h
  have he : countAt (endpoint 11 m) (endpoint 15 m) p = 3 := h
  have hc := first_cap hm hp
  omega

theorem second_perturbed_rate {ρ : ℕ → NNReal} (hρ : Tendsto ρ atTop (𝓝 (rate 25 36))) :
    ∀ᶠ m in atTop, ∀ (w : ℕ → ℝ) (hw : Weights (primeBlock 72 75 1 m) w),
      (3 : ℝ) / 500 < totalVariation (weightedLaw hw (countAt (endpoint 25 m) (endpoint 36 m)))
        (poissonMeasure (ρ m)).toProbabilityMeasure := by
  have ht := (((continuous_poisson_atom 3).add (continuous_poisson_atom 4)).tendsto _).comp hρ
  filter_upwards [eventually_ge_atTop 1, ht.eventually (lt_mem_nhds second_mass_three_four_gt)] with m hm hmass
  intro w hw
  rw [totalVariation_weightedLaw]
  let E : Set ℕ := {3} ∪ {4}
  have he : (poissonMeasure (ρ m)).real E =
      (poissonMeasure (ρ m)).real {3} + (poissonMeasure (ρ m)).real {4} :=
    measureReal_union (by simp : Disjoint ({3} : Set ℕ) {4}) (measurableSet_singleton 4)
  apply lt_of_lt_of_le (he.symm ▸ hmass) (impossible_event_gap hw _ _ E ?_)
  intro p hp h
  have hc := second_cap (p := p) (A := endpoint 25 m) (B := endpoint 36 m) hm hp le_rfl
  have hh : countAt (endpoint 25 m) (endpoint 36 m) p = 3 ∨ countAt (endpoint 25 m) (endpoint 36 m) p = 4 := h
  omega


/-- A sequence of count laws may choose different exponent weights in each
block. The eventual hypothesis permits finitely many empty initial blocks. -/
def IsWeightedCountLaw (s : Finset ℕ) (X : ℕ → ℕ) (μ : ProbabilityMeasure ℕ) : Prop :=
  ∃ (w : ℕ → ℝ) (hw : Weights s w), μ = weightedLaw hw X

private theorem weighted_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ} {s : ℕ → Finset ℕ}
    {X : ℕ → ℕ → ℕ} {r : NNReal} (hr : 0 < r)
    (hlaws : ∀ᶠ m in atTop, IsWeightedCountLaw (s m) (X m) (μ m))
    (hcap : ∀ᶠ m in atTop, ∀ p ∈ s m, X m p ≤ 2) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure r).toProbabilityMeasure) := by
  intro hweak
  apply no_poisson_limit (f := fun m => (μ m : Measure ℕ).real {3}) hr ?_ ?_
  · filter_upwards [hlaws, hcap] with m hl hc
    obtain ⟨w, hw, he⟩ := hl
    rw [he, weightedLaw_real]
    classical
    apply Finset.sum_eq_zero
    intro p hp
    have H := hc p hp
    have hne : X m p ≠ 3 := by omega
    simp [hne]
  · exact (NNReal.continuous_coe.tendsto _).comp
      (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hweak (isClopen_discrete ({3} : Set ℕ)))

theorem first_weighted_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (hlaws : ∀ᶠ m in atTop, IsWeightedCountLaw (primeBlock 31 32 0 m)
      (countAt (endpoint 11 m) (endpoint 15 m)) (μ m)) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 11 15)).toProbabilityMeasure) := by
  apply weighted_no_weak_limit first_block.1.positive_rate hlaws
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact fun _ hp => first_cap hm hp

theorem second_weighted_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ}
    (hlaws : ∀ᶠ m in atTop, IsWeightedCountLaw (primeBlock 72 75 1 m)
      (countAt (endpoint 25 m) (endpoint 36 m)) (μ m)) :
    ¬ Tendsto μ atTop (𝓝 (poissonMeasure (rate 25 36)).toProbabilityMeasure) := by
  apply weighted_no_weak_limit second_block.1.positive_rate hlaws
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact fun _ hp => second_cap hm hp le_rfl

def SixErrorsWithin (m : ℕ) (w : ℕ → ℝ) (ε : ℝ) : Prop :=
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 30 m)) (rate 5 6) ε ∧
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 30 m) (endpoint 36 m)) (rate 5 6) ε ∧
  WithinZeroOne (primeBlock 72 75 1 m) w (countAt (endpoint 25 m) (endpoint 36 m)) (rate 25 36) ε

/-- Theorem 1. Both quantitative bounds and the six probability errors
are unconditional. -/
theorem UP0338 : ¬ GilliesFullRange ∧
    (∀ (m : ℕ) (_ : 0 < m) (w : ℕ → ℝ) (hw : Weights (primeBlock 31 32 0 m) w),
      (1 : ℝ) / 300 < totalVariation (weightedLaw hw (countAt (endpoint 11 m) (endpoint 15 m)))
        (poissonMeasure (rate 11 15)).toProbabilityMeasure) ∧
    (∀ (m : ℕ) (_ : 0 < m) (w : ℕ → ℝ) (hw : Weights (primeBlock 72 75 1 m) w),
      (3 : ℝ) / 500 < totalVariation (weightedLaw hw (countAt (endpoint 25 m) (endpoint 36 m)))
        (poissonMeasure (rate 25 36)).toProbabilityMeasure) ∧
    (∀ (m : ℕ) (_ : 0 < m) (w : ℕ → ℝ), Weights (primeBlock 72 75 1 m) w →
      ¬ SixErrorsWithin m w (1 / 2000)) :=
  ⟨gillies_full_range_false, fun _ hm _ hw => first_law_separation hm hw,
    fun _ hm _ hw => second_law_separation hm hw, fun _ hm _ hw => second_six_probability_errors hm hw⟩

/-! ### The arithmetic consequence of rational abc in Theorem 2 -/

namespace AbcExtension
open UniqueFactorizationMonoid

/-- The arithmetic radical is formed in the naturals before casting to the reals. -/
noncomputable abbrev natRadical (n : ℕ) : ℕ := radical n

/-- The natural-number form equivalent to Tau Ceti's rational abc conjecture. -/
def RationalAbc : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ,
  0 < a → 0 < b → a.Coprime b → a + b = c →
  (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- The sequence of exponents used in Alpöge's announced rational statement.
His specified triple-exponential constant is one possible function K here. -/
def AbcExponentFamily (K : ℕ → ℝ) : Prop := ∀ n a b c : ℕ,
  0 < a → 0 < b → a.Coprime b → a + b = c →
  (c : ℝ) ≤ K n * (natRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

theorem rationalAbc_of_exponent_family {K : ℕ → ℝ} (h : AbcExponentFamily K) : RationalAbc := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' := (div_lt_iff₀ hε).mp hn
  have hsmall : 1 / ((n : ℝ) + 1) ≤ ε := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  refine ⟨max (K n) 1, ?_⟩
  intro a b c ha hb hab hc
  have hone : (1 : ℝ) ≤ (natRadical (a * b * c) : ℝ) := by exact_mod_cast (show 1 ≤ natRadical (a * b * c) from Nat.radical_pos _)
  exact (h n a b c ha hb hab hc).trans (mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hone (by linarith)) (by positivity)
    (zero_le_one.trans (le_max_right _ _)))

private theorem index_le_mersenne (n : ℕ) : n ≤ mersenne n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  unfold mersenne
  omega

private theorem log_mersenne_tendsto :
    Tendsto (fun n : ℕ => Real.log (mersenne n : ℝ)) atTop atTop := by
  have h : Tendsto mersenne atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono fun n hn => hn.trans (index_le_mersenne n)
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

/-- Apply abc to 1 + (2^n - 1) = 2^n. The logarithm of the Mersenne radical
controls log M up to an arbitrarily small multiplicative loss. -/
private theorem log_mersenne_le (habc : RationalAbc) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → Real.log (mersenne n : ℝ) ≤
      C + (1 + δ) * Real.log (natRadical (mersenne n) : ℝ) := by
  obtain ⟨K, hK⟩ := habc δ hδ
  let D := max K 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨Real.log D + (1 + δ) * Real.log 2, ?_⟩
  intro n hn
  have hM : 0 < mersenne n := hn.trans_le (index_le_mersenne n)
  have hMR : (0 : ℝ) < mersenne n := by exact_mod_cast hM
  have hp : (0 : ℕ) < 2 ^ n := by positivity
  have he : 1 + mersenne n = 2 ^ n := by unfold mersenne; omega
  have hrad : natRadical (mersenne n * 2 ^ n) ≤ natRadical (mersenne n) * 2 := by
    have H := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos (mersenne n)) (Nat.radical_pos (2 ^ n)))
      (radical_mul_dvd (a := mersenne n) (b := 2 ^ n))
    rwa [radical_pow 2 hn.ne', radical_of_prime Nat.prime_two.prime, normalize_eq] at H
  have hr : (0 : ℝ) < (natRadical (mersenne n) : ℝ) := by exact_mod_cast Nat.radical_pos _
  have hbase : (natRadical (1 * mersenne n * 2 ^ n) : ℝ) ≤ 2 * (natRadical (mersenne n) : ℝ) := by
    simpa [mul_comm] using (show (natRadical (mersenne n * 2 ^ n) : ℝ) ≤ (natRadical (mersenne n) : ℝ) * 2 by exact_mod_cast hrad)
  have hpow := hK 1 (mersenne n) (2 ^ n) (by decide) hM (by simp) he
  have hMle : (mersenne n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (show mersenne n ≤ 2 ^ n by omega)
  have hl := Real.log_le_log hMR (hMle.trans (hpow.trans (mul_le_mul (le_max_left K 1)
    (Real.rpow_le_rpow (by positivity) hbase (by linarith)) (by positivity) hD.le)))
  change Real.log (mersenne n : ℝ) ≤ Real.log (D * (2 * (natRadical (mersenne n) : ℝ)) ^ (1 + δ)) at hl
  rw [Real.log_mul hD.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_mul (by norm_num) hr.ne'] at hl
  linarith

noncomputable def radicalRatio (n : ℕ) : ℝ :=
  Real.log (natRadical (mersenne n) : ℝ) / Real.log (mersenne n : ℝ)

theorem radicalRatio_tendsto (habc : RationalAbc) : Tendsto radicalRatio atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨C, hbound⟩ := log_mersenne_le habc (show 0 < ε / 2 by positivity)
  filter_upwards [eventually_ge_atTop 2, (tendsto_atTop.1 log_mersenne_tendsto) (2 * (|C| + 1) / ε)] with n hn hfloor
  have hM : 1 < mersenne n := hn.trans (index_le_mersenne n)
  have hL : 0 < Real.log (mersenne n : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hr : (0 : ℝ) < (natRadical (mersenne n) : ℝ) := by exact_mod_cast Nat.radical_pos _
  have hU : Real.log (natRadical (mersenne n) : ℝ) ≤ Real.log (mersenne n : ℝ) :=
    Real.log_le_log hr (by exact_mod_cast Nat.radical_le_self_iff.mpr (by omega : mersenne n ≠ 0))
  have hC := (div_le_iff₀ hε).mp hfloor
  have hB := hbound n (by omega)
  have hratio : radicalRatio n ≤ 1 := (div_le_one hL).2 hU
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hratio)]
  have hlow : 1 - ε < radicalRatio n := (lt_div_iff₀ hL).2 (by
    nlinarith [le_abs_self C, mul_nonneg (by positivity : 0 ≤ ε / 2) (sub_nonneg.mpr hU)])
  linarith

/-- Prime factors visible up to the power n^β, each counted once. -/
noncomputable def smallPrimes (n : ℕ) (β : ℝ) : Finset ℕ :=
  n.primeFactors.filter fun q : ℕ => (q : ℝ) ≤ (n : ℝ) ^ β

noncomputable def smallProduct (n : ℕ) (β : ℝ) : ℕ := ∏ q ∈ smallPrimes n β, q

private theorem small_prime {n q : ℕ} {β : ℝ} (hq : q ∈ smallPrimes n β) : q.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1

noncomputable def truncatedMass (n : ℕ) (β : ℝ) : ℝ :=
  Real.log (smallProduct n β : ℝ) / Real.log (n : ℝ)

theorem truncatedMass_eq_sum (n : ℕ) (β : ℝ) : truncatedMass n β =
    ∑ q ∈ smallPrimes n β, Real.log (q : ℝ) / Real.log (n : ℝ) := by
  have hn : ∀ q ∈ smallPrimes n β, (q : ℝ) ≠ 0 := fun q hq =>
    by exact_mod_cast (small_prime hq).ne_zero
  simp only [truncatedMass, smallProduct, Nat.cast_prod, Real.log_prod hn, Finset.sum_div]

/-- A missing factor larger than n^β caps the observed logarithmic mass.
Otherwise the observed product is the whole radical. -/
theorem truncatedMass_alternative {n : ℕ} (hn : 1 < n) (β : ℝ) :
    truncatedMass n β ≤ 1 - β ∨
    truncatedMass n β = Real.log (natRadical n : ℝ) / Real.log (n : ℝ) := by
  classical
  have hsub : smallPrimes n β ⊆ n.primeFactors := Finset.filter_subset _ _
  by_cases hall : smallPrimes n β = n.primeFactors
  · right
    simp only [truncatedMass, smallProduct, hall, natRadical, Nat.radical_eq_prod_primeFactors]
  · left
    have hnot : ¬ n.primeFactors ⊆ smallPrimes n β := fun h => hall (Finset.Subset.antisymm hsub h)
    obtain ⟨q, hq, hnq⟩ := Finset.not_subset.mp hnot
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hprime.pos
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hp : (0 : ℕ) < smallProduct n β := Finset.prod_pos fun p hp => (small_prime hp).pos
    have hpr : (0 : ℝ) < smallProduct n β := by exact_mod_cast hp
    have hlarge : (n : ℝ) ^ β < q := lt_of_not_ge fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hnpos β) hlarge
    rw [Real.log_rpow hnpos] at hlog
    have hi : insert q (smallPrimes n β) ⊆ n.primeFactors := Finset.insert_subset hq hsub
    have hd := (Finset.prod_dvd_prod_of_subset (insert q (smallPrimes n β)) n.primeFactors id hi).trans
      (Nat.prod_primeFactors_dvd n)
    have hu := Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hd
    rw [Finset.prod_insert hnq] at hu
    have hu' : (q : ℝ) * (smallProduct n β : ℝ) ≤ n := by exact_mod_cast hu
    have hlogs := Real.log_le_log (mul_pos hqpos hpr) hu'
    rw [Real.log_mul hqpos.ne' hpr.ne'] at hlogs
    exact (div_le_iff₀ hl).2 (by nlinarith)

/-- Under rational abc, every closed interval strictly inside (1-β,1) is
ultimately avoided. This holds along all exponents, hence along prime exponents. -/
theorem truncatedMass_eventually_avoids (habc : RationalAbc) {β a b : ℝ}
    (ha : 1 - β < a) (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, truncatedMass (mersenne n) β ∉ Set.Icc a b := by
  filter_upwards [eventually_ge_atTop 2, (radicalRatio_tendsto habc).eventually (lt_mem_nhds hb)] with n hn hR
  have hM : 1 < mersenne n := hn.trans (index_le_mersenne n)
  rcases truncatedMass_alternative hM β with hlo | heq
  · exact fun h => (not_le_of_gt ha) (h.1.trans hlo)
  · change b < radicalRatio n at hR
    change truncatedMass (mersenne n) β = radicalRatio n at heq
    exact fun h => (not_le_of_gt hR) (heq ▸ h.2)

/-- Rational inequality stated in Alpöge's December 2026 release, fully unfolded.
It appears as a proposition argument, with no imported proof declaration. -/
def AnnouncedRationalAbc : Prop := ∀ n a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
  (c : ℝ) ≤ ((2 ^ (2 ^ (2 ^ (12 * n + 90))) : ℕ) : ℝ) *
    ((∏ q ∈ (a * b * c).primeFactors, q : ℕ) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

theorem rationalAbc_of_announced_bound (h : AnnouncedRationalAbc) : RationalAbc := by
  apply rationalAbc_of_exponent_family (K := fun n => ((2 ^ (2 ^ (2 ^ (12 * n + 90))) : ℕ) : ℝ))
  intro n a b c ha hb hab hc
  simpa only [natRadical, Nat.radical_eq_prod_primeFactors] using h n a b c ha hb hab hc

theorem avoidance_of_announced_bound (h : AnnouncedRationalAbc) {β a b : ℝ}
    (ha : 1 - β < a) (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, truncatedMass (mersenne n) β ∉ Set.Icc a b :=
  truncatedMass_eventually_avoids (rationalAbc_of_announced_bound h) ha hb

end AbcExtension

end PrimeFactorWindows

/-! ### Reproducible transitive axiom audit -/

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations : Array Name := #[
    ``PrimeFactorWindows.first_block,
    ``PrimeFactorWindows.second_block,
    ``PrimeFactorWindows.unrestricted_poisson_law_false,
    ``PrimeFactorWindows.first_mass_three_gt,
    ``PrimeFactorWindows.second_tail_gt,
    ``PrimeFactorWindows.first_tv_for_all_weights,
    ``PrimeFactorWindows.second_tv_for_all_weights,
    ``PrimeFactorWindows.second_six_probability_errors,
    ``PrimeFactorWindows.gillies_full_range_false,
    ``PrimeFactorWindows.second_weak_counterexample,
    ``PrimeFactorWindows.second_six_error_lower_bound,
    ``PrimeFactorWindows.first_law_separation,
    ``PrimeFactorWindows.second_law_separation,
    ``PrimeFactorWindows.first_perturbed_rate,
    ``PrimeFactorWindows.second_perturbed_rate,
    ``PrimeFactorWindows.AbcExtension.rationalAbc_of_exponent_family,
    ``PrimeFactorWindows.AbcExtension.radicalRatio_tendsto,
    ``PrimeFactorWindows.AbcExtension.truncatedMass_eq_sum,
    ``PrimeFactorWindows.AbcExtension.truncatedMass_eventually_avoids,
    ``PrimeFactorWindows.UP0338,
    ``PrimeFactorWindows.first_weighted_no_weak_limit,
    ``PrimeFactorWindows.second_weighted_no_weak_limit,
    ``PrimeFactorWindows.AbcExtension.avoidance_of_announced_bound]
  for decl in declarations do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"Transitive axiom audit passed for {declarations.size} declarations."



/-!
# Logarithmic mass and the Poisson law for sieve candidates

Theorem 2 separates the logarithmic mass of distinct prime factors from
two Poisson models under the rational abc hypothesis. The comparison
measure is the law of the sum of the points of a finite Poisson process.

For Theorem 3, this module derives joint convergence in total variation
over the prime sample from two prime-counting estimates. M239GRH.lean
supplies them under Dirichlet GRH or the Dedekind zeta hypothesis E.
The maximum-gap identity in Proposition 4 is unconditional.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace PrimeFactorWindows.Extensions
/-- A unit-rate Poisson cloud on the log interval (a,b], pushed forward by
x ↦ exp x and summed. The n-th term is the usual Janossy measure on n
ordered coordinates, divided by n! to forget ordering. -/
def intensity (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)
def rate (a b : ℝ) : ℝ≥0 := (b-a).toNNReal
def coeff (v : ℝ≥0) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(v : ℝ)) / n.factorial)
def points (a b : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => intensity a b)
def jumpSum {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, Real.exp (x i)
lemma jumpSum_measurable (n : ℕ) : Measurable (@jumpSum n) := by unfold jumpSum; fun_prop
def band (a b : ℝ) : Measure ℝ := Measure.sum fun n : ℕ =>
  coeff (rate a b) n • (points a b n).map jumpSum

lemma intensity_univ (a b : ℝ) : intensity a b univ = ENNReal.ofReal (b-a) := by
  simp [intensity, Real.volume_Ioc]
instance (a b : ℝ) : IsFiniteMeasure (intensity a b) :=
  ⟨by rw [intensity_univ]; exact ENNReal.ofReal_lt_top⟩
lemma points_univ (a b : ℝ) (n : ℕ) : points a b n univ = (ENNReal.ofReal (b-a))^n := by
  simp [points, Measure.pi_univ, intensity_univ]
lemma coeff_prob (v : ℝ≥0) (n : ℕ) : coeff v n * (v : ℝ≥0∞)^n = poissonMeasure v {n} := by
  rw [poissonMeasure_singleton, coeff, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
lemma poisson_total (v : ℝ≥0) : (∑' n : ℕ, poissonMeasure v {n}) = 1 := by
  have h := congrArg (fun μ : Measure ℕ => μ univ) (Measure.sum_smul_dirac (poissonMeasure v))
  change (Measure.sum (fun n : ℕ => poissonMeasure v {n} • Measure.dirac n)) univ = poissonMeasure v univ at h
  rw [Measure.sum_apply _ MeasurableSet.univ] at h
  simpa only [smul_apply, measure_univ, smul_eq_mul, mul_one] using h
instance band_probability (a b : ℝ) : IsProbabilityMeasure (band a b) := by
  constructor
  rw [band, Measure.sum_apply _ MeasurableSet.univ]
  convert poisson_total (rate a b) using 1
  apply tsum_congr
  intro n
  rw [smul_apply, Measure.map_apply (jumpSum_measurable n) MeasurableSet.univ,
    preimage_univ, points_univ]
  exact coeff_prob (rate a b) n

lemma exp_mass (a b : ℝ) (hab : a ≤ b) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂intensity a b = ENNReal.ofReal (Real.exp b - Real.exp a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    change (∫ x in Ioc a b, Real.exp x) = _
    rw [← intervalIntegral.integral_of_le hab, integral_exp]
  · exact (Real.continuous_exp.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos x).le)

lemma coord_mass (a b : ℝ) (hab : a ≤ b) (n : ℕ) (i : Fin (n+1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (x i)) ∂points a b (n+1)) =
      ENNReal.ofReal (b-a)^n * ENNReal.ofReal (Real.exp b - Real.exp a) := by
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp t)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp Real.measurable_exp
  change (∫⁻ x : Fin (n+1) → ℝ, f (Function.eval i x) ∂points a b (n+1)) = _
  rw [← lintegral_map hf (measurable_pi_apply i), points, Measure.pi_map_eval,
    lintegral_smul_measure]
  change _ * (∫⁻ t, ENNReal.ofReal (Real.exp t) ∂intensity a b) = _
  rw [exp_mass a b hab]
  simp [intensity_univ, Finset.prod_const]
lemma jump_mass_succ (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (jumpSum x) ∂points a b (n+1)) =
      (n+1 : ℝ≥0∞) * (ENNReal.ofReal (b-a)^n * ENNReal.ofReal (Real.exp b - Real.exp a)) := by
  simp only [jumpSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  simp [coord_mass a b hab, nsmul_eq_mul]

lemma coeff_succ (v : ℝ≥0) (n : ℕ) : coeff v (n+1) * (n+1 : ℝ≥0∞) = coeff v n := by
  have he : (n+1 : ℝ≥0∞) = ENNReal.ofReal (n+1 : ℝ) := by rw [ENNReal.ofReal_add (by positivity) (by positivity)]; simp
  rw [he, coeff, coeff, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma tsum_shift_zero (f : ℕ → ℝ≥0∞) (hf : f 0 = 0) :
    (∑' n, f n) = ∑' n, f (n+1) := by
  symm
  apply Nat.succ_injective.tsum_eq
  rintro (_ | n) hn
  · exact (hn hf).elim
  · exact ⟨n, rfl⟩

lemma band_first_moment (a b : ℝ) (hab : a ≤ b) :
    (∫⁻ x, ENNReal.ofReal x ∂band a b) = ENNReal.ofReal (Real.exp b - Real.exp a) := by
  rw [band, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_map ENNReal.measurable_ofReal (jumpSum_measurable _)]
  rw [tsum_shift_zero (fun n => coeff (rate a b) n *
    ∫⁻ x, ENNReal.ofReal (jumpSum x) ∂points a b n) (by simp [jumpSum])]
  calc
    _ = ∑' n : ℕ, poissonMeasure (rate a b) {n} * ENNReal.ofReal (Real.exp b - Real.exp a) := by
      apply tsum_congr; intro n
      rw [jump_mass_succ a b hab, ← mul_assoc, coeff_succ, ← mul_assoc, ← coeff_prob]
      rfl
    _ = _ := by rw [ENNReal.tsum_mul_right, poisson_total, one_mul]

lemma band_hit (a b c d : ℝ) (hac : a ≤ c) (hdb : d ≤ b) (r : ℕ) :
    coeff (rate a b) r * (ENNReal.ofReal (d-c))^r ≤
      band a b (Icc ((r:ℝ) * Real.exp c) (r * Real.exp d)) := by
  rw [band, Measure.sum_apply _ measurableSet_Icc]
  apply le_trans _ (le_tsum _ r)
  rw [smul_apply, Measure.map_apply (jumpSum_measurable r) measurableSet_Icc]
  apply mul_le_mul_right (a := coeff (rate a b) r)
  let rect := Set.univ.pi (fun _ : Fin r => Ioc c d)
  have hrect : points a b r rect = ENNReal.ofReal (d-c)^r := by
    simp [rect, points, Measure.pi_pi, intensity, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hac hdb), Real.volume_Ioc]
  rw [← hrect]
  apply measure_mono
  intro v hv
  have hv' (i : Fin r) : v i ∈ Ioc c d := hv i (mem_univ i)
  constructor
  · calc (r:ℝ) * Real.exp c = ∑ _ : Fin r, Real.exp c := by simp
         _ ≤ _ := Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr (hv' i).1.le)
  · calc jumpSum v ≤ ∑ _ : Fin r, Real.exp d := Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr (hv' i).2)
         _ = _ := by simp
/-- At least half the small-band mass samples lie below twice its upper endpoint. -/
lemma small_band_probability (l e : ℝ) (hl : 0 < l) (hle : l ≤ e) :
    1 / 2 ≤ (band (Real.log l) (Real.log e)).real (Iic (2*e)) := by
  let μ := band (Real.log l) (Real.log e)
  have he : 0 < e := hl.trans_le hle
  have hm := band_first_moment (Real.log l) (Real.log e) (Real.log_le_log hl hle)
  rw [Real.exp_log hl, Real.exp_log he] at hm
  have hm' := mul_meas_ge_le_lintegral₀ (μ := μ) ENNReal.measurable_ofReal.aemeasurable (ENNReal.ofReal (2*e))
  rw [show (∫⁻ x, ENNReal.ofReal x ∂μ) = ENNReal.ofReal (e-l) from hm] at hm'
  have hsub : Ioi (2*e) ⊆ {x : ℝ | ENNReal.ofReal (2*e) ≤ ENNReal.ofReal x} :=
    fun _ hx => ENNReal.ofReal_le_ofReal hx.le
  have hh := (mul_le_mul_right (measure_mono (μ := μ) hsub) (ENNReal.ofReal (2*e))).trans hm'
  have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at hh'
  change 2*e * μ.real (Ioi (2*e)) ≤ e-l at hh'
  change 1 / 2 ≤ μ.real _
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  have : μ.real (Ioi (2*e)) ≤ 1 / 2 := by nlinarith
  linarith

lemma high_band_probability {e β a b : ℝ} (he : 0 < e) (hea : e ≤ a) (hab : a ≤ b) (hbβ : b ≤ β) (r : ℕ) :
    (e/β) * (Real.log b - Real.log a)^r / r.factorial ≤
      (band (Real.log e) (Real.log β)).real (Icc ((r:ℝ)*a) (r*b)) := by
  have ha := he.trans_le hea
  have hb := ha.trans_le hab
  have hβ := hb.trans_le hbβ
  have ht := band_hit (Real.log e) (Real.log β) (Real.log a) (Real.log b)
    (Real.log_le_log he hea) (Real.log_le_log hb hbβ) r
  rw [Real.exp_log ha, Real.exp_log hb] at ht
  have ht' := ENNReal.toReal_mono (measure_ne_top _ _) ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab)),
    coeff, ENNReal.toReal_ofReal (by positivity)] at ht'
  have her : ((rate (Real.log e) (Real.log β) : ℝ≥0) : ℝ) = Real.log β - Real.log e :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (Real.log_le_log he (hea.trans (hab.trans hbβ))))
  rw [her, neg_sub, Real.exp_sub, Real.exp_log he, Real.exp_log hβ] at ht'
  calc _ = (e/β/r.factorial) * (Real.log b - Real.log a)^r := by ring
       _ ≤ _ := ht'
lemma band_nonnegative (a b : ℝ) : ∀ᵐ x ∂band a b, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change band a b (Iio 0) = 0
  rw [band, Measure.sum_apply _ measurableSet_Iio]
  have he (n : ℕ) : (@jumpSum n) ⁻¹' Iio 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    change ¬ (∑ i : Fin n, Real.exp (x i)) < 0
    exact not_lt.mpr (Finset.sum_nonneg (fun i _ => (Real.exp_pos (x i)).le))
  simp [smul_apply, Measure.map_apply (jumpSum_measurable _) measurableSet_Iio, he]

/-- Independent finite Poisson clouds on the adjacent intervals (l,e] and
(e,β] in the original coordinate, both with intensity dx/x. -/
def cloud (l e β : ℝ) : Measure ℝ :=
  ((band (Real.log l) (Real.log e)).prod (band (Real.log e) (Real.log β))).map
    (fun z : ℝ × ℝ => z.1 + z.2)
instance cloud_probability (l e β : ℝ) : IsProbabilityMeasure (cloud l e β) := by
  constructor
  rw [cloud, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

lemma cloud_hit {l e β a b : ℝ} (hl : 0 < l) (hle : l ≤ e) (hea : e ≤ a)
    (hab : a ≤ b) (hbβ : b ≤ β) (r : ℕ) :
    (1/2) * ((e/β) * (Real.log b - Real.log a)^r / r.factorial) ≤
      (cloud l e β).real (Icc ((r:ℝ)*a) (r*b + 2*e)) := by
  let L := band (Real.log l) (Real.log e)
  let H := band (Real.log e) (Real.log β)
  have hL : L (Icc 0 (2*e)) = L (Iic (2*e)) := by
    apply measure_congr
    filter_upwards [band_nonnegative (Real.log l) (Real.log e)] with x hx
    simp [hx]
  have hLp : 1/2 ≤ L.real (Icc 0 (2*e)) := by
    simpa only [measureReal_def, hL] using (small_band_probability l e hl hle)
  have hH := high_band_probability (hl.trans_le hle) hea hab hbβ r
  let A := Icc (0:ℝ) (2*e)
  let B := Icc ((r:ℝ)*a) (r*b)
  let C := Icc ((r:ℝ)*a) (r*b + 2*e)
  calc
    _ ≤ L.real A * H.real B := mul_le_mul hLp hH (by
      have := sub_nonneg.mpr (Real.log_le_log ((hl.trans_le hle).trans_le hea) hab)
      have := (hl.trans_le hle).le; have := (hl.trans_le (hle.trans (hea.trans (hab.trans hbβ)))).le
      positivity) (by positivity)
    _ = (L.prod H).real (A ×ˢ B) := by simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    _ ≤ (cloud l e β).real C := by
      rw [measureReal_def, measureReal_def, cloud, Measure.map_apply (by fun_prop) (show MeasurableSet C from measurableSet_Icc)]
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact ⟨by linarith [hx.1,hy.1], by linarith [hx.2,hy.2]⟩

/-- A fixed continuous test with support in [a,d] and unit plateau [b,c]. -/
def bump (a b c d x : ℝ) : ℝ := max 0 (min 1 (min ((x-a)/(b-a)) ((d-x)/(d-c))))
lemma bump_cont (a b c d : ℝ) : Continuous (bump a b c d) := by unfold bump; fun_prop
lemma bump_range (a b c d x : ℝ) : bump a b c d x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
lemma bump_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∈ Icc b c) :
    bump a b c d x = 1 := by
  have h₁ : 1 ≤ (x-a)/(b-a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx.1])
  have h₂ : 1 ≤ (d-x)/(d-c) := (le_div_iff₀ (sub_pos.mpr hcd)).mpr (by linarith [hx.2])
  simp [bump, min_eq_left (le_min h₁ h₂)]
lemma bump_zero {a b c d x : ℝ} (hab : a < b) (hcd : c < d) (hx : x ∉ Icc a d) :
    bump a b c d x = 0 := by
  apply max_eq_left
  by_cases ha : x < a
  · exact (min_le_right ..).trans ((min_le_left ..).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ha.le) (sub_nonneg.mpr hab.le)))
  · have hd : d < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt ha, h⟩)
    exact (min_le_right ..).trans ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hd.le) (sub_nonneg.mpr hcd.le)))
lemma integral_test_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    μ.real (Icc b c) ≤ ∫ x, bump a b c d x ∂μ := by
  have hi : Integrable (bump a b c d) μ := (integrable_const (1:ℝ)).mono'
    (bump_cont ..).aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bump_range a b c d x).1]; exact (bump_range ..).2))
  rw [← integral_indicator_one (μ := μ) (measurableSet_Icc (a := b) (b := c))]
  apply integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Icc) hi
  intro x
  by_cases hx : x ∈ Icc b c
  · simp [hx, bump_one hab hcd hx]
  · simpa [hx] using (bump_range a b c d x).1

lemma conditioning_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] {b c : ℝ}
    (hc : c ≤ 1) (hp : 0 < μ.real (Icc b c)) :
    μ.real (Icc b c) ≤ (cond μ (Iic 1)).real (Icc b c) := by
  have hs : Icc b c ⊆ Iic 1 := fun _ hx => hx.2.trans hc
  have hm : 0 < μ.real (Iic 1) := hp.trans_le (measureReal_mono hs)
  have h1 : μ.real (Iic 1) ≤ 1 := by simp
  simp only [measureReal_def, cond_apply measurableSet_Iic, inter_eq_right.mpr hs,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change μ.real _ ≤ (μ.real (Iic 1))⁻¹ * μ.real _
  exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hm).mpr h1)

/-- Expectations in the original cloud and after conditioning its total to be at most one. -/
def expectations (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ × ℝ :=
  (∫ x, f x ∂μ, ∫ x, f x ∂cond μ (Iic 1))
lemma both_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b c d v : ℝ}
    (hab : a < b) (hcd : c < d) (hc : c ≤ 1) (hv : 0 < v) (hp : v ≤ μ.real (Icc b c)) :
    v ≤ (expectations μ (bump a b c d)).1 ∧ v ≤ (expectations μ (bump a b c d)).2 := by
  have hs : Icc b c ⊆ Iic 1 := fun _ hx => hx.2.trans hc
  have hpos : 0 < μ.real (Iic 1) := (hv.trans_le hp).trans_le (measureReal_mono hs)
  have hn : μ (Iic 1) ≠ 0 := fun h => by simp [measureReal_def, h] at hpos
  let _ := cond_isProbabilityMeasure hn
  exact ⟨hp.trans (integral_test_bounds μ hab hcd),
    (hp.trans (conditioning_lower μ hc (hv.trans_le hp))).trans (integral_test_bounds _ hab hcd)⟩

lemma beta_geometry {β : ℝ} (hβ : 0 < β) (hhalf : β < 1 / 2) :
    ∃ r : ℕ, ∃ a b : ℝ, β/16 < a ∧ a < b ∧ b ≤ β ∧
      (r:ℝ)*a = 1-3*β/4 ∧ (r:ℝ)*b = 1-β/2 := by
  let r := ⌈1/β⌉₊
  have h₁ : 1 ≤ (r:ℝ)*β := (div_le_iff₀ hβ).mp (Nat.le_ceil (1/β))
  have h₂ : (r:ℝ) * β < 1+β := by
    have H := (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (a := 1/β) (by positivity)) hβ)
    dsimp [r]; convert H using 1; field_simp
  have hr : 0 < (r:ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hβ.le]
  refine ⟨r,(1-3*β/4)/r,(1-β/2)/r, (lt_div_iff₀ hr).2 ?_,
    (div_lt_div_iff_of_pos_right hr).2 (by linarith), (div_le_iff₀ hr).2 (by nlinarith), ?_, ?_⟩
  · nlinarith
  · field_simp
  · field_simp

lemma explicit_cloud_bounds {l : ℝ} (hl : 0 < l) (hle : l ≤ 1/40) :
    let μ := cloud l ((2/5)/16) (2/5)
    let f := bump (5/8) (2/3) (17/20) (9/10)
    1/2304 ≤ (expectations μ f).1 ∧ 1/2304 ≤ (expectations μ f).2 := by
  dsimp only
  apply both_bounds _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := cloud_hit (β := (2/5:ℝ)) (a := 1/3) (b := 2/5) hl hle
    (by norm_num) (by norm_num) (by norm_num) 2
  have hlog := Real.one_sub_inv_le_log_of_pos (x := (6/5:ℝ)) (by norm_num)
  norm_num at hlog
  have heq : Real.log (2/5:ℝ) - Real.log (1/3:ℝ) = Real.log (6/5:ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [heq] at h
  norm_num [Nat.factorial] at h ⊢
  exact le_trans (by nlinarith [sq_nonneg (Real.log (6/5) - 1/6)]) h
def generalTest (β : ℝ) : ℝ → ℝ := bump (1-7*β/8) (1-3*β/4) (1-3*β/8) (1-β/4)
def numericalTest : ℝ → ℝ := bump (5/8) (2/3) (17/20) (9/10)
lemma general_cloud_bounds {β : ℝ} (hβ : 0 < β) (hh : β < 1/2) :
    ∃ v : ℝ, 0 < v ∧ ∀ l : ℝ, 0 < l → l ≤ β/16 →
      v ≤ (expectations (cloud l (β/16) β) (generalTest β)).1 ∧
      v ≤ (expectations (cloud l (β/16) β) (generalTest β)).2 := by
  obtain ⟨r,a,b,hea,hab,hbβ,ha,hb⟩ := beta_geometry hβ hh
  let v : ℝ := (1/2) * (((β/16)/β) * (Real.log b - Real.log a)^r / r.factorial)
  have hap : 0 < a := (show 0 < β/16 by positivity).trans hea
  have hlog := sub_pos.mpr (Real.log_lt_log hap hab)
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨v,hv,?_⟩
  intro l hl hle
  have h := cloud_hit hl hle hea.le hab.le hbβ r
  rw [ha,hb,show 1-β/2+2*(β/16) = 1-3*β/8 by ring] at h
  exact both_bounds _ (by linarith) (by linarith) (by linarith) hv h

/-- Relative control of all residue-class weights also controls the average of
any nonnegative statistic, including unbounded factorial moments. -/
theorem residue_expectation_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (w F : ι → ℝ) {m ε : ℝ} (hm : 0 < m) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hw : ∀ i, |w i - m| ≤ ε*m) (hF : ∀ i, 0 ≤ F i) :
    let A := (∑ i, F i) / Fintype.card ι
    let E := (∑ i, w i * F i) / ∑ i, w i
    (1-ε)/(1+ε)*A ≤ E ∧ E ≤ (1+ε)/(1-ε)*A := by
  dsimp only
  let N := (Fintype.card ι : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hlow : ∀ i, (1-ε)*m ≤ w i := fun i => by have h := (abs_le.mp (hw i)).1; linarith
  have hupp : ∀ i, w i ≤ (1+ε)*m := fun i => by have h := (abs_le.mp (hw i)).2; linarith
  have wlo : N*((1-ε)*m) ≤ ∑ i, w i := by simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)
  have whi : (∑ i, w i) ≤ N*((1+ε)*m) := by simpa [N] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hupp i)
  have flo : (1-ε)*m*(∑ i, F i) ≤ ∑ i, w i * F i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hlow i) (hF i))
  have fhi : (∑ i, w i * F i) ≤ (1+ε)*m*(∑ i, F i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hupp i) (hF i))
  have hminus : 0 < 1-ε := by linarith
  have hplus : 0 < 1+ε := by linarith
  have hwpos : 0 < ∑ i, w i := (mul_pos hN (mul_pos hminus hm)).trans_le wlo
  have hsum : 0 ≤ ∑ i, F i := Finset.sum_nonneg (fun i _ => hF i)
  have hweighted : 0 ≤ ∑ i, w i * F i := (mul_nonneg (mul_nonneg hminus.le hm.le) hsum).trans flo
  change _ * (_ / N) ≤ _ ∧ _ ≤ _ * (_ / N)
  constructor
  · calc _ = ((1-ε)*m*(∑ i, F i))/(N*((1+ε)*m)) := by field_simp
         _ ≤ _ := div_le_div₀ hweighted flo hwpos whi
  · calc _ ≤ ((1+ε)*m*(∑ i, F i))/(N*((1-ε)*m)) :=
           div_le_div₀ (by positivity) fhi (by positivity) wlo
         _ = _ := by field_simp
section Characteristic
open Complex
def phase (u x : ℝ) : ℂ := Complex.exp (↑(u*x) * Complex.I)
private lemma phase_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) : Integrable (phase u) μ :=
  (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (ae_of_all _ (fun x =>
    (Complex.norm_exp_ofReal_mul_I _).le))
private lemma phase_sum (u : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    phase u (jumpSum x) = ∏ i, phase u (Real.exp (x i)) := by
  simp only [phase,jumpSum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

/-- The characteristic function of the single-interval finite Poisson sum. -/
theorem band_charFun (a b u : ℝ) : charFun (band a b) u =
    Complex.exp ((∫ t, phase u (Real.exp t) ∂intensity a b) - (rate a b : ℝ)) := by
  have hcf : charFun (band a b) u = ∫ x, phase u x ∂band a b := by simp [charFun_apply_real,phase]
  rw [hcf,band,integral_sum_measure (phase_integrable (band a b) u)]
  let z : ℂ := ∫ t, phase u (Real.exp t) ∂intensity a b
  have hn (n : ℕ) : (∫ x, phase u x ∂coeff (rate a b) n • (points a b n).map jumpSum) =
      Complex.exp (-((rate a b : ℝ) : ℂ)) * (z^n/n.factorial) := by
    rw [integral_smul_measure,integral_map (jumpSum_measurable n).aemeasurable (by unfold phase; fun_prop)]
    simp only [phase_sum, points]
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => intensity a b) (fun _ : Fin n => fun t : ℝ => phase u (Real.exp t))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [coeff, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    dsimp [z]
    push_cast
    ring
  simp_rw [hn]
  rw [tsum_mul_left,← show NormedSpace.exp z = ∑' n : ℕ, z^n/n.factorial by rw [NormedSpace.exp_eq_tsum_div],
    ← Complex.exp_eq_exp_ℂ,← Complex.exp_add]
  congr 1; dsimp [z]; ring

/-- Splitting a log interval at any intermediate point gives exactly the same
law as the one-interval Poisson sampling construction. -/
theorem split_band {a e b : ℝ} (hae : a ≤ e) (heb : e ≤ b) :
    ((band a e).prod (band e b)).map (fun z : ℝ × ℝ => z.1 + z.2) = band a b := by
  apply Measure.ext_of_charFun
  funext u
  have hprod : charFun (((band a e).prod (band e b)).map (fun z : ℝ × ℝ => z.1+z.2)) u =
      charFun (band a e) u * charFun (band e b) u := by
    simp only [charFun_apply_real]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    exact integral_prod_mul (μ := band a e) (ν := band e b)
      (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) (fun y : ℝ => Complex.exp ((u:ℂ)*y*Complex.I))
  rw [hprod,band_charFun,band_charFun,band_charFun,← Complex.exp_add]
  have hcont : Continuous (fun t : ℝ => phase u (Real.exp t)) := by
    unfold phase
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_exp)).mul continuous_const)
  have hinn (v w : ℝ) : IntervalIntegrable (fun t => phase u (Real.exp t)) volume v w := hcont.intervalIntegrable v w
  have hi := intervalIntegral.integral_add_adjacent_intervals (hinn a e) (hinn e b)
  rw [intervalIntegral.integral_of_le hae,intervalIntegral.integral_of_le heb,
    intervalIntegral.integral_of_le (hae.trans heb)] at hi
  have hrate (x y : ℝ) (hxy : x ≤ y) : (rate x y : ℝ) = y-x := Real.coe_toNNReal _ (sub_nonneg.mpr hxy)
  simp only [hrate a e hae,hrate e b heb,hrate a b (hae.trans heb),Complex.ofReal_sub,intensity]
  congr 1; linear_combination hi
end Characteristic
def lowerCut (n : ℕ) : ℝ := Real.log (2*(n:ℝ)) / Real.log (mersenne n : ℝ)
private lemma log_mersenne_linear (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ) * (Real.log 2 / 2) ≤ Real.log (mersenne n : ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpow : (2:ℕ)^k ≤ mersenne (k+1) := by
    simp only [mersenne, pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have hre : (2:ℝ)^k ≤ (mersenne (k+1):ℝ) := by exact_mod_cast hpow
  have hrlog := Real.log_le_log (by positivity) hre
  rw [Real.log_pow] at hrlog
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

lemma lowerCut_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lowerCut n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < Real.log (mersenne n : ℝ) := lt_of_lt_of_le (by positivity) (log_mersenne_linear n hn)
  exact div_pos (Real.log_pos (by linarith)) hd

lemma lowerCut_tendsto : Tendsto lowerCut atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun n : ℕ => Real.log (2*(n:ℝ))/(2*(n:ℝ))) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) tendsto_natCast_atTop_atTop)
  apply squeeze_zero' ((eventually_ge_atTop 2).mono fun n hn => (lowerCut_pos hn).le) _
    (show Tendsto (fun n : ℕ => (Real.log (2*(n:ℝ))/(2*(n:ℝ))) * (4/Real.log 2)) atTop (𝓝 0) by
      simpa using hlim.mul_const (4/Real.log 2))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n:ℝ) := by linarith
  have hnlog : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  calc lowerCut n ≤ Real.log (2*(n:ℝ))/((n:ℝ)*(Real.log 2/2)) :=
         div_le_div_of_nonneg_left hnlog (by positivity) (log_mersenne_linear n hn)
       _ = _ := by field_simp; ring

def comparison (n : ℕ) (β : ℝ) : Measure ℝ := band (Real.log (lowerCut n)) (Real.log β)
instance (n : ℕ) (β : ℝ) : IsProbabilityMeasure (comparison n β) := band_probability ..

/-- The probability statements also hold along every subsequence of exponents
that tends to infinity. In particular the sequence may enumerate the primes. -/
def Separates (β c : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f x ∈ Icc 0 1) ∧
  (∀ᶠ n : ℕ in atTop, f (AbcExtension.truncatedMass (mersenne n) β) = 0) ∧
  ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
    c < liminf (fun j => (expectations (comparison (p j) β) f).1) atTop ∧
    c < liminf (fun j => (expectations (comparison (p j) β) f).2) atTop

private lemma liminf_pair {u : ℕ → ℝ × ℝ} {c v : ℝ} (hcv : c < v)
    (hu : ∀ᶠ n in atTop, v ≤ (u n).1 ∧ v ≤ (u n).2)
    (hbound : ∃ K : ℝ, ∀ᶠ n in atTop, (u n).1 ≤ K ∧ (u n).2 ≤ K) :
    c < liminf (fun j => (u j).1) atTop ∧ c < liminf (fun j => (u j).2) atTop := by
  obtain ⟨K,hK⟩ := hbound
  exact ⟨hcv.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (hK.mono fun _ h => h.1)) (hu.mono fun _ h => h.1)),
         hcv.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (hK.mono fun _ h => h.2)) (hu.mono fun _ h => h.2))⟩
private lemma expectations_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d : ℝ) :
    (expectations μ (bump a b c d)).1 ≤ 1 ∧ (expectations μ (bump a b c d)).2 ≤ 1 := by
  have aux (ν : Measure ℝ) [IsProbabilityMeasure ν] : (∫ x, bump a b c d x ∂ν) ≤ 1 := by
    have hi : Integrable (bump a b c d) ν := (integrable_const (1:ℝ)).mono'
      (bump_cont ..).aestronglyMeasurable (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bump_range a b c d x).1]; exact (bump_range ..).2))
    simpa using integral_mono hi (integrable_const (1:ℝ)) (fun x => (bump_range a b c d x).2)
  refine ⟨aux μ,?_⟩
  by_cases hn : μ (Iic 1) = 0
  · simp [expectations, ProbabilityTheory.cond, hn]
  · let _ := cond_isProbabilityMeasure hn
    exact aux _

private lemma separation_of_bump (h : AbcExtension.RationalAbc) {β a b c d v threshold : ℝ}
    (hβ : 0 < β) (hleft : 1-β < a) (hright : d < 1) (hab : a < b) (hcd : c < d)
    (hv : threshold < v)
    (hcloud : ∀ l : ℝ, 0 < l → l ≤ β/16 →
      v ≤ (expectations (cloud l (β/16) β) (bump a b c d)).1 ∧
      v ≤ (expectations (cloud l (β/16) β) (bump a b c d)).2) :
    Separates β threshold (bump a b c d) := by
  refine ⟨bump_cont ..,bump_range a b c d,?_,?_⟩
  · exact (AbcExtension.truncatedMass_eventually_avoids h hleft hright).mono
      (fun _ hx => bump_zero hab hcd hx)
  · intro p hp
    have hbnd : ∀ᶠ n : ℕ in atTop, 0 < lowerCut n ∧ lowerCut n ≤ β/16 :=
      ((eventually_ge_atTop 2).mono fun _ hn => lowerCut_pos hn).and
        ((lowerCut_tendsto.eventually (gt_mem_nhds (show 0 < β/16 by positivity))).mono fun _ hx => hx.le)
    apply liminf_pair hv
    · filter_upwards [hp.eventually hbnd] with j hj
      have heq : cloud (lowerCut (p j)) (β/16) β = comparison (p j) β :=
        split_band (Real.log_le_log hj.1 hj.2) (Real.log_le_log (by positivity) (by linarith))
      simpa only [heq] using hcloud _ hj.1 hj.2
    · exact ⟨1, Eventually.of_forall (fun j => expectations_le_one (comparison (p j) β) a b c d)⟩

/-- Theorem 2 for every 0 < β < 1/2. -/
theorem M130_conditioned (h : AbcExtension.RationalAbc) {β : ℝ} (hβ : 0 < β) (hh : β < 1/2) :
    Separates β 0 (generalTest β) := by
  obtain ⟨v,hv,hv'⟩ := general_cloud_bounds hβ hh
  exact separation_of_bump h hβ (by linarith) (by linarith) (by linarith) (by linarith) hv hv'

/-- At β = 2/5 both lower limits exceed 1/2500. -/
theorem M130_explicit_threshold (h : AbcExtension.RationalAbc) {t : ℝ} (ht : t < 1/2304) : Separates (2/5) t numericalTest := by
  apply separation_of_bump (v := 1/2304) h (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht
  intro l hl hle
  exact explicit_cloud_bounds hl (by convert hle using 1; norm_num)

theorem M130_explicit (h : AbcExtension.RationalAbc) : Separates (2/5) (1/2500) numericalTest :=
  M130_explicit_threshold h (by norm_num)

theorem M130_announced (h : AbcExtension.AnnouncedRationalAbc) :
    (∀ β : ℝ, 0 < β → β < 1/2 → Separates β 0 (generalTest β)) ∧ Separates (2/5) (1/2500) numericalTest :=
  ⟨fun _ hβ hh => M130_conditioned (AbcExtension.rationalAbc_of_announced_bound h) hβ hh,
   M130_explicit (AbcExtension.rationalAbc_of_announced_bound h)⟩
/-- Neither numerical bound on the model needs abc. Every sequence tending to infinity,
including the prime exponents in increasing order, has both liminfs at least 1/2304. -/
theorem M130_numerical_liminf (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).1) atTop ∧
    1/2304 ≤ liminf (fun j => (expectations (comparison (p j) (2/5)) numericalTest).2) atTop := by
  have hb : ∀ᶠ n in atTop, 0 < lowerCut n ∧ lowerCut n ≤ 1/40 :=
    ((eventually_ge_atTop 2).mono fun _ hn => lowerCut_pos hn).and
      ((lowerCut_tendsto.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40))).mono fun _ h => h.le)
  have low := (hp.eventually hb).mono fun j hj => explicit_cloud_bounds hj.1 hj.2
  have high (j : ℕ) := expectations_le_one (comparison (p j) (2/5)) (5/8) (2/3) (17/20) (9/10)
  have hlo : ∀ᶠ j in atTop, 1/2304 ≤ (expectations (comparison (p j) (2/5)) numericalTest).1 ∧
      1/2304 ≤ (expectations (comparison (p j) (2/5)) numericalTest).2 := by
    filter_upwards [hp.eventually hb,low] with j hj hv
    have heq : cloud (lowerCut (p j)) ((2/5)/16) (2/5) = comparison (p j) (2/5) :=
      split_band (Real.log_le_log hj.1 (by convert hj.2 using 1; norm_num)) (Real.log_le_log (by norm_num) (by norm_num))
    simpa only [heq,numericalTest] using hv
  exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun j => (high j).1))
             (hlo.mono fun _ h => h.1),
         le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall fun j => (high j).2))
             (hlo.mono fun _ h => h.2)⟩
theorem residue_expectation_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (w F : (n : ℕ) → ι n → ℝ) {m ε : ℕ → ℝ} {M : ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hw : ∀ᶠ n in atTop, 0 < m n ∧ 0 ≤ ε n ∧ (∀ i, |w n i - m n| ≤ ε n*m n) ∧ (∀ i, 0 ≤ F n i))
    (hu : Tendsto (fun n => (∑ i, F n i) / Fintype.card (ι n)) atTop (𝓝 M)) :
    Tendsto (fun n => (∑ i, w n i * F n i) / ∑ i, w n i) atTop (𝓝 M) := by
  have hminus : Tendsto (fun n => 1-ε n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hε
  have hplus : Tendsto (fun n => 1+ε n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hε
  have h := hw.and (hε.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)))
  have bounds := h.mono (fun n H => residue_expectation_bounds (w n) (F n) H.1.1 H.1.2.1 H.2 H.1.2.2.1 H.1.2.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hminus.div hplus one_ne_zero).mul hu)
    (by simpa using (hplus.div hminus one_ne_zero).mul hu)
    (bounds.mono (fun _ H => H.1)) (bounds.mono (fun _ H => H.2))

/-- The uniform large-prime error in the mixed-factorial-moment calculation.
Each exceptional prime divides D. The proof uses the product of distinct
prime divisors, so multiplicities do not enter. -/
theorem exceptional_reciprocals {D : ℕ} (hD : 0 < D) {y : ℝ} (hy : 1 < y) :
    ∑ q ∈ D.primeFactors.filter (fun q : ℕ => y < (q:ℝ)), (1/(q:ℝ)) ≤ Real.log D/(y*Real.log y) := by
  classical
  let S := D.primeFactors.filter (fun q : ℕ => y < (q:ℝ))
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hyq (q) (hq : q ∈ S) : y < (q:ℝ) := (Finset.mem_filter.mp hq).2
  have hdiv := (Finset.prod_dvd_prod_of_subset S D.primeFactors id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd D)
  have hp : 0 < ∏ q ∈ S, (q:ℝ) := Finset.prod_pos fun q hq => hy0.trans (hyq q hq)
  have hpn : (∏ q ∈ S, q) ≤ D := Nat.le_of_dvd hD hdiv
  have hprod : ∏ q ∈ S, (q:ℝ) ≤ D := by
    have hpcast : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ D := by exact_mod_cast hpn
    simpa only [Nat.cast_prod] using hpcast
  have hl := Real.log_le_log hp hprod
  rw [Real.log_prod (fun q hq => (hy0.trans (hyq q hq)).ne')] at hl
  have hc : (S.card:ℝ) * Real.log y ≤ Real.log D := by
    calc _ = ∑ _ ∈ S, Real.log y := by simp
         _ ≤ ∑ q ∈ S, Real.log (q:ℝ) := Finset.sum_le_sum (fun q hq => Real.log_le_log hy0 (hyq q hq).le)
         _ ≤ _ := hl
  calc _ ≤ ∑ _ ∈ S, 1/y := Finset.sum_le_sum (fun q hq => one_div_le_one_div_of_le hy0 (hyq q hq).le)
       _ = (S.card:ℝ)/y := by simp [div_eq_mul_inv]
       _ ≤ _ := by apply (le_div_iff₀ (mul_pos hy0 hlog)).2; field_simp; exact hc

/-- Multiplication by the inverse of the exponent translates the sieve to an additive wheel. -/
theorem inverse_sieve {Q c t : ℕ} (hc : Nat.Coprime c Q) (ht : c*t ≡ 1 [MOD Q]) (k : ℕ) :
    Nat.Coprime (2*k*c+1) Q ↔ Nat.Coprime (t+2*k) Q := by
  have hm : 2*k*c+1 ≡ c*(t+2*k) [MOD Q] := by
    have H := ht.symm.add_left (2*k*c)
    convert H using 1; ring
  change (2*k*c+1).gcd Q = 1 ↔ _
  rw [hm.gcd_eq]
  change Nat.Coprime (c*(t+2*k)) Q ↔ _
  rw [Nat.coprime_mul_iff_left]
  exact ⟨And.right, fun h => ⟨hc,h⟩⟩
lemma survivor_exists (Q c : ℕ) (hQ : 0 < Q) :
    ∃ k : ℕ, 0 < k ∧ Nat.Coprime (2*k*c+1) Q := by
  refine ⟨Q,hQ,?_⟩
  rw [show 2*Q*c+1 = 1+Q*(2*c) by ring]
  exact ((Nat.coprime_add_mul_left_right Q 1 (2*c)).mpr (Nat.coprime_one_right Q)).symm

def firstSurvivor (Q c : ℕ) (hQ : 0 < Q) : ℕ := Nat.find (survivor_exists Q c hQ)
lemma gap_exists (Q t : ℕ) (hQ : 0 < Q) (ht : Nat.Coprime t (2*Q)) :
    ∃ g : ℕ, 0 < g ∧ Nat.Coprime (t+g) (2*Q) := by
  refine ⟨2*Q,by positivity,?_⟩
  simpa using ((Nat.coprime_add_mul_left_right (2*Q) t 1).mpr ht.symm).symm
/-- The gap to the next integer coprime to 2Q. The definition includes wraparound. -/
def wheelGap (Q t : ℕ) (hQ : 0 < Q) (ht : Nat.Coprime t (2*Q)) : ℕ := Nat.find (gap_exists Q t hQ ht)

theorem wheel_gap_pointwise {Q c t : ℕ} (hQ : 0 < Q) (hc : Nat.Coprime c Q)
    (hu : Nat.Coprime t (2*Q)) (ht : c*t ≡ 1 [MOD Q]) :
    wheelGap Q t hQ hu = 2 * firstSurvivor Q c hQ := by
  have ho : Odd t := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hu).1
  have hstep (k : ℕ) : Nat.Coprime (2*k*c+1) Q ↔ Nat.Coprime (t+2*k) (2*Q) := by
    rw [inverse_sieve hc ht, Nat.coprime_mul_iff_right, Nat.coprime_two_right]
    have he : Odd (t+2*k) := by obtain ⟨a,ha⟩ := ho; exact ⟨a+k,by omega⟩
    simp [he]
  let s := firstSurvivor Q c hQ
  let g := wheelGap Q t hQ hu
  have hs : 0 < s ∧ Nat.Coprime (2*s*c+1) Q := Nat.find_spec (survivor_exists Q c hQ)
  have hg : 0 < g ∧ Nat.Coprime (t+g) (2*Q) := Nat.find_spec (gap_exists Q t hQ hu)
  have hgs : g ≤ 2*s := Nat.find_min' (gap_exists Q t hQ hu) ⟨by omega,(hstep s).mp hs.2⟩
  have hog : Odd (t+g) := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hg.2).1
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hog
  have hh : g = 2*(g/2) := by omega
  have hsle : s ≤ g/2 := Nat.find_min' (survivor_exists Q c hQ) ⟨by omega,(hstep _).mpr (hh ▸ hg.2)⟩
  change g = 2*s
  omega
private lemma has_inverse {Q c : ℕ} (hQ : 0 < Q) (hc : Nat.Coprime c Q) :
    ∃ t : ℕ, Nat.Coprime t Q ∧ c*t ≡ 1 [MOD Q] := by
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let u := ZMod.unitOfCoprime c hc
  let t := ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q).val
  have ht : (t : ZMod Q) = ↑(u⁻¹) := ZMod.natCast_zmod_val _
  refine ⟨t,(ZMod.isUnit_iff_coprime t Q).mp (ht ▸ (u⁻¹).isUnit),?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ht,show (c:ZMod Q) = ↑u from rfl, Units.mul_inv]

private lemma odd_inverse_lift {Q c : ℕ} (hQ : 0 < Q) (ho : Odd Q) (hc : Nat.Coprime c Q) :
    ∃ t : ℕ, Nat.Coprime t (2*Q) ∧ c*t ≡ 1 [MOD Q] := by
  obtain ⟨s,hs,hcs⟩ := has_inverse hQ hc
  obtain ⟨t,h2,ht⟩ := Nat.chineseRemainder (Nat.coprime_two_right.mpr ho).symm 1 s
  refine ⟨t,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,(ht.mul_left c).trans hcs⟩
  · change t.gcd 2 = 1
    rw [h2.gcd_eq]; decide
  · change t.gcd Q = 1
    rw [ht.gcd_eq]; exact hs

/-- K*(Q) is the maximum initial run rejected over all reduced residue classes.
All natural representatives are admitted, which also includes repetitions of a class. -/
def exclusionSet (Q : ℕ) (hQ : 0 < Q) : Set ℕ := {k | ∃ c : ℕ, Nat.Coprime c Q ∧ k = firstSurvivor Q c hQ - 1}
/-- Lengths of gaps between consecutive integers coprime to 2Q. -/
def gapSet (Q : ℕ) (hQ : 0 < Q) : Set ℕ := {g | ∃ t : ℕ, ∃ ht : Nat.Coprime t (2*Q), g = wheelGap Q t hQ ht}

lemma wheel_spectrum {Q : ℕ} (hQ : 0 < Q) (ho : Odd Q) :
    exclusionSet Q hQ = (fun g : ℕ => g/2-1) '' gapSet Q hQ := by
  ext k
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,hu,ht⟩ := odd_inverse_lift hQ ho hc
    refine ⟨_,⟨t,hu,rfl⟩,?_⟩
    rw [wheel_gap_pointwise hQ hc hu ht]; simp
  · rintro ⟨g,⟨t,hu,rfl⟩,rfl⟩
    obtain ⟨c,hc,ht⟩ := has_inverse hQ (Nat.coprime_mul_iff_right.mp hu).2
    refine ⟨c,hc,?_⟩
    rw [wheel_gap_pointwise hQ hc hu (by simpa [Nat.mul_comm] using ht)]; simp

/-- The exact wheel identity in Proposition 4, valid for every positive odd Q. -/
theorem M239_maximum_gap {Q : ℕ} (hQ : 0 < Q) (ho : Odd Q) :
    sSup (exclusionSet Q hQ) = sSup (gapSet Q hQ)/2-1 := by
  have hne : (gapSet Q hQ).Nonempty := ⟨_,1,Nat.coprime_one_left _,rfl⟩
  have hbound : BddAbove (gapSet Q hQ) := by
    refine ⟨2*Q,?_⟩
    rintro g ⟨t,ht,rfl⟩
    apply Nat.find_min' (gap_exists Q t hQ ht)
    exact ⟨by positivity,by simpa using ((Nat.coprime_add_mul_left_right (2*Q) t 1).mpr ht.symm).symm⟩
  rw [wheel_spectrum hQ ho]
  have hmax := Nat.sSup_mem hne hbound
  have hmono : Monotone (fun g : ℕ => g/2-1) := fun x y h => Nat.sub_le_sub_right (Nat.div_le_div_right h) 1
  have hupper : ∀ x ∈ (fun g : ℕ => g/2-1) '' gapSet Q hQ, x ≤ sSup (gapSet Q hQ)/2-1 := by
    rintro _ ⟨g,hg,rfl⟩; exact hmono (le_csSup hbound hg)
  exact le_antisymm (csSup_le (hne.image _) hupper) (le_csSup ⟨_,hupper⟩ ⟨_,hmax,rfl⟩)
/-- Distinct nonzero residues forbidden to the translated unit u modulo q. -/
def forbidden (q : ℕ) (ks : Finset ℕ) : Finset (ZMod q) :=
  (ks.image (fun k : ℕ => -(2*(k : ZMod q)))).erase 0

def localSurvivors (q : ℕ) [NeZero q] (ks : Finset ℕ) : Finset (ZMod q) :=
  Finset.univ.filter (fun u => u ≠ 0 ∧ ∀ k ∈ ks, u+2*(k:ZMod q) ≠ 0)

/-- The survivor numerator for a uniform nonzero residue. For a prime modulus
these residues are precisely the available units. -/
theorem local_survivor_card (q : ℕ) [NeZero q] (ks : Finset ℕ) :
    (localSurvivors q ks).card = q-1-(forbidden q ks).card := by
  classical
  let U := (Finset.univ : Finset (ZMod q)).erase 0
  have hsub : forbidden q ks ⊆ U := fun u hu => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,Finset.mem_univ _⟩
  have heq : localSurvivors q ks = U \ forbidden q ks := by
    ext u
    simp only [localSurvivors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      U, Finset.mem_erase, and_true,forbidden,Finset.mem_image]
    constructor
    · rintro ⟨hu,hk⟩; refine ⟨hu,?_⟩
      rintro ⟨_,k,hks,rfl⟩; exact hk k hks (neg_add_cancel _)
    · rintro ⟨hu,hn⟩; refine ⟨hu,?_⟩
      intro k hk he; apply hn; exact ⟨hu,k,hk,(eq_neg_of_add_eq_zero_left he).symm⟩
  rw [heq,Finset.card_sdiff_of_subset hsub]
  simp [U,Finset.card_erase_of_mem,ZMod.card]
def passes (q : ℕ) (ks : Finset ℕ) (u : ZMod q) : Prop :=
  IsUnit u ∧ ∀ k ∈ ks, IsUnit (u + 2*(k : ZMod q))

def survivorCount (q : ℕ) (ks : Finset ℕ) : ℕ := Nat.card {u : ZMod q // passes q ks u}

lemma survivorCount_mul {m n : ℕ} (hmn : m.Coprime n) (ks : Finset ℕ) :
    survivorCount (m*n) ks = survivorCount m ks * survivorCount n ks := by
  let e := ZMod.chineseRemainder hmn
  have units (x : ZMod (m*n)) : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [← Prod.isUnit_iff]
    exact ⟨fun h => h.map e.toMonoidHom, fun h => by simpa using h.map e.symm.toMonoidHom⟩
  have split (u) : passes (m*n) ks u ↔ passes m ks (e u).1 ∧ passes n ks (e u).2 := by
    have atK (k : ℕ) : IsUnit (u+2*(k : ZMod (m*n))) ↔
        IsUnit ((e u).1+2*(k : ZMod m)) ∧ IsUnit ((e u).2+2*(k : ZMod n)) := by
      simpa only [map_add,map_mul,map_ofNat,map_natCast,Prod.fst_add,Prod.snd_add,Prod.fst_mul,
        Prod.snd_mul,Prod.fst_ofNat,Prod.snd_ofNat,Prod.fst_natCast,Prod.snd_natCast] using units (u+2*k)
    unfold passes
    constructor
    · rintro ⟨hu,hk⟩
      exact ⟨⟨((units u).mp hu).1,fun k h => ((atK k).mp (hk k h)).1⟩,
        ⟨((units u).mp hu).2,fun k h => ((atK k).mp (hk k h)).2⟩⟩
    · rintro ⟨⟨hum,hm⟩,⟨hun,hn⟩⟩
      exact ⟨(units u).mpr ⟨hum,hun⟩,fun k h => (atK k).mpr ⟨hm k h,hn k h⟩⟩
  let ep := e.toEquiv.subtypeEquiv (p := passes (m*n) ks)
    (q := fun x : ZMod m × ZMod n => passes m ks x.1 ∧ passes n ks x.2) split
  let pack : {x : ZMod m × ZMod n // passes m ks x.1 ∧ passes n ks x.2} ≃
      {x : ZMod m // passes m ks x} × {x : ZMod n // passes n ks x} :=
    { toFun := fun x => (⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩),
      invFun := fun x => ⟨(x.1.1,x.2.1),x.1.2,x.2.2⟩,left_inv := fun _ => rfl,right_inv := fun _ => rfl }
  exact (Nat.card_congr (ep.trans pack)).trans (Nat.card_prod _ _)

lemma survivorCount_prime {q : ℕ} (hq : q.Prime) (ks : Finset ℕ) :
    survivorCount q ks = q-1-(forbidden q ks).card := by
  let _ : Fact q.Prime := ⟨hq⟩
  let S := localSurvivors q ks
  have e : {u : ZMod q // passes q ks u} ≃ ↥S := Equiv.subtypeEquivRight fun u => by
    simp [S,localSurvivors,passes,isUnit_iff_ne_zero]
  calc _ = Nat.card ↥S := Nat.card_congr e
       _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
       _ = _ := local_survivor_card _ _

/-- The exact joint survival numerator over a squarefree wheel. The denominator
for uniform sampling of units is the same expression with the empty tuple. -/
theorem M239_survivor_product (qs ks : Finset ℕ) (hp : ∀ q ∈ qs, q.Prime) :
    survivorCount (∏ q ∈ qs, q) ks = ∏ q ∈ qs, (q-1-(forbidden q ks).card) := by
  classical
  induction qs using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,survivorCount]
    let _ : Unique {x : ZMod 1 // passes 1 ks x} :=
      { default := ⟨1,by simp [passes,Subsingleton.elim (α := ZMod 1) _ 1]⟩,
        uniq := fun _ => Subsingleton.elim .. }
    simp
  | @insert q s hqs ih =>
    have hpq := hp q (Finset.mem_insert_self ..)
    have hps : ∀ t ∈ s, t.Prime := fun t ht => hp t (Finset.mem_insert_of_mem ht)
    have cop : q.Coprime (∏ t ∈ s, t) := Nat.Coprime.prod_right (fun t ht =>
      hpq.coprime_iff_not_dvd.mpr fun h => hqs (((Nat.dvd_prime (hps t ht)).mp h).elim
        (fun hq => (hpq.ne_one hq).elim) (fun hq => hq ▸ ht)))
    rw [Finset.prod_insert hqs,Finset.prod_insert hqs,survivorCount_mul cop,
      survivorCount_prime hpq,ih hps]
lemma forbidden_card_le (q : ℕ) [NeZero q] (ks : Finset ℕ) :
    (forbidden q ks).card ≤ q-1 := by
  have sub : forbidden q ks ⊆ (Finset.univ : Finset (ZMod q)).erase 0 :=
    fun _ hu => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,Finset.mem_univ _⟩
  simpa [Finset.card_erase_of_mem,ZMod.card] using Finset.card_le_card sub

/-- The probability that every member of ks survives when u is a uniformly
chosen unit modulo the product of the primes in qs. -/
def survivalFraction (Q : ℕ) (ks : Finset ℕ) : ℝ :=
  (survivorCount Q ks : ℝ) / survivorCount Q ∅

theorem M239_survival_fraction (qs ks : Finset ℕ) (hp : ∀ q ∈ qs, q.Prime) :
    survivalFraction (∏ q ∈ qs, q) ks = ∏ q ∈ qs, (1-(forbidden q ks).card/((q:ℝ)-1)) := by
  classical
  rw [survivalFraction,M239_survivor_product qs ks hp,M239_survivor_product qs ∅ hp]
  simp only [forbidden,Finset.image_empty,Finset.erase_empty,Finset.card_empty,Nat.sub_zero,Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := hp q hq
  let _ : NeZero q := ⟨hqp.ne_zero⟩
  have hf := forbidden_card_le q ks
  have hpos : (1:ℝ) < q := by exact_mod_cast hqp.one_lt
  change ((q-1-(forbidden q ks).card : ℕ):ℝ) / (↑(q-1 : ℕ) : ℝ) = _
  rw [Nat.cast_sub hf,Nat.cast_sub hqp.one_lt.le,Nat.cast_one]
  change ((q:ℝ)-1-(forbidden q ks).card)/((q:ℝ)-1) = 1-(forbidden q ks).card/((q:ℝ)-1)
  rw [sub_div,div_self (by linarith)]
lemma regular_prime_forbidden_card {q : ℕ} (hqp : q.Prime) (hq2 : 2 < q) (ks : Finset ℕ)
    (hzero : ∀ k ∈ ks, ¬ q ∣ k)
    (hinj : ∀ i ∈ ks, ∀ j ∈ ks, i ≡ j [MOD q] → i = j) :
    (forbidden q ks).card = ks.card := by
  classical
  let _ : Fact q.Prime := ⟨hqp⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ¬ ((2:ℕ) : ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hq2
  let f := fun k : ℕ => -(2*(k : ZMod q))
  have hn : (0 : ZMod q) ∉ ks.image f := by
    rintro h
    obtain ⟨k,hk,hf⟩ := Finset.mem_image.mp h
    change -(2*(k : ZMod q)) = 0 at hf
    exact hzero k hk ((ZMod.natCast_eq_zero_iff ..).mp ((mul_eq_zero.mp (neg_eq_zero.mp hf)).resolve_left htwo))
  change ((ks.image f).erase 0).card = _
  rw [Finset.erase_eq_of_notMem hn,Finset.card_image_of_injOn]
  intro i hi j hj hij
  change -(2*(i:ZMod q)) = -(2*(j:ZMod q)) at hij
  exact hinj i hi j hj ((ZMod.natCast_eq_natCast_iff ..).mp (mul_left_cancel₀ htwo (neg_injective hij)))

/-- The uniform prime-count error of order sqrt(X) log(X)^2 in (5) transfers
factorial moments whenever the main term is at least c sqrt(X) log(X)^3. -/
theorem M239_transfer_of_progression_estimate {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (w F : (n : ℕ) → ι n → ℝ) {X m : ℕ → ℝ} {M c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hX : Tendsto X atTop atTop)
    (hAP : ∀ᶠ n in atTop, c*Real.sqrt (X n)*(Real.log (X n))^3 ≤ m n ∧
      (∀ i, |w n i - m n| ≤ C*Real.sqrt (X n)*(Real.log (X n))^2) ∧ (∀ i, 0 ≤ F n i))
    (hu : Tendsto (fun n => (∑ i, F n i) / Fintype.card (ι n)) atTop (𝓝 M)) :
    Tendsto (fun n => (∑ i, w n i * F n i) / ∑ i, w n i) atTop (𝓝 M) := by
  have hlog := Real.tendsto_log_atTop.comp hX
  have he : Tendsto (fun n => (C/c)/(Real.log (X n))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog).const_mul (C/c)
  apply residue_expectation_tendsto w F (m := m) he _ hu
  filter_upwards [hAP,hX.eventually_gt_atTop 1] with n hn hXn
  have hLn := Real.log_pos hXn
  have hX0 : 0 < X n := lt_trans zero_lt_one hXn
  have hs := Real.sqrt_pos.mpr hX0
  have hm : 0 < m n := lt_of_lt_of_le (by positivity) hn.1
  refine ⟨hm,by positivity,?_,hn.2.2⟩
  intro i
  calc _ ≤ C*Real.sqrt (X n)*Real.log (X n)^2 := hn.2.1 i
       _ = ((C/c)/Real.log (X n))*(c*Real.sqrt (X n)*Real.log (X n)^3) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left hn.1 (by positivity)
theorem survivorCount_empty (q : ℕ) [NeZero q] : survivorCount q ∅ = q.totient := by
  classical
  let e : {u : ZMod q // passes q ∅ u} ≃ (ZMod q)ˣ :=
    { toFun := fun x => x.2.1.unit,
      invFun := fun u => ⟨↑u,u.isUnit,by simp⟩,
      left_inv := fun x => Subtype.ext x.2.1.unit_spec,
      right_inv := fun u => Units.ext u.isUnit.unit_spec }
  exact (Nat.card_congr e).trans ((Nat.card_eq_fintype_card).trans (ZMod.card_units_eq_totient q))
/-- Every actual prime factor supplies one of the arithmetic candidate indices. -/
theorem M239_factor_index {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hd : q ∣ mersenne p) : ∃ k : ℕ, 0 < k ∧ q = 2*k*p+1 ∧ (k%4=0 ∨ (k+p)%4=0) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨t,ht⟩ := hd
    simp only [mersenne,hj,pow_succ] at ht
    have H : 0 < (2:ℕ)^j := by positivity
    omega
  have hqgt : 2 < q := by have := hq.two_le; omega
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ¬ ((2:ℕ):ZMod q) = 0
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hqgt
  have hpos : 0 < (2:ℕ)^p := by positivity
  have hv : mersenne p + 1 = 2^p := Nat.sub_add_cancel hpos
  have hc := congrArg (fun n : ℕ => (n : ZMod q)) hv
  push_cast at hc
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hc
  have hpow : (2 : ZMod q)^p = 1 := hc.symm
  have hord : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h | h
    · have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
      have : (1 : ZMod q) = 0 := by linear_combination h21
      exact (one_ne_zero this).elim
    · exact h
  have hpd : p ∣ q-1 := hord ▸ (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one htwo))
  have hoq := hq.eq_two_or_odd.resolve_left hq2
  have hop := hp.odd_of_ne_two (by omega)
  have hcop := (Nat.coprime_two_right.mpr hop).symm
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega) hpd
  have hqe : q = 2*k*p+1 := by
    calc q = (q-1)+1 := by omega
         _ = _ := by rw [hk]; ring
  refine ⟨k,?_,hqe,?_⟩
  · by_contra! hz; have : k=0 := by omega
    simp [this] at hqe; omega
  · obtain ⟨j,hj⟩ := hop
    have hsq : IsSquare (2 : ZMod q) := by
      refine ⟨(2 : ZMod q)^(j+1),?_⟩
      rw [← pow_add,show j+1+(j+1)=p+1 by omega,pow_succ,hpow,one_mul]
    have he := (ZMod.exists_sq_eq_two_iff hq2).mp hsq
    have hmod : 2*k*p+1 ≡ 2*(k%8)*(p%8)+1 [MOD 8] :=
      (((Nat.ModEq.refl 2).mul (Nat.mod_modEq _ _).symm).mul (Nat.mod_modEq _ _).symm).add_right 1
    change (2*k*p+1)%8 = (2*(k%8)*(p%8)+1)%8 at hmod
    rw [←hqe] at hmod
    have hrs : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases hrs with h | h | h | h <;> rw [h] at hmod <;> omega

theorem M239_prime_factor_survives {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hd : q ∣ mersenne p) (qs : Finset ℕ) (hqs : ∀ t ∈ qs, 0 < t ∧ t < q) :
    ∃ k : ℕ, 0 < k ∧ q = 2*k*p+1 ∧ (k%4=0 ∨ (k+p)%4=0) ∧
      Nat.Coprime (2*k*p+1) (∏ t ∈ qs, t) := by
  obtain ⟨k,hk,heq,hr⟩ := M239_factor_index hp hp2 hq hd
  refine ⟨k,hk,heq,hr,?_⟩
  rw [← heq]
  exact Nat.Coprime.prod_right (fun t ht => hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (hqs t ht).1 (hqs t ht).2))
section MixedMoments
variable {ι : Type*} [Fintype ι]
/-- Ordered selections without replacement in each candidate window. -/
abbrev PooledTuples (A : ι → Finset ℕ) (j : ι → ℕ) := (i : ι) → Fin (j i) ↪ ↥(A i)
def tupleIndices {A : ι → Finset ℕ} {j : ι → ℕ} (f : PooledTuples A j) : Finset ℕ :=
  Finset.univ.biUnion (fun i => Finset.univ.image (fun h => ((f i h : A i) : ℕ)))
private lemma all_indices {A : ι → Finset ℕ} {j : ι → ℕ} (f : PooledTuples A j) (P : ℕ → Prop) :
    (∀ k ∈ tupleIndices f, P k) ↔ ∀ i h, P (f i h) := by
  constructor
  · intro H i h; exact H _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩⟩)
  · intro H k hk; obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp hk; obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hh; exact H i h

def candidatePool (Q : ℕ) (u : (ZMod Q)ˣ) (K : Finset ℕ) : Finset ℕ := by
  classical
  exact K.filter fun k => IsUnit ((u : ZMod Q)+2*k)

/-- Exact, finite mixed factorial moment as a double count. It applies to the
allowed residue classes modulo four intersected with any finite candidate windows. -/
theorem M239_mixed_factorial_count [DecidableEq ι] (Q : ℕ) [NeZero Q] (A : ι → Finset ℕ) (j : ι → ℕ) :
    (∑ u : (ZMod Q)ˣ, ∏ i, (candidatePool Q u (A i)).card.descFactorial (j i)) =
      ∑ f : PooledTuples A j, survivorCount Q (tupleIndices f) := by
  classical
  let P (u : (ZMod Q)ˣ) (k : ℕ) := IsUnit ((u:ZMod Q)+2*k)
  let G (u : (ZMod Q)ˣ) (f : PooledTuples A j) := ∀ i h, P u (f i h)
  have rows (u : (ZMod Q)ˣ) : (∏ i, (candidatePool Q u (A i)).card.descFactorial (j i)) =
      ∑ f : PooledTuples A j, if G u f then 1 else 0 := by
    let B := fun i => candidatePool Q u (A i)
    have hb (i k) : k ∈ B i ↔ k ∈ A i ∧ P u k := by simp [B,candidatePool,P]
    let e : {f : PooledTuples A j // G u f} ≃ ((i : ι) → Fin (j i) ↪ ↥(B i)) :=
      { toFun := fun f i =>
          ⟨fun h => ⟨((f.1 i h):ℕ),(hb i _).mpr ⟨(f.1 i h).property,f.2 i h⟩⟩,
            fun x y h => (f.1 i).injective (Subtype.ext (congrArg (fun z : B i => (z:ℕ)) h))⟩
        invFun := fun g => ⟨fun i =>
          ⟨fun h => ⟨((g i h):ℕ),((hb i _).mp (g i h).property).1⟩,
            fun x y h => (g i).injective (Subtype.ext (congrArg (fun z : A i => (z:ℕ)) h))⟩,
          fun i h => ((hb i _).mp (g i h).property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have H := Fintype.card_congr e
    rw [Fintype.card_subtype,Finset.card_filter,Fintype.card_pi] at H
    simpa [Fintype.card_embedding_eq,B] using H.symm
  have cols (f : PooledTuples A j) : survivorCount Q (tupleIndices f) =
      ∑ u : (ZMod Q)ˣ, if G u f then 1 else 0 := by
    let e : {x : ZMod Q // passes Q (tupleIndices f) x} ≃ {u : (ZMod Q)ˣ // G u f} :=
      { toFun := fun x => ⟨x.2.1.unit,by
          have H := (all_indices f (fun k => IsUnit (x.1+2*(k:ZMod Q)))).mp x.2.2
          intro i h; simpa [P, IsUnit.unit_spec] using H i h⟩
        invFun := fun u => ⟨(u.1:ZMod Q),u.1.isUnit,(all_indices f _).mpr u.2⟩
        left_inv := fun x => Subtype.ext x.2.1.unit_spec
        right_inv := fun u => Subtype.ext (Units.ext u.1.isUnit.unit_spec) }
    calc _ = Nat.card {u : (ZMod Q)ˣ // G u f} := Nat.card_congr e
         _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp_rw [rows,cols]
  exact Finset.sum_comm
end MixedMoments
/-- Uniform-unit mixed falling-factorial moment, written as the sum of the
explicit CRT products over ordered tuples. Here A may already include the two
permitted classes modulo four and the rescaling by φ(Q)/(2Q). -/
theorem M239_mixed_factorial_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ℕ) [NeZero Q] (qs : Finset ℕ) (hQ : Q = ∏ q ∈ qs, q) (hp : ∀ q ∈ qs, q.Prime)
    (A : ι → Finset ℕ) (j : ι → ℕ) :
    ((∑ u : (ZMod Q)ˣ, ∏ i, (candidatePool Q u (A i)).card.descFactorial (j i) : ℕ) : ℝ) / Q.totient =
      ∑ f : PooledTuples A j, ∏ q ∈ qs, (1-(forbidden q (tupleIndices f)).card/((q:ℝ)-1)) := by
  rw [M239_mixed_factorial_count,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  rw [← survivorCount_empty Q]
  change survivalFraction Q (tupleIndices f) = _
  rw [hQ,M239_survival_fraction qs _ hp]
/-- A second-order estimate at zero, including explicit constants on [0,1/2]. -/
private lemma log_one_sub_error {t : ℝ} (hhalf : t ≤ 1 / 2) :
    |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have lower := Real.one_sub_inv_le_log_of_pos hpos
  have upper := Real.log_le_sub_one_of_pos hpos
  have hrem : 1 - (1 - t)⁻¹ + t = -(t ^ 2 / (1 - t)) := by field_simp; ring
  have hrem_le : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
  exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg t]⟩

private lemma log_one_sub_crude {t : ℝ} (ht : 0 ≤ t) (hhalf : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ 0 := by
  have h := (abs_le.mp (log_one_sub_error hhalf)).1
  have u := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  exact ⟨by nlinarith [mul_nonneg ht (show 0 ≤ 1 - 2 * t by linarith)], by linarith⟩

/-- At a prime avoiding the discriminant of the tuple, the logarithmic
error in its local survival factor is quadratic in the reciprocal prime. -/
theorem regular_local_log_error {j u : ℝ} (hj : 0 ≤ j) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hju : 2 * j * u ≤ 1 / 2) :
    |Real.log (1 - j * u / (1 - u)) - j * Real.log (1 - u)| ≤
      (8 * j ^ 2 + 4 * j) * u ^ 2 := by
  let t := j * u / (1 - u)
  have hd : 0 < 1 - u := by linarith
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hj hu) hd.le
  have ht : t ≤ 2 * j * u := (div_le_iff₀ hd).2 (by
    nlinarith [mul_nonneg (mul_nonneg hj hu) (show 0 ≤ 1 - 2 * u by linarith)])
  have hrel : t * (1 - u) = j * u := div_mul_cancel₀ _ hd.ne'
  have hdiff : 0 ≤ t - j * u := by nlinarith [mul_nonneg ht0 hu]
  have hdu : t - j * u ≤ 2 * j * u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ht hu]
  have hs : t ^ 2 ≤ (2 * j * u) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2*j*u+t by positivity)]
  have hr := abs_le.mp (log_one_sub_error (ht.trans hju))
  have huerr := abs_le.mp (log_one_sub_error hu')
  change |Real.log (1-t) - j * Real.log (1-u)| ≤ _
  apply abs_le.mpr
  constructor
  · nlinarith only [hr.1, mul_le_mul_of_nonneg_left huerr.2 hj, hs, hdu]
  · nlinarith only [hr.2, mul_le_mul_of_nonneg_left huerr.1 hj, hs, hdiff,
      mul_nonneg hj (sq_nonneg u)]

/-- The first-order error bound at primes dividing the tuple discriminant. -/
theorem exceptional_local_log_error {j v u : ℝ} (hv : 0 ≤ v) (hvj : v ≤ j)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) (hju : 2 * j * u ≤ 1 / 2) :
    |Real.log (1 - v * u / (1-u)) - j * Real.log (1-u)| ≤ 4*j*u := by
  let t := v*u/(1-u)
  have hd : 0 < 1-u := by linarith
  have hj : 0 ≤ j := hv.trans hvj
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hv hu) hd.le
  have ht : t ≤ 2*j*u := (div_le_iff₀ hd).2 (by
    nlinarith [mul_le_mul_of_nonneg_right hvj hu,
      mul_nonneg (mul_nonneg hj hu) (show 0 ≤ 1-2*u by linarith)])
  have H := log_one_sub_crude ht0 (ht.trans hju)
  have U := log_one_sub_crude hu hu'
  change |Real.log (1-t) - j*Real.log (1-u)| ≤ _
  apply abs_le.mpr
  exact ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos hj U.2],
    by nlinarith [mul_le_mul_of_nonneg_left U.1 hj, mul_nonneg hj hu]⟩

private lemma reciprocal_square_range (Y n : ℕ) (hY : 0 < Y) :
    ∑ i ∈ Finset.range n, (1 / ((Y:ℝ) + i + 1)) ^ 2 ≤ 1/Y - 1/((Y:ℝ)+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hpos : 0 < (Y:ℝ) + n := by positivity
    have hstep : (1 / ((Y:ℝ)+n+1)) ^ 2 ≤ 1/((Y:ℝ)+n) - 1/((Y:ℝ)+n+1) := by
      have h := mul_pos hpos (show 0 < ((Y:ℝ)+n+1)^2 by positivity)
      apply (le_of_mul_le_mul_right (a := ((Y:ℝ)+n)*((Y:ℝ)+n+1)^2) _ h)
      field_simp
      nlinarith
    rw [← add_assoc (Y:ℝ) (n:ℝ) 1]
    linarith

private lemma reciprocal_square_tail (s : Finset ℕ) {Y : ℕ} (hY : 0 < Y)
    (hs : ∀ q ∈ s, Y < q) :
    ∑ q ∈ s, (1/(q:ℝ))^2 ≤ (1:ℝ)/Y := by
  let n := s.sup id
  let f := fun i : ℕ => Y+i+1
  have hi : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have sub : s ⊆ (Finset.range n).image f := by
    intro q hq
    have h₁ := hs q hq
    have h₂ : q ≤ n := Finset.le_sup (f := id) hq
    exact Finset.mem_image.mpr ⟨q-Y-1, Finset.mem_range.mpr (by omega), by dsimp [f]; omega⟩
  calc _ ≤ ∑ q ∈ (Finset.range n).image f, (1/(q:ℝ))^2 :=
         Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
       _ = ∑ i ∈ Finset.range n, (1/((Y:ℝ)+i+1))^2 := by
         rw [Finset.sum_image (fun _ _ _ _ h => hi h)]; simp [f]
       _ ≤ 1/Y - 1/((Y:ℝ)+n) := reciprocal_square_range Y n hY
       _ ≤ _ := sub_le_self _ (by positivity)

/-- Uniform in the tuple and the upper cutoff. D can be any nonzero integer
majorizing the exceptional primes by divisibility. -/
theorem M239_large_prime_log_bound (s : Finset ℕ) {Y D j : ℕ} (hY : 1 < Y)
    (hjY : 4*j ≤ Y) (hD : 0 < D) (v : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ Y < q ∧ v q ≤ j ∧ (¬ q ∣ D → v q = j)) :
    |∑ q ∈ s, (Real.log (1-(v q : ℝ)/((q:ℝ)-1)) - j*Real.log (1-1/(q:ℝ)))| ≤
      (8*(j:ℝ)^2+4*j)/Y + (4*j)*(Real.log D/(Y*Real.log Y)) := by
  classical
  let C := 8*(j:ℝ)^2+4*j
  let E := 4*(j:ℝ)
  let u := fun q : ℕ => 1/(q:ℝ)
  let g := fun q : ℕ => Real.log (1-(v q : ℝ)/((q:ℝ)-1)) - j*Real.log (1-u q)
  have hj : (0:ℝ) ≤ j := by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have point (q : ℕ) (hq : q ∈ s) : |g q| ≤ C*(u q)^2 + (if q ∣ D then E*u q else 0) := by
    obtain ⟨_,hyq,hvj,hoff⟩ := hs q hq
    have hq1 : (1:ℝ) < q := by exact_mod_cast hY.trans hyq
    have hq0 : (0:ℝ) < q := by linarith
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have h4 : 4*(j:ℝ) ≤ q := by exact_mod_cast hjY.trans hyq.le
    have hu : 0 ≤ u q := by dsimp [u]; positivity
    have hhalf : u q ≤ 1/2 := by dsimp [u]; apply one_div_le_one_div_of_le (by norm_num) hq2
    have hju : 2*j*u q ≤ 1/2 := by dsimp [u]; field_simp; linarith
    have hquot : (v q:ℝ) / ((q:ℝ)-1) = v q*u q/(1-u q) := by
      dsimp [u]; field_simp
    have Hreg := regular_local_log_error hj hu hhalf hju
    have Hex := exceptional_local_log_error (Nat.cast_nonneg (v q)) (by exact_mod_cast hvj) hu hhalf hju
    dsimp only [g]; rw [hquot]
    by_cases h : q ∣ D
    · simp only [h, ↓reduceIte]; exact Hex.trans (le_add_of_nonneg_left (mul_nonneg hC (sq_nonneg _)))
    · simp only [h, ↓reduceIte,add_zero,hoff h]; exact Hreg
  have hsq := reciprocal_square_tail s (show 0 < Y by omega) (fun q hq => (hs q hq).2.1)
  have hexc : ∑ q ∈ s.filter (fun q => q ∣ D), u q ≤ Real.log D/(Y*Real.log Y) := by
    apply le_trans _ (exceptional_reciprocals hD (by exact_mod_cast hY : (1:ℝ)<Y))
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => by dsimp [u]; positivity)
    intro q hq
    obtain ⟨hq,hdq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hs q hq).1,hdq,hD.ne'⟩,by exact_mod_cast (hs q hq).2.1⟩
  change |∑ q ∈ s, g q| ≤ _
  calc _ ≤ ∑ q ∈ s, |g q| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ q ∈ s, (C*(u q)^2 + if q ∣ D then E*u q else 0) := Finset.sum_le_sum point
       _ = C*(∑ q ∈ s, (u q)^2) + E*(∑ q ∈ s.filter (fun q => q ∣ D), u q) := by
         simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]
       _ ≤ _ := by
         convert add_le_add (mul_le_mul_of_nonneg_left hsq hC) (mul_le_mul_of_nonneg_left hexc hE) using 1
         dsimp [C,E]; ring

/-- The large-prime part of the mixed-moment comparison tends to one uniformly
for every sequence of tuples with log D bounded by a fixed multiple of Y. -/
theorem M239_large_prime_product_tendsto {Y D : ℕ → ℕ} (j : ℕ) (s : ℕ → Finset ℕ)
    (v : ℕ → ℕ → ℕ) {K : ℝ} (hY : Tendsto Y atTop atTop)
    (h : ∀ᶠ n in atTop, 0 < D n ∧ Real.log (D n) ≤ K * (Y n : ℝ) ∧
      ∀ q ∈ s n, q.Prime ∧ Y n < q ∧ v n q ≤ j ∧ (¬ q ∣ D n → v n q = j)) :
    Tendsto (fun n => ∏ q ∈ s n, (1-(v n q : ℝ)/((q:ℝ)-1)) / (1-1/(q:ℝ))^j) atTop (𝓝 1) := by
  let G (n : ℕ) := ∑ q ∈ s n, (Real.log (1-(v n q : ℝ)/((q:ℝ)-1)) - j*Real.log (1-1/(q:ℝ)))
  let C := 8*(j:ℝ)^2+4*j
  let B (n : ℕ) := C / Y n + (4*j)*(K/Real.log (Y n))
  have hYr : Tendsto (fun n => (Y n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hY
  have hL := Real.tendsto_log_atTop.comp hYr
  have hb : Tendsto B atTop (𝓝 0) := by
    have H := ((tendsto_inv_atTop_zero.comp hYr).const_mul C).add
      (((tendsto_inv_atTop_zero.comp hL).const_mul K).const_mul (4*(j:ℝ)))
    simpa [B,div_eq_mul_inv] using H
  have he := (h.and (hY.eventually_gt_atTop 1)).and (hY.eventually_ge_atTop (4*j))
  have hbound : ∀ᶠ n in atTop, |G n| ≤ B n := by
    filter_upwards [he] with n H
    obtain ⟨⟨⟨hd,hD,hs⟩,hy⟩,hj⟩ := H
    have ht := M239_large_prime_log_bound (s n) hy hj hd (v n) hs
    have hy' : (1:ℝ) < Y n := by exact_mod_cast hy
    have hlog := Real.log_pos hy'
    have den : 0 < (Y n : ℝ)*Real.log (Y n) := mul_pos (by linarith) hlog
    have hr : Real.log (D n) / (Y n * Real.log (Y n)) ≤ K / Real.log (Y n) := by
      calc _ ≤ (K * (Y n:ℝ)) / (Y n * Real.log (Y n)) := div_le_div_of_nonneg_right hD den.le
           _ = _ := by field_simp
    exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*(j:ℝ) by positivity)) _)
  have hg : Tendsto G atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hb.neg) hb (hbound.mono fun _ H => (abs_le.mp H).1) (hbound.mono fun _ H => (abs_le.mp H).2)
  have hExp : Tendsto (fun n => Real.exp (G n)) atTop (𝓝 1) := by simpa only [Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hg
  apply hExp.congr'
  filter_upwards [he] with n H
  obtain ⟨⟨⟨_,_,hs⟩,hy⟩,hj⟩ := H
  dsimp only [G]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨_,hyq,hvj,_⟩ := hs q hq
  have hw : (v n q:ℝ) < (q:ℝ)-1 := by
    have hh : (v n q : ℝ)+1 < q := by exact_mod_cast (show v n q + 1 < q by omega)
    linarith
  have hq1 : (1:ℝ) < q := by exact_mod_cast hy.trans hyq
  have hpos : 0 < 1-(v n q : ℝ)/((q:ℝ)-1) := sub_pos.mpr ((div_lt_one (by linarith)).2 hw)
  have hbase : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).2 hq1)
  rw [Real.exp_sub,Real.exp_log hpos,Real.exp_nat_mul,Real.exp_log hbase]

/-- The nonzero tuple discriminant controlling both collisions and zero residues. -/
def tupleDiscriminant (K : Finset ℕ) : ℕ :=
  (∏ k ∈ K, k) * ∏ x ∈ K, ∏ y ∈ K.filter (fun y => x < y), (y-x)

lemma tupleDiscriminant_pos (K : Finset ℕ) (hk : ∀ k ∈ K, 0 < k) : 0 < tupleDiscriminant K :=
  Nat.mul_pos (Finset.prod_pos hk) (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hy => Nat.sub_pos_of_lt (Finset.mem_filter.mp hy).2)

lemma tupleDiscriminant_le {K : Finset ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ k ∈ K, k ≤ B) :
    tupleDiscriminant K ≤ B ^ (K.card + K.card^2) := by
  have rows (x : ℕ) : (∏ y ∈ K.filter (fun y => x<y), (y-x)) ≤ B^K.card := by
    calc _ ≤ ∏ _ ∈ K.filter (fun y => x<y), B :=
           Finset.prod_le_prod (fun y hy => (Nat.sub_le y x).trans (h y (Finset.mem_filter.mp hy).1))
         _ ≤ _ := by simp only [Finset.prod_const]; exact Nat.pow_le_pow_right hB (Finset.card_filter_le ..)
  unfold tupleDiscriminant
  rw [pow_add]
  apply Nat.mul_le_mul
  · simpa only [Finset.prod_const] using Finset.prod_le_prod (s := K) h
  · have H := Finset.prod_le_prod (s := K) (fun x _ => rows x)
    simpa only [Finset.prod_const,← pow_mul,pow_two] using H

lemma tuple_regular {K : Finset ℕ} {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hD : ¬ q ∣ tupleDiscriminant K) :
    (forbidden q K).card = K.card := by
  have single {k : ℕ} (hk : k ∈ K) : k ∣ tupleDiscriminant K :=
    (Finset.dvd_prod_of_mem id hk).trans (dvd_mul_right ..)
  have diff {a b : ℕ} (ha : a ∈ K) (hb : b ∈ K) (hab : a < b) : b-a ∣ tupleDiscriminant K := by
    have H := Finset.dvd_prod_of_mem (fun y => y-a) (Finset.mem_filter.mpr ⟨hb,hab⟩)
    have H' := Finset.dvd_prod_of_mem (fun x => ∏ y ∈ K.filter (fun y => x<y), (y-x)) ha
    exact (H.trans H').trans (dvd_mul_left ..)
  apply regular_prime_forbidden_card hq hq2 K (fun k hk hd => hD (hd.trans (single hk)))
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | h | hba
  · exact (hD (((Nat.modEq_iff_dvd' hab.le).mp he).trans (diff ha hb hab))).elim
  · exact h
  · exact (hD (((Nat.modEq_iff_dvd' hba.le).mp he.symm).trans (diff hb ha hba))).elim

/-- Large primes contribute the predicted density to the mixed factorial moment.
The tuple can vary arbitrarily with n, including an extremal tuple at each n. -/
theorem M239_tuple_tail_tendsto {Y B : ℕ → ℕ} (j : ℕ) (s K : ℕ → Finset ℕ) {c : ℝ}
    (hY : Tendsto Y atTop atTop)
    (h : ∀ᶠ n in atTop, 0 < B n ∧ Real.log (B n) ≤ c*(Y n:ℝ) ∧ (K n).card = j ∧
      (∀ k ∈ K n, 0 < k ∧ k ≤ B n) ∧ (∀ q ∈ s n, q.Prime ∧ Y n < q)) :
    Tendsto (fun n => ∏ q ∈ s n, (1-((forbidden q (K n)).card : ℝ)/((q:ℝ)-1)) / (1-1/(q:ℝ))^j)
      atTop (𝓝 1) := by
  apply M239_large_prime_product_tendsto (D := fun n => tupleDiscriminant (K n)) j s _
    (K := ((j+j^2:ℕ):ℝ)*c) hY
  filter_upwards [h,hY.eventually_gt_atTop 2] with n H hy
  obtain ⟨hb,hlog,hcard,hk,hs⟩ := H
  have hD := tupleDiscriminant_pos (K n) (fun k hm => (hk k hm).1)
  have hd := tupleDiscriminant_le hb (fun k hm => (hk k hm).2)
  rw [hcard] at hd
  have hdc : (tupleDiscriminant (K n):ℝ) ≤ (B n : ℝ)^(j+j^2) := by exact_mod_cast hd
  have hdl := Real.log_le_log (by exact_mod_cast hD) hdc
  rw [Real.log_pow] at hdl
  refine ⟨hD,hdl.trans ?_,?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro q hq
    obtain ⟨hp,hqY⟩ := hs q hq
    have hf : (forbidden q (K n)).card ≤ j := by
      rw [← hcard]
      exact (Finset.card_erase_le).trans Finset.card_image_le
    exact ⟨hp,hqY,hf,fun hD => (tuple_regular hp (hy.trans hqY) hD).trans hcard⟩


/-- Each increment advances by four in k and by eight in u+2k. -/
def wheelTerm (W : ℕ) (u : ZMod W) (n : ℕ) : ℕ := by
  classical
  exact if IsUnit (u+8*(n : ZMod W)) then 1 else 0

lemma M239_full_small_period (W : ℕ) [NeZero W] (ho : Odd W) (u : ZMod W) (start : ℕ) :
    ∑ i ∈ Finset.range W, wheelTerm W u (start+i) = W.totient := by
  classical
  have h8 : Nat.Coprime 8 W := (Nat.coprime_two_right.mpr ho).symm.pow_left 3
  let d := ZMod.unitOfCoprime 8 h8
  let eFin : Fin W ≃ ZMod W :=
    { toFun := fun i => (i.val : ZMod W), invFun := fun z => ⟨z.val,z.val_lt⟩,
      left_inv := fun i => Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]),
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let e := eFin.trans (d.mulLeft.trans (Equiv.addLeft (u+8*(start : ZMod W))))
  have htot := survivorCount_empty W
  rw [survivorCount,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter] at htot
  calc _ = ∑ i : Fin W, wheelTerm W u (start+i.val) := (Fin.sum_univ_eq_sum_range _ W).symm
       _ = ∑ z : ZMod W, if IsUnit z then 1 else 0 := by
         apply Fintype.sum_equiv e
         intro i
         have he : e i = u+8*((start+i.val:ℕ):ZMod W) := by
           change u+8*(start:ZMod W)+(↑d:ZMod W)*(i.val:ZMod W) = _
           have hd : (↑d:ZMod W) = 8 := by change ((8:ℕ):ZMod W) = 8; norm_num
           rw [hd,Nat.cast_add,mul_add,add_assoc]
         by_cases hz : IsUnit (u+8*((start+i.val:ℕ):ZMod W)) <;> simp_all only [wheelTerm, ↓reduceIte]
       _ = _ := by simpa [passes] using htot

/-- Discrepancy on an arbitrary piece of either allowed progression is at most
one wheel period, uniformly in the initial residue and starting index. -/
theorem M239_small_prime_discrepancy (W : ℕ) [NeZero W] (ho : Odd W) (u : ZMod W) (start n : ℕ) :
    |((∑ i ∈ Finset.range n, wheelTerm W u (start+i) : ℕ) : ℝ) - (n:ℝ)*(W.totient/(W:ℝ))| ≤ W := by
  have hW : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  have blocks (k : ℕ) : ∑ i ∈ Finset.range (k*W), wheelTerm W u (start+i) = k*W.totient := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Nat.succ_mul]
      simpa only [Nat.add_assoc] using congrArg (fun x => k*W.totient+x) (M239_full_small_period W ho u (start+k*W))
  let k := n/W
  let r := n%W
  have hn : n = k*W+r := by simpa [k,r,Nat.mul_comm] using (Nat.div_add_mod n W).symm
  let t := ∑ i ∈ Finset.range r, wheelTerm W u (start+(k*W+i))
  have ht : t ≤ r := by
    calc _ ≤ ∑ _ ∈ Finset.range r, 1 := Finset.sum_le_sum (fun i _ => by unfold wheelTerm; split <;> omega)
         _ = _ := by simp
  have hsum : ∑ i ∈ Finset.range n, wheelTerm W u (start+i) = k*W.totient+t := by
    calc _ = ∑ i ∈ Finset.range (k*W+r), wheelTerm W u (start+i) := congrArg (fun z : ℕ => ∑ i ∈ Finset.range z, wheelTerm W u (start+i)) hn
         _ = _ := by rw [Finset.sum_range_add,blocks]
  have hδ : (W.totient:ℝ)/(W:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hW)).mpr (by exact_mod_cast W.totient_le)
  have hδ0 : 0 ≤ (W.totient:ℝ)/(W:ℝ) := by positivity
  have hr : r ≤ W := (Nat.mod_lt n hW).le
  have hrem : |(t:ℝ)-r*(W.totient/(W:ℝ))| ≤ W := by
    have h₁ : (t:ℝ) ≤ r := by exact_mod_cast ht
    have h₂ : (r:ℝ) ≤ W := by exact_mod_cast hr
    have h₃ := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg r)
    have h₄ := mul_nonneg (Nat.cast_nonneg r) hδ0
    exact abs_le.mpr ⟨by linarith [show (0:ℝ) ≤ t by positivity],by linarith⟩
  rw [hsum]
  have hn' : (n:ℝ) = (k:ℝ)*W+r := by exact_mod_cast hn
  rw [hn',Nat.cast_add,Nat.cast_mul]
  convert hrem using 2
  field_simp
  ring

private lemma falling_scaled {N : ℕ → ℕ} {U : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hU : Tendsto U atTop atTop) (hN : Tendsto (fun n => (N n:ℝ)/U n) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun n => ((N n).descFactorial j:ℝ)/(U n)^j) atTop (𝓝 (a^j)) := by
  have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := by
    apply (hN.pos_mul_atTop ha hU).congr'
    filter_upwards [hU.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  induction j with
  | zero => simp
  | succ k ih =>
    have ht := hN.sub (hU.const_div_atTop (k:ℝ))
    simp only [sub_zero] at ht
    have hs : Tendsto (fun n => ((N n-k:ℕ):ℝ)/U n) atTop (𝓝 a) := by
      apply ht.congr'
      filter_upwards [hn.eventually_ge_atTop (k:ℝ)] with n hn
      rw [Nat.cast_sub (by exact_mod_cast hn : k ≤ N n),sub_div]
    convert hs.mul ih using 1
    · funext n; rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]; ring
    · rw [pow_succ,mul_comm (a^k) a]

/-- The two allowed progressions modulo four can have different starting
points and lengths. Their initial residue classes may vary at every cutoff. -/
def twoProgressionCount (W : ℕ) (u v : ZMod W) (a b m n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range m, wheelTerm W u (a+i)) + ∑ i ∈ Finset.range n, wheelTerm W v (b+i)

theorem M239_small_prime_factorial_tendsto (W A B M N : ℕ → ℕ) [∀ n, NeZero (W n)]
    (u v : (n : ℕ) → ZMod (W n)) (odd : ∀ n, Odd (W n)) {U : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hU : Tendsto U atTop atTop)
    (hW : Tendsto (fun n => (W n:ℝ)/U n) atTop (𝓝 0))
    (hsize : Tendsto (fun n => ((M n:ℝ)+N n)*((W n).totient/(W n:ℝ))/U n) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (fun n => ((twoProgressionCount (W n) (u n) (v n) (A n) (B n) (M n) (N n)).descFactorial j:ℝ)/(U n)^j)
      atTop (𝓝 (L^j)) := by
  let P (n : ℕ) := twoProgressionCount (W n) (u n) (v n) (A n) (B n) (M n) (N n)
  let main (n : ℕ) : ℝ := ((M n:ℝ)+N n)*((W n).totient/(W n:ℝ))
  have he (n : ℕ) : |(P n:ℝ) - main n| ≤ 2*W n := by
    have h₁ := M239_small_prime_discrepancy (W n) (odd n) (u n) (A n) (M n)
    have h₂ := M239_small_prime_discrepancy (W n) (odd n) (v n) (B n) (N n)
    dsimp [P,twoProgressionCount,main]
    rw [Nat.cast_add,add_mul]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
      by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩
  have h2 : Tendsto (fun n => 2*((W n:ℝ)/U n)) atTop (𝓝 0) := by simpa using hW.const_mul 2
  have herr : Tendsto (fun n => ((P n:ℝ)-main n)/U n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h2
    filter_upwards [hU.eventually_gt_atTop 0] with n hu
    rw [abs_div,abs_of_pos hu,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (he n) hu.le
  apply falling_scaled hL hU _ j
  have hsum := herr.add hsize
  simp only [zero_add] at hsum
  apply hsum.congr' (Eventually.of_forall (fun n => ?_))
  change ((P n:ℝ)-main n)/U n + main n/U n = (P n:ℝ)/U n
  ring

/-- The number of positive integers at most K in the class of r, with 1 ≤ r ≤ 4. -/
def progressionEnd (K r : ℕ) := (K+4-r)/4

def progressionPiece (l h r : ℕ) : Finset ℕ :=
  (Finset.range (progressionEnd h r - progressionEnd l r)).image
    (fun n => 4*(progressionEnd l r+n)+r)

lemma progressionPiece_spec {k l h r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 4) :
    k ∈ progressionPiece l h r ↔ l < k ∧ k ≤ h ∧ k % 4 = r % 4 := by
  simp only [progressionPiece,Finset.mem_image,Finset.mem_range,progressionEnd]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨hl,hh,hm⟩
    refine ⟨(k-r)/4 - (l+4-r)/4,?_,?_⟩ <;> omega

def allowedPool (a b T : ℝ) (r : ℕ) : Finset ℕ :=
  progressionPiece ⌊2*a*T⌋₊ ⌊2*b*T⌋₊ 4 ∪ progressionPiece ⌊2*a*T⌋₊ ⌊2*b*T⌋₊ r

lemma allowedPool_spec {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T)
    {r k : ℕ} (hr : 1 ≤ r) (hr' : r < 4) :
    k ∈ allowedPool a b T r ↔ (k : ℝ)/(2*T) ∈ Ioc a b ∧ (k%4 = 0 ∨ k%4 = r) := by
  have he {t : ℝ} (ht : 0 ≤ t) : (k : ℝ)/(2*T) ≤ t ↔ k ≤ ⌊2*t*T⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),div_le_iff₀ (by positivity)]; ring_nf
  have he' : a < (k : ℝ)/(2*T) ↔ ⌊2*a*T⌋₊ < k := lt_iff_lt_of_le_iff_le (he ha)
  simp only [allowedPool,Finset.mem_union,progressionPiece_spec (r := 4) (by decide) (by decide),
    progressionPiece_spec hr hr'.le,Nat.mod_eq_of_lt hr',Set.mem_Ioc,he',he hb]
  omega

private lemma progressionPiece_pass_count (q : ℕ) (u : (ZMod q)ˣ) (l h r : ℕ) :
    (candidatePool q u (progressionPiece l h r)).card =
      ∑ n ∈ Finset.range (progressionEnd h r-progressionEnd l r),
        wheelTerm q ((u : ZMod q)+2*(r : ZMod q)) (progressionEnd l r+n) := by
  classical
  let f (n : ℕ) := 4*(progressionEnd l r+n)+r
  have hf : Function.Injective f := by intro i j hh; dsimp [f] at hh; omega
  unfold candidatePool progressionPiece
  rw [Finset.card_filter,Finset.sum_image (fun _ _ _ _ hh => hf hh)]
  apply Finset.sum_congr rfl
  intro n hn
  unfold wheelTerm
  have E : (u : ZMod q)+2*((4*(progressionEnd l r+n)+r : ℕ):ZMod q) =
      (u : ZMod q)+2*(r:ZMod q)+8*((progressionEnd l r+n:ℕ):ZMod q) := by push_cast; ring
  rw [E]

lemma allowedPool_pass_count (q : ℕ) (u : (ZMod q)ˣ) (a b T : ℝ) {r : ℕ}
    (hr : 1 ≤ r) (hr' : r < 4) :
    (candidatePool q u (allowedPool a b T r)).card =
      twoProgressionCount q ((u:ZMod q)+2*(4:ℕ)) ((u:ZMod q)+2*(r:ZMod q))
        (progressionEnd ⌊2*a*T⌋₊ 4) (progressionEnd ⌊2*a*T⌋₊ r)
        (progressionEnd ⌊2*b*T⌋₊ 4-progressionEnd ⌊2*a*T⌋₊ 4)
        (progressionEnd ⌊2*b*T⌋₊ r-progressionEnd ⌊2*a*T⌋₊ r) := by
  classical
  let l := ⌊2*a*T⌋₊
  let h := ⌊2*b*T⌋₊
  have dis : Disjoint (progressionPiece l h 4) (progressionPiece l h r) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have h₁ := ((progressionPiece_spec (r := 4) (by decide) (by decide)).mp hk).2.2
    have h₂ := ((progressionPiece_spec hr hr'.le).mp hk').2.2
    omega
  have hdis : Disjoint (candidatePool q u (progressionPiece l h 4)) (candidatePool q u (progressionPiece l h r)) :=
    dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  change (candidatePool q u (progressionPiece l h 4 ∪ progressionPiece l h r)).card = _
  have hh (A B : Finset ℕ) : candidatePool q u (A ∪ B) = candidatePool q u A ∪ candidatePool q u B := by
    simp only [candidatePool,Finset.filter_union]
  rw [hh,Finset.card_union_of_disjoint hdis,progressionPiece_pass_count,progressionPiece_pass_count]
  rfl

private lemma four_progressionEnd {v : ℝ} (hv : 0 ≤ v) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 4) :
    |4*(progressionEnd ⌊v⌋₊ r : ℝ)-v| ≤ 4 := by
  have h₁ : 4*progressionEnd ⌊v⌋₊ r ≤ ⌊v⌋₊+3 := by unfold progressionEnd; omega
  have h₂ : ⌊v⌋₊ ≤ 4*progressionEnd ⌊v⌋₊ r+3 := by unfold progressionEnd; omega
  have h₃ : (4:ℝ)*progressionEnd ⌊v⌋₊ r ≤ (⌊v⌋₊:ℝ)+3 := by exact_mod_cast h₁
  have h₄ : (⌊v⌋₊:ℝ) ≤ (4:ℝ)*progressionEnd ⌊v⌋₊ r+3 := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one v],by linarith [Nat.floor_le hv]⟩

private lemma progressionLength_error {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hT : 0 ≤ T)
    {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 4) :
    |((progressionEnd ⌊2*b*T⌋₊ r-progressionEnd ⌊2*a*T⌋₊ r : ℕ):ℝ) - (b-a)*T/2| ≤ 2 := by
  have hm := Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℝ)≤2)) hT)
  have he : progressionEnd ⌊2*a*T⌋₊ r ≤ progressionEnd ⌊2*b*T⌋₊ r := by unfold progressionEnd; omega
  rw [Nat.cast_sub he]
  have ha' := abs_le.mp (four_progressionEnd (v := 2*a*T) (by positivity) hr hr')
  have hb' := abs_le.mp (four_progressionEnd (v := 2*b*T) (mul_nonneg (mul_nonneg (by norm_num) (ha.trans hab)) hT) hr hr')
  exact abs_le.mpr ⟨by linarith [ha'.2,hb'.1],by linarith [ha'.1,hb'.2]⟩

/-- The two allowed progressions contain (b-a)T positions up to a bounded
rounding error. The residue and both cutoffs may vary. -/
theorem M239_small_window_factorials (W : ℕ → ℕ) [∀ n, NeZero (W n)]
    (odd : ∀ n, Odd (W n)) (u : (n : ℕ) → (ZMod (W n))ˣ) (r : ℕ → ℕ)
    (hr : ∀ n, 1 ≤ r n ∧ r n < 4) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {T U : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hU : Tendsto U atTop atTop)
    (hW : Tendsto (fun n => (W n : ℝ)/U n) atTop (𝓝 0))
    (hUT : ∀ᶠ n in atTop, U n = T n*((W n).totient/(W n:ℝ))) (j : ℕ) :
    Tendsto (fun n => ((candidatePool (W n) (u n) (allowedPool a b (T n) (r n))).card.descFactorial j:ℝ)/(U n)^j)
      atTop (𝓝 ((b-a)^j)) := by
  let E (v : ℝ) (s n : ℕ) := progressionEnd ⌊2*v*T n⌋₊ s
  let M (n : ℕ) := E b 4 n - E a 4 n
  let N (n : ℕ) := E b (r n) n - E a (r n) n
  have hs : Tendsto (fun n => ((M n:ℝ) + N n)/T n) atTop (𝓝 (b-a)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hT.eventually_gt_atTop (4/ε),hT.eventually_gt_atTop 0] with n he ht
    have H := abs_le.mp (progressionLength_error ha hab.le ht.le (r := 4) (by decide) (by decide))
    have G := abs_le.mp (progressionLength_error ha hab.le ht.le (hr n).1 (hr n).2.le)
    have e : 4 < ε*T n := by linarith [(div_lt_iff₀ hε).mp he]
    rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
    constructor
    · apply (lt_div_iff₀ ht).mpr; dsimp [M,N,E]; nlinarith [H.1,G.1]
    · apply (div_lt_iff₀ ht).mpr; dsimp [M,N,E]; nlinarith [H.2,G.2]
  have hs' : Tendsto (fun n => ((M n:ℝ)+N n)*((W n).totient/(W n:ℝ))/U n) atTop (𝓝 (b-a)) := by
    apply hs.congr'
    filter_upwards [hUT,hT.eventually_gt_atTop 0] with n he ht
    have hw : (0:ℝ)<(W n).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (W n)))
    have hW0 : (W n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (W n)
    rw [he]; field_simp [hW0]
  have H := M239_small_prime_factorial_tendsto W (E a 4) (fun n => E a (r n) n) M N
    (fun n => (u n : ZMod (W n))+2*(4:ℕ)) (fun n => (u n : ZMod (W n))+2*(r n:ZMod (W n)))
    odd (sub_pos.mpr hab) hU hW hs' j
  apply H.congr (fun n => ?_)
  rw [allowedPool_pass_count _ _ _ _ _ (hr n).1 (hr n).2]

/-- Control of the mean over a varying finite sample from control along every
choice of a sample point. Both extrema really belong to the sample. -/
private theorem varying_average_tendsto {α : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)]
    (F : (n : ℕ) → α n → ℝ) {v : ℝ} (h : ∀ t : (n : ℕ) → α n, Tendsto (fun n => F n (t n)) atTop (𝓝 v)) :
    Tendsto (fun n => (∑ t, F n t)/(Fintype.card (α n):ℝ)) atTop (𝓝 v) := by
  classical
  choose a _ ha using fun n => Finset.exists_min_image Finset.univ (F n) Finset.univ_nonempty
  choose b _ hb using fun n => Finset.exists_max_image Finset.univ (F n) Finset.univ_nonempty
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (h a) (h b)
  · intro n
    apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := α n))).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun t ht => ha n t ht)
  · intro n
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α n))).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun t ht => hb n t ht)

def wheelMoment {ι : Type*} [Fintype ι] (q : ℕ) [NeZero q] (A : ι → Finset ℕ) (j : ι → ℕ) : ℝ :=
  ((∑ u : (ZMod q)ˣ, ∏ i, (candidatePool q u (A i)).card.descFactorial (j i) : ℕ):ℝ)/q.totient

theorem M239_small_mixed_limit {ι : Type*} [Fintype ι] (W : ℕ → ℕ) [∀ n, NeZero (W n)]
    (odd : ∀ n, Odd (W n)) (r : ℕ → ℕ) (hr : ∀ n, 1 ≤ r n ∧ r n < 4)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    {T U : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hU : Tendsto U atTop atTop)
    (hW : Tendsto (fun n => (W n : ℝ)/U n) atTop (𝓝 0))
    (hUT : ∀ᶠ n in atTop, U n = T n*((W n).totient/(W n:ℝ))) (j : ι → ℕ) :
    Tendsto (fun n => wheelMoment (W n) (fun i => allowedPool (a i) (b i) (T n) (r n)) j/(U n)^(∑ i,j i))
      atTop (𝓝 (∏ i,(b i-a i)^j i)) := by
  classical
  let F (i : ι) (n : ℕ) (u : (ZMod (W n))ˣ) : ℝ :=
    ((candidatePool (W n) u (allowedPool (a i) (b i) (T n) (r n))).card.descFactorial (j i) : ℝ)/(U n)^(j i)
  have hmean := varying_average_tendsto (fun n u => ∏ i, F i n u) (v := ∏ i,(b i-a i)^j i)
    (fun u => tendsto_finsetProd Finset.univ (fun i _ => M239_small_window_factorials W odd u r hr (ha i) (hab i) hT hU hW hUT (j i)))
  apply hmean.congr (fun n => ?_)
  simp only [F,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,← Finset.sum_div,
    wheelMoment,Nat.cast_sum,Nat.cast_prod,ZMod.card_units_eq_totient]
  ring

lemma tupleIndices_card_disjoint {ι : Type*} [Fintype ι] {A : ι → Finset ℕ} {j : ι → ℕ}
    (hdis : Pairwise (fun i k => Disjoint (A i) (A k))) (f : PooledTuples A j) :
    (tupleIndices f).card = ∑ i,j i := by
  classical
  let P (i : ι) := Finset.univ.image (fun h => ((f i h : A i):ℕ))
  have sub (i : ι) : P i ⊆ A i := by
    intro k hk; obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hk; exact (f i h).property
  change (Finset.univ.biUnion P).card = _
  rw [Finset.card_biUnion (fun i _ k _ h => (hdis h).mono (sub i) (sub k))]
  apply Finset.sum_congr rfl
  intro i hi
  have inj : Function.Injective (fun h => ((f i h : A i):ℕ)) := fun _ _ he => (f i).injective (Subtype.ext he)
  simp [P,Finset.card_image_of_injective _ inj]

def localPass (q : ℕ) (K : Finset ℕ) : ℝ := 1-((forbidden q K).card:ℝ)/((q:ℝ)-1)
def primeDensity (s : Finset ℕ) : ℝ := ∏ q ∈ s, (1-1/(q:ℝ))

lemma primeDensity_pos {s : Finset ℕ} (h : ∀ q ∈ s, q.Prime) : 0 < primeDensity s := by
  apply Finset.prod_pos
  intro q hq
  have hq' : (1:ℝ)<q := by exact_mod_cast (h q hq).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hq')

lemma localPass_nonneg {q : ℕ} (h : q.Prime) (K : Finset ℕ) : 0 ≤ localPass q K := by
  let _ : NeZero q := ⟨h.ne_zero⟩
  have hq' : (1:ℝ) < q := by exact_mod_cast h.one_lt
  have hf := forbidden_card_le q K
  have hh : ((forbidden q K).card:ℝ) ≤ q-1 := by
    rw [← Nat.cast_one,← Nat.cast_sub h.one_lt.le]; exact_mod_cast hf
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hh)

/-- Split the small- and large-prime products and sum uniformly over all
ordered tuples, including empty sets of tuples and moment order zero. -/
theorem M239_two_range_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (small big : ℕ → Finset ℕ) (W Q Y B : ℕ → ℕ) [∀ n, NeZero (W n)] [∀ n, NeZero (Q n)]
    (A : ℕ → ι → Finset ℕ) (j : ι → ℕ) {U : ℕ → ℝ} {M c : ℝ}
    (hsmall : ∀ n, W n = ∏ q ∈ small n,q) (hfull : ∀ n, Q n = ∏ q ∈ small n ∪ big n,q)
    (hprime : ∀ n q, q ∈ small n ∪ big n → q.Prime) (hsplit : ∀ n, Disjoint (small n) (big n))
    (hU : ∀ᶠ n in atTop, U n = (primeDensity (big n))⁻¹)
    (hY : Tendsto Y atTop atTop)
    (hgeom : ∀ᶠ n in atTop, 0 < B n ∧ (∑ i,j i) ≤ B n ∧ Real.log (B n) ≤ c*(Y n:ℝ) ∧
      (∀ i k, k ∈ A n i → 0 < k ∧ k ≤ B n) ∧ Pairwise (fun i k => Disjoint (A n i) (A n k)) ∧
      ∀ q ∈ big n, Y n < q)
    (hm : Tendsto (fun n => wheelMoment (W n) (A n) j/(U n)^(∑ i,j i)) atTop (𝓝 M)) :
    Tendsto (fun n => wheelMoment (Q n) (A n) j) atTop (𝓝 M) := by
  classical
  let J := ∑ i,j i
  let R (n : ℕ) (K : Finset ℕ) := ∏ q ∈ big n, localPass q K/(1-1/(q:ℝ))^J
  let V (n : ℕ) (f : PooledTuples (A n) j) := (∏ q ∈ small n, localPass q (tupleIndices f))*(primeDensity (big n))^J
  let P (n : ℕ) := PooledTuples (A n) j
  let D (n : ℕ) := Finset.univ.image (fun f : P n => tupleIndices f) ∪ {Finset.Icc 1 J}
  have hD (n : ℕ) : (D n).Nonempty := ⟨Finset.Icc 1 J,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  choose K hmem hmax using fun n => Finset.exists_max_image (D n) (fun K => |R n K-1|) (hD n)
  have hr : Tendsto (fun n => R n (K n)) atTop (𝓝 1) := by
    apply M239_tuple_tail_tendsto (B := B) (Y := Y) (c := c) J _ _ hY
    filter_upwards [hgeom] with n H
    obtain ⟨hb,hj,hlog,hA,hdis,hbig⟩ := H
    have geom : (K n).card = J ∧ ∀ k ∈ K n, 0 < k ∧ k ≤ B n := by
      rcases Finset.mem_union.mp (hmem n) with hi | hi
      · obtain ⟨f,_,he⟩ := Finset.mem_image.mp hi
        rw [← he]
        exact ⟨tupleIndices_card_disjoint hdis f,(all_indices f _).mpr (fun i h => hA i _ (f i h).property)⟩
      · rw [Finset.mem_singleton.mp hi]
        exact ⟨by simp,fun k hk => ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2.trans hj⟩⟩
    exact ⟨hb,hlog,geom.1,geom.2,fun q hq => ⟨hprime n q (Finset.mem_union_right _ hq),hbig q hq⟩⟩
  let e (n : ℕ) := |R n (K n)-1|
  have he : Tendsto e atTop (𝓝 0) := by simpa [e] using (hr.sub_const 1).abs
  have hs (n : ℕ) : ∀ q ∈ small n,q.Prime := fun q hq => hprime n q (Finset.mem_union_left _ hq)
  have hb (n : ℕ) : ∀ q ∈ big n,q.Prime := fun q hq => hprime n q (Finset.mem_union_right _ hq)
  have hv n (f : P n) : 0 ≤ V n f := mul_nonneg (Finset.prod_nonneg (fun q hq => localPass_nonneg (hs n q hq) _)) (pow_nonneg (primeDensity_pos (hb n)).le _)
  have hsum : Tendsto (fun n => ∑ f : P n,V n f) atTop (𝓝 M) := by
    apply hm.congr'
    filter_upwards [hU] with n hu
    rw [wheelMoment,M239_mixed_factorial_formula _ _ (hsmall n) (hs n),hu,inv_pow,div_inv_eq_mul,Finset.sum_mul]
    rfl
  have heq (n : ℕ) : wheelMoment (Q n) (A n) j = ∑ f : P n, V n f*R n (tupleIndices f) := by
    rw [wheelMoment,M239_mixed_factorial_formula _ _ (hfull n) (hprime n)]
    apply Finset.sum_congr rfl
    intro f _
    change (∏ q ∈ small n ∪ big n, localPass q (tupleIndices f)) = _
    rw [Finset.prod_union (hsplit n)]
    dsimp only [V,R]
    rw [Finset.prod_div_distrib,Finset.prod_pow]
    have hp := primeDensity_pos (hb n)
    change _ = _ * (_ / (primeDensity (big n))^J)
    field_simp [hp.ne']
  have diff (n : ℕ) : |wheelMoment (Q n) (A n) j - ∑ f : P n,V n f| ≤ e n*(∑ f : P n,V n f) := by
    rw [heq,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro f hf
    rw [← mul_sub_one,abs_mul,abs_of_nonneg (hv n f),mul_comm (e n)]
    exact mul_le_mul_of_nonneg_left (hmax n _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩))) (hv n f)
  have herr : Tendsto (fun n => wheelMoment (Q n) (A n) j - ∑ f : P n,V n f) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) diff (by simpa using he.mul hsum)
  simpa only [sub_add_cancel,zero_add] using herr.add hsum

/-- The odd primes cut off at z and their squarefree product. -/
def oddSieve (z : ℕ) := (Nat.primesLE z).erase 2
def oddWheel (z : ℕ) := ∏ p ∈ oddSieve z,p
lemma oddSieve_prime {p z : ℕ} (h : p ∈ oddSieve z) : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_erase.mp h).2
lemma oddWheel_pos (z : ℕ) : 0 < oddWheel z := Finset.prod_pos fun _ hp => (oddSieve_prime hp).pos
instance (z : ℕ) : NeZero (oddWheel z) := ⟨(oddWheel_pos z).ne'⟩
lemma oddWheel_odd (z : ℕ) : Odd (oddWheel z) :=
  Finset.prod_induction _ _ (fun _ _ h h' => h.mul h') (by decide) (fun _ hp => (oddSieve_prime hp).odd_of_ne_two (Finset.mem_erase.mp hp).1)
lemma oddWheel_le (z : ℕ) : oddWheel z ≤ 4^z := by
  apply le_trans _ (primorial_le_four_pow z)
  apply Nat.le_of_dvd (primorial_pos z)
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset _ _)

lemma wheel_density (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime) :
    let q := ∏ p ∈ s,p
    (q.totient:ℝ)/q = primeDensity s := by
  let q := ∏ p ∈ s,p
  have hq : 0 < q := Finset.prod_pos (fun p hp => (hs p hp).pos)
  let _ : NeZero q := ⟨hq.ne'⟩
  have he := (survivorCount_empty q).symm.trans (M239_survivor_product s ∅ hs)
  simp only [forbidden,Finset.image_empty,Finset.erase_empty,Finset.card_empty,Nat.sub_zero] at he
  change (q.totient:ℝ)/(q:ℝ) = _
  rw [he]; dsimp [q,primeDensity]; simp only [Nat.cast_prod,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_lt.le,Nat.cast_one,sub_div,div_self (by exact_mod_cast (hs p hp).ne_zero)]

/-- The scale is exactly Q/φ(Q). -/
def indexScale (z : ℕ) : ℝ := (primeDensity (oddSieve z))⁻¹
lemma indexScale_pos (z : ℕ) : 0 < indexScale z := inv_pos.mpr (primeDensity_pos (fun _ hp => oddSieve_prime hp))
lemma indexScale_eq (z : ℕ) : indexScale z = (oddWheel z:ℝ)/(oddWheel z).totient := by
  dsimp only [indexScale]; rw [← wheel_density _ (fun _ hp => oddSieve_prime hp),inv_div]; rfl

lemma indexScale_tendsto : Tendsto indexScale atTop atTop := by
  let f := {p : ℕ | Nat.Prime p}.indicator (fun n : ℕ => (1:ℝ)/n)
  have hn : ∀ n, 0 ≤ f n := by intro n; by_cases h : n.Prime <;> simp [f,h]
  have hs := (not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp not_summable_one_div_on_primes
  have hs' : Tendsto (fun n : ℕ => ∑ p ∈ n.primesLE,(1:ℝ)/p) atTop atTop := by
    apply (hs.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp [Nat.primesLE_eq_filter_range,Finset.sum_filter,f,Set.indicator_apply]
  have hodd : Tendsto (fun n : ℕ => ∑ p ∈ oddSieve n,(1:ℝ)/p) atTop atTop := by
    apply (tendsto_atTop_add_const_right atTop (-(1/2:ℝ)) hs').congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have H := Finset.sum_erase_add (n.primesLE) (fun p : ℕ => (1:ℝ)/p) (Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩)
    dsimp [oddSieve]; norm_num at H ⊢; linarith
  have loghi : Tendsto (fun n => Real.log (indexScale n)) atTop atTop := by
    apply tendsto_atTop_mono _ hodd
    intro n
    unfold indexScale primeDensity
    have H p (hp : p ∈ oddSieve n) : 0 < 1-1/(p:ℝ) := by
      have hh : (1:ℝ)<p := by exact_mod_cast (oddSieve_prime hp).one_lt
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hh)
    rw [Real.log_inv,Real.log_prod (fun p hp => (H p hp).ne'),← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp; linarith [Real.log_le_sub_one_of_pos (H p hp)]
  exact (Real.tendsto_exp_atTop.comp loghi).congr (fun n => Real.exp_log (indexScale_pos n))

private lemma natFloor_tendsto {V : ℕ → ℝ} (h : Tendsto V atTop atTop) : Tendsto (fun n => ⌊V n⌋₊) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [h.eventually_ge_atTop (k:ℝ),h.eventually_ge_atTop 0] with n hn hn'
  exact (Nat.le_floor_iff hn').mpr hn

def innerCut (z : ℕ) := ⌊Real.log (indexScale z)/3⌋₊
def innerWheel (z : ℕ) := oddWheel (innerCut z)
def innerScale (z : ℕ) : ℝ := indexScale z * ((innerWheel z).totient/(innerWheel z:ℝ))
instance (z : ℕ) : NeZero (innerWheel z) := inferInstanceAs (NeZero (oddWheel _))
lemma innerCut_tendsto : Tendsto innerCut atTop atTop :=
  natFloor_tendsto ((Real.tendsto_log_atTop.comp indexScale_tendsto).atTop_div_const (by norm_num : (0:ℝ)<3))

private lemma log_four_bound : Real.log 4 < 7/5 := by
  have h := Real.log_two_lt_d9
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; linarith

lemma indexScale_one_le (z : ℕ) : 1 ≤ indexScale z := by
  rw [indexScale_eq]
  have ht := Nat.totient_pos.mpr (oddWheel_pos z)
  exact (one_le_div (by exact_mod_cast ht)).mpr (by exact_mod_cast (oddWheel z).totient_le)

lemma innerCut_estimates (z : ℕ) :
    3*(innerCut z:ℝ) ≤ Real.log (indexScale z) ∧ Real.log (indexScale z) < 3*((innerCut z:ℝ)+1) := by
  have H := Nat.floor_le (div_nonneg (Real.log_nonneg (indexScale_one_le z)) (by norm_num : (0:ℝ)≤3))
  have G := Nat.lt_floor_add_one (Real.log (indexScale z)/3)
  dsimp only [innerCut]; constructor <;> linarith

lemma innerCut_le (z : ℕ) : innerCut z ≤ z := by
  have H := (innerCut_estimates z).1
  have hp := oddWheel_le z
  have ht : (1:ℝ) ≤ (oddWheel z).totient := by exact_mod_cast Nat.totient_pos.mpr (oddWheel_pos z)
  have h : indexScale z ≤ (4:ℝ)^z := by
    rw [indexScale_eq]
    exact (div_le_self (by positivity) ht).trans (by exact_mod_cast hp)
  have hl := Real.log_le_log (indexScale_pos z) h
  rw [Real.log_pow] at hl
  have h' : (innerCut z:ℝ) ≤ z := by nlinarith [mul_nonneg (Nat.cast_nonneg z (α:=ℝ)) (sub_nonneg.mpr (log_four_bound.le))]
  exact_mod_cast h'

/-- The crude bound primorial(y) ≤ 4^y suffices for W/(T δ_y) → 0. -/
lemma innerScale_limits : Tendsto innerScale atTop atTop ∧
    Tendsto (fun n => (innerWheel n : ℝ)/innerScale n) atTop (𝓝 0) := by
  let y (n : ℕ) := (innerCut n:ℝ)
  have hy : Tendsto y atTop atTop := tendsto_natCast_atTop_atTop.comp innerCut_tendsto
  have hT (n : ℕ) : Real.exp (3*y n) ≤ indexScale n := by
    rw [← Real.exp_log (indexScale_pos n)]
    apply Real.exp_le_exp.mpr; exact (innerCut_estimates n).1
  have hW (n : ℕ) : (innerWheel n:ℝ) ≤ Real.exp ((7/5)*y n) := by
    calc (innerWheel n:ℝ) ≤ (4:ℝ)^(innerCut n) := by exact_mod_cast oddWheel_le (innerCut n)
         _ = Real.exp (y n*Real.log 4) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
         _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (innerCut n) (α:=ℝ)) (sub_nonneg.mpr log_four_bound.le)])
  have hUs (n : ℕ) : Real.exp ((8/5)*y n) ≤ innerScale n := by
    have hw : (0:ℝ) < innerWheel n := by exact_mod_cast oddWheel_pos (innerCut n)
    have ht : (1:ℝ)≤(innerWheel n).totient := by exact_mod_cast Nat.totient_pos.mpr (oddWheel_pos (innerCut n))
    change _ ≤ indexScale n * ((innerWheel n).totient/(innerWheel n:ℝ))
    rw [← mul_div_assoc,le_div_iff₀ hw]
    apply (mul_le_mul_of_nonneg_left (hW n) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,show 8/5*y n+7/5*y n = 3*y n by ring]
    exact (hT n).trans (le_mul_of_one_le_right (indexScale_pos n).le ht)
  refine ⟨tendsto_atTop_mono hUs (Real.tendsto_exp_atTop.comp (hy.const_mul_atTop (by norm_num))),?_⟩
  have hzero := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hy.const_mul_atTop (by norm_num : 0 < (1/5:ℝ)))
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) ((Real.exp_pos _).le.trans (hUs n))) _ hzero
  intro n
  calc _ ≤ Real.exp ((7/5)*y n)/Real.exp ((8/5)*y n) := div_le_div₀ (Real.exp_pos _).le (hW n) (Real.exp_pos _) (hUs n)
       _ = _ := by change _ = Real.exp (-(1/5*y n)); rw [← Real.exp_sub]; congr 1; ring

/-- The uniform-unit model at the actual primorial has the independent Poisson
mixed falling-factorial moments. The residue modulo four can vary with z. -/
theorem M239_uniform_wheel_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ → ℕ) (hr : ∀ n, 1 ≤ r n ∧ r n < 4) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) (j : ι → ℕ) :
    Tendsto (fun z => wheelMoment (oddWheel z) (fun i => allowedPool (a i) (b i) (indexScale z) (r z)) j)
      atTop (𝓝 (∏ i,(b i-a i)^j i)) := by
  classical
  let S n := oddSieve (innerCut n)
  let G n := oddSieve n \ S n
  have sub (n : ℕ) : S n ⊆ oddSieve n := Finset.erase_subset_erase _ (Nat.primesLE_mono (innerCut_le n))
  have both (n : ℕ) : S n ∪ G n = oddSieve n := Finset.union_sdiff_of_subset (sub n)
  have dis (n : ℕ) : Disjoint (S n) (G n) := Finset.disjoint_left.mpr (fun _ hs hg => (Finset.mem_sdiff.mp hg).2 hs)
  have ss n : ∀ p ∈ S n,p.Prime := fun p hp => oddSieve_prime hp
  have sg n : ∀ p ∈ G n,p.Prime := fun p hp => oddSieve_prime (Finset.mem_sdiff.mp hp).1
  have hU (n : ℕ) : innerScale n = (primeDensity (G n))⁻¹ := by
    change (primeDensity (oddSieve n))⁻¹ * ((innerWheel n).totient/(innerWheel n:ℝ)) = _
    have he := wheel_density (S n) (ss n)
    change ((innerWheel n).totient:ℝ)/(innerWheel n:ℝ) = _ at he
    rw [he]
    have hp : primeDensity (G n)*primeDensity (S n) = primeDensity (oddSieve n) := Finset.prod_sdiff (sub n)
    rw [← hp]; field_simp [(primeDensity_pos (ss n)).ne',(primeDensity_pos (sg n)).ne']
  let J := ∑ i,j i
  let D := 2+∑ i,|2*b i|
  let B (n : ℕ) := ⌊D*indexScale n⌋₊+J+1
  have hD : 0 < D := by dsimp [D]; positivity
  have upper (i : ι) : 2*b i ≤ D := by
    have H := Finset.single_le_sum (f := fun i => |2*b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [D]; linarith [le_abs_self (2*b i)]
  let K := D+J+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hb (n : ℕ) : (B n:ℝ) ≤ K*indexScale n := by
    have h := Nat.floor_le (mul_nonneg hD.le (indexScale_pos n).le)
    have ht := indexScale_one_le n
    dsimp [B,K]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg J (α:=ℝ)) (sub_nonneg.mpr ht)]
  let c := |Real.log K|+6
  apply M239_two_range_limit S G innerWheel oddWheel innerCut B _ j (U := innerScale) (c := c)
    (fun _ => rfl) (fun n => by rw [both]; rfl)
    (fun n q h => oddSieve_prime (both n ▸ h)) dis (Eventually.of_forall hU) innerCut_tendsto
  · filter_upwards [innerCut_tendsto.eventually_ge_atTop 1] with n hy
    have hy' : (1:ℝ) ≤ innerCut n := by exact_mod_cast hy
    have hBp : 0 < B n := Nat.succ_pos _
    have hlog := Real.log_le_log (by exact_mod_cast hBp) (hb n)
    rw [Real.log_mul hK.ne' (indexScale_pos n).ne'] at hlog
    refine ⟨hBp,by dsimp [B,J]; omega,?_,?_,?_,?_⟩
    · have h1 := (innerCut_estimates n).2
      have h2 := le_mul_of_one_le_right (abs_nonneg (Real.log K)) hy'
      dsimp [c]; nlinarith [le_abs_self (Real.log K)]
    · intro i k hk
      obtain ⟨hmem,_⟩ := (allowedPool_spec (ha i) ((ha i).trans (hab i).le) (indexScale_pos n) (hr n).1 (hr n).2).mp hk
      have htpos := indexScale_pos n
      have hden : 0 < 2*indexScale n := mul_pos (by norm_num) htpos
      have hkp : (0:ℝ)<k := by
        have HH := (lt_div_iff₀ hden).mp hmem.1
        nlinarith [mul_nonneg (ha i) hden.le]
      have hkb := (div_le_iff₀ hden).mp hmem.2
      have hle : k ≤ ⌊D*indexScale n⌋₊ := (Nat.le_floor_iff (mul_nonneg hD.le (indexScale_pos n).le)).mpr (by nlinarith [mul_le_mul_of_nonneg_right (upper i) (indexScale_pos n).le])
      exact ⟨by exact_mod_cast hkp,hle.trans (by dsimp [B]; omega)⟩
    · intro i k hi
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      exact Set.disjoint_left.mp (hd hi)
        ((allowedPool_spec (ha i) ((ha i).trans (hab i).le) (indexScale_pos n) (hr n).1 (hr n).2).mp hp).1
        ((allowedPool_spec (ha k) ((ha k).trans (hab k).le) (indexScale_pos n) (hr n).1 (hr n).2).mp hp').1
    · intro q hq
      have H := Finset.mem_sdiff.mp hq
      apply lt_of_not_ge
      intro hh
      apply H.2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp H.1).1,Nat.mem_primesLE.mpr ⟨hh,sg n q hq⟩⟩
  · exact M239_small_mixed_limit innerWheel (fun n => oddWheel_odd _) r hr a b ha hab indexScale_tendsto
      innerScale_limits.1 innerScale_limits.2 (Eventually.of_forall fun _ => rfl) j

/-- Prime prefixes and half-open prime-exponent samples. -/
def primePrefix (x : ℝ) : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
def primeWindow (x y : ℝ) : Finset ℕ := primePrefix y \ primePrefix x

def primeClassCount (q : ℕ) (c : (ZMod q)ˣ) (S : Finset ℕ) : ℕ :=
  (S.filter fun (p : ℕ) => (c : ZMod q) = (p : ZMod q)).card

/-- The uniform primitive character bound in the Elkies-primes formalization. -/
def PrimitivePrimeSumBound : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ ≠ 1 →
    ∀ x : ℝ, 2 ≤ x → ‖∑ p ∈ primePrefix x, χ (p : ZMod m)‖ ≤
      C * Real.sqrt x * (Real.log ((m : ℝ) * x)) ^ 2 / Real.log x

lemma primeWindow_spec {p : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ primeWindow x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [primeWindow,primePrefix,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Iic,
    Nat.le_floor_iff hx,Nat.le_floor_iff hy]
  grind

/-- Orthogonality transfers a bound for all nonprincipal characters to a uniform
absolute error in the count for every reduced class. -/
theorem M239_class_count_error {q : ℕ} [NeZero q] (S : Finset ℕ)
    (hc : ∀ p ∈ S, p.Coprime q) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ p ∈ S, χ (p : ZMod q)‖ ≤ B)
    (c : (ZMod q)ˣ) : |(primeClassCount q c S : ℝ) - S.card / (q.totient : ℝ)| ≤ B := by
  classical
  let F (χ : DirichletCharacter ℂ q) := χ (↑c : ZMod q)⁻¹ * ∑ p ∈ S, χ (p : ZMod q)
  have allF : (∑ χ, F χ) = (primeClassCount q c S : ℂ) * q.totient := by
    simp only [F,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit]
    rw [← Finset.sum_filter]
    simp [primeClassCount]
  have principal : F 1 = S.card := by
    have H (p : ℕ) (hp : p ∈ S) : (1 : DirichletCharacter ℂ q) (p : ZMod q) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr (hc p hp))
    have hu : IsUnit ((↑c : ZMod q)⁻¹) := ZMod.inv_coe_unit c ▸ (c⁻¹).isUnit
    simp only [F,MulChar.one_apply hu]
    rw [one_mul,Finset.sum_congr rfl H]
    simp
  let A : Finset (DirichletCharacter ℂ q) := Finset.univ.erase 1
  have resid : (primeClassCount q c S : ℂ) * q.totient - S.card = ∑ χ ∈ A, F χ := by
    rw [← allF,← principal]
    exact sub_eq_of_eq_add (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have countA : A.card ≤ q.totient := by
    have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at hcard
    exact (Finset.card_erase_le).trans (by simpa using hcard.le)
  have norms : ‖(primeClassCount q c S : ℂ) * q.totient - S.card‖ ≤ (q.totient : ℝ)*B := by
    rw [resid]
    calc _ ≤ ∑ χ ∈ A, ‖F χ‖ := norm_sum_le _ _
         _ ≤ ∑ _χ ∈ A, B := Finset.sum_le_sum (fun χ hm => by
           rw [show ‖F χ‖ = ‖χ (↑c : ZMod q)⁻¹‖ * ‖∑ p ∈ S, χ (p : ZMod q)‖ from norm_mul ..]
           exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
             (by rw [one_mul]; exact h χ (Finset.mem_erase.mp hm).1))
         _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast countA) hB
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hreal : |(primeClassCount q c S : ℝ)*q.totient - S.card| ≤ q.totient*B := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simpa using norms
  have hid : (primeClassCount q c S : ℝ) - S.card/(q.totient:ℝ) = ((primeClassCount q c S:ℝ)*q.totient-S.card)/q.totient := by field_simp
  rw [hid,abs_div,abs_of_pos hφ,div_le_iff₀ hφ,mul_comm B]
  exact hreal

/-- Only primes larger than q are sampled, so passing to the primitive character
of its conductor agrees at every prime in the interval. -/
theorem M239_primitive_interval_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x y : ℝ} (hx : (q : ℝ) ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ primeWindow x y, χ (p : ZMod q) =
      (∑ p ∈ primePrefix y, χ.primitiveCharacter (p : ZMod χ.conductor)) -
      ∑ p ∈ primePrefix x, χ.primitiveCharacter (p : ZMod χ.conductor) := by
  have sub : primePrefix x ⊆ primePrefix y := by
    intro p hp
    simp only [primePrefix,Finset.mem_filter,Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hxy),hp.2⟩
  rw [← eq_sub_of_add_eq (Finset.sum_sdiff (f := fun p : ℕ => χ.primitiveCharacter (p : ZMod χ.conductor)) sub)]
  apply Finset.sum_congr rfl
  intro p hp
  have hx0 := (Nat.cast_nonneg q (α := ℝ)).trans hx
  obtain ⟨hprime,hpgt,_⟩ := (primeWindow_spec hx0 (hx0.trans hxy)).mp hp
  have hpq : q < p := by exact_mod_cast hx.trans_lt hpgt
  have hc : p.Coprime q := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (NeZero.ne q)) hpq)
  simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)).symm

/-- The factor on the right is independent of the conductor and the class. -/
theorem M239_uniform_short_AP (hbound : PrimitivePrimeSumBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (c : (ZMod q)ˣ) (x y : ℝ),
      2 ≤ x → 1 ≤ Real.log x → (q : ℝ) ≤ x → x ≤ y → y ≤ 2*x →
      |(primeClassCount q c (primeWindow x y) : ℝ) - (primeWindow x y).card/(q.totient : ℝ)| ≤
        C * Real.sqrt x * (Real.log x)^2 := by
  obtain ⟨C,hC,H⟩ := hbound
  refine ⟨36*C,by positivity,?_⟩
  intro q hq c x y hx hlog hqle hxy hyx
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  apply M239_class_count_error _ _ _ (by positivity) _ c
  · intro p hp
    obtain ⟨hp',hpx,_⟩ := (primeWindow_spec hx0.le (hx0.le.trans hxy)).mp hp
    exact hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq0 (by exact_mod_cast hqle.trans_lt hpx))
  · intro χ hχ
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hp := χ.primitiveCharacter_isPrimitive
    have hn : χ.primitiveCharacter ≠ 1 := by
      intro h
      apply hχ
      apply DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      change χ.primitiveCharacter.conductor = χ.conductor at hp
      simpa only [h,DirichletCharacter.conductor_one] using hp.symm
    have hcut (v : ℝ) (hv : x ≤ v) (hv' : v ≤ 2*x) :
        ‖∑ p ∈ primePrefix v, χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 18*C * Real.sqrt x * (Real.log x)^2 := by
      have hm0 : (1:ℝ) ≤ χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
      have hm : (χ.conductor:ℝ) ≤ x := (by exact_mod_cast Nat.le_of_dvd hq0 χ.conductor_dvd_level : (χ.conductor:ℝ) ≤ q).trans hqle
      have logv := Real.log_le_log hx0 hv
      have lo : 0 ≤ Real.log ((χ.conductor:ℝ)*v) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hm0 (by linarith))
      have hi : Real.log ((χ.conductor:ℝ)*v) ≤ 3*Real.log x := by
        have hh : (χ.conductor:ℝ)*v ≤ x*(x*x) := mul_le_mul hm (by nlinarith) (by linarith) hx0.le
        calc _ ≤ Real.log (x*(x*x)) := Real.log_le_log (mul_pos (by linarith) (hx0.trans_le hv)) hh
             _ = _ := by rw [Real.log_mul hx0.ne' (mul_pos hx0 hx0).ne',Real.log_mul hx0.ne' hx0.ne']; ring
      have hs : Real.sqrt v ≤ 2*Real.sqrt x := by nlinarith [Real.sq_sqrt hx0.le,Real.sq_sqrt (hx0.le.trans hv),Real.sqrt_nonneg v,Real.sqrt_nonneg x]
      have hsquare : (Real.log ((χ.conductor:ℝ)*v))^2 ≤ 9*(Real.log x)^2 := by nlinarith [sq_nonneg (Real.log x),mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 3*Real.log x + Real.log ((χ.conductor:ℝ)*v) by linarith)]
      apply (H _ _ hp hn v (hx.trans hv)).trans
      apply (div_le_iff₀ (by linarith : 0 < Real.log v)).mpr
      calc _ ≤ C * (2*Real.sqrt x) * (9*(Real.log x)^2) := mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hsquare (sq_nonneg _) (by positivity)
           _ = 18*C*Real.sqrt x*(Real.log x)^2 := by ring
           _ ≤ _ := le_mul_of_one_le_right (by positivity) (hlog.trans logv)
    rw [M239_primitive_interval_sum χ hqle hxy]
    exact (norm_sub_le ..).trans (by linarith [hcut y hxy hyx,hcut x le_rfl (by linarith)])

/-- The outer cutoff z, short-interval length H, and logarithmic integral in (5). -/
def outerCut (x : ℝ) : ℕ := ⌊Real.log x / Real.sqrt (Real.log (Real.log x))⌋₊
def shortLength (x : ℝ) : ℝ := Real.sqrt x * oddWheel (outerCut x) * (Real.log x)^4
def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, (Real.log t)⁻¹

def OrdinaryPrimeCountBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
  |(⌊x⌋₊.primeCounting:ℝ)-li x| ≤ C * Real.sqrt x * Real.log x

lemma outerCut_tendsto {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : Tendsto (fun n => outerCut (x n)) atTop atTop := by
  have hL := Real.tendsto_log_atTop.comp hx
  have hLL := Real.tendsto_log_atTop.comp hL
  apply natFloor_tendsto
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_sqrt_atTop.comp hL)
  filter_upwards [hL.eventually_gt_atTop 1,hLL.eventually_gt_atTop 0] with n hl hll
  change 1 < Real.log (x n) at hl
  change 0 < Real.log (Real.log (x n)) at hll
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hll)).mpr
  have hh : Real.sqrt (Real.log (Real.log (x n))) ≤ Real.sqrt (Real.log (x n)) :=
    Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (x n) by linarith)])
  change Real.sqrt (Real.log (x n)) * Real.sqrt (Real.log (Real.log (x n))) ≤ Real.log (x n)
  nlinarith [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (Real.log (x n))),Real.sq_sqrt (show 0 ≤ Real.log (x n) by linarith)]

lemma M239_outer_geometry {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ∀ᶠ n in atTop, 2 ≤ x n ∧ 1 ≤ Real.log (x n) ∧
      (4*(oddWheel (outerCut (x n)):ℝ)) ≤ x n ∧ 0 < shortLength (x n) ∧ shortLength (x n) ≤ x n := by
  let L n := Real.log (x n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hx
  have hs := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
  have hpoly := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (hL.atTop_div_const (by norm_num : (0:ℝ)<4))
  have hsm := hpoly.eventually (gt_mem_nhds (show (0:ℝ)<1/256 by norm_num))
  filter_upwards [hx.eventually_ge_atTop 2,hL.eventually_ge_atTop 4,hs.eventually_ge_atTop 16,hsm] with n hn hl hd he
  change 4 ≤ L n at hl
  change 16 ≤ Real.sqrt (Real.log (L n)) at hd
  have hxp : 0 < x n := by linarith
  have hlog : 0 ≤ L n := by linarith
  have hden : 0 < Real.sqrt (Real.log (L n)) := by linarith
  have hcut : (outerCut (x n):ℝ) ≤ L n/16 :=
    (Nat.floor_le (div_nonneg hlog hden.le)).trans (div_le_div_of_nonneg_left hlog (by norm_num) hd)
  have hQ : (oddWheel (outerCut (x n)):ℝ) ≤ Real.exp (L n/8) := by
    calc _ ≤ (4:ℝ)^(outerCut (x n)) := by exact_mod_cast oddWheel_le _
         _ = Real.exp ((outerCut (x n):ℝ)*Real.log 4) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
         _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (outerCut (x n)) (α:=ℝ)) (sub_nonneg.mpr log_four_bound.le)])
  have hpow : (L n)^4 ≤ Real.exp (L n/4) := by
    change (L n/4)^4*Real.exp (-(L n/4)) < 1/256 at he
    rw [Real.exp_neg,← div_eq_mul_inv] at he
    have H := (div_lt_iff₀ (Real.exp_pos _)).mp he
    linarith [show (L n)^4 = 256*(L n/4)^4 by ring]
  have eL : Real.exp (L n) = x n := Real.exp_log hxp
  have h4 : 4 ≤ Real.exp (L n/2) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4)]; exact Real.exp_le_exp.mpr (by linarith [log_four_bound])
  have hqpos : (0:ℝ) < oddWheel (outerCut (x n)) := by exact_mod_cast oddWheel_pos _
  refine ⟨hn,by change 1 ≤ L n; linarith,?_,?_,?_⟩
  · calc _ ≤ Real.exp (L n/2)*Real.exp (L n/8) := mul_le_mul h4 hQ hqpos.le (Real.exp_pos _).le
         _ ≤ _ := by rw [← Real.exp_add,← eL]; exact Real.exp_le_exp.mpr (by linarith)
  · dsimp [shortLength]; exact mul_pos (mul_pos (Real.sqrt_pos.mpr hxp) hqpos) (pow_pos (show 0 < L n by linarith) _)
  · have hroot : Real.sqrt (x n) = Real.exp (L n/2) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hxp]; dsimp [L]; congr 1; ring
    change Real.sqrt (x n) * _ * (L n)^4 ≤ x n
    rw [hroot]
    calc _ ≤ (Real.exp (L n/2)*Real.exp (L n/8))*Real.exp (L n/4) := mul_le_mul (mul_le_mul_of_nonneg_left hQ (Real.exp_pos _).le) hpow (pow_nonneg hlog _) (by positivity)
         _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,← eL]; exact Real.exp_le_exp.mpr (by linarith)

lemma li_increment_lower {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (y-x)/Real.log y ≤ li y-li x := by
  have integ {v w : ℝ} (hv : 2 ≤ v) (hw : v ≤ w) : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume v w := by
    apply ContinuousOn.intervalIntegrable_of_Icc hw
    apply (Real.continuousOn_log.mono (fun t ht => by exact ne_of_gt (by linarith [ht.1] : 0 < t))).inv₀
    intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have he := intervalIntegral.integral_add_adjacent_intervals (integ (v := 2) le_rfl hx) (integ hx hxy)
  have hh := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := (Real.log y)⁻¹)) (integ hx hxy)
    (fun t ht => inv_anti₀ (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  change _ ≤ (∫ t in (2:ℝ)..y, (Real.log t)⁻¹)-(∫ t in (2:ℝ)..x, (Real.log t)⁻¹)
  rw [← he,div_eq_mul_inv]; linarith

lemma primeWindow_card_real {x y : ℝ} (h : x ≤ y) :
    ((primeWindow x y).card : ℝ) = (⌊y⌋₊.primeCounting:ℝ)-⌊x⌋₊.primeCounting := by
  have same (t : ℝ) : primePrefix t = Nat.primesLE ⌊t⌋₊ := by
    ext p; simp [primePrefix,Nat.mem_primesLE]
  have sub : primePrefix x ⊆ primePrefix y := by simpa only [same] using Nat.primesLE_mono (Nat.floor_mono h)
  rw [primeWindow,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),same,same,
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

/-- Equation (5), with a single absolute constant for every sufficiently large
endpoint and every reduced residue, and its main-term lower bound. -/
theorem M239_equation_five (hs : PrimitivePrimeSumBound) (hg : OrdinaryPrimeCountBound)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      let X := x n
      let Y := X+shortLength X
      let q := 4*oddWheel (outerCut X)
      let m := (li Y-li X)/(q.totient:ℝ)
      (1/8)*Real.sqrt X*(Real.log X)^3 ≤ m ∧ ∀ c : (ZMod q)ˣ,
        |(primeClassCount q c (primeWindow X Y):ℝ)-m| ≤ C*Real.sqrt X*(Real.log X)^2 := by
  obtain ⟨A,hA,hclasses⟩ := M239_uniform_short_AP hs
  obtain ⟨D,hD,hπ⟩ := hg
  refine ⟨A+5*D,by positivity,?_⟩
  filter_upwards [M239_outer_geometry hx] with n hn
  let X := x n
  let H := shortLength X
  let Q := oddWheel (outerCut X)
  let q := 4*Q
  let Y := X+H
  obtain ⟨hX,hlog,hqX,hH,hH'⟩ := hn
  change 2 ≤ X at hX; change 1 ≤ Real.log X at hlog
  change 4*(Q:ℝ) ≤ X at hqX; change 0 < H at hH; change H ≤ X at hH'
  have hX0 : 0 < X := by linarith
  have hY : X ≤ Y := by dsimp [Y]; linarith
  have hY' : Y ≤ 2*X := by dsimp [Y]; linarith
  have hlogY := Real.log_le_log hX0 hY
  have hlog2 : Real.log Y ≤ 2*Real.log X := by
    calc _ ≤ Real.log (X*X) := Real.log_le_log (hX0.trans_le hY) (by nlinarith)
         _ = _ := by rw [Real.log_mul hX0.ne' hX0.ne']; ring
  have hsqrt : Real.sqrt Y ≤ 2*Real.sqrt X := by
    nlinarith [Real.sq_sqrt hX0.le,Real.sq_sqrt (hX0.le.trans hY),Real.sqrt_nonneg X,Real.sqrt_nonneg Y]
  have hq : 0 < q := Nat.mul_pos (by decide) (oddWheel_pos _)
  let _ : NeZero q := ⟨hq.ne'⟩
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ1 : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  change (1/8)*Real.sqrt X*(Real.log X)^3 ≤ (li Y-li X)/(q.totient:ℝ) ∧ _
  constructor
  · apply (le_div_iff₀ hφ).mpr
    apply le_trans _ (li_increment_lower hX hY)
    apply (le_div_iff₀ (by linarith : 0 < Real.log Y)).mpr
    have hφ' : (q.totient:ℝ) ≤ 4*(Q:ℝ) := by exact_mod_cast q.totient_le
    have h1 : (1/8)*Real.sqrt X*(Real.log X)^3 ≥ 0 := by positivity
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hφ' h1) hlog2 (by linarith) (mul_nonneg h1 (by positivity))
    calc _ ≤ _ := hprod
         _ = Y-X := by dsimp [Y,H,shortLength,Q]; ring
  · intro c
    have hc := hclasses q c X Y hX hlog (by exact_mod_cast hqX) hY hY'
    have he : |((primeWindow X Y).card:ℝ)-(li Y-li X)| ≤ 5*D*Real.sqrt X*Real.log X := by
      rw [primeWindow_card_real hY]
      have U := abs_le.mp (hπ Y (hX.trans hY))
      have L := abs_le.mp (hπ X hX)
      have bd := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hD.le) hlog2 (by linarith) (by positivity)
      exact abs_le.mpr ⟨by linarith [U.1,L.2],by linarith [U.2,L.1]⟩
    have hnorm : |(primeWindow X Y).card/(q.totient:ℝ)-(li Y-li X)/(q.totient:ℝ)| ≤ 5*D*Real.sqrt X*(Real.log X)^2 := by
      rw [← sub_div,abs_div,abs_of_pos hφ]
      apply (div_le_self (abs_nonneg _) hφ1).trans
      apply he.trans
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (show 0 ≤ Real.log X by linarith) (sub_nonneg.mpr hlog)]) (by positivity)
    have H' := abs_add_le ((primeClassCount q c (primeWindow X Y):ℝ)-(primeWindow X Y).card/(q.totient:ℝ)) ((primeWindow X Y).card/(q.totient:ℝ)-(li Y-li X)/(q.totient:ℝ))
    change |(primeClassCount q c (primeWindow X Y):ℝ)-(li Y-li X)/(q.totient:ℝ)| ≤ _
    rw [sub_add_sub_cancel] at H'
    linarith

/-- The two CRT coordinates of the reduced exponent class; the second
coordinate is inverted inside classCandidate. -/
def wheelCRT (z : ℕ) : (ZMod (4*oddWheel z))ˣ ≃ ((ZMod 4)ˣ × (ZMod (oddWheel z))ˣ) :=
  ((Units.mapEquiv (ZMod.chineseRemainder ((Nat.coprime_two_right.mpr (oddWheel_odd z)).symm.pow_left 2)).toMulEquiv).trans MulEquiv.prodUnits).toEquiv

def negativeFour (c : (ZMod 4)ˣ) := (-(c:ZMod 4)).val
lemma negativeFour_range : ∀ c : (ZMod 4)ˣ, 1 ≤ negativeFour c ∧ negativeFour c < 4 := by decide

def classCandidate (z : ℕ) (c : (ZMod (4*oddWheel z))ˣ) (a b : ℝ) : ℕ :=
  (candidatePool (oddWheel z) ((wheelCRT z c).2)⁻¹
    (allowedPool a b (indexScale z) (negativeFour (wheelCRT z c).1))).card

/-- The candidate count written using only the sampled integer exponent. -/
def actualCandidate (z p : ℕ) (a b : ℝ) : ℕ :=
  ((allowedPool a b (indexScale z) (-(p:ZMod 4)).val).filter (fun k => Nat.Coprime (2*k*p+1) (oddWheel z))).card

def residueClass (q p : ℕ) : (ZMod q)ˣ := if h : p.Coprime q then ZMod.unitOfCoprime p h else 1

lemma residueClass_val {q p : ℕ} (h : p.Coprime q) : (residueClass q p : ZMod q) = p := by
  rw [residueClass,dite_eq_left h]; rfl

lemma wheelCRT_val {z p : ℕ} (h : p.Coprime (4*oddWheel z)) :
    (((wheelCRT z (residueClass _ p)).1 : ZMod 4),((wheelCRT z (residueClass _ p)).2 : ZMod (oddWheel z))) = ((p:ZMod 4),(p:ZMod (oddWheel z))) := by
  change (ZMod.chineseRemainder ((Nat.coprime_two_right.mpr (oddWheel_odd z)).symm.pow_left 2)) (residueClass (4*oddWheel z) p : ZMod (4*oddWheel z)) = _
  rw [residueClass_val h,map_natCast]; rfl

lemma classCandidate_agrees {z p : ℕ} (h : p.Coprime (4*oddWheel z)) (a b : ℝ) :
    classCandidate z (residueClass _ p) a b = actualCandidate z p a b := by
  let w := (wheelCRT z (residueClass (4*oddWheel z) p)).2
  have hw : (w:ZMod (oddWheel z)) = p := congrArg Prod.snd (wheelCRT_val h)
  have hf := congrArg Prod.fst (wheelCRT_val h)
  change (((wheelCRT z (residueClass _ p)).1):ZMod 4) = (p:ZMod 4) at hf
  unfold classCandidate negativeFour actualCandidate candidatePool
  rw [hf]
  congr 1
  ext k
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  change IsUnit (((w⁻¹ : (ZMod (oddWheel z))ˣ):ZMod (oddWheel z))+2*(k:ZMod (oddWheel z))) ↔ _
  rw [← ZMod.isUnit_iff_coprime]
  have e : (((w⁻¹ : (ZMod (oddWheel z))ˣ):ZMod (oddWheel z))+2*(k:ZMod (oddWheel z)))*(w:ZMod (oddWheel z)) = ((2*k*p+1:ℕ):ZMod (oddWheel z)) := by
    rw [add_mul,Units.inv_mul,hw]; push_cast; ring
  rw [← e]
  constructor
  · intro H; exact H.mul w.isUnit
  · intro H; simpa only [mul_assoc,Units.mul_inv, mul_one] using H.mul (w⁻¹).isUnit

/-- Reindex the uniform class moment into the two mod-four classes and the
uniform inverse exponent modulo the odd wheel. -/
lemma uniform_class_moment {ι : Type*} [Fintype ι] (z : ℕ) (a b : ι → ℝ) (j : ι → ℕ) :
    (∑ c : (ZMod (4*oddWheel z))ˣ, ∏ i, ((classCandidate z c (a i) (b i)).descFactorial (j i):ℝ))/Fintype.card (ZMod (4*oddWheel z))ˣ =
      (∑ d : (ZMod 4)ˣ,wheelMoment (oddWheel z) (fun i => allowedPool (a i) (b i) (indexScale z) (negativeFour d)) j)/Fintype.card (ZMod 4)ˣ := by
  classical
  let F (d : (ZMod 4)ˣ) (u : (ZMod (oddWheel z))ˣ) := ∏ i, ((candidatePool (oddWheel z) u
    (allowedPool (a i) (b i) (indexScale z) (negativeFour d))).card.descFactorial (j i):ℝ)
  have row (d : (ZMod 4)ˣ) : (∑ u, F d u⁻¹)/(oddWheel z).totient = wheelMoment (oddWheel z)
      (fun i => allowedPool (a i) (b i) (indexScale z) (negativeFour d)) j := by
    rw [wheelMoment,Nat.cast_sum]; simp only [Nat.cast_prod]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
  have tot := (wheelCRT z).symm.sum_comp (fun c => ∏ i, ((classCandidate z c (a i) (b i)).descFactorial (j i):ℝ))
  rw [← tot,Fintype.card_congr (wheelCRT z),Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [classCandidate,Equiv.apply_symm_apply]
  change (∑ d,∑ u,F d u⁻¹)/(_*_) = _
  simp_rw [← row]
  rw [← Finset.sum_div,ZMod.card_units_eq_totient (oddWheel z)]; ring

lemma prime_class_sum {q : ℕ} [NeZero q] (S : Finset ℕ) (hc : ∀ p ∈ S,p.Coprime q) (F : (ZMod q)ˣ → ℝ) :
    ∑ c, (primeClassCount q c S:ℝ)*F c = ∑ p ∈ S,F (residueClass q p) := by
  classical
  rw [← Finset.sum_fiberwise S (residueClass q) (fun p => F (residueClass q p))]
  apply Finset.sum_congr rfl
  intro c _
  have same : S.filter (fun p => residueClass q p = c) = S.filter (fun (p:ℕ) => (c:ZMod q)=(p:ZMod q)) := by
    ext p
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hp
    rw [← residueClass_val (hc p hp)]; exact ⟨fun h => congrArg Units.val h.symm,fun h => Units.ext h.symm⟩
  calc _ = ∑ _p ∈ S.filter (fun p => residueClass q p=c), F c := by simp [same,primeClassCount]
       _ = _ := Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])

def primeSample (x : ℝ) : Finset ℕ := primeWindow x (x+shortLength x)

def sampleMoment {ι : Type*} [Fintype ι] (x : ℝ) (a b : ι → ℝ) (j : ι → ℕ) : ℝ :=
  (∑ p ∈ primeSample x, ∏ i, ((actualCandidate (outerCut x) p (a i) (b i)).descFactorial (j i):ℝ))/(primeSample x).card

private lemma sample_coprime {x : ℝ} (hx : 2 ≤ x) (hH : 0 ≤ shortLength x) (hq : 4*(oddWheel (outerCut x):ℝ) ≤ x)
    {p : ℕ} (hp : p ∈ primeSample x) : p.Coprime (4*oddWheel (outerCut x)) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨hprime,hgt,_⟩ := (primeWindow_spec hx0 (add_nonneg hx0 hH)).mp hp
  apply hprime.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (by decide) (oddWheel_pos _)) (by exact_mod_cast hq.trans_lt hgt)

/-- Mixed moments for the prime exponents sampled in Theorem 3. -/
theorem M239_prime_mixed_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : PrimitivePrimeSumBound) (hg : OrdinaryPrimeCountBound)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) (j : ι → ℕ) :
    Tendsto (fun x : ℝ => sampleMoment x a b j) atTop (𝓝 (∏ i,(b i-a i)^j i)) := by
  classical
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  let z n := outerCut (x n)
  let q n := 4*oddWheel (z n)
  let _ (n : ℕ) : NeZero (q n) := ⟨(Nat.mul_pos (by decide : 0<4) (oddWheel_pos (z n))).ne'⟩
  let w (n : ℕ) (c : (ZMod (q n))ˣ) : ℝ := primeClassCount (q n) c (primeSample (x n))
  let F (n : ℕ) (c : (ZMod (q n))ˣ) : ℝ := ∏ i, ((classCandidate (z n) c (a i) (b i)).descFactorial (j i):ℝ)
  let m n := (li (x n+shortLength (x n))-li (x n))/((q n).totient:ℝ)
  let v := ∏ i,(b i-a i)^j i
  have huni : Tendsto (fun n => (∑ c,F n c)/(Fintype.card (ZMod (q n))ˣ:ℝ)) atTop (𝓝 v) := by
    have H (d : (ZMod 4)ˣ) := (M239_uniform_wheel_moments (fun _ => negativeFour d) (fun _ => negativeFour_range d) a b ha hab hd j).comp (outerCut_tendsto hx)
    have hsum := tendsto_finsetSum Finset.univ (fun d _ => H d)
    have hv : (∑ _d : (ZMod 4)ˣ,v)/(Fintype.card (ZMod 4)ˣ:ℝ) = v := by simp
    apply (hv ▸ hsum.div_const (Fintype.card (ZMod 4)ˣ:ℝ)).congr (fun n => ?_)
    exact (uniform_class_moment (z n) a b j).symm
  obtain ⟨C,hC,hE⟩ := M239_equation_five hs hg hx
  have htr := M239_transfer_of_progression_estimate w F (X := x) (m := m) (c := 1/8) (C := C) (by norm_num) hC hx
    (hE.mono (fun n H => ⟨H.1,H.2,fun c => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)⟩)) huni
  apply htr.congr'
  filter_upwards [M239_outer_geometry hx] with n H
  have cop : ∀ p ∈ primeSample (x n),p.Coprime (q n) := fun p hp => sample_coprime H.1 H.2.2.2.1.le H.2.2.1 hp
  have denom := prime_class_sum (primeSample (x n)) cop (fun _ => (1:ℝ))
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at denom
  change (∑ c,(primeClassCount (q n) c (primeSample (x n)):ℝ)*F n c)/(∑ c,(primeClassCount (q n) c (primeSample (x n)):ℝ)) = sampleMoment (x n) a b j
  rw [prime_class_sum _ cop,denom,sampleMoment]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (fun t : ℕ => (t.descFactorial (j i):ℝ)) (classCandidate_agrees (z := z n) (cop p hp) (a i) (b i))

/-- Finite empirical means, also defined when the sample is empty. -/
def empiricalMean (S : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ S,f p)/S.card

private def coef (q t : ℕ) : ℝ := (-1:ℝ)^t/((q.factorial:ℝ)*t.factorial)
private def trunc (M q : ℕ) (g : ℕ → ℝ) : ℝ := ∑ t ∈ Finset.range (M+1),coef q t*g (q+t)
private def hit (q z : ℕ) : ℝ := if z=q then 1 else 0

private lemma trunc_count (M q z : ℕ) :
    trunc M q (fun k => (z.descFactorial k:ℝ)) = if z=q then 1 else
      (-1:ℝ)^M*(z.choose q:ℝ)*((z-q-1).choose M:ℝ) := by
  have term (t : ℕ) : coef q t * (z.descFactorial (q+t):ℝ) =
      (z.choose q:ℝ)*((-1:ℝ)^t*((z-q).choose t:ℝ)) := by
    have H := Nat.choose_mul_factorial_mul_factorial (n:=q+t) (k:=q) (Nat.le_add_right q t)
    have G := Nat.choose_mul (n:=z) (k:=q+t) (s:=q) (Nat.le_add_right q t)
    rw [Nat.add_sub_cancel_left] at H G
    rw [coef,Nat.descFactorial_eq_factorial_mul_choose,← H]
    push_cast
    have g : (z.choose (q+t):ℝ)*(Nat.choose (q+t) q:ℝ)=(z.choose q:ℝ)*((z-q).choose t:ℝ) := by exact_mod_cast G
    field_simp; nlinarith only [g]
  rw [trunc]; simp_rw [term]; rw [← Finset.mul_sum]
  by_cases h : z=q
  · subst z; simp [Finset.sum_range_succ',Nat.choose_zero_succ]
  · rw [ite_eq_right h]
    by_cases hz : z<q
    · simp [Nat.choose_eq_zero_of_lt hz]
    · have hpos : 0 < z-q := by omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hd]; simp only [Nat.succ_sub_one]
      have H : (∑ k ∈ Finset.range (M+1), (-1:ℝ)^k*(Nat.choose (d+1) k:ℝ)) = (-1:ℝ)^M*(d.choose M:ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=d) (m:=M))
      rw [H]; ring

private lemma trunc_upper_lower (q z m : ℕ) :
    trunc (2*m+1) q (fun k => (z.descFactorial k:ℝ)) ≤ hit q z ∧
      hit q z ≤ trunc (2*m) q (fun k => (z.descFactorial k:ℝ)) := by
  simp only [trunc_count,hit]
  by_cases h : z=q
  · simp [h]
  · have even : (-1:ℝ)^(2*m)=1 := by rw [pow_mul]; norm_num
    simp only [ite_eq_right h,pow_succ (n := 2*m),even]; constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (z.choose q) (α:=ℝ)) (Nat.cast_nonneg ((z-q-1).choose (2*m+1)) (α:=ℝ)),mul_nonneg (Nat.cast_nonneg (z.choose q) (α:=ℝ)) (Nat.cast_nonneg ((z-q-1).choose (2*m)) (α:=ℝ))]

private lemma trunc_poisson (q : ℕ) (rate' : ℝ≥0) :
    Tendsto (fun M => trunc M q (fun k => (rate':ℝ)^k)) atTop (𝓝 ((poissonMeasure rate').real {q})) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(rate':ℝ))
  rw [← Real.exp_eq_exp_ℝ] at h
  have H := (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul ((rate':ℝ)^q/(q.factorial:ℝ))
  rw [poissonMeasure_real_singleton]
  convert H using 1
  · funext M
    rw [trunc]; simp only [Function.comp_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht; rw [coef,pow_add,neg_eq_neg_one_mul,mul_pow]; ring
  · congr 1; ring

private lemma prod_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (G I L : ι → ℝ)
    (hI : ∀ i, 0 ≤ I i) (hG : ∀ i, I i ≤ G i) (hL : ∀ i, L i ≤ I i) :
    (∏ i ∈ s,G i)-(∏ i ∈ s,I i) ≤ ∑ i ∈ s,(G i-L i)*∏ k ∈ s.erase i,G k := by
  have g : ∀ i, 0 ≤ G i := fun i => (hI i).trans (hG i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,Finset.erase_insert ha]
    have hsum : (∑ i ∈ s,(G i-L i)*∏ k ∈ (insert a s).erase i,G k) =
        I a*(∑ i ∈ s,(G i-L i)*∏ k ∈ s.erase i,G k) +
        (G a-I a)*(∑ i ∈ s,(G i-L i)*∏ k ∈ s.erase i,G k) := by
      rw [← add_mul,add_sub_cancel]; simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have ne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne ne,Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]; ring
    have he := mul_le_mul_of_nonneg_left ih (hI a)
    have hd := mul_le_mul_of_nonneg_right (sub_le_sub_left (hL a) (G a)) (Finset.prod_nonneg (s := s) (fun i _ => g i))
    have hpos := mul_nonneg (sub_nonneg.mpr (hG a)) (Finset.sum_nonneg (s := s) (fun i _ => mul_nonneg (sub_nonneg.mpr ((hL i).trans (hG i))) (Finset.prod_nonneg (s := s.erase i) (fun k _ => g k))))
    rw [hsum]; linarith

private lemma trunc_product {ι : Type*} [Fintype ι] [DecidableEq ι] (M q : ι → ℕ) (g : ι → ℕ → ℝ) :
    ∏ i,trunc (M i) (q i) (g i) = ∑ t : (i : ι) → Fin (M i+1), (∏ i,coef (q i) (t i)) * ∏ i,g i (q i+t i) := by
  classical
  have H i : trunc (M i) (q i) (g i) = ∑ t : Fin (M i+1),coef (q i) t*g i (q i+t) :=
    (Fin.sum_univ_eq_sum_range (fun t : ℕ => coef (q i) t*g i (q i+t)) (M i+1)).symm
  simp_rw [H]; rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t ht; rw [Finset.prod_mul_distrib]

private lemma trunc_product_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℝ → Finset ℕ) (Z : ℝ → ι → ℕ → ℕ)
    (rate : ι → ℝ≥0) (M q : ι → ℕ)
    (hm : ∀ j : ι → ℕ,Tendsto (fun x => empiricalMean (S x) (fun p => ∏ i,((Z x i p).descFactorial (j i):ℝ))) atTop (𝓝 (∏ i,(rate i:ℝ)^j i))) :
    Tendsto (fun x => empiricalMean (S x) (fun p => ∏ i,trunc (M i) (q i) (fun j => ((Z x i p).descFactorial j:ℝ)))) atTop
      (𝓝 (∏ i,trunc (M i) (q i) (fun j => (rate i:ℝ)^j))) := by
  classical
  rw [trunc_product]
  apply (tendsto_finsetSum Finset.univ (fun (t : (i : ι) → Fin (M i+1)) _ => (hm (fun i => q i+t i)).const_mul (∏ i,coef (q i) (t i)))).congr (fun x => ?_)
  dsimp only [empiricalMean]
  simp only [trunc_product]
  rw [Finset.sum_comm (s := S x),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _; rw [← Finset.mul_sum,mul_div_assoc]

private lemma empiricalMean_sub (S : Finset ℕ) (f g : ℕ → ℝ) :
    empiricalMean S (fun p => f p-g p) = empiricalMean S f-empiricalMean S g := by
  rw [empiricalMean,empiricalMean,empiricalMean,Finset.sum_sub_distrib,sub_div]
private lemma empiricalMean_sum {ι : Type*} [Fintype ι] (S : Finset ℕ) (f : ι → ℕ → ℝ) :
    empiricalMean S (fun p => ∑ i,f i p) = ∑ i,empiricalMean S (f i) := by
  simp only [empiricalMean,← Finset.sum_div]; rw [Finset.sum_comm]
private lemma empiricalMean_mono {S : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ p,f p ≤ g p) : empiricalMean S f ≤ empiricalMean S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => h p)) (Nat.cast_nonneg _)

private lemma replace_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (G L : ι → ℝ) :
    (∏ k, G k)-(∏ k,if k=i then L k else G k) = (G i-L i)*∏ k ∈ Finset.univ.erase i,G k := by
  have he (f : ι → ℝ) : (∏ k,f k) = f i*∏ k ∈ Finset.univ.erase i,f k := (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)).symm
  rw [he G,he (fun k => if k=i then L k else G k),ite_eq_left rfl]
  have h : (∏ k ∈ Finset.univ.erase i,if k=i then L k else G k) = ∏ k ∈ Finset.univ.erase i,G k :=
    Finset.prod_congr rfl (fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1)
  rw [h]; ring

/-- The probability of a joint count vector under uniform sampling from S. -/
def jointFrequency {ι : Type*} [Fintype ι] (S : Finset ℕ) (Z : ι → ℕ → ℕ) (q : ι → ℕ) : ℝ :=
  ((S.filter (fun p => ∀ i,Z i p=q i)).card:ℝ)/S.card

private lemma jointFrequency_eq {ι : Type*} [Fintype ι] (S : Finset ℕ) (Z : ι → ℕ → ℕ) (q : ι → ℕ) :
    jointFrequency S Z q = empiricalMean S (fun p => ∏ i,hit (q i) (Z i p)) := by
  classical
  unfold jointFrequency empiricalMean
  rw [Finset.card_filter,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : ∀ i,Z i p=q i
  · simp [hit,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [ite_eq_right h,Nat.cast_zero]
    change 0 = ∏ k,hit (q k) (Z k p)
    exact (Finset.prod_eq_zero (f := fun k => hit (q k) (Z k p)) (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Multivariate factorial-moment convergence on finite empirical samples.
Alternating binomial truncations bound joint point probabilities on both sides. -/
theorem empirical_joint_poisson {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ → Finset ℕ) (Z : ℝ → ι → ℕ → ℕ) (rate : ι → ℝ≥0)
    (hm : ∀ j : ι → ℕ,Tendsto (fun x => empiricalMean (S x) (fun p => ∏ i,((Z x i p).descFactorial (j i):ℝ))) atTop (𝓝 (∏ i,(rate i:ℝ)^j i)))
    (q : ι → ℕ) : Tendsto (fun x => jointFrequency (S x) (Z x) q) atTop (𝓝 (∏ i,(poissonMeasure (rate i)).real {q i})) := by
  classical
  let E (m : ℕ) (_i : ι) := 2*m
  let C (m : ℕ) (i k : ι) := if k=i then 2*m+1 else 2*m
  let val (J : ι → ℕ) (x : ℝ) (p : ℕ) := ∏ i,trunc (J i) (q i) (fun k => ((Z x i p).descFactorial k:ℝ))
  let av (J : ι → ℕ) (x : ℝ) := empiricalMean (S x) (val J x)
  let lim (J : ι → ℕ) := ∏ i,trunc (J i) (q i) (fun k => (rate i:ℝ)^k)
  let P := ∏ i,(poissonMeasure (rate i)).real {q i}
  have hv (J : ι → ℕ) : Tendsto (av J) atTop (𝓝 (lim J)) := trunc_product_tendsto S Z rate J q hm
  have hlim (J : ℕ → ι → ℕ) (hJ : ∀ i,Tendsto (fun m => J m i) atTop atTop) : Tendsto (fun m => lim (J m)) atTop (𝓝 P) :=
    tendsto_finsetProd Finset.univ (fun i _ => (trunc_poisson (q i) (rate i)).comp (hJ i))
  have evlim : Tendsto (fun m => lim (E m)) atTop (𝓝 P) := hlim E (fun _ => tendsto_atTop.mpr (fun k => (eventually_ge_atTop k).mono (fun m hm => by dsimp [E]; omega)))
  have mixlim (i : ι) : Tendsto (fun m => lim (C m i)) atTop (𝓝 P) := hlim _ (fun k => tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun m hm => by dsimp [C]; split <;> omega)))
  let low m x := av (E m) x-∑ i,(av (E m) x-av (C m i) x)
  let lowLim m := lim (E m)-∑ i,(lim (E m)-lim (C m i))
  have hlowlim : Tendsto lowLim atTop (𝓝 P) := by simpa [lowLim] using evlim.sub (tendsto_finsetSum Finset.univ (fun i _ => evlim.sub (mixlim i)))
  have hlow m : Tendsto (low m) atTop (𝓝 (lowLim m)) := (hv _).sub (tendsto_finsetSum Finset.univ (fun i _ => (hv _).sub (hv _)))
  have bounds (m : ℕ) (x : ℝ) : low m x ≤ jointFrequency (S x) (Z x) q ∧ jointFrequency (S x) (Z x) q ≤ av (E m) x := by
    rw [jointFrequency_eq]
    have hp (p : ℕ) : val (E m) x p-(∑ i,(val (E m) x p-val (C m i) x p)) ≤ (∏ i,hit (q i) (Z x i p)) ∧
        (∏ i,hit (q i) (Z x i p)) ≤ val (E m) x p := by
      let G (i : ι) := trunc (2*m) (q i) (fun k => ((Z x i p).descFactorial k:ℝ))
      let L (i : ι) := trunc (2*m+1) (q i) (fun k => ((Z x i p).descFactorial k:ℝ))
      let I (i : ι) := hit (q i) (Z x i p)
      have hn (i : ι) : 0 ≤ I i := by dsimp [I,hit]; split <;> norm_num
      have hg (i : ι) : I i ≤ G i := (trunc_upper_lower (q i) (Z x i p) m).2
      have hl (i : ι) : L i ≤ I i := (trunc_upper_lower (q i) (Z x i p) m).1
      have mix (i : ι) : val (E m) x p-val (C m i) x p = (G i-L i)*∏ k ∈ Finset.univ.erase i,G k := by
        rw [← replace_factor i G L]
        congr 1
        apply Finset.prod_congr rfl
        intro k _
        by_cases he : k=i <;> simp [C,G,L,he]
      simp_rw [mix]
      have h := prod_error Finset.univ G I L hn hg hl
      exact ⟨sub_le_iff_le_add.mpr (by change (∏ i,G i) ≤ (∏ i,I i)+_; linarith),Finset.prod_le_prod₀ (fun i _ => hn i) (fun i _ => hg i)⟩
    constructor
    · have h := empiricalMean_mono (S := S x) (fun p => (hp p).1)
      rw [empiricalMean_sub,empiricalMean_sum] at h
      simp_rw [empiricalMean_sub] at h
      exact h
    · exact empiricalMean_mono (fun p => (hp p).2)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨m,hm⟩ := (hlowlim.eventually (Ioi_mem_nhds hl)).exists
    exact ((hlow m).eventually (Ioi_mem_nhds hm)).mono fun x hx => hx.trans_le (bounds m x).1
  · intro h hh
    obtain ⟨m,hm⟩ := (evlim.eventually (Iio_mem_nhds hh)).exists
    exact ((hv (E m)).eventually (Iio_mem_nhds hm)).mono fun x hx => (bounds m x).2.trans_lt hx

/-- The indices retained by the sieve in (4), as counted in Theorem 3. -/
def retainedIndices (z p : ℕ) (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊2*b*indexScale z⌋₊).filter (fun k =>
    (k%4=0 ∨ (k+p)%4=0) ∧ Nat.Coprime (2*k*p+1) (oddWheel z) ∧
      ((oddWheel z).totient/(oddWheel z:ℝ))*(k:ℝ)/2 ∈ Ioc a b)

lemma actualCandidate_eq_retained {z p : ℕ} (hp : p.Coprime 4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    actualCandidate z p a b = (retainedIndices z p a b).card := by
  let hunit := ZMod.unitOfCoprime p hp
  have hu : (hunit:ZMod 4)=p := rfl
  have hneg := negativeFour_range hunit
  change 1 ≤ (-(hunit:ZMod 4)).val ∧ (-(hunit:ZMod 4)).val < 4 at hneg
  rw [hu] at hneg
  have hT := indexScale_pos z
  have delta : ((oddWheel z).totient/(oddWheel z:ℝ)) = (indexScale z)⁻¹ := by rw [indexScale_eq,inv_div]
  unfold actualCandidate retainedIndices
  congr 1; ext k
  have modfour : k%4 = (-(p:ZMod 4)).val ↔ (k+p)%4=0 := by
    have H : ∀ v w : ZMod 4, v.val = (-w).val ↔ (v.val+w.val)%4=0 := by decide
    simpa only [ZMod.val_natCast,← Nat.add_mod] using H (k:ZMod 4) (p:ZMod 4)
  have val (k : ℕ) : ((indexScale z)⁻¹*(k:ℝ)/2) = (k:ℝ)/(2*indexScale z) := by ring
  simp only [Finset.mem_filter,Finset.mem_Ioc,allowedPool_spec ha hb hT hneg.1 hneg.2,delta,val,modfour]
  constructor
  · rintro ⟨⟨hwin,hr⟩,hc⟩
    have hp : (0:ℝ)<k := by
      have HH := (lt_div_iff₀ (mul_pos (by norm_num) hT)).mp hwin.1
      linarith [mul_nonneg ha (mul_pos (by norm_num : (0:ℝ)<2) hT).le]
    have hk : k ≤ ⌊2*b*indexScale z⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by nlinarith [(div_le_iff₀ (mul_pos (by norm_num) hT)).mp hwin.2])
    exact ⟨⟨by exact_mod_cast hp,hk⟩,hr,hc,hwin⟩
  · rintro ⟨_,hr,hc,hw⟩; exact ⟨⟨hw,hr⟩,hc⟩

/-- The actual sample assigns positive mass to every reduced residue once X
is sufficiently large. This also establishes well-defined uniform sampling. -/
theorem M239_class_occurrence (hs : PrimitivePrimeSumBound) (hg : OrdinaryPrimeCountBound)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : ∀ᶠ n in atTop,
      ∀ c : (ZMod (4*oddWheel (outerCut (x n))))ˣ, 0 < primeClassCount _ c (primeSample (x n)) := by
  obtain ⟨C,_,h⟩ := M239_equation_five hs hg hx
  have hL := Real.tendsto_log_atTop.comp hx
  filter_upwards [h,hx.eventually_gt_atTop 2,hL.eventually_gt_atTop (8*C),hL.eventually_gt_atTop 1] with n H hx h₁ h₂
  intro c
  change 8*C < Real.log (x n) at h₁
  change 1 < Real.log (x n) at h₂
  have ht := (abs_le.mp (H.2 c)).1
  have Hm := H.1
  change 0 < primeClassCount _ c (primeWindow (x n) (x n+shortLength (x n)))
  have he := mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith : 0<x n)) (sq_pos_of_pos (by linarith : 0<Real.log (x n)))) (show 0<Real.log (x n)/8-C by linarith)
  exact_mod_cast (show (0:ℝ) < (primeClassCount _ c (primeWindow (x n) (x n+shortLength (x n))):ℝ) by nlinarith)

/-- Theorem 3 from the two prime-counting estimates. The sample consists of
prime exponents, and the counts use the coprimality condition in (4). -/
theorem M239_from_prime_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : PrimitivePrimeSumBound) (hg : OrdinaryPrimeCountBound)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) (q : ι → ℕ) :
    Tendsto (fun x : ℝ => jointFrequency (primeSample x) (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) q)
      atTop (𝓝 (∏ i,(poissonMeasure (b i-a i).toNNReal).real {q i})) := by
  classical
  let rate i := (b i-a i).toNNReal
  have mom (j : ι → ℕ) : Tendsto (fun x => empiricalMean (primeSample x)
      (fun p => ∏ i,((actualCandidate (outerCut x) p (a i) (b i)).descFactorial (j i):ℝ))) atTop (𝓝 (∏ i,(rate i:ℝ)^j i)) := by
    simpa only [rate,Real.coe_toNNReal _ (sub_nonneg.mpr (hab _).le),sampleMoment,empiricalMean] using M239_prime_mixed_moments hs hg a b ha hab hd j
  apply (empirical_joint_poisson primeSample (fun x i p => actualCandidate (outerCut x) p (a i) (b i)) rate mom q).congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  unfold jointFrequency
  congr 2
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter]
  apply and_congr_right; intro hp
  have hx0 : 0 ≤ x := by linarith
  have hH : 0 ≤ shortLength x := by unfold shortLength; positivity
  obtain ⟨hprime,hpgt,_⟩ := (primeWindow_spec hx0 (add_nonneg hx0 hH)).mp hp
  have hfour : 4 < p := by exact_mod_cast hx.trans_lt hpgt
  have hc : p.Coprime 4 := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hfour)
  exact forall_congr' (fun i => by rw [actualCandidate_eq_retained hc (ha i) ((ha i).trans (hab i).le)])


private lemma jointFrequency_hasSum {ι : Type*} [Fintype ι] (S : Finset ℕ) (Z : ι → ℕ → ℕ) :
    HasSum (jointFrequency S Z) ((S.card:ℝ)/S.card) := by
  classical
  have unnorm (A : Finset ℕ) : HasSum (fun v : ι → ℕ => ∑ p ∈ A,if v=(fun i => Z i p) then (1:ℝ) else 0) (A.card:ℝ) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert p A hp ih =>
      simpa [Finset.sum_insert hp,Finset.card_insert_of_notMem hp,add_comm] using ((hasSum_ite_eq (fun i => Z i p) (1:ℝ)).add ih)
  apply ((unnorm S).div_const S.card).congr_fun
  intro v
  unfold jointFrequency
  congr 1
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext p; simp [funext_iff,eq_comm]

private lemma productPoisson_hasSum {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) :
    HasSum (fun v : ι → ℕ => ∏ i,(poissonMeasure (rate i)).real {v i}) 1 := by
  classical
  let μ := Measure.pi (fun i => poissonMeasure (rate i))
  have all : ∑' v : ι → ℕ,μ {v} = 1 := by
    rw [← measure_iUnion (fun _ _ h => Set.disjoint_singleton.mpr h) (fun i => measurableSet_singleton i),Set.iUnion_of_singleton]
    exact measure_univ
  have H := ENNReal.hasSum_toReal (f := fun v : ι → ℕ => μ {v}) (by rw [all]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun v => measure_ne_top μ {v}),all,ENNReal.toReal_one] at H
  simpa only [μ,Measure.pi_singleton,Measure.real_def,ENNReal.toReal_prod] using H

/-- On the countable outcome space the joint atom limits converge in total
variation. This also handles a possibly empty empirical sample at small x. -/
theorem joint_totalVariation_of_atoms {ι : Type*} [Fintype ι] (S : ℝ → Finset ℕ)
    (Z : ℝ → ι → ℕ → ℕ) (rate : ι → ℝ≥0)
    (h : ∀ v : ι → ℕ,Tendsto (fun x => jointFrequency (S x) (Z x) v) atTop (𝓝 (∏ i,(poissonMeasure (rate i)).real {v i}))) :
    Tendsto (fun x => (∑' v : ι → ℕ,|jointFrequency (S x) (Z x) v-∏ i,(poissonMeasure (rate i)).real {v i}|)/2) atTop (𝓝 0) := by
  classical
  let g (v : ι → ℕ) := ∏ i,(poissonMeasure (rate i)).real {v i}
  let f x := jointFrequency (S x) (Z x)
  let k x v := min (f x v) (g v)
  have hg : HasSum g 1 := productPoisson_hasSum rate
  have gf v : 0 ≤ g v := Finset.prod_nonneg (fun _ _ => measureReal_nonneg)
  have ff x v : 0 ≤ f x v := by unfold f jointFrequency; positivity
  have hk x v : 0 ≤ k x v := le_min (ff x v) (gf v)
  have ks x : Summable (k x) := hg.summable.of_nonneg_of_le (hk x) (fun v => min_le_right _ _)
  have kl : Tendsto (fun x => ∑' v,k x v) atTop (𝓝 1) := by
    rw [← hg.tsum_eq]
    apply tendsto_tsum_of_dominated_convergence hg.summable _ (Eventually.of_forall (fun x v => ?_))
    · intro v
      have H : Tendsto (fun x => f x v) atTop (𝓝 (g v)) := h v
      simpa only [min_self] using H.min (tendsto_const_nhds (x := g v))
    · rw [Real.norm_eq_abs,abs_of_nonneg (hk x v)]; exact min_le_right _ _
  have eqn x : ∑' v,|f x v-g v| = (S x).card/( (S x).card:ℝ)+1-2*(∑' v,k x v) := by
    apply ((jointFrequency_hasSum (S x) (Z x)).add hg |>.sub ((ks x).hasSum.mul_left 2)).congr_fun (fun v => ?_) |>.tsum_eq
    change |f x v - g v| = f x v + g v - 2*min (f x v) (g v)
    rcases le_total (f x v) (g v) with hh | hh
    · rw [min_eq_left hh,abs_of_nonpos (sub_nonpos.mpr hh)]; ring
    · rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]; ring
  have H : Tendsto (fun x => (2-2*(∑' v,k x v))/2) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (2:ℝ))).sub (kl.const_mul 2) |>.div_const 2 using 1; norm_num
  apply squeeze_zero (fun x => div_nonneg (tsum_nonneg (fun _ => abs_nonneg _)) (by norm_num)) _ H
  intro x
  change (∑' v,|f x v-g v|)/2 ≤ _
  rw [eqn]; linarith [div_self_le_one ((S x).card:ℝ)]

/-- The joint law of Theorem 3 converges in total variation. -/
theorem M239_totalVariation_from_prime_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : PrimitivePrimeSumBound) (hg : OrdinaryPrimeCountBound)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hd : Pairwise (fun i k => Disjoint (Ioc (a i) (b i)) (Ioc (a k) (b k)))) :
    Tendsto (fun x : ℝ => (∑' v : ι → ℕ, |jointFrequency (primeSample x)
      (fun i p => (retainedIndices (outerCut x) p (a i) (b i)).card) v -
      ∏ i,(poissonMeasure (b i-a i).toNNReal).real {v i}|)/2) atTop (𝓝 0) :=
  joint_totalVariation_of_atoms _ _ _ (M239_from_prime_bounds hs hg a b ha hab hd)

end PrimeFactorWindows.Extensions

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let checked : Array Name := #[
    ``PrimeFactorWindows.Extensions.band_probability,
    ``PrimeFactorWindows.Extensions.band_first_moment,
    ``PrimeFactorWindows.Extensions.band_hit,
    ``PrimeFactorWindows.Extensions.split_band,
    ``PrimeFactorWindows.Extensions.general_cloud_bounds,
    ``PrimeFactorWindows.Extensions.explicit_cloud_bounds,
    ``PrimeFactorWindows.Extensions.M130_conditioned,
    ``PrimeFactorWindows.Extensions.M130_explicit,
    ``PrimeFactorWindows.Extensions.M130_announced,
    ``PrimeFactorWindows.Extensions.M130_numerical_liminf,
    ``PrimeFactorWindows.Extensions.residue_expectation_tendsto,
    ``PrimeFactorWindows.Extensions.M239_transfer_of_progression_estimate,
    ``PrimeFactorWindows.Extensions.exceptional_reciprocals,
    ``PrimeFactorWindows.Extensions.inverse_sieve,
    ``PrimeFactorWindows.Extensions.wheel_spectrum,
    ``PrimeFactorWindows.Extensions.M239_maximum_gap,
    ``PrimeFactorWindows.Extensions.regular_prime_forbidden_card,
    ``PrimeFactorWindows.Extensions.M239_survivor_product,
    ``PrimeFactorWindows.Extensions.M239_survival_fraction,
    ``PrimeFactorWindows.Extensions.survivorCount_empty,
    ``PrimeFactorWindows.Extensions.M239_factor_index,
    ``PrimeFactorWindows.Extensions.M239_prime_factor_survives,
    ``PrimeFactorWindows.Extensions.M239_mixed_factorial_count,
    ``PrimeFactorWindows.Extensions.M239_mixed_factorial_formula,
    ``PrimeFactorWindows.Extensions.regular_local_log_error,
    ``PrimeFactorWindows.Extensions.exceptional_local_log_error,
    ``PrimeFactorWindows.Extensions.M239_large_prime_log_bound,
    ``PrimeFactorWindows.Extensions.M239_large_prime_product_tendsto,
    ``PrimeFactorWindows.Extensions.tuple_regular,
    ``PrimeFactorWindows.Extensions.M239_tuple_tail_tendsto,
    ``PrimeFactorWindows.Extensions.M239_full_small_period,
    ``PrimeFactorWindows.Extensions.M239_small_prime_discrepancy,
    ``PrimeFactorWindows.Extensions.M239_small_prime_factorial_tendsto]
  for decl in checked do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError m!"{decl} uses unexpected axiom {ax}"
  logInfo m!"Extension audit passed for {checked.size} declarations."

#print axioms PrimeFactorWindows.UP0338
#print axioms PrimeFactorWindows.Extensions.M130_conditioned
#print axioms PrimeFactorWindows.Extensions.M130_explicit
#print axioms PrimeFactorWindows.Extensions.M239_survival_fraction
#print axioms PrimeFactorWindows.Extensions.M239_maximum_gap
#print axioms PrimeFactorWindows.Extensions.M239_tuple_tail_tendsto
#print axioms PrimeFactorWindows.Extensions.M239_small_prime_factorial_tendsto
#eval Lean.versionString

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let checked : Array Name := #[
    ``PrimeFactorWindows.Extensions.allowedPool_spec,
    ``PrimeFactorWindows.Extensions.allowedPool_pass_count,
    ``PrimeFactorWindows.Extensions.M239_small_window_factorials,
    ``PrimeFactorWindows.Extensions.M239_small_mixed_limit,
    ``PrimeFactorWindows.Extensions.tupleIndices_card_disjoint,
    ``PrimeFactorWindows.Extensions.M239_two_range_limit,
    ``PrimeFactorWindows.Extensions.wheel_density,
    ``PrimeFactorWindows.Extensions.indexScale_tendsto,
    ``PrimeFactorWindows.Extensions.innerScale_limits,
    ``PrimeFactorWindows.Extensions.M239_uniform_wheel_moments,
    ``PrimeFactorWindows.Extensions.M239_class_count_error,
    ``PrimeFactorWindows.Extensions.M239_primitive_interval_sum,
    ``PrimeFactorWindows.Extensions.M239_uniform_short_AP,
    ``PrimeFactorWindows.Extensions.M239_outer_geometry,
    ``PrimeFactorWindows.Extensions.M239_equation_five,
    ``PrimeFactorWindows.Extensions.classCandidate_agrees,
    ``PrimeFactorWindows.Extensions.uniform_class_moment,
    ``PrimeFactorWindows.Extensions.M239_prime_mixed_moments,
    ``PrimeFactorWindows.Extensions.empirical_joint_poisson,
    ``PrimeFactorWindows.Extensions.actualCandidate_eq_retained,
    ``PrimeFactorWindows.Extensions.M239_class_occurrence,
    ``PrimeFactorWindows.Extensions.M239_from_prime_bounds,
    ``PrimeFactorWindows.Extensions.joint_totalVariation_of_atoms,
    ``PrimeFactorWindows.Extensions.M239_totalVariation_from_prime_bounds]
  for decl in checked do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError m!"{decl} uses unexpected axiom {ax}"
  logInfo m!"M239 concrete sample audit passed for {checked.size} declarations."

#print axioms PrimeFactorWindows.Extensions.M239_equation_five
#print axioms PrimeFactorWindows.Extensions.M239_prime_mixed_moments
#print axioms PrimeFactorWindows.Extensions.M239_from_prime_bounds
#print axioms PrimeFactorWindows.Extensions.M239_totalVariation_from_prime_bounds
#eval "M239 concrete joint Poisson proof checked"
