module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Tactic

@[expose] public section

/-!
# Limits of Gillies’ Poisson model for prime factors of Mersenne numbers

The arithmetic product bound gives two explicit counterexamples.
The random variable counts distinct prime factors of 2^p - 1, where p
is sampled uniformly from the primes of a proportional block. The
endpoints are real and common to the block. The Poisson rate may
vary with p and converge uniformly. The limit uses mathlib's topology on
ProbabilityMeasure ℕ. Both finite total variation bounds hold for arbitrary
sampling weights. Total variation is the supremum of absolute event errors.

-/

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
theorem scaled_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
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

theorem many_primes {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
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

theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right m hm]

theorem endpoint_ratio {a b : ℕ} (hab : a < b) (t : ℕ) :
    ∀ᶠ m in atTop, t * endpoint a m ≤ endpoint b m := by
  filter_upwards [eventually_ge_atTop t] with m hm
  calc
    t * endpoint a m ≤ 2 ^ m * endpoint a m :=
      Nat.mul_le_mul_right _ (hm.trans (Nat.lt_two_pow_self : m < 2 ^ m).le)
    _ = 2 ^ ((a + 1) * m) := by simp only [endpoint, ← pow_add]; ring_nf
    _ ≤ endpoint b m := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hab)

theorem block_geometry {c d offset a b m p : ℕ} (hab : a < b) (hm : 0 < m)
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

theorem log_lower {q x : ℝ} (k : ℕ) (hq : 0 < q) (hx : q ^ k ≤ x) :
    (k : ℝ) * (1 - q⁻¹) ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  calc
    (k : ℝ) * (1 - q⁻¹) ≤ k * Real.log q := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    _ = Real.log (q ^ k) := (Real.log_pow q k).symm
    _ ≤ Real.log x := Real.log_le_log (pow_pos hq k) hx

theorem mass_formula {a b k : ℕ} (ha : 0 < a) (hab : a < b) :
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

theorem event_le_tv {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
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

theorem impossible_event_gap {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
    (X : ℕ → ℕ) (r : NNReal) (E : Set ℕ) (h : ∀ p ∈ s, X p ∉ E) :
    (poissonMeasure r).real E ≤ tv s w X r := by
  classical
  have hz : eventMass s w X E = 0 := Finset.sum_eq_zero fun p hp => by simp [h p hp]
  simpa [hz, abs_of_nonneg MeasureTheory.measureReal_nonneg] using event_le_tv hw X r E

def countAt (A B p : ℕ) : ℕ := (window (mersenne p) A B).card

theorem first_cap {p m : ℕ} (hm : 0 < m) (hp : p ∈ primeBlock 31 32 0 m) :
    countAt (endpoint 11 m) (endpoint 15 m) p ≤ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := block_geometry (a := 11) (b := 15) (by decide) hm (by decide) (by decide) hp
  obtain ⟨_, _, hpos, hcube⟩ := window_geometry h₁ h₂ h₃
  exact window_card_le_two hpos (by unfold endpoint; positivity) hcube

theorem second_cap {p m A B : ℕ} (hm : 0 < m) (hp : p ∈ primeBlock 72 75 1 m)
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

noncomputable def average (s : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ) := ∑ p ∈ s, w p * X p

theorem cap_average {s : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ} (hw : Weights s w)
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

theorem average_add {s : Finset ℕ} {w : ℕ → ℝ} {X Y Z : ℕ → ℕ}
    (h : ∀ p ∈ s, Z p = X p + Y p) : average s w Z = average s w X + average s w Y := by
  simp only [average, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p hp, Nat.cast_add, mul_add]

theorem split_count {p A C B : ℕ} (hAC : A ≤ C) (hCB : C ≤ B) (hC : ¬ C.Prime) :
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

theorem approx_mean {s : Finset ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ} {r : NNReal} {ε : ℝ}
    (hw : Weights s w) (hc : ∀ p ∈ s, X p ≤ 2) (h : WithinZeroOne s w X r ε) :
    |average s w X - (2 - 2 * (poissonMeasure r).real {0} - (poissonMeasure r).real {1})| ≤ 3 * ε := by
  rw [cap_average hw hc]
  obtain ⟨a, b⟩ := abs_le.mp h.1
  obtain ⟨c, d⟩ := abs_le.mp h.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem log_six_fifths_upper : Real.log ((6 : ℝ) / 5) ≤ 49 / 268 := by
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

/-- The unrestricted Gillies prediction fails for uniform sampling of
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

theorem eventMass_nonneg {s : Finset ℕ} {w : ℕ → ℝ} (hw : Weights s w)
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

theorem continuous_poisson_atom (k : ℕ) :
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

theorem weighted_no_weak_limit {μ : ℕ → ProbabilityMeasure ℕ} {s : ℕ → Finset ℕ}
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

/-- Both quantitative bounds and the six probability errors
are unconditional. -/
theorem explicit_counterexamples : ¬ GilliesFullRange ∧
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

end PrimeFactorWindows
