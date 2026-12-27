module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# A single positive-mean counterexample

Sample uniformly from every prime in (72m, 75m]. The two endpoints are
fixed across that sample. The theorem below checks the hypotheses and
shows failure for the probability of exactly three distinct prime divisors.
This file uses only mathlib.
-/

@[expose] public section
open Filter Real
open scoped Topology

namespace GilliesShort
noncomputable section

def sample (m : ℕ) := (Finset.Ioc (72 * m) (75 * m)).filter Nat.Prime
def M (p : ℕ) : ℕ := 2 ^ p - 1
def A (m : ℕ) : ℕ := 2 ^ (25 * m)
def B (m : ℕ) : ℕ := 2 ^ (36 * m)

def factors (m p : ℕ) :=
  (M p).primeFactors.filter (fun q => A m ≤ q ∧ q ≤ B m)

def frequency (m : ℕ) : ℝ :=
  ((sample m).filter (fun p => (factors m p).card = 3)).card / ((sample m).card : ℝ)

def parameter (m p : ℕ) : ℝ := log (log (B m) / log (max (A m) (2 * p)))
def s : ℝ := log (36 / 25)
def poissonThree : ℝ := exp (-s) * s ^ 3 / Nat.factorial 3

-- The prime number theorem supplies one more prime in each fixed subinterval.
private theorem many (k : ℕ) {b : ℝ} (hb : 72 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, S.card = k ∧
      ∀ p ∈ S, p.Prime ∧ 72 * m < p ∧ (p : ℝ) ≤ b * m := by
  induction k generalizing b with
  | zero => exact Eventually.of_forall fun _ => ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hc₀ : 0 < c := by linarith
    have ht : Tendsto (fun m : ℕ => c * (m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc₀ tendsto_natCast_atTop_atTop
    have he := sub_pos.mpr ((one_lt_div hc₀).mpr hcb)
    filter_upwards [ih hc, ht.eventually (Nat.eventually_exists_prime_mem_Ioc he)] with m hS hp
    obtain ⟨S, hcard, hmem⟩ := hS
    obtain ⟨p, hprime, hlo, hhi⟩ := hp
    rw [show (1 + (b / c - 1)) * (c * m) = b * m by field_simp; ring] at hhi
    have hf : p ∉ S := fun h => hlo.not_ge (hmem p h).2.2
    refine ⟨insert p S, by simp [hf, hcard], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have h := (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg m)).trans_lt hlo
      exact ⟨hprime, by exact_mod_cast h, hhi⟩
    · exact ⟨(hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.trans
        (mul_le_mul_of_nonneg_right hcb.le (Nat.cast_nonneg m))⟩

private theorem ratio_grows : Tendsto (fun m => (B m : ℝ) / A m) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Eventually.of_forall
  intro m
  rw [le_div_iff₀ (show 0 < (A m : ℝ) by unfold A; positivity)]
  have h : m * A m ≤ B m := calc
    m * A m ≤ 2 ^ m * A m := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ B m := by unfold A B; rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

-- The product of the selected distinct primes divides the Mersenne number.
private theorem cap {m p : ℕ} (hm : 0 < M p) (hu : M p < A m ^ 3) :
    (factors m p).card ≤ 2 := by
  let S := factors m p
  have hd : (∏ q ∈ S, q) ∣ M p :=
    (Finset.prod_dvd_prod_of_subset S (M p).primeFactors id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have hl : A m ^ S.card ≤ ∏ q ∈ S, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun _ hq => (Finset.mem_filter.mp hq).2.1
  by_contra! h
  exact hu.not_ge ((Nat.pow_le_pow_right (show 0 < A m by unfold A; positivity) h).trans
    (hl.trans (Nat.le_of_dvd hm hd)))

private theorem windows {m p : ℕ} (hm : 0 < m) (hp : p ∈ sample m) :
    1 < A m ∧ A m < B m ∧ (B m : ℝ) < sqrt (M p) ∧ 2 * p ≤ B m ∧
    parameter m p = s ∧ (factors m p).card ≤ 2 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hA : 150 * m ≤ A m := by
    clear hp hl hu
    induction m, hm using Nat.le_induction with
    | base => norm_num [A]
    | succ m hm ih =>
      rw [A, Nat.mul_succ 25, pow_add]
      exact le_trans (show 150 * (m + 1) ≤ 150 * m * 2 by omega) (Nat.mul_le_mul ih (by decide))
  have hAB : A m < B m := Nat.pow_lt_pow_right (by decide) (by omega)
  -- B² ≤ 2^(p-1) < M < 2^p ≤ A³.
  have hs : B m ^ 2 < M p := by
    have h : (2 : ℕ) ^ (36 * m * 2 + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h
    have h₁ : 2 ^ 1 ≤ (2 : ℕ) ^ (36 * m * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold B M
    rw [← pow_mul]
    omega
  have hc : M p < A m ^ 3 := by
    have h : (2 : ℕ) ^ p ≤ 2 ^ (25 * m * 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h₁ : 0 < (2 : ℕ) ^ p := by positivity
    unfold A M
    rw [← pow_mul]
    omega
  refine ⟨by omega, hAB, (Real.lt_sqrt (Nat.cast_nonneg _)).mpr (by exact_mod_cast hs),
    by omega, ?_, cap (by omega) hc⟩
  have hpA : 2 * p ≤ A m := by omega
  rw [parameter, max_eq_left (show 2 * (p : ℝ) ≤ A m by exact_mod_cast hpA)]
  simp only [A, B, s, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  have h₂ : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp

/-- All range conditions hold, yet the observed frequency at three is zero
and cannot approach the positive Poisson probability. -/
theorem counterexample :
    Tendsto (fun m => (sample m).card) atTop atTop ∧
    (∀ t : ℕ, ∀ᶠ m in atTop, ∀ p ∈ sample m, t < p) ∧
    (∀ m : ℕ, 0 < m → ∀ p ∈ sample m,
      1 < A m ∧ A m < B m ∧ (B m : ℝ) < sqrt (M p) ∧ 2 * p ≤ B m ∧
      parameter m p = s ∧ (factors m p).card ≤ 2) ∧
    Tendsto (fun m => (B m : ℝ) / A m) atTop atTop ∧
    0 < s ∧ (∀ m, 0 < m → frequency m = 0) ∧ 0 < poissonThree ∧
    ¬ Tendsto frequency atTop (𝓝 poissonThree) := by
  have hs : 0 < s := Real.log_pos (by norm_num)
  have ht : 0 < poissonThree := by unfold poissonThree; positivity
  have hz (m : ℕ) (hm : 0 < m) : frequency m = 0 := by
    have he : (sample m).filter (fun p => (factors m p).card = 3) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
      have := (windows hm hp).2.2.2.2.2
      omega
    simp [frequency, he]
  refine ⟨tendsto_atTop.2 ?_, ?_, fun _ hm _ hp => windows hm hp, ratio_grows, hs, hz, ht, ?_⟩
  · intro k
    filter_upwards [many k (b := 75) (by norm_num)] with m h
    obtain ⟨S, rfl, hS⟩ := h
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hP, hlo, hhi⟩ := hS p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, by exact_mod_cast hhi⟩, hP⟩
  · intro t
    filter_upwards [eventually_ge_atTop t] with m hm
    intro p hp
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    omega
  · intro h
    have h₀ : Tendsto frequency atTop (𝓝 0) := tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun m hm => (hz m hm).symm)
    exact ht.ne' (tendsto_nhds_unique h h₀)

end
end GilliesShort
