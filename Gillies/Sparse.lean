module

public import Gillies.JumpCorollaries

@[expose] public section

/-!
# Sparsity of simultaneous prime values in a finite family of linear forms

A finite congruence sieve followed by the prime number theorem in fixed progressions
suffices to show that almost all prime exponents in a dyadic block avoid every
prime value of 2 k p + 1 for k in a fixed finite range.
-/

open Filter
open Real (log)
open scoped Topology

namespace PrimeFactorWindows.Sparse

noncomputable section

def bad (K X : ℕ) : Finset ℕ :=
  (primeBlock 1 2 1 X).filter (fun p => ∃ k ∈ Finset.Icc 1 K, (2 * k * p + 1).Prime)

open Jump (sample proportion)

/-- The single forbidden residue modulo any modulus coprime to the slope is reduced. -/
private theorem residue {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (hc : Nat.Coprime m a) :
    ∃ b : ℕ, Nat.Coprime b m ∧ ∀ p : ℕ, m ∣ a * p + 1 ↔ p ≡ b [MOD m] := by
  obtain ⟨x, hx, hx'⟩ := Nat.chineseRemainder hc 0 1
  have hma : m * a ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have he : x + m * a ≡ 1 [MOD a] := by simpa using hx'.add hma
  obtain ⟨b, hb⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ x + m * a by
    have := Nat.mul_pos hm ha
    omega)).mp he.symm
  have hd : m ∣ a * b + 1 := by
    rw [add_comm, ← hb]
    exact dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (dvd_mul_right _ _)
  have hmod := Nat.modEq_zero_iff_dvd.mpr hd
  refine ⟨b, Nat.Coprime.of_dvd_right hd (by rw [Nat.coprime_mul_right_add_right]; simp), ?_⟩
  intro p
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h.trans hmod.symm))
  · intro h
    exact ((h.mul_left a).add_right 1).trans hmod

private def count (a m : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, if m ∣ a * p + 1 then (1 : ℝ) else 0

private theorem count_limit {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (hc : Nat.Coprime m a) :
    Tendsto (fun x => count a m x * log x / x) atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  obtain ⟨b, hb, h⟩ := residue ha hm hc
  let _ : NeZero m := ⟨hm.ne'⟩
  refine (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hb).congr ?_
  intro x
  simp only [count, Nat.primesLE_eq_filter_Ioc_zero, h, Finset.sum_boole, Finset.filter_filter]

private theorem count_scaled {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (hc : Nat.Coprime m a)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℕ => count a m (r * u) * log u / u)
      atTop (𝓝 (r * (m.totient : ℝ)⁻¹)) := by
  have hu : Tendsto (fun u : ℕ => r * (u : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun u : ℕ => r * u / (u : ℝ)) atTop (𝓝 r) := by
    refine Jump.ratio_of_bounded_diff tendsto_id (C := 0) ?_
    exact Eventually.of_forall fun _ => by simp
  have hl := Jump.log_ratio_limit hr tendsto_id hratio
  have H := (((count_limit ha hm hc).comp hu).const_mul r).div hl one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hu.eventually_gt_atTop 1] with u hu hur
  have hu' := Real.log_pos (show 1 < (u : ℝ) by exact_mod_cast (show 1 < u by omega))
  have hur' := Real.log_pos hur
  simp only [Function.comp_def, Pi.div_apply, id_eq]
  field_simp

private def sift (r : ℝ) (a m : ℕ) (s : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ p ∈ sample r X,
    if m ∣ a * p + 1 ∧ ∀ q ∈ s, ¬ q ∣ a * p + 1 then (1 : ℝ) else 0

private theorem sift_empty {r : ℝ} (hr : 1 < r) (a m X : ℕ) :
    sift r a m ∅ X = count a m (r * X) - count a m X := by
  have hrX : (X : ℝ) ≤ r * X := by nlinarith [Nat.cast_nonneg (α := ℝ) X]
  have hsub : Nat.primesLE X ⊆ Nat.primesLE ⌊r * X⌋₊ :=
    Nat.primesLE_mono (Nat.le_floor hrX)
  simp only [sift, sample, Finset.notMem_empty, false_implies, implies_true, and_true,
    Finset.sum_sdiff_eq_sub hsub, count, Nat.floor_natCast]

private theorem sift_insert (r : ℝ) (a : ℕ) {m q : ℕ} (hc : Nat.Coprime m q)
    (s : Finset ℕ) (X : ℕ) :
    sift r a m (insert q s) X = sift r a m s X - sift r a (m * q) s X := by
  unfold sift
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hd : m * q ∣ a * p + 1 ↔ m ∣ a * p + 1 ∧ q ∣ a * p + 1 :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [Finset.forall_mem_insert, hd]
  split_ifs <;> first | norm_num; done | tauto

/-- Inclusion-exclusion over a fixed finite set of primes. -/
private theorem sift_limit {r : ℝ} (hr : 1 < r) {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q.Coprime a) {m : ℕ} (hm : 0 < m) (hma : m.Coprime a)
    (hc : ∀ q ∈ s, Nat.Coprime m q) :
    Tendsto (fun X => sift r a m s X * log X / X)
      atTop (𝓝 ((r - 1) * (m.totient : ℝ)⁻¹ * proportion s)) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have H := (count_scaled ha hm hma (zero_lt_one.trans hr)).sub
      (count_scaled ha hm hma (r := 1) one_pos)
    simpa only [sift_empty hr, sub_mul, sub_div, proportion, Finset.prod_empty, mul_one, one_mul]
      using H
  | @insert q s hq ih =>
    rw [Finset.forall_mem_insert] at hs hc
    have H₀ := ih hs.2 hm hma hc.2
    have hc' : ∀ t ∈ s, Nat.Coprime (m * q) t := by
      intro t ht
      refine (hc.2 t ht).mul_left ((Nat.coprime_primes hs.1.1 (hs.2 t ht).1).mpr ?_)
      exact fun he => hq (he.symm ▸ ht)
    have H₁ := ih hs.2 (Nat.mul_pos hm hs.1.1.pos) (hma.mul_left hs.1.2) hc'
    have H := H₀.sub H₁
    rw [Nat.totient_mul hc.1, Nat.cast_mul, mul_inv] at H
    convert H using 1
    · ext X
      rw [sift_insert r a hc.1, sub_mul, sub_div]
    · unfold proportion
      rw [Finset.prod_insert hq]
      congr 1
      ring

private theorem sift_proportion {r : ℝ} (hr : 1 < r) {a : ℕ} (ha : 0 < a) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime ∧ q.Coprime a) :
    Tendsto (fun X => sift r a 1 s X / (sample r X).card) atTop (𝓝 (proportion s)) := by
  have H := sift_limit hr ha s hs one_pos (by simp) (by simp)
  have D := sift_limit hr ha ∅ (by simp) one_pos (by simp) (by simp)
  have he (X : ℕ) : sift r a 1 ∅ X = (sample r X).card := by simp [sift]
  simp only [he, Nat.totient_one, Nat.cast_one, inv_one, mul_one] at H D
  simp only [proportion, Finset.prod_empty, mul_one] at D
  have hr' := (sub_pos.mpr hr).ne'
  have ht := H.div D hr'
  rw [mul_div_cancel_left₀ _ hr'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog := Real.log_pos (show 1 < (X : ℝ) by exact_mod_cast (show 1 < X by omega))
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hX0.ne', mul_div_mul_right _ _ hlog.ne']

/-- Removing the finitely many prime divisors of the slope does not prevent
the sieve product from becoming arbitrarily small. -/
private theorem small_proportion {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q.Coprime a) ∧ proportion s < ε := by
  let t := a.primeFactors.erase 2
  have ht : ∀ q ∈ t, q.Prime ∧ q ≠ 2 := by
    intro q hq
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hp, hne⟩
  have htpos : 0 < proportion t := by
    refine Finset.prod_pos fun q hq => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    rw [Nat.totient_prime (ht q hq).1]
    have := (ht q hq).1.two_le
    have := (ht q hq).2
    exact_mod_cast (show 1 < q - 1 by omega)
  obtain ⟨s, hs, hsε⟩ := Jump.small_proportion _ (mul_pos hε htpos)
  refine ⟨s \ t, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqs, hqt⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hp, ho⟩ := hs q hqs
    refine ⟨hp, hp.coprime_iff_not_dvd.mpr fun hd => hqt ?_⟩
    exact Finset.mem_erase.mpr ⟨by rintro rfl; norm_num at ho,
      Nat.mem_primeFactors.mpr ⟨hp, hd, ha.ne'⟩⟩
  · apply lt_of_mul_lt_mul_right _ htpos.le
    change proportion (s \ t) * proportion t < ε * proportion t
    have he : proportion (s \ t) * proportion t = proportion (s ∪ t) := by
      unfold proportion
      rw [← Finset.prod_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_self_eq_union]
    rw [he]
    refine lt_of_le_of_lt ?_ hsε
    refine Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left ?_ ?_
    · intro q hq
      have hp : q.Prime := (Finset.mem_union.mp hq).elim
        (fun h => (hs q h).1) (fun h => (ht q h).1)
      have hφ := Nat.totient_pos.mpr hp.pos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hφ))
    · intro q _ _
      exact sub_le_self _ (by positivity)

private def linear (r : ℝ) (a X : ℕ) : Finset ℕ :=
  (sample r X).filter (fun p => (a * p + 1).Prime)

private theorem linear_le_sift {r : ℝ} (hr : 1 < r) {a : ℕ} (ha : 0 < a) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime ∧ q.Coprime a) {X : ℕ} (hX : s.sup id ≤ X) :
    ((linear r a X).card : ℝ) ≤ sift r a 1 s X := by
  rw [linear, ← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro p hp
  have hlo := ((Jump.mem_sample hr).mp hp).2.1
  have hp' : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  split_ifs with h h' <;> norm_num
  exfalso
  apply h'
  refine ⟨one_dvd _, ?_⟩
  intro q hq hd
  have hq1 := (hs q hq).1.one_lt
  have hsmall : q ≤ X := (Finset.le_sup (f := id) hq).trans hX
  have := (Nat.dvd_prime h).mp hd
  omega

/-- For each fixed positive slope, the relative density of simultaneous prime
values of p and a p + 1 vanishes on every fixed proportional sample. -/
theorem sparse_linear {r : ℝ} (hr : 1 < r) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun X => (((sample r X).filter (fun p => (a * p + 1).Prime)).card : ℝ) /
      (sample r X).card) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs, hsε⟩ := small_proportion ha hε
  filter_upwards [eventually_ge_atTop (s.sup id),
    (sift_proportion hr ha hs).eventually (gt_mem_nhds hsε)] with X hX h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right (linear_le_sift hr ha hs hX)
    (Nat.cast_nonneg _)).trans_lt h

/-- The union bound extends the result to any fixed finite family of slopes. -/
theorem sparse_family {r : ℝ} (hr : 1 < r) (s : Finset ℕ) {a : ℕ → ℕ}
    (ha : ∀ i ∈ s, 0 < a i) :
    Tendsto (fun X => (((sample r X).filter (fun p =>
      ∃ i ∈ s, (a i * p + 1).Prime)).card : ℝ) / (sample r X).card) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (f := fun i X =>
    ((linear r (a i) X).card : ℝ) / (sample r X).card) (a := fun _ => (0 : ℝ)) s
      (fun i hi => sparse_linear hr (ha i hi))
  rw [Finset.sum_const_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
  · intro X
    positivity
  intro X
  dsimp only
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he : (sample r X).filter (fun p => ∃ i ∈ s, (a i * p + 1).Prime) =
      s.biUnion (fun i => linear r (a i) X) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, linear]
    grind
  rw [he]
  exact_mod_cast (Finset.card_biUnion_le (s := s) (t := fun i => linear r (a i) X))

private theorem sample_two (X : ℕ) : sample 2 X = primeBlock 1 2 1 X := by
  ext p
  rw [Jump.mem_sample (by norm_num), primeBlock, Finset.mem_filter, Finset.mem_Icc, one_mul]
  norm_cast
  grind

/-- Almost all primes in (X, 2X] avoid prime values of 2 k p + 1 for every
1 ≤ k ≤ K. The assertion includes the empty family K = 0. -/
theorem sparse (K : ℕ) :
    Tendsto (fun X => ((bad K X).card : ℝ) / (primeBlock 1 2 1 X).card)
      atTop (𝓝 0) := by
  have h := sparse_family (r := 2) (by norm_num) (Finset.Icc 1 K)
    (a := fun k => 2 * k) (fun k hk => Nat.mul_pos (by decide) (Finset.mem_Icc.mp hk).1)
  simp_rw [sample_two] at h
  exact h

end
end PrimeFactorWindows.Sparse
