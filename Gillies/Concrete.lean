module

public import Gillies.Selector

@[expose] public section

/-! The exact power identity and the three explicit choices of endpoints
for the mean log 2 in Theorem 9. -/

open Filter MeasureTheory ProbabilityTheory
open Real (log exp)
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Selector

theorem Rule.power {s : NNReal} {A B : ℕ → ℝ} (h : Rule s A B) (p : ℕ) :
    B p = A p ^ exp (s : ℝ) := by
  obtain ⟨ha,hp,hb⟩ := h.lower_bounds p
  have ha' := zero_lt_one.trans ha
  have hb' := ha'.trans hb
  have he := h.mean p
  rw [gilliesMean, max_eq_left hp] at he
  have he' := congrArg Real.exp he
  rw [Real.exp_log (div_pos (Real.log_pos (ha.trans hb)) (Real.log_pos ha))] at he'
  have hl := (div_eq_iff (Real.log_pos ha).ne').mp he'
  rw [← Real.log_rpow ha'] at hl
  simpa only [Real.exp_log hb', Real.exp_log (Real.rpow_pos_of_pos ha' _)] using congrArg exp hl

theorem Rule.displayed_bounds {s : NNReal} {A B : ℕ → ℝ} (h : Rule s A B) {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 ≤ A p ∧ A p < B p ∧ B p = A p ^ exp (s : ℝ) ∧
    B p ≤ (2 * (p : ℝ) ^ (2 * exp (s : ℝ))) ^ exp (s : ℝ) ∧
    (p : ℝ) ^ (2 * (exp (s : ℝ) - 1)) ≤ B p / A p ∧
    gilliesMean p (A p) (B p) = s ∧ realCount (A p) (B p) p ≠ 1 := by
  have he (x : ℝ) : (p : ℝ) ^ (2 * x) = ((p : ℝ) ^ 2) ^ x := by
    rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two]
  rw [he, he, ← base_eq hp]
  exact ⟨h.lower p, h.ordered p, h.power p, h.upper p, h.ratio_le p, h.mean p, h.avoids p⟩

/-- The endpoints precede the choice of any sequence of exponent laws. -/
theorem theorem_nine (s : NNReal) (hs : 0 < s) :
    ∃ A B : ℕ → ℝ, Rule s A B ∧
      (∀ p : ℕ, 2 ≤ p →
        (p : ℝ) ^ 2 ≤ A p ∧ A p < B p ∧ B p = A p ^ exp (s : ℝ) ∧
        B p ≤ (2 * (p : ℝ) ^ (2 * exp (s : ℝ))) ^ exp (s : ℝ) ∧
        (p : ℝ) ^ (2 * (exp (s : ℝ) - 1)) ≤ B p / A p ∧
        gilliesMean p (A p) (B p) = s ∧ realCount (A p) (B p) p ≠ 1) ∧
      Tendsto (fun p => B p / A p) atTop atTop ∧
      Tendsto (fun p => log (B p) / (p : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ p in atTop, B p < Real.sqrt (mersenne p)) ∧
      (∀ μ : ℕ → ProbabilityMeasure ℕ, Separation (fun n => (μ n).map (count A B)) s) ∧
      Separation (fun X => empiricalLaw (primeBlock 1 2 1 X) (count A B)) s := by
  obtain ⟨A,B,h⟩ := polynomial s hs
  exact ⟨A,B,h,fun _ hp => h.displayed_bounds hp,h.ratio,h.sublinear,h.below_sqrt,
    h.separates,h.dyadic.2.2⟩

/-- No integer lies in the added half unit at the upper endpoint. -/
theorem slide_empty {p q : ℕ} (hq : q ∈ (mersenne p).primeFactors)
    (hc : realCount q ((q : ℝ)^2) p = 1) :
    realCount (Real.sqrt ((q : ℝ)^2 + 1/2)) ((q : ℝ)^2 + 1/2) p = 0 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  have hl : (q : ℝ) < Real.sqrt ((q : ℝ)^2 + 1/2) :=
    (Real.lt_sqrt (by positivity)).mpr (by linarith)
  unfold realCount at hc ⊢
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr,ha,hb⟩ := Finset.mem_filter.mp hr
  have hqr := hl.trans_le ha
  have hle : (r : ℝ) ≤ (q : ℝ)^2 := by
    by_contra! h
    have hi : q^2 < r := by exact_mod_cast h
    have hi' : (q : ℝ)^2 + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hi
    linarith
  have he := Finset.card_le_one_iff.mp hc.le
    (Finset.mem_filter.mpr ⟨hq, le_rfl, by nlinarith⟩)
    (Finset.mem_filter.mpr ⟨hr, hqr.le, hle⟩)
  exact hqr.ne (congrArg Nat.cast he)

/-- The three alternatives, starting at [L,R]. In the third case the
shifted interval has count zero. -/
def Recipe (p : ℕ) (L R A B : ℝ) : Prop :=
  (realCount L R p ≠ 1 ∧ A = L ∧ B = R) ∨
    (realCount L R p = 1 ∧ ∃ q ∈ (mersenne p).primeFactors, L ≤ (q : ℝ) ∧ (q : ℝ) ≤ R ∧
      ((realCount q ((q : ℝ)^2) p ≠ 1 ∧ A = q ∧ B = (q : ℝ)^2) ∨
       (realCount q ((q : ℝ)^2) p = 1 ∧ A = Real.sqrt ((q : ℝ)^2 + 1/2) ∧
        B = (q : ℝ)^2 + 1/2 ∧ realCount A B p = 0)))

theorem recipe_at (p : ℕ) {L : ℝ} (hl : 1 < L) :
    ∃ A : ℝ, L ≤ A ∧ A^2 ≤ (2 * L^2)^2 ∧ realCount A (A^2) p ≠ 1 ∧
      Recipe p L (L^2) A (A^2) := by
  have hL : 1 < L^2 := by nlinarith
  have hL' : L^2 < (L^2)^2 := by nlinarith
  by_cases h : realCount L (L^2) p = 1
  · have hp : 0 < realCount L (L^2) p := by omega
    obtain ⟨q,hq⟩ := Finset.card_pos.mp hp
    obtain ⟨hq,hqa,hqb⟩ := Finset.mem_filter.mp hq
    have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqb 2
    have hu : (q : ℝ)^2 + 1/2 ≤ (2 * L^2)^2 := by nlinarith
    by_cases hc : realCount q ((q : ℝ)^2) p = 1
    · have hq' : (q : ℝ) < Real.sqrt ((q : ℝ)^2 + 1/2) :=
        (Real.lt_sqrt (by positivity)).mpr (by linarith)
      have hs := slide_empty hq hc
      refine ⟨_,hqa.trans hq'.le,?_⟩
      rw [Real.sq_sqrt (by positivity)]
      exact ⟨hu,hs.trans_ne zero_ne_one,
        Or.inr ⟨h,q,hq,hqa,hqb,Or.inr ⟨hc,rfl,rfl,hs⟩⟩⟩
    exact ⟨q,hqa,by linarith,hc,Or.inr ⟨h,q,hq,hqa,hqb,Or.inl ⟨hc,rfl,rfl⟩⟩⟩
  exact ⟨L,le_rfl,by nlinarith,h,Or.inl ⟨h,rfl,rfl⟩⟩

theorem log_two_recipe :
    ∃ A B : ℕ → ℝ, Rule Cutoff.logTwo A B ∧
      (∀ p : ℕ, 2 ≤ p → Recipe p ((p : ℝ)^2) ((p : ℝ)^4) (A p) (B p)) ∧
      (∀ p, B p = A p ^ 2 ∧ gilliesMean p (A p) (B p) = log 2 ∧
        realCount (A p) (B p) p ≠ 1) ∧
      (poissonMeasure Cutoff.logTwo).real {1} = log 2 / 2 := by
  choose A hA using fun p => recipe_at p (base_bounds p).1
  have hs : (Cutoff.logTwo : ℝ) = log 2 :=
    Real.coe_toNNReal _ (Real.log_pos one_lt_two).le
  have he : exp (Cutoff.logTwo : ℝ) = 2 := by rw [hs, Real.exp_log (by norm_num)]
  have ha (p : ℕ) := (base_bounds p).1.trans_le (hA p).1
  have hm (p : ℕ) : gilliesMean p (A p) (A p ^ 2) = log 2 := by
    rw [gilliesMean, max_eq_left ((base_bounds p).2.trans (hA p).1), Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos (ha p)).ne', Nat.cast_ofNat]
  refine ⟨A, fun p => A p ^ 2, ⟨Cutoff.logTwo_pos, fun p => (hA p).1, ?_, ?_, ?_,
    fun p => (hm p).trans hs.symm, fun p => (hA p).2.2.1⟩, ?_,
    fun p => ⟨rfl,hm p,(hA p).2.2.1⟩, ?_⟩
  · intro p
    nlinarith [ha p]
  · intro p
    rw [he, Real.rpow_two, Real.rpow_two]
    exact (hA p).2.1
  · intro p
    rw [he, show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, sq,
      mul_div_cancel_right₀ _ (zero_lt_one.trans (ha p)).ne']
    exact (hA p).1
  · intro p hp
    have h := (hA p).2.2.2
    rw [base_eq hp, ← pow_mul] at h
    exact h
  · rw [poissonMeasure_real_singleton, Real.exp_neg, he, hs]
    norm_num
    ring

end PrimeFactorWindows.Selector
