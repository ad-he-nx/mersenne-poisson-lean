module

public import Gillies.Laws

@[expose] public section

/-!
Prime blocks with arbitrary real dilation constants. The argument for the
moving upper endpoint is shared by the exact-rate example and the example
attaining the best possible common product bound.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Blocks

/-- All primes in (cX, CX], including the right endpoint. -/
def sample (c C : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.range (⌊C * X⌋₊ + 1)).filter fun p : ℕ =>
    p.Prime ∧ c * X < (p : ℝ) ∧ (p : ℝ) ≤ C * X

@[simp] theorem mem {c C : ℝ} {X p : ℕ} :
    p ∈ sample c C X ↔ p.Prime ∧ c * X < (p : ℝ) ∧ (p : ℝ) ≤ C * X := by
  simp only [sample, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨Nat.le_floor h.2.2, h⟩⟩

theorem dyadic (X : ℕ) : sample 1 2 X = primeBlock 1 2 1 X := by
  ext p
  simp only [mem, primeBlock, Finset.mem_filter, Finset.mem_Icc, one_mul]
  have h1 : (X : ℝ) < p ↔ X + 1 ≤ p := by exact_mod_cast (Iff.rfl : X < p ↔ X < p)
  have h2 : (p : ℝ) ≤ 2 * X ↔ p ≤ 2 * X := by norm_cast
  rw [h1, h2, and_comm]

theorem grows {c C : ℝ} (hc : 0 < c) (hC : c < C) :
    Tendsto (fun X => (sample c C X).card) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [many_primes hc hC k] with X h
  obtain ⟨S, hS, hm⟩ := h
  rw [← hS]
  exact Finset.card_le_card fun p hp => mem.mpr (hm p hp)

theorem linear {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => a * (X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop ha

theorem exponents {c : ℝ} (hc : 0 < c) (C t : ℝ) :
    ∀ᶠ X in atTop, ∀ p ∈ sample c C X, t < (p : ℝ) := by
  filter_upwards [(linear hc).eventually (eventually_ge_atTop t)] with X ht p hp
  exact ht.trans_lt (mem.mp hp).2.1

theorem numbers {c : ℝ} (hc : 0 < c) (C t : ℝ) :
    ∀ᶠ X in atTop, ∀ p ∈ sample c C X, t ≤ (mersenne p : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Normalized.mersenne_atTop.eventually (eventually_ge_atTop t))
  filter_upwards [exponents hc C N] with X h p hp
  exact hN _ (by exact_mod_cast (h p hp).le)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem m_upper (p : ℕ) : (mersenne p : ℝ) < 2 ^ p := by
  have he : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
  linarith

theorem log_bounds {p : ℕ} (hp : 0 < p) :
    ((p : ℝ) - 1) * Real.log 2 ≤ Real.log (mersenne p) ∧
    Real.log (mersenne p) < (p : ℝ) * Real.log 2 := by
  have hM : (1 : ℝ) ≤ mersenne p := by exact_mod_cast mersenne_pos.mpr hp
  have he : (mersenne p : ℝ) + 1 = 2 ^ p := by exact_mod_cast succ_mersenne p
  have h0 := zero_lt_one.trans_le hM
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ p)
    (show (2 : ℝ) ^ p ≤ 2 * mersenne p by linarith)
  rw [Real.log_pow, Real.log_mul (by norm_num) h0.ne'] at h
  refine ⟨by linarith, ?_⟩
  simpa only [Real.log_pow] using Real.log_lt_log h0 (m_upper p)

def lower (a : ℝ) (X : ℕ) : ℝ := (2 : ℝ) ^ (a * X)

def upper (f : ℕ → ℝ) (X : ℕ) : ℝ := (2 : ℝ) ^ f X

theorem above {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ X in atTop, 2 * C * X < lower a X := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) / ((2 : ℝ) ^ a) ^ X) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1
      (Real.one_lt_rpow one_lt_two ha)
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1 / (2 * C) by positivity)] with X h
  rw [lower, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have he := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  linarith

theorem cap_pow {C a : ℝ} (ha : 0 < a) {p X : ℕ} (hu : (p : ℝ) ≤ C * X) :
    (mersenne p : ℝ) < lower a X ^ ⌈C / a⌉₊ := by
  apply (m_upper p).trans_le
  have he := (div_le_iff₀ ha).mp (Nat.le_ceil (C / a))
  rw [lower, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  exact hu.trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg X)).trans_eq (by ring))


/-- The gap to the power cutoff is measured in base-two logarithms. -/
def Margin (c θ : ℝ) (f : ℕ → ℝ) : Prop :=
  Tendsto (fun X => θ * (c * X - 1) - f X) atTop atTop

def Below (S : ℕ → Finset ℕ) (B : ℕ → ℝ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ p ∈ S X, B X / (mersenne p : ℝ) ^ θ < ε

theorem below {c θ : ℝ} (C : ℝ) {f : ℕ → ℝ} (hθ : 0 < θ) (hm : Margin c θ f) :
    Below (sample c C) (upper f) θ := by
  intro ε hε
  filter_upwards [show ∀ᶠ X in atTop, -Real.log ε / Real.log 2 < θ * (c * X - 1) - f X from
    hm.eventually (eventually_gt_atTop _)] with X h p hp
  obtain ⟨hprime, hl, _⟩ := mem.mp hp
  have hp0 : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr hprime.pos
  have h1 := (div_lt_iff₀ log_two_pos).mp h
  have h2 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sub_le_sub_right hl.le 1) log_two_pos.le).trans
      (log_bounds hprime.pos).1) hθ.le
  unfold upper
  apply (Real.log_lt_log_iff (by positivity) hε).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow hp0]
  linarith

theorem below_strict {S : ℕ → Finset ℕ} {B : ℕ → ℝ} {θ : ℝ}
    (hb : Below S B θ) (hS : ∀ X, ∀ p ∈ S X, p.Prime) :
    ∀ᶠ X in atTop, ∀ p ∈ S X, B X < (mersenne p : ℝ) ^ θ := by
  filter_upwards [hb 1 zero_lt_one] with X h p hp
  have hp0 : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr (hS X p hp).pos
  exact (div_lt_one (by positivity)).mp (h p hp)

theorem ratio_growth {a b : ℝ} {f : ℕ → ℝ} (hab : a < b)
    (hf : Tendsto (fun X => f X / (X : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun X => upper f X / lower a X) atTop atTop := by
  have ht : Tendsto (fun X : ℕ => f X - a * X) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (linear (show 0 < (b - a) / 2 by linarith))
    filter_upwards [hf.eventually_const_lt (show (a+b)/2 < b by linarith),
      eventually_gt_atTop 0] with X h hX
    have H := (lt_div_iff₀ (by positivity : 0 < (X : ℝ))).mp h
    linarith
  apply ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp ht).congr'
  exact Eventually.of_forall fun _ => Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _

theorem mean_eq {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ} {X p : ℕ} (hX : 0 < X)
    (hl : 2 * (p : ℝ) < lower a X) :
    gilliesMean p (lower a X) (upper f X) = Real.log (f X / (X : ℝ) / a) := by
  rw [gilliesMean, max_eq_left hl.le, lower, upper, Real.log_rpow (by norm_num),
    Real.log_rpow (by norm_num), mul_div_mul_right _ _ log_two_pos.ne']
  congr 1
  field_simp

theorem exp_params {s : NNReal} {b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    let a := b * Real.exp (-(s : ℝ))
    0 < a ∧ a < b ∧ Real.log (b / a) = s := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have h1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs')
  refine ⟨by positivity, mul_lt_of_lt_one_right hb h1, ?_⟩
  have he : b / (b * Real.exp (-(s : ℝ))) = Real.exp (s : ℝ) := by
    rw [Real.exp_neg]
    field_simp
  rw [he, Real.log_exp]


/-- Both the uniform and weighted assertions are about the full distribution. -/
structure Result (c C θ : ℝ) (s : NNReal) (A B : ℕ → ℝ) (k : ℕ) : Prop where
  valid : FullAdmissible (sample c C) A B s
  cutoff : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ
  negligible : Below (sample c C) B θ
  bound : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, (mersenne p : ℝ) < A X ^ k
  cap : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, realCount (A X) (B X) p < k
  empirical : MissingTail (fun X => empiricalLaw (sample c C X) (realCount (A X) (B X))) s k
  weighted : ∀ μ : ℕ → ProbabilityMeasure ℕ,
    (∀ᶠ X in atTop, IsWeightedCountLaw (sample c C X) (realCount (A X) (B X)) (μ X)) →
    MissingTail μ s k

theorem of_bound {c C θ : ℝ} {s : NNReal} {A B : ℕ → ℝ} {k : ℕ}
    (hv : FullAdmissible (sample c C) A B s) (hb : Below (sample c C) B θ)
    (hpow : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, (mersenne p : ℝ) < A X ^ k) :
    Result c C θ s A B k := by
  have hc : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, realCount (A X) (B X) p < k := by
    filter_upwards [hv.windows, hpow] with X hw hm p hp
    exact realCount_lt_of_pow (hw p hp).1.pos (hw p hp).2.1 (hm p hp)
  refine ⟨hv, below_strict hb (fun _ _ hp => (mem.mp hp).1), hb, hpow, hc, ?_, ?_⟩
  · apply missing_tail hv.positive_rate
    filter_upwards [hv.sample_grows.eventually (eventually_gt_atTop 0), hc] with X he h
    exact empirical_tail_zero (Finset.card_pos.mp he) h
  · intro μ hl
    apply missing_tail hv.positive_rate
    filter_upwards [hl, hc] with X h h'
    exact weighted_tail_zero h h'


theorem construction {c C θ a b : ℝ} {f : ℕ → ℝ} {s : NNReal}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2)
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) (he : Real.log (b / a) = s)
    (hf : Tendsto (fun X => f X / (X : ℝ)) atTop (𝓝 b)) (hm : Margin c θ f) :
    Result c C θ s (lower a) (upper f) ⌈C / a⌉₊ := by
  have hb := below C hθ hm
  have hcut := below_strict hb (fun _ _ hp => (mem.mp hp).1)
  have hr := ratio_growth hab hf
  have hl : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, 2 * (p : ℝ) < lower a X ∧
      1 < lower a X ∧ lower a X < upper f X := by
    filter_upwards [above ha (hc.trans hC), hr.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with X hx h hX p hp
    have h1 : 1 < lower a X := Real.one_lt_rpow one_lt_two (by positivity)
    have h2 := (mem.mp hp).2.2
    exact ⟨by linarith, h1, (one_lt_div (zero_lt_one.trans h1)).mp h⟩
  refine of_bound ⟨⟨hs, grows hc hC, hr, numbers hc C, ?_, ?_⟩, ?_, exponents hc C⟩ hb ?_
  · filter_upwards [hl, hcut] with X h hθ' p hp
    have hpr := (mem.mp hp).1
    have hp1 : (1 : ℝ) ≤ mersenne p := by exact_mod_cast mersenne_pos.mpr hpr.pos
    refine ⟨hpr, (h p hp).2.1, (h p hp).2.2, ?_⟩
    rw [Real.sqrt_eq_rpow]
    exact (hθ' p hp).trans_le (Real.rpow_le_rpow_of_exponent_le hp1 hh)
  · intro ε hε
    have ht := (hf.div_const a).log (div_pos (ha.trans hab) ha).ne'
    rw [he] at ht
    filter_upwards [hl, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht ε hε)]
      with X h hX hh' p hp
    rw [mean_eq ha hX (h p hp).1]
    simpa only [Real.dist_eq] using hh'
  · filter_upwards [hl] with X h p hp
    exact ((h p hp).1.trans (h p hp).2.2).le
  · exact Eventually.of_forall fun _ _ hp => cap_pow ha (mem.mp hp).2.2


def Exact (c C : ℝ) (s : NNReal) (A B : ℕ → ℝ) : Prop :=
  ∀ᶠ X in atTop, ∀ p ∈ sample c C X, gilliesMean p (A X) (B X) = s

/-- All b in the stated open range, with a prescribed exact mean. -/
theorem for_any_b {c C θ b : ℝ} {s : NNReal}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2)
    (hs : 0 < s) (hb : 0 < b) (hbc : b < c * θ) :
    let a := b * Real.exp (-(s : ℝ))
    Result c C θ s (lower a) (lower b) ⌈C / a⌉₊ ∧ Exact c C s (lower a) (lower b) := by
  let a := b * Real.exp (-(s : ℝ))
  obtain ⟨ha, hab, he⟩ := exp_params hs hb
  have hf : Tendsto (fun X : ℕ => b * X / (X : ℝ)) atTop (𝓝 b) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact (mul_div_cancel_right₀ b (by positivity : (X : ℝ) ≠ 0)).symm
  have hm : Margin c θ (fun X : ℕ => b * X) := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [(linear (sub_pos.mpr hbc)).eventually_ge_atTop (t + θ)] with X h
    linarith
  refine ⟨construction (f := fun X : ℕ => b * X) hc hC hθ hh hs ha hab he hf hm, ?_⟩
  filter_upwards [above ha (hc.trans hC), eventually_gt_atTop 0] with X h hX p hp
  have hu := (mem.mp hp).2.2
  have hp' : 2 * (p : ℝ) < lower a X := by linarith
  change gilliesMean p (lower a X) (upper (fun Y : ℕ => b * Y) X) = _
  rw [mean_eq ha hX hp', mul_div_cancel_right₀ b (by positivity : (X : ℝ) ≠ 0)]
  exact he

theorem theorem_one_i {c C θ : ℝ} {s : NNReal}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2) (hs : 0 < s) :
    ∃ (A B : ℕ → ℝ) (k : ℕ), Result c C θ s A B k ∧ Exact c C s A B := by
  obtain ⟨b, hb, hbc⟩ := exists_between (mul_pos hc hθ)
  exact ⟨_, _, _, for_any_b hc hC hθ hh hs hb hbc⟩

/-- The extra lower bound 2p ≤ B is inside the quantified proposition. -/
theorem full_range_false : ¬ FullRangeLaw := by
  intro H
  obtain ⟨A, B, k, h, _⟩ := theorem_one_i (c := 1) (C := 2) (θ := 1/2) (s := 1)
    zero_lt_one one_lt_two (by norm_num) le_rfl zero_lt_one
  exact h.empirical.not_weak (H _ _ _ _ h.valid)

end PrimeFactorWindows.Blocks
