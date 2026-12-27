module

public import Gillies.AllRules

@[expose] public section

/-!
# Void probabilities force a vanishing maximal rate

The two closed subintervals cover the whole interval. The whole interval
is empty exactly when both parts are empty. A fourth, adaptive interval is
empty exactly when either part is empty. Inclusion-exclusion thus gives
an exact identity for the observed void probabilities. The corresponding
Poisson probabilities have a positive discrepancy on every high-rate stratum.
-/

open Filter MeasureTheory ProbabilityTheory
open Real (exp)
open scoped Topology Classical
noncomputable section

namespace PrimeFactorWindows.AllRules

open Cutoff

def Zeros (μ : Laws) (U : Rule) : Prop :=
  ∀ A B, Cutoff.Admissible μ U A B → Tendsto (fun n =>
    (observation μ arithmetic A B n : Measure ℕ).real {0} -
    (observation μ target A B n : Measure ℕ).real {0}) atTop (𝓝 0)

namespace Union

abbrev Ends := ℝ × ℝ
abbrev Test := ℕ → ℕ → Ends

def lo (R : Test) : Rule := fun n p => (R n p).1
def hi (R : Test) : Rule := fun n p => (R n p).2

def atom (P : Response) (n p : ℕ) (I : Ends) : ℝ :=
  (P n p I.1 I.2 : Measure ℕ).real {0}

def mass (μ : Laws) (P : Response) (n : ℕ) (R : Test) : ℝ :=
  (observation μ P (lo R) (hi R) n : Measure ℕ).real {0}

def pick (p : ℕ) (I J : Ends) : Ends :=
  if realCount I.1 I.2 p = 0 then I else J

theorem empty_iff {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (p : ℕ) :
    realCount a c p = 0 ↔ realCount a b p = 0 ∧ realCount b c p = 0 := by
  simp only [realCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨fun q hq => h q ⟨hq.1, hq.2.1, hq.2.2.trans hbc⟩,
      fun q hq => h q ⟨hq.1, hab.trans hq.2.1, hq.2.2⟩⟩
  · rintro ⟨hl, hr⟩ q ⟨hq, ha, hc⟩
    rcases le_total (q : ℝ) b with hb | hb
    · exact hl q ⟨hq, ha, hb⟩
    · exact hr q ⟨hq, hb, hc⟩

theorem arithmetic_identity {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (n p : ℕ) :
    atom arithmetic n p (a,b) + atom arithmetic n p (b,c) -
      atom arithmetic n p (a,c) - atom arithmetic n p (pick p (a,b) (b,c)) = 0 := by
  by_cases hl : realCount a b p = 0 <;> by_cases hr : realCount b c p = 0 <;>
    simp [atom, arithmetic, measureReal_def, pick, empty_iff hab hbc p, hl, hr]

theorem poisson_atom {a s : ℝ} {p : ℕ} (ha : 1 < a) (hp : 2 * (p : ℝ) ≤ a)
    (hs : 0 ≤ s) (n : ℕ) : atom target n p (a, a ^ exp s) = exp (-s) := by
  have he : gilliesMean p a (a ^ exp s) = s := by
    rw [gilliesMean, max_eq_left hp, Real.log_rpow (zero_lt_one.trans ha),
      mul_div_cancel_right₀ _ (Real.log_pos ha).ne', Real.log_exp]
  change (poissonMeasure (level p a (a ^ exp s))).real {0} = _
  rw [poissonMeasure_real_singleton, level, he, Real.coe_toNNReal _ hs]
  simp

/-- A common lower bound for all four ratios, including on the fallback stratum. -/
def growth (t : ℝ) (p : ℕ) :=
  min ((2 * (p : ℝ)) ^ (exp (t/2) - 1)) (2 * (p : ℝ) / (3/2))

theorem growth_limit {t : ℝ} (ht : 0 < t) : Tendsto (growth t) atTop atTop := by
  have hp : Tendsto (fun p : ℕ => 2 * (p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have h₁ := (tendsto_rpow_atTop
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < t/2)))).comp hp
  have h₂ := hp.atTop_div_const (by norm_num : (0 : ℝ) < 3/2)
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [h₁.eventually_ge_atTop r, h₂.eventually_ge_atTop r] with p ha hb
  exact le_min ha hb

def Fits (p : ℕ) (u t : ℝ) (I : Ends) : Prop :=
  Window p u I.1 I.2 ∧ growth t p ≤ I.2 / I.1

theorem room {u t : ℝ} {p : ℕ} (hg : Good p u) (hh : t ≤ peak p u) :
    (2 * (p : ℝ)) ^ exp t ≤ u := by
  have hp := (good_logs hg).2.1
  have h2 := zero_lt_one.trans hp
  have hu := hp.trans_le hg.2.2.1
  have he := Real.exp_le_exp.mpr hh
  rw [peak, Real.exp_log (div_pos (Real.log_pos hu) (Real.log_pos hp))] at he
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans hu)).mp
  rw [Real.log_rpow h2]
  exact (le_div_iff₀ (Real.log_pos hp)).mp he

theorem larger {x t : ℝ} (hx : 1 < x) (ht : 0 < t) : x < x ^ exp t := by
  simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_lt hx (Real.one_lt_exp_iff.mpr ht)

theorem power_fits {p : ℕ} {a u t : ℝ} (ht : 0 < t) (ha : 1 < a)
    (hp : 2 * (p : ℝ) ≤ a) (hu : a ^ exp (t/2) ≤ u) :
    Fits p u t (a, a ^ exp (t/2)) := by
  have hγ := Real.one_lt_exp_iff.mpr (by positivity : 0 < t/2)
  have he := larger ha (by positivity : 0 < t/2)
  refine ⟨⟨ha, he, hu, hp.trans he.le⟩, (min_le_left _ _).trans ?_⟩
  have hh := Real.rpow_le_rpow (by positivity) hp (sub_nonneg.mpr hγ.le)
  rwa [Real.rpow_sub (zero_lt_one.trans ha), Real.rpow_one] at hh

def first (t : ℝ) (p : ℕ) : Ends := (2 * p, (2 * (p : ℝ)) ^ exp (t/2))
def second (t : ℝ) (p : ℕ) : Ends := ((first t p).2, (first t p).2 ^ exp (t/2))
def whole (t : ℝ) (p : ℕ) : Ends := ((first t p).1, (second t p).2)
def selected (t : ℝ) (p : ℕ) : Ends := pick p (first t p) (second t p)

/-- Outside the high-rate stratum all four tests use precisely the same window. -/
def test (U : Rule) (t : ℝ) (f : ℕ → Ends) : Test :=
  fun n p => if p ∈ high U t n then f p else (3/2, 2 * p)

def gap (t : ℝ) := exp (-(t/2)) - exp (-t)

theorem gap_pos {t : ℝ} (ht : 0 < t) : 0 < gap t :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem high_fits {p : ℕ} {u t : ℝ} (ht : 0 < t) (hg : Good p u) (hh : t ≤ peak p u) :
    Fits p u t (first t p) ∧ Fits p u t (second t p) ∧
      Fits p u t (whole t p) ∧ Fits p u t (selected t p) := by
  have hL := (good_logs hg).2.1
  have hs : 0 < t/2 := by positivity
  have hLM := larger hL hs
  have hMH := larger (hL.trans hLM) hs
  have hU : ((2 * (p : ℝ)) ^ exp (t/2)) ^ exp (t/2) ≤ u := by
    rw [← Real.rpow_mul (by positivity), ← Real.exp_add, show t/2 + t/2 = t by ring]
    exact room hg hh
  have h1 : Fits p u t (first t p) := power_fits ht hL le_rfl (hMH.le.trans hU)
  have h2 : Fits p u t (second t p) := power_fits ht (hL.trans hLM) hLM.le hU
  refine ⟨h1, h2, ⟨⟨hL, hLM.trans hMH, hU, (hLM.trans hMH).le⟩,
    h1.2.trans (div_le_div_of_nonneg_right hMH.le (by unfold first; dsimp; positivity))⟩, ?_⟩
  unfold selected pick
  split
  · exact h1
  · exact h2

theorem high_identity {p : ℕ} {u t : ℝ} (ht : 0 < t) (hg : Good p u) (n : ℕ) :
    atom arithmetic n p (first t p) + atom arithmetic n p (second t p) -
        atom arithmetic n p (whole t p) - atom arithmetic n p (selected t p) = 0 ∧
    atom target n p (first t p) + atom target n p (second t p) -
        atom target n p (whole t p) - atom target n p (selected t p) = gap t := by
  have hL := (good_logs hg).2.1
  have hs : 0 < t/2 := by positivity
  have hLM := larger hL hs
  have hMH := larger (hL.trans hLM) hs
  refine ⟨arithmetic_identity hLM.le hMH.le n p, ?_⟩
  have h1 : atom target n p (first t p) = exp (-(t/2)) :=
    poisson_atom hL le_rfl hs.le n
  have h2 : atom target n p (second t p) = exp (-(t/2)) :=
    poisson_atom (hL.trans hLM) hLM.le hs.le n
  have h3 : atom target n p (whole t p) = exp (-t) := by
    simp only [whole, second, first]
    rw [← Real.rpow_mul (by positivity), ← Real.exp_add, show t/2 + t/2 = t by ring]
    exact poisson_atom hL le_rfl ht.le n
  have h4 : atom target n p (selected t p) = exp (-(t/2)) := by
    unfold selected pick
    split
    · exact h1
    · exact h2
  rw [h1, h2, h3, h4, gap]
  ring

def Valid (μ : Laws) (U : Rule) (R : Test) := Cutoff.Admissible μ U (lo R) (hi R)

theorem admissible {μ : Laws} {U : Rule} (h : Sampling μ U) {t : ℝ} (ht : 0 < t)
    {f : ℕ → Ends} (hf : ∀ {p : ℕ} {u : ℝ}, Good p u → t ≤ peak p u → Fits p u t (f p)) :
    Valid μ U (test U t f) := by
  have hw (n p : ℕ) (hg : Good p (U n p)) :
      Fits p (U n p) t (test U t f n p) := by
    unfold test
    split
    · exact hf hg ‹p ∈ high U t n›
    · exact ⟨⟨by norm_num, by dsimp; linarith [(good_logs hg).1], hg.2.2.1, le_rfl⟩,
        min_le_right _ _⟩
  refine ⟨fun n => (h.ceiling n).mono fun p hg => (hw n p hg).1, ?_⟩
  intro r
  have hh := h.escapes.transfer ((growth_limit ht).eventually_gt_atTop r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => measureReal_nonneg)
  intro n
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.ceiling n] with p hg
  exact fun hp => ((hw n p hg).2.trans hp).not_gt

theorem four_valid {μ : Laws} {U : Rule} (h : Sampling μ U) {t : ℝ} (ht : 0 < t) :
    Valid μ U (test U t (first t)) ∧ Valid μ U (test U t (second t)) ∧
    Valid μ U (test U t (whole t)) ∧ Valid μ U (test U t (selected t)) :=
  ⟨admissible h ht (fun hg hh => (high_fits ht hg hh).1),
    admissible h ht (fun hg hh => (high_fits ht hg hh).2.1),
    admissible h ht (fun hg hh => (high_fits ht hg hh).2.2.1),
    admissible h ht (fun hg hh => (high_fits ht hg hh).2.2.2)⟩

def signed {α : Type} (f : α → ℝ) (I J K M : α) := f I + f J - f K - f M

theorem signed_point {U : Rule} {t : ℝ} (ht : 0 < t) {n p : ℕ} (hg : Good p (U n p)) :
    signed (atom arithmetic n p) (test U t (first t) n p) (test U t (second t) n p)
        (test U t (whole t) n p) (test U t (selected t) n p) = 0 ∧
    signed (atom target n p) (test U t (first t) n p) (test U t (second t) n p)
        (test U t (whole t) n p) (test U t (selected t) n p) =
      (high U t n).indicator (fun _ => gap t) p := by
  by_cases hh : p ∈ high U t n
  · simp only [test, ite_eq_left hh, Set.indicator_of_mem hh]
    exact high_identity ht hg n
  · simp only [test, ite_eq_right hh, signed, Set.indicator_of_notMem hh]
    constructor <;> ring

theorem atom_integrable (μ : Laws) (P : Response) (n : ℕ) (R : Test) :
    Integrable (fun p => atom P n p (R n p)) (μ n : Measure ℕ) :=
  integ_prob (μ n) (fun p => P n p (R n p).1 (R n p).2) {0}

theorem mass_integral (μ : Laws) (P : Response) (n : ℕ) (R : Test) :
    mass μ P n R = ∫ p, atom P n p (R n p) ∂(μ n : Measure ℕ) :=
  mix_real (μ n) (fun p => P n p (R n p).1 (R n p).2) {0}

theorem signed_integral (μ : Laws) (P : Response) (n : ℕ) (I J K M : Test) :
    signed (mass μ P n) I J K M =
      ∫ p, signed (atom P n p) (I n p) (J n p) (K n p) (M n p) ∂(μ n : Measure ℕ) := by
  have hi := atom_integrable μ P n
  have hIJ : Integrable (fun p => atom P n p (I n p) + atom P n p (J n p)) (μ n : Measure ℕ) :=
    (hi I).add (hi J)
  have hIJK : Integrable (fun p => atom P n p (I n p) + atom P n p (J n p) -
      atom P n p (K n p)) (μ n : Measure ℕ) := hIJ.sub (hi K)
  unfold signed
  rw [mass_integral, mass_integral, mass_integral, mass_integral,
    ← integral_add (hi I) (hi J), ← integral_sub hIJ (hi K), ← integral_sub hIJK (hi M)]

/-- Exact, finite-stage comparison of the two inclusion-exclusion identities. -/
theorem signed_masses {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    signed (mass μ arithmetic n) (test U t (first t)) (test U t (second t))
        (test U t (whole t)) (test U t (selected t)) = 0 ∧
    signed (mass μ target n) (test U t (first t)) (test U t (second t))
        (test U t (whole t)) (test U t (selected t)) =
      (μ n : Measure ℕ).real (high U t n) * gap t := by
  rw [signed_integral, signed_integral]
  constructor
  · exact integral_eq_zero_of_ae ((h.ceiling n).mono fun _ hg => (signed_point ht hg).1)
  · have hm := (Set.to_countable (high U t n)).measurableSet
    rw [← smul_eq_mul, ← integral_indicator_const _ hm]
    exact integral_congr_ae ((h.ceiling n).mono fun _ hg => (signed_point ht hg).2)

def diff (μ : Laws) (n : ℕ) (R : Test) := mass μ arithmetic n R - mass μ target n R

theorem four_errors {μ : Laws} {U : Rule} (h : Sampling μ U) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    signed (diff μ n) (test U t (first t)) (test U t (second t))
        (test U t (whole t)) (test U t (selected t)) =
      -((μ n : Measure ℕ).real (high U t n) * gap t) := by
  obtain ⟨ha, hp⟩ := signed_masses h ht n
  unfold signed at ha hp ⊢
  unfold diff
  linarith only [ha, hp]

/-- At every stage at least one of the four void-probability errors has
magnitude at least a quarter of the stratum discrepancy. -/
theorem max_error_bound {μ : Laws} {U : Rule} (h : Sampling μ U)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (μ n : Measure ℕ).real (high U t n) * gap t / 4 ≤
      max (max |diff μ n (test U t (first t))| |diff μ n (test U t (second t))|)
          (max |diff μ n (test U t (whole t))| |diff μ n (test U t (selected t))|) := by
  have he := four_errors h ht n
  unfold signed at he
  by_contra hb
  obtain ⟨hl, hr⟩ := max_lt_iff.mp (lt_of_not_ge hb)
  obtain ⟨hI, hJ⟩ := max_lt_iff.mp hl
  obtain ⟨hK, hM⟩ := max_lt_iff.mp hr
  linarith only [he, (abs_lt.mp hI).1, (abs_lt.mp hJ).1, (abs_lt.mp hK).2, (abs_lt.mp hM).2]

end Union

open PrimeFactorWindows.AllRules.Union

/-- Agreement just on the zero atom for every admissible endpoint rule
forces the maximal predicted rate to tend to zero in probability. -/
theorem tiny_of_zeros {μ : Laws} {U : Rule} (h : Sampling μ U) (hz : Zeros μ U) :
    Tiny μ U := by
  intro t ht
  obtain ⟨hI, hJ, hK, hM⟩ := four_valid h ht
  have hv (R : Test) (hr : Valid μ U R) :
      Tendsto (fun n => diff μ n R) atTop (𝓝 0) := hz (lo R) (hi R) hr
  have he := ((((hv _ hI).add (hv _ hJ)).sub (hv _ hK)).sub (hv _ hM)).neg.div_const (gap t)
  rw [zero_add, sub_zero, sub_zero, neg_zero, zero_div] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change -signed (diff μ n) (test U t (first t)) (test U t (second t))
    (test U t (whole t)) (test U t (selected t)) / gap t =
      (μ n : Measure ℕ).real (high U t n)
  rw [four_errors h ht, neg_neg, mul_div_cancel_right₀ _ (gap_pos ht).ne']

end PrimeFactorWindows.AllRules
