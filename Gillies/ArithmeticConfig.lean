module

public import Gillies.Cutoff

@[expose] public section

/-!
# Arithmetic configurations in Section 4

For each sampled exponent, encode all the distinct prime divisors below
the given ceiling by their normalized logarithms. A single finite set
works for every admissible window. Its conditional law is a point mass.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Cutoff

variable {p q : ℕ} {u a b : ℝ}

/-- The distinct prime divisors at or below the ceiling, in the original
integer coordinates. -/
def factorsBelow (p : ℕ) (u : ℝ) : Finset ℕ :=
  (mersenne p).primeFactors.filter fun q => (q : ℝ) ≤ u

theorem mem_factorsBelow :
    q ∈ factorsBelow p u ↔ q ∈ (mersenne p).primeFactors ∧ (q : ℝ) ≤ u :=
  Finset.mem_filter

private theorem factor_pos (hq : q ∈ factorsBelow p u) : 0 < (q : ℝ) := by
  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_factorsBelow.mp hq).1).pos

theorem factor_above (hg : Good p u) (hq : q ∈ factorsBelow p u) :
    2 * (p : ℝ) < q := by
  have hh := (mem_factorsBelow.mp hq).1
  obtain ⟨k, hk, he, _⟩ := Small.divisor_constraints hg.1 hg.2.1
    (Nat.prime_of_mem_primeFactors hh) (Nat.dvd_of_mem_primeFactors hh)
  have hlo : 2 * p ≤ 2 * k * p := Nat.mul_le_mul_right p (by omega)
  exact_mod_cast (show 2 * p < q by omega)

theorem factor_coord_inj (hg : Good p u) :
    Set.InjOn (fun q : ℕ => coord p q) (↑(factorsBelow p u) : Set ℕ) := by
  intro q hq r hr he
  have hm := (good_logs hg).2.2.1
  have hqr := (coord_le_iff hm (factor_pos hq) (factor_pos hr)).mp he.le
  have hrq := (coord_le_iff hm (factor_pos hr) (factor_pos hq)).mp he.ge
  exact_mod_cast le_antisymm hqr hrq

/-- The sum of the logarithmic coordinates is bounded by the logarithm
of the Mersenne number divided by itself. -/
theorem factor_budget (hg : Good p u) :
    ∑ q ∈ factorsBelow p u, coord p q ≤ 1 := by
  have hdvd : (∏ q ∈ factorsBelow p u, q) ∣ mersenne p :=
    (Finset.prod_dvd_prod_of_subset _ _ id
      (show factorsBelow p u ⊆ (mersenne p).primeFactors from Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd _)
  have hprod : ∏ q ∈ factorsBelow p u, (q : ℝ) ≤ mersenne p := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (mersenne_pos.mpr hg.1.pos) hdvd
  have hpos : 0 < ∏ q ∈ factorsBelow p u, (q : ℝ) :=
    Finset.prod_pos fun _ hq => factor_pos hq
  have hlog := Real.log_le_log hpos hprod
  rw [Real.log_prod (fun _ hq => (factor_pos hq).ne')] at hlog
  simp only [coord, ← Finset.sum_div]
  exact (div_le_one (Real.log_pos (good_logs hg).2.2.1)).mpr hlog

/-- The point set of actual prime divisors satisfies the support and
budget constraints of the real point model. -/
def arithmeticConfig (hg : Good p u) : Config (lower p) (coord p u) where
  points := (factorsBelow p u).image fun q : ℕ => coord p q
  window := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, h2, hm, _⟩ := good_logs hg
    have hu := zero_lt_one.trans (h2.trans_le hg.2.2.1)
    exact ⟨(coord_le_iff hm (zero_lt_one.trans h2) (factor_pos hq)).mpr (factor_above hg hq).le,
      (coord_le_iff hm (factor_pos hq) hu).mpr (mem_factorsBelow.mp hq).2⟩
  budget := by
    rw [Finset.sum_image (factor_coord_inj hg)]
    exact factor_budget hg

/-- No distinct prime factors are identified by the coordinate change. -/
theorem arithmeticConfig_card (hg : Good p u) :
    (arithmeticConfig hg).points.card = (factorsBelow p u).card :=
  Finset.card_image_of_injOn (factor_coord_inj hg)

/-- The literal closed interval in logarithmic coordinates reads the
arithmetic count, whether or not its lower endpoint is below 2p. -/
theorem read_arithmeticConfig (hg : Good p u) (hw : Window p u a b) :
    read (coord p a) (coord p b) (arithmeticConfig hg) = realCount a b p := by
  have hm := (good_logs hg).2.2.1
  have ha := zero_lt_one.trans hw.1
  have hb := ha.trans hw.2.1
  rw [read, arithmeticConfig, Finset.filter_image,
    Finset.card_image_of_injOn ((factor_coord_inj hg).mono (Finset.filter_subset _ _))]
  unfold realCount
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_factorsBelow]
  constructor
  · rintro ⟨hq, hlo, hhi⟩
    have hq' := factor_pos (mem_factorsBelow.mpr hq)
    exact ⟨hq.1, (coord_le_iff hm ha hq').mp hlo, (coord_le_iff hm hq' hb).mp hhi⟩
  · rintro ⟨hq, hlo, hhi⟩
    have hq' := ha.trans_le hlo
    exact ⟨⟨hq, hhi.trans hw.2.2.1⟩, (coord_le_iff hm ha hq').mpr hlo,
      (coord_le_iff hm hq' hb).mpr hhi⟩

open scoped Classical in
/-- Away from the prescribed support use the empty set. Such exponents
have zero probability at each stage of a valid sample. -/
def arithmeticModel (U : Rule) : Model U := fun n p =>
  if h : Good p (U n p) then (Measure.dirac (arithmeticConfig h)).toProbabilityMeasure
  else (Measure.dirac (⟨∅, by simp, by simp⟩ : Config (lower p) (beta U n p))).toProbabilityMeasure

variable {μ : Laws} {U A B : Rule} {n : ℕ}

theorem from_arithmeticModel (hg : Good p (U n p)) (hw : Window p (U n p) a b) :
    fromModel (arithmeticModel U) n p a b = arithmetic n p a b := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [fromModel, arithmeticModel, dite_eq_left hg, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure, Measure.map_dirac'
      (measurable_read (l := lower p) (u := coord p (U n p)) (coord p (max a (2 * p))) (coord p b)),
    read_unclipped hg hw, read_arithmeticConfig hg hw, arithmetic, Measure.coe_toProbabilityMeasure]

/-- At every stage, the mixed count law of the deterministic point model
is the observed arithmetic law. -/
theorem arithmetic_observation (h : Sampling μ U) (hw : Admissible μ U A B) (n : ℕ) :
    observation μ (fromModel (arithmeticModel U)) A B n = observation μ arithmetic A B n := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro E _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, observation, observation, mix_real, mix_real]
  apply integral_congr_ae
  filter_upwards [h.ceiling n, hw.window n] with p hg hp
  rw [from_arithmeticModel hg hp]

theorem arithmetic_universal_iff (h : Sampling μ U) :
    Universal μ U (fromModel (arithmeticModel U)) ↔ Universal μ U arithmetic := by
  have he (A B : Rule) (hw : Admissible μ U A B) :
      error μ (fromModel (arithmeticModel U)) A B = error μ arithmetic A B := by
    funext n
    rw [error, error, arithmetic_observation h hw]
  exact ⟨fun h₁ A B hw => he A B hw ▸ h₁ A B hw,
    fun h₂ A B hw => (he A B hw).symm ▸ h₂ A B hw⟩

end PrimeFactorWindows.Cutoff
