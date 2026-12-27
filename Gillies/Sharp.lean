module

public import Gillies.Blocks

@[expose] public section

/-!
Optimality for a common, deterministic product bound. No claim is made
that the largest arithmetically possible count reaches that bound.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace PrimeFactorWindows.Blocks

def firstExcluded (c C θ : ℝ) (s : NNReal) : ℕ :=
  ⌈C * Real.exp (s : ℝ) / (c * θ)⌉₊

def commonFloor (c C : ℝ) (A : ℕ → ℝ) (X : ℕ) : ℕ :=
  (sample c C X).sup fun p => ⌊Real.log (mersenne p) / Real.log (A X)⌋₊

theorem floor_le_of_bound {c C : ℝ} {A : ℕ → ℝ} {X k : ℕ}
    (hA : 1 < A X) (hpow : ∀ p ∈ sample c C X, (mersenne p : ℝ) < A X ^ k) :
    commonFloor c C A X ≤ k - 1 := by
  apply Finset.sup_le
  intro p hp
  have hp0 : 0 < (mersenne p : ℝ) := by
    exact_mod_cast mersenne_pos.mpr (mem.mp hp).1.pos
  have h := Real.log_lt_log hp0 (hpow p hp)
  rw [Real.log_pow] at h
  have hk := (div_lt_iff₀ (Real.log_pos hA)).mpr h
  exact Nat.le_sub_one_of_lt (Nat.floor_lt (div_nonneg
    (Real.log_nonneg (by exact_mod_cast mersenne_pos.mpr (mem.mp hp).1.pos))
    (Real.log_pos hA).le) |>.mpr hk)

theorem side_primes {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hg : c + δ < C) :
    ∀ᶠ X in atTop, ∃ p ∈ sample c C X, ∃ q ∈ sample c C X,
      (p : ℝ) ≤ (c + δ) * X ∧ (C - 2*δ) * X ≤ (q : ℝ) - 1 := by
  filter_upwards [scaled_prime hc (show c < c + δ by linarith),
    scaled_prime (show 0 < C - δ by linarith) (show C - δ < C by linarith),
    (linear hδ).eventually_ge_atTop 1] with X hp hq hx
  obtain ⟨p, hp, hp', hp''⟩ := hp
  obtain ⟨q, hq, hq', hq''⟩ := hq
  have hu := mul_le_mul_of_nonneg_right hg.le (Nat.cast_nonneg X)
  have hl := mul_le_mul_of_nonneg_right (show c ≤ C - δ by linarith) (Nat.cast_nonneg X)
  exact ⟨p, mem.mpr ⟨hp, hp', hp''.trans hu⟩, q, mem.mpr ⟨hq, hl.trans_lt hq', hq''⟩,
    hp'', by linarith⟩

theorem slack {c C θ : ℝ} {s : NNReal} {n : ℕ}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hn : n < firstExcluded c C θ s) :
    ∃ δ : ℝ, 0 < δ ∧ c + δ < C ∧
      (n : ℝ) * (Real.exp (δ - s) * (θ * (c + δ))) < C - 2 * δ := by
  have hn' := (lt_div_iff₀ (mul_pos hc hθ)).mp (Nat.lt_ceil.mp hn)
  have h : (n : ℝ) * (Real.exp (0 - (s : ℝ)) * (θ * (c + 0))) < C - 2 * 0 := by
    rw [zero_sub, Real.exp_neg]
    have he := Real.exp_pos (s : ℝ)
    field_simp
    linarith
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (n : ℝ) * (Real.exp (δ - s) * (θ * (c + δ))) < C - 2 * δ :=
    (show ContinuousWithinAt (fun δ : ℝ => (n : ℝ) *
      (Real.exp (δ - s) * (θ * (c + δ)))) (Set.Ioi 0) 0 by fun_prop).tendsto.eventually_lt
      (show ContinuousWithinAt (fun δ : ℝ => C - 2 * δ) (Set.Ioi 0) 0 by fun_prop).tendsto h
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < C - c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hC))
  obtain ⟨δ, hδ, hδ', hgood⟩ := (hpos.and (hlt.and ht)).exists
  exact ⟨δ, hδ, by linarith, hgood⟩


theorem upper_from_mean {A B s θ : ℝ} {p : ℕ} (hA : 1 < A) (hAB : A < B)
    (hp : p.Prime) (hb : B < (mersenne p : ℝ) ^ θ) (hθ : 0 < θ)
    (h : s ≤ gilliesMean p A B) :
    Real.log A ≤ Real.exp (-s) * (θ * ((p : ℝ) * Real.log 2)) := by
  have hm := Real.log_pos (hA.trans_le (le_max_left A (2 * p)))
  have hp0 : 0 < (mersenne p : ℝ) := by exact_mod_cast mersenne_pos.mpr hp.pos
  have hB := zero_lt_one.trans (hA.trans hAB)
  have he := Real.exp_le_exp.mpr h
  rw [gilliesMean, Real.exp_log (div_pos (Real.log_pos (hA.trans hAB)) hm)] at he
  have hx := (le_div_iff₀ hm).mp he
  have hu := Real.log_lt_log hB hb
  rw [Real.log_rpow hp0] at hu
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact ((mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hA)
    (le_max_left _ _)) (Real.exp_pos s).le).trans hx).trans
    (hu.trans (mul_lt_mul_of_pos_left (log_bounds hp.pos).2 hθ)).le

/-- Each n strictly below the threshold is permitted by at least one of
the product bounds in every sufficiently large block. -/
theorem floor_ge {c C θ : ℝ} {s : NNReal} {A B : ℕ → ℝ} {n : ℕ}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hv : FullAdmissible (sample c C) A B s)
    (hcut : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ)
    (hn : n < firstExcluded c C θ s) :
    ∀ᶠ X in atTop, n ≤ commonFloor c C A X := by
  obtain ⟨δ, hδ, hg, hgap⟩ := slack hc hC hθ hn
  filter_upwards [side_primes hc hδ hg, hv.windows, hv.means_converge δ hδ, hcut]
    with X hpr hw hm hθ'
  obtain ⟨p, hp, q, hq, hp', hq'⟩ := hpr
  obtain ⟨hprime, hA, hAB, _⟩ := hw p hp
  have hh := upper_from_mean hA hAB hprime (hθ' p hp) hθ
    (show (s : ℝ) - δ ≤ gilliesMean p (A X) (B X) by linarith [(abs_lt.mp (hm p hp)).1])
  rw [neg_sub] at hh
  have hL := log_two_pos
  refine le_trans (b := ⌊Real.log (mersenne q) / Real.log (A X)⌋₊) ?_ (Finset.le_sup
    (f := fun t => ⌊Real.log (mersenne t) / Real.log (A X)⌋₊) hq)
  apply Nat.le_floor
  rw [le_div_iff₀ (Real.log_pos hA)]
  calc
    _ ≤ (n : ℝ) * (Real.exp (δ - s) * (θ * ((p : ℝ) * Real.log 2))) :=
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * (Real.exp (δ - s) * (θ * ((c + δ) * X * Real.log 2))) := by gcongr
    _ = (n : ℝ) * (Real.exp (δ - s) * (θ * (c + δ))) * X * Real.log 2 := by ring
    _ ≤ (C - 2*δ) * X * Real.log 2 := by gcongr
    _ ≤ ((q : ℝ) - 1) * Real.log 2 := by gcongr
    _ ≤ Real.log (mersenne q) := (log_bounds (mem.mp hq).1.pos).1


theorem first_pos {c C θ : ℝ} (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (s : NNReal) :
    0 < firstExcluded c C θ s := by
  have := hc.trans hC
  exact Nat.ceil_pos.mpr (by positivity)

theorem lower_bound {c C θ : ℝ} {s : NNReal} {A B : ℕ → ℝ}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hv : FullAdmissible (sample c C) A B s)
    (hcut : ∀ᶠ X in atTop, ∀ p ∈ sample c C X, B X < (mersenne p : ℝ) ^ θ) :
    ∀ᶠ X in atTop, firstExcluded c C θ s - 1 ≤ commonFloor c C A X :=
  floor_ge hc hC hθ hv hcut (Nat.sub_lt (first_pos hc hC hθ s) zero_lt_one)

def edge (c θ : ℝ) (X : ℕ) := θ * (c * (X : ℝ) - Real.sqrt X)

theorem edge_limit (c θ : ℝ) :
    Tendsto (fun X => edge c θ X / X) atTop (𝓝 (c * θ)) := by
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_const_nhds (x := c) |>.sub ht.inv_tendsto_atTop).const_mul θ
  rw [sub_zero, mul_comm θ c] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with X hX
  have h : 0 < Real.sqrt (X : ℝ) := by positivity
  change θ * (c - (Real.sqrt X)⁻¹) = θ * (c * (X : ℝ) - Real.sqrt X) / (X : ℝ)
  field_simp
  nlinarith [congrArg (fun y : ℝ => θ * y) (Real.sq_sqrt (Nat.cast_nonneg X))]

theorem edge_margin (c : ℝ) {θ : ℝ} (hθ : 0 < θ) : Margin c θ (edge c θ) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro t
  filter_upwards [(ht.const_mul_atTop hθ).eventually_ge_atTop (t + θ)] with X h
  change t + θ ≤ θ * Real.sqrt X at h
  dsimp [edge]
  linarith

/-- Attainment of the optimal common floor, including an integral
argument of the ceiling. The rate tends uniformly to the designated s. -/
theorem sharp_floor {c C θ : ℝ} {s : NNReal}
    (hc : 0 < c) (hC : c < C) (hθ : 0 < θ) (hh : θ ≤ 1 / 2) (hs : 0 < s) :
    let A := lower (c * θ * Real.exp (-(s : ℝ)))
    let B := upper (edge c θ)
    let k := firstExcluded c C θ s
    Result c C θ s A B k ∧ ∀ᶠ X in atTop, commonFloor c C A X = k - 1 := by
  obtain ⟨ha, hab, he⟩ := exp_params hs (mul_pos hc hθ)
  have h := construction hc hC hθ hh hs ha hab he (edge_limit c θ) (edge_margin c hθ)
  have hceil : C / (c * θ * Real.exp (-(s : ℝ))) = C * Real.exp (s : ℝ) / (c * θ) := by
    rw [Real.exp_neg]
    field_simp
  rw [hceil] at h
  refine ⟨h, ?_⟩
  filter_upwards [lower_bound hc hC hθ h.valid h.cutoff, h.bound, eventually_gt_atTop 0]
    with X hl hb hX
  exact le_antisymm (floor_le_of_bound (Real.one_lt_rpow one_lt_two
    (mul_pos ha (by positivity))) hb) hl

end PrimeFactorWindows.Blocks
