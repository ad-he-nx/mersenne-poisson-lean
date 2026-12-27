module

public import Gillies.Necessary
public import Gillies.Polynomial

@[expose] public section

/-!
For polynomial endpoints, convergence on the whole dyadic block forces
large empirical means on some growing consecutive subblocks. Selection
here depends on the counts. It does not refute whole-block convergence.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

namespace PrimeFactorWindows.Subblocks
open PrimeFactorWindows.Polynomial

def Segment (T S : Finset ℕ) : Prop :=
  T ⊆ S ∧ ∀ x ∈ T, ∀ z ∈ T, ∀ y ∈ S, x ≤ y → y ≤ z → y ∈ T

theorem shrink {p : ℕ} {S : Finset ℕ} (hp : p ∈ S) (hS : 1 < S.card) :
    ∃ T : Finset ℕ, Segment T S ∧ p ∈ T ∧ T.card + 1 = S.card := by
  have hn : S.Nonempty := ⟨p, hp⟩
  let a := S.min' hn
  let b := S.max' hn
  have ha : a ∈ S := Finset.min'_mem _ _
  have hb : b ∈ S := Finset.max'_mem _ _
  have hmin : ∀ x ∈ S, a ≤ x := fun x hx => Finset.min'_le S x hx
  have hmax : ∀ x ∈ S, x ≤ b := fun x hx => Finset.le_max' S x hx
  by_cases he : p = a
  · have hpb : p ≠ b := by
      intro h
      have hh : S ⊆ {p} := fun x hx =>
        Finset.mem_singleton.mpr (le_antisymm (by simpa [h] using hmax x hx)
          (by simpa [he] using hmin x hx))
      have hc := Finset.card_le_card hh
      simp only [Finset.card_singleton] at hc
      omega
    refine ⟨S.erase b, ⟨Finset.erase_subset _ _, ?_⟩, Finset.mem_erase.mpr ⟨hpb,hp⟩,
      ?_⟩
    · intro x hx z hz y hy hxy hyz
      obtain ⟨hne,hz'⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨(hyz.trans_lt (lt_of_le_of_ne (hmax _ hz') hne)).ne, hy⟩
    · rw [Finset.card_erase_of_mem hb]
      omega
  · refine ⟨S.erase a, ⟨Finset.erase_subset _ _, ?_⟩, Finset.mem_erase.mpr ⟨he,hp⟩, ?_⟩
    · intro x hx z hz y hy hxy hyz
      obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨((lt_of_le_of_ne (hmin _ hx') hne.symm).trans_le hxy).ne', hy⟩
    · rw [Finset.card_erase_of_mem ha]
      omega

theorem Segment.trans {S T U : Finset ℕ} (ht : Segment T S) (hu : Segment U T) :
    Segment U S := by
  refine ⟨fun _ h => ht.1 (hu.1 h), ?_⟩
  intro x hx z hz y hy hxy hyz
  exact hu.2 x hx z hz y (ht.2 _ (hu.1 hx) _ (hu.1 hz) _ hy hxy hyz) hxy hyz

theorem choose_segment {p k : ℕ} {S : Finset ℕ} (hp : p ∈ S) (hk : 0 < k) (hle : k ≤ S.card) :
    ∃ T : Finset ℕ, Segment T S ∧ p ∈ T ∧ T.card = k := by
  by_cases he : k = S.card
  · exact ⟨S, ⟨fun _ h => h, fun _ _ _ _ _ h _ _ => h⟩, hp, he.symm⟩
  obtain ⟨T, ht, hpt, hc⟩ := shrink hp (by omega)
  obtain ⟨U, hu, hpu, hc'⟩ := choose_segment hpt hk (by omega)
  exact ⟨U, ht.trans hu, hpu, hc'⟩
termination_by S.card
decreasing_by omega

def avg (T : Finset ℕ) (D : ℕ → ℕ) := (∑ p ∈ T, (D p : ℝ)) / T.card

def size (S : Finset ℕ) (D : ℕ → ℕ) := min S.card (S.sup D).sqrt

theorem segment_avg (S : Finset ℕ) (D : ℕ → ℕ) :
    ∃ T : Finset ℕ, Segment T S ∧ T.card = size S D ∧ (size S D : ℝ) ≤ avg T D := by
  by_cases hz : 0 < size S D
  · have hpos := (lt_min_iff.mp hz).1
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup S (Finset.card_pos.mp hpos) D
    obtain ⟨T, ht, hpt, hc⟩ := choose_segment hp hz (min_le_left _ _)
    refine ⟨T, ht, hc, ?_⟩
    rw [avg, hc, le_div_iff₀ (by positivity)]
    have hsq := Nat.le_sqrt.mp (show size S D ≤ (S.sup D).sqrt from min_le_right _ _)
    rw [he] at hsq
    refine le_trans (b := (D p : ℝ)) ?_ ?_
    · exact_mod_cast hsq
    · exact Finset.single_le_sum (f := fun i => (D i : ℝ)) (fun _ _ => by positivity) hpt
  · have he : size S D = 0 := by omega
    exact ⟨∅, ⟨Finset.empty_subset _, by simp⟩, by simp [he], by simp [avg, he]⟩


theorem divergence {S : ℕ → Finset ℕ} {A B : ℕ → ℝ} {s : NNReal} (hv : FullAdmissible S A B s)
    (hlim : Tendsto (fun X => empiricalLaw (S X) (realCount (A X) (B X))) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure)) :
    ∃ T : ℕ → Finset ℕ, (∀ X, Segment (T X) (S X)) ∧
      Tendsto (fun X => (T X).card) atTop atTop ∧
      Tendsto (fun X => avg (T X) (realCount (A X) (B X))) atTop atTop := by
  have hr : Blocks.Realizes S A B := by
    apply Blocks.realizes_of_convergence hv.positive_rate hlim
    intro k
    filter_upwards [hv.sample_grows.eventually_gt_atTop 0] with X h
    exact empirical_tail_zero (Finset.card_pos.mp h)
  let D := fun X => realCount (A X) (B X)
  have ht : Tendsto (fun X => size (S X) (D X)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hv.sample_grows.eventually_ge_atTop k, hr (k * k)] with X he h
    obtain ⟨p,hp,hk⟩ := h
    exact le_min he (Nat.le_sqrt.mpr (hk.trans (Finset.le_sup (f := D X) hp)))
  choose T hT hc ha using fun X => segment_avg (S X) (D X)
  refine ⟨T, hT, ht.congr (fun X => (hc X).symm), ?_⟩
  exact tendsto_atTop_mono ha (tendsto_natCast_atTop_atTop.comp ht)

/-- Two assertions about polynomial endpoints which cannot both hold. -/
theorem incompatible {s : NNReal} (hs : 0 < s) :
    let D := fun X => realCount (square X) (high s square X)
    ¬ (Tendsto (fun X => empiricalLaw (block X) (D X)) atTop
      (𝓝 (poissonMeasure s).toProbabilityMeasure) ∧
      ∀ T : ℕ → Finset ℕ, (∀ X, Segment (T X) (block X)) →
      Tendsto (fun X => (T X).card) atTop atTop →
      Tendsto (fun X => avg (T X) (D X)) atTop (𝓝 (s : ℝ))) := by
  rintro D ⟨hlim,hm⟩
  obtain ⟨T,hT,hg,hd⟩ := divergence (square_valid hs) hlim
  exact not_tendsto_nhds_of_tendsto_atTop hd _ (hm T hT hg)

end PrimeFactorWindows.Subblocks
