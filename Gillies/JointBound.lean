module

public import Gillies.Grouped

@[expose] public section

/-!
# Mass of a finite set of joint outcomes

For product weights on words over three symbols, Cauchy–Schwarz bounds the
mass of any family of words using its size and the one-coordinate sum of squares.
-/

namespace PrimeFactorWindows.Joint

noncomputable section

def mass {d : ℕ} (w : Fin 3 → ℝ) (v : Fin d → Fin 3) : ℝ := ∏ i, w (v i)

theorem mass_nonneg {d : ℕ} {w : Fin 3 → ℝ} (hw : ∀ a, 0 ≤ w a) (v : Fin d → Fin 3) :
    0 ≤ mass w v :=
  Finset.prod_nonneg fun i _ => hw (v i)

theorem sum_mass (d : ℕ) (w : Fin 3 → ℝ) :
    (∑ v : Fin d → Fin 3, mass w v) = (∑ a, w a) ^ d := by
  simpa only [mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin d => Fin 3) (fun _ a => w a)).symm

theorem mass_total (d : ℕ) {w : Fin 3 → ℝ} (hw : ∑ a, w a = 1) :
    (∑ v : Fin d → Fin 3, mass w v) = 1 := by
  rw [sum_mass, hw, one_pow]

theorem sum_mass_sq (d : ℕ) (w : Fin 3 → ℝ) :
    (∑ v : Fin d → Fin 3, mass w v ^ 2) = (∑ a, w a ^ 2) ^ d := by
  rw [← sum_mass d (fun a => w a ^ 2)]
  exact Finset.sum_congr rfl fun v _ => (Finset.prod_pow Finset.univ 2 (fun i => w (v i))).symm

theorem mass_sq_le {d : ℕ} (w : Fin 3 → ℝ) (S : Finset (Fin d → Fin 3)) :
    (∑ v ∈ S, mass w v) ^ 2 ≤ (S.card : ℝ) * (∑ a, w a ^ 2) ^ d := by
  calc
    _ ≤ (S.card : ℝ) * ∑ v ∈ S, mass w v ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (mass w)
    _ ≤ (S.card : ℝ) * ∑ v : Fin d → Fin 3, mass w v ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_mass_sq]

end
end PrimeFactorWindows.Joint
