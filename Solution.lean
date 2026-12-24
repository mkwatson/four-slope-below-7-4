module

public import KatzTao.Double

@[expose] public section

open Finset

namespace FourSlope

set_option exponentiation.threshold 4500

/-- The four-slope sum-difference constant in entry 3c of Tao's table. -/
noncomputable def C3c : ℝ :=
  sInf {r : ℝ | ∀ (A B : Finset ℝ) (G : Finset (ℝ × ℝ)), G ⊆ A ×ˢ B →
    ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
      ((max (max A.card B.card) (max (G.image (fun p => p.1 + p.2)).card
        (G.image (fun p => p.1 + 2 * p.2)).card) : ℕ) : ℝ) ^ r}

/-- The weighted inequality and its consequence for the largest projection. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    let X := (E.image Prod.fst).card
    let Y := (E.image Prod.snd).card
    let S := (E.image (fun p => p.1 + p.2)).card
    let T := (E.image (fun p => p.1 + 2 * p.2)).card
    let D := (E.image (fun p => p.1 - p.2)).card
    let M := max (max X Y) (max S T)
    D ^ 2553 ≤ X ^ 1298 * Y ^ 1255 * S ^ 1271 * T ^ 642 ∧
      X ^ 1298 * Y ^ 1255 * S ^ 1271 * T ^ 642 ≤ M ^ 4466 := by
  intro X Y S T D M
  refine ⟨KatzTao.Double.weighted_four E, ?_⟩
  have hx : X ≤ M := le_max_left X Y |>.trans (le_max_left _ _)
  have hy : Y ≤ M := le_max_right X Y |>.trans (le_max_left _ _)
  have hs : S ≤ M := le_max_left S T |>.trans (le_max_right _ _)
  have ht : T ≤ M := le_max_right S T |>.trans (le_max_right _ _)
  calc
    _ ≤ M ^ 1298 * M ^ 1255 * M ^ 1271 * M ^ 642 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx _)
        (Nat.pow_le_pow_left hy _)) (Nat.pow_le_pow_left hs _)) (Nat.pow_le_pow_left ht _)
    _ = M ^ 4466 := by rw [← pow_add, ← pow_add, ← pow_add]

/-- The resulting bound for the optimal exponent. -/
theorem c3c_upper_bound : C3c ≤ 4466 / 2553 := by
  apply csInf_le
  · -- A single edge with an unused vertex forces every admissible exponent to be nonnegative.
    refine ⟨0, fun r hr => ?_⟩
    have h := hr {0, 1} {0} {(0, 0)} (by simp)
    norm_num at h
    exact le_of_not_gt fun hn => (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hn).not_ge h
  · intro A B G hG
    have ha : G.image Prod.fst ⊆ A := image_subset_iff.mpr fun _ h => (mem_product.mp (hG h)).1
    have hb : G.image Prod.snd ⊆ B := image_subset_iff.mpr fun _ h => (mem_product.mp (hG h)).2
    have h := (four_slope G).1.trans (four_slope G).2
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (max_le_max (max_le_max (card_le_card ha) (card_le_card hb)) le_rfl))
      (by norm_num))
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2553 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity),
      show (4466 : ℝ) / 2553 * (2553 : ℕ) = (4466 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h

end FourSlope
