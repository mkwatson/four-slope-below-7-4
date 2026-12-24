module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod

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
  sorry

/-- The resulting bound for the optimal exponent. -/
theorem c3c_upper_bound : C3c ≤ 4466 / 2553 := by
  sorry

end FourSlope
