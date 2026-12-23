module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

public section

set_option exponentiation.threshold 6000

/-- For a finite set of real pairs, let $D$ count differences and $M$ be the
largest of the four image sizes for $x,y,x+y,x+2y$. Then $D^{2945} \le M^{5152}$.
The constant is one, and the empty set is allowed. -/
theorem KatzTao.four_slope_bound (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 2945 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2*p.2)).card)) ^ 5152 := by
  sorry
