module

public import KatzTao.Fivefold
public import KatzTao.OrderedGrowth

@[expose] public section
open Finset
open scoped Pointwise
namespace KatzTao.Integer

variable {A B : Finset ℤ}

/-- Keep the endpoint term after eliminating the fivefold sumset. -/
theorem fivefold_ordered (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card ^ 4 * ((A - B).card ^ 10 + (A + B).card ^ 10 * B.card ^ 5 * (A.card - 1)) ≤
      (A + B).card ^ 15 * B.card ^ 5 := by
  have h : A.card ^ 4 * ((5 • B).card + (A.card - 1)) ≤ (A + B).card ^ 5 := by
    rw [← Nat.add_sub_assoc (card_pos.mpr ha)]
    exact ordered_growth ha hb 4
  calc
    _ ≤ A.card ^ 4 * ((A + B).card ^ 10 * B.card ^ 5 * (5 • B).card +
        (A + B).card ^ 10 * B.card ^ 5 * (A.card - 1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (fivefold ha hb) _)
    _ = (A + B).card ^ 10 * B.card ^ 5 * (A.card ^ 4 * ((5 • B).card + (A.card - 1))) := by ring
    _ ≤ (A + B).card ^ 10 * B.card ^ 5 * (A + B).card ^ 5 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem fivefold_small (ha : A.Nonempty) (hb : B.Nonempty) {K : ℕ}
    (small : (A + B).card ≤ K * A.card) :
    (A - B).card ^ 10 ≤ K ^ 4 * (A + B).card ^ 11 * B.card ^ 5 := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (card_pos.mpr ha) 4)
  calc
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (fivefold_ordered ha hb)
    _ = (A + B).card ^ 4 * ((A + B).card ^ 11 * B.card ^ 5) := by ring
    _ ≤ (K * A.card) ^ 4 * ((A + B).card ^ 11 * B.card ^ 5) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 4)
    _ = _ := by ring

set_option exponentiation.threshold 2000 in
/-- A violation at 162/125 now requires |B| > |A+B|^(49/125). -/
theorem refined_window (ha : A.Nonempty) (hb : B.Nonempty) {K : ℕ}
    (small : (A + B).card ≤ K * A.card)
    (large : K ^ 125 * (A + B).card ^ 162 < (A - B).card ^ 125) :
    (A + B).card ^ 49 < B.card ^ 125 ∧ B.card ^ 125 < (A + B).card ^ 88 := by
  refine ⟨?_, (window ha hb small large).2⟩
  by_contra! h
  let S := (A + B).card
  let D := (A - B).card
  have hk : 1 ≤ K := by
    by_contra! h
    rw [show K = 0 by omega, zero_mul] at small
    exact (card_pos.mpr (ha.add hb)).not_ge small
  have main : D ^ 10 ≤ K ^ 4 * S ^ 11 * B.card ^ 5 := fivefold_small ha hb small
  have e : (D ^ 125) ^ 10 ≤ (K ^ 125 * S ^ 162) ^ 10 := by
    calc
      _ = (D ^ 10) ^ 125 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 125 10]
      _ ≤ (K ^ 4 * S ^ 11 * B.card ^ 5) ^ 125 := Nat.pow_le_pow_left main _
      _ = K ^ 500 * S ^ 1375 * (B.card ^ 125) ^ 5 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 5 125]
      _ ≤ K ^ 1250 * S ^ 1375 * (S ^ 49) ^ 5 := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by decide))) (Nat.pow_le_pow_left h _)
      _ = _ := by rw [mul_assoc, ← pow_mul, ← pow_add, mul_pow, ← pow_mul, ← pow_mul]
  exact (Nat.pow_lt_pow_left large (by decide : 10 ≠ 0)).not_ge e

end KatzTao.Integer
