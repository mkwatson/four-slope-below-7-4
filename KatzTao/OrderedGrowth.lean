module

public import KatzTao.Integer
public import Mathlib.Data.Finset.Powerset

/-! Keep the ordered boundary of the minimizing translate set in
Plünnecke's inequality. -/

@[expose] public section

open Finset
open scoped Pointwise
namespace KatzTao.Integer

variable {A B : Finset ℤ}

private lemma boundary (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  have r := triangle ha (singleton_nonempty (0 : ℤ)) hb
  change A.card * (0 : Finset ℤ).card + ((A - 0).card + B.card) * (B.card - 1) ≤
      (A + B).card * (0 + B).card at r
  simp only [sub_zero, zero_add, Finset.card_zero, mul_one] at r
  have b := card_pos.mpr hb
  apply Nat.le_of_mul_le_mul_right _ b
  have e : (A.card + B.card - 1) * B.card =
      A.card + (A.card + B.card) * (B.card - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [hm]
    simp only [Nat.succ_eq_add_one, ← add_assoc, Nat.add_sub_cancel]
    ring
  rw [e]
  exact r

private lemma grow {R : Finset ℤ} (hr : R.Nonempty)
    (h : ∀ U ⊆ R, (R + B).card * U.card ≤ (U + B).card * R.card) (n : ℕ) :
    ((R + n • B).card : ℚ≥0) ≤ ((R + B).card / (R.card : ℚ≥0)) ^ n * R.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (0 : ℚ≥0) < R.card := by exact_mod_cast card_pos.mpr hr
    refine le_of_mul_le_mul_right ?_ p
    calc
      _ = (((n • B + R + B).card : ℚ≥0) * R.card) := by
        rw [succ_nsmul, add_comm (n • B) R, add_assoc]
      _ ≤ (R + B).card * ((n • B + R).card : ℚ≥0) := by
        exact_mod_cast pluennecke_petridis_inequality_add (n • B) h
      _ ≤ (R + B).card * (((R + B).card / (R.card : ℚ≥0)) ^ n * R.card) := by
        rw [add_comm (n • B) R]
        exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; field_simp

/-- The endpoint correction works for every positive number of summands. -/
theorem ordered_growth (ha : A.Nonempty) (hb : B.Nonempty) (n : ℕ) :
    A.card ^ n * (((n + 1) • B).card + A.card - 1) ≤ (A + B).card ^ (n + 1) := by
  have a : A ∈ A.powerset.erase ∅ :=
    mem_erase_of_ne_of_mem ha.ne_empty (mem_powerset_self _)
  obtain ⟨R, hr, m⟩ := exists_min_image (A.powerset.erase ∅)
    (fun U => ((U + B).card : ℚ≥0) / U.card) ⟨A, a⟩
  rw [mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hr
  have hp : (0 : ℚ≥0) < R.card := by exact_mod_cast card_pos.mpr hr.1
  have split (U) (hu : U ⊆ R) : (R + B).card * U.card ≤ (U + B).card * R.card := by
    rcases U.eq_empty_or_nonempty with rfl | hu'
    · simp
    have up : (0 : ℚ≥0) < U.card := by exact_mod_cast card_pos.mpr hu'
    exact_mod_cast (div_le_div_iff₀ hp up).mp (m _ <|
      mem_erase_of_ne_of_mem hu'.ne_empty <| mem_powerset.mpr (hu.trans hr.2))
  have ap : (0 : ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr ha
  have q := (grow hr.1 split (n + 1)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (m _ a) (n + 1)) (by positivity))
  have upper : (R + (n + 1) • B).card * A.card ^ (n + 1) ≤ (A + B).card ^ (n + 1) * R.card := by
    have h : ((R + (n + 1) • B).card : ℚ≥0) * (A.card : ℚ≥0) ^ (n + 1) ≤
        ((A + B).card : ℚ≥0) ^ (n + 1) * R.card := by
      refine (mul_le_mul_of_nonneg_right q (by positivity : (0 : ℚ≥0) ≤
          (A.card : ℚ≥0) ^ (n + 1))).trans ?_
      rw [div_pow]
      exact le_of_eq (by field_simp)
    exact_mod_cast h
  have ne : ((n + 1) • B).Nonempty := hb.nsmul
  have low := boundary hr.1 ne
  let j := ((n + 1) • B).card - 1
  rw [Nat.add_sub_assoc (card_pos.mpr ne)] at low
  have low' : R.card + j ≤ (R + (n + 1) • B).card := low
  rw [Nat.add_comm _ A.card, Nat.add_sub_assoc (card_pos.mpr ne)]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hr.1)
  calc
    _ = (R.card * A.card + j * R.card) * A.card ^ n := by unfold j; ring
    _ ≤ (R.card * A.card + j * A.card) * A.card ^ n := by gcongr; exact hr.2
    _ = (R.card + j) * A.card ^ (n + 1) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ low').trans upper

/-- A strict finite form of the normalized single-set inequality (3d). -/
theorem normalized (ha : A.Nonempty) :
    A.card * ((A + A).card + A.card - 1) ≤ (A - A).card ^ 2 := by
  have h := ordered_growth (A := A) (B := -A) ha ha.neg 1
  rw [pow_one, show 1 + 1 = 2 from rfl, two_nsmul, ← neg_add, card_neg, ← sub_eq_add_neg] at h
  exact h

private lemma diagonal (A : Finset ℤ) :
    (A - A).card + A.card ≤ A.card ^ 2 + 1 := by
  let P := (A ×ˢ A).filter fun p => p.1 ≠ p.2
  have inc : A - A ⊆ insert 0 (P.image fun p => p.1 - p.2) := by
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
    by_cases e : x = y
    · simp [e]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(x, y), mem_filter.mpr
        ⟨mem_product.mpr ⟨hx, hy⟩, e⟩, rfl⟩)
  have r := (card_le_card inc).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    (show (P.image fun p => p.1 - p.2).card ≤ P.card from card_image_le) 1))
  have t : P.card + A.card ≤ A.card ^ 2 := by
    have h : A.card ≤ ((A ×ˢ A).filter fun p => ¬ p.1 ≠ p.2).card := by
      apply card_le_card_of_injOn (fun x => (x, x))
      · exact fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, fun g => g rfl⟩
      · exact fun _ _ _ _ e => (Prod.mk.inj e).1
    refine (Nat.add_le_add_left h _).trans ?_
    unfold P
    rw [card_filter_add_card_filter_not, card_product, sq]
  omega

/-- Freiman-Pigaev with a lower order term (3e). -/
theorem unnormalized (h : 1 < A.card) :
    (A - A).card ^ 2 * ((A - A).card + 3 * A.card) ≤ (A + A).card ^ 4 := by
  have ha := card_pos.mp (show 0 < A.card by omega)
  have t := triangle ha ha ha
  have d := diagonal A
  have x : (A - A).card * (A.card + 1) ≤ (A + A).card ^ 2 := by
    rw [sq]
    refine le_trans ?_ t
    have e : (A - A).card * A.card = (A - A).card * (A.card - 1) + (A - A).card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have f : A.card * A.card = A.card * (A.card - 1) + A.card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [mul_add, mul_one, add_mul _ A.card (A.card - 1), e]
    rw [sq] at d
    omega
  have y : (A - A).card + 3 * A.card ≤ (A.card + 1) ^ 2 := by nlinarith only [d]
  calc
    _ ≤ (A - A).card ^ 2 * (A.card + 1) ^ 2 := Nat.mul_le_mul_left _ y
    _ = ((A - A).card * (A.card + 1)) ^ 2 := (mul_pow ..).symm
    _ ≤ ((A + A).card ^ 2) ^ 2 := Nat.pow_le_pow_left x _
    _ = _ := by rw [← pow_mul]

end KatzTao.Integer
