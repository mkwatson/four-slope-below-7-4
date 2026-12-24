module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Two deletions in the sum box of an integer rectangle. -/

@[expose] public section

open Finset
open scoped Pointwise
namespace KatzTao.Integer

variable {A B C : Finset ℤ}

/-- At the first shift keep every pair. At each later shift keep the
rightmost representative of every difference. -/
private lemma inside (hC : C.Nonempty) (A B : Finset ℤ) :
    A.card * B.card + (A - B).card * (C.card - 1) ≤
    (((A + C) ×ˢ (B + C)).filter fun p => p.1 - p.2 ∈ A - B).card := by
  let u := C.min' hC
  have um : u ∈ C := min'_mem _ hC
  let F (d : ℤ) := B.filter fun b => d + b ∈ A
  have ne (d) (hd : d ∈ A - B) : (F d).Nonempty := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    exact ⟨b, mem_filter.mpr ⟨hb, by simpa⟩⟩
  let r (d : ℤ) := if h : d ∈ A - B then (F d).max' (ne d h) else 0
  have last (d) (hd : d ∈ A - B) :
      r d ∈ B ∧ d + r d ∈ A ∧ ∀ b ∈ B, d + b ∈ A → b ≤ r d := by
    simp only [r, dite_eq_left hd]
    have p := mem_filter.mp (show (F d).max' (ne d hd) ∈ F d from max'_mem _ _)
    exact ⟨p.1, p.2, fun b hb e => le_max' _ _ (mem_filter.mpr ⟨hb, e⟩)⟩
  let f (p : ℤ × ℤ) := (p.1 + u, p.2 + u)
  let g (p : ℤ × ℤ) := (p.1 + r p.1 + p.2, r p.1 + p.2)
  let L := (A ×ˢ B).image f
  let R := ((A - B) ×ˢ C.erase u).image g
  have lc : L.card = A.card * B.card := by
    unfold L
    rw [card_image_of_injOn, card_product]
    intro i _ j _ e
    simpa [f, Prod.ext_iff] using e
  have rc : R.card = (A - B).card * (C.card - 1) := by
    unfold R
    rw [card_image_of_injOn, card_product, card_erase_of_mem um]
    rintro ⟨d, c⟩ _ ⟨e, b⟩ _ eq
    simp only [g, Prod.mk.injEq] at eq
    have he : d = e := by omega
    subst e
    exact Prod.ext rfl (by dsimp; omega)
  have separate : Disjoint L R := by
    apply disjoint_left.mpr
    intro p hl hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hl
    obtain ⟨⟨d, c⟩, hdc, eq⟩ := mem_image.mp hr
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hd, hc⟩ := mem_product.mp hdc
    obtain ⟨nc, mc⟩ := mem_erase.mp hc
    have cu : u ≤ c := min'_le _ _ mc
    simp only [g, f, Prod.mk.injEq] at eq
    have e : d + b = a := by omega
    have lt := (last d hd).2.2 b hb (by rwa [e])
    change c ≠ u at nc
    omega
  rw [← lc, ← rc, ← card_union_of_disjoint separate]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    refine mem_filter.mpr ⟨mem_product.mpr ⟨add_mem_add ha um, add_mem_add hb um⟩, ?_⟩
    simpa [f] using sub_mem_sub ha hb
  obtain ⟨⟨d, c⟩, hdc, rfl⟩ := mem_image.mp h
  obtain ⟨hd, hc⟩ := mem_product.mp hdc
  have hc' := (mem_erase.mp hc).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨add_mem_add (last d hd).2.1 hc',
    add_mem_add (last d hd).1 hc'⟩, by simpa [g] using hd⟩

/-- Unequal shifts of opposite endpoints put the difference strictly
outside the whole original difference interval. -/
private lemma outside (ha : A.Nonempty) (hb : B.Nonempty) (C : Finset ℤ) :
    C.card * (C.card - 1) ≤
    (((A + C) ×ˢ (B + C)).filter fun p => p.1 - p.2 ∉ A - B).card := by
  let u := A.min' ha
  let v := A.max' ha
  let w := B.min' hb
  let z := B.max' hb
  let code (p : ℤ × ℤ) := if p.1 < p.2 then (u + p.1, z + p.2) else (v + p.1, w + p.2)
  have uv : u ≤ v := min'_le A v (max'_mem A ha)
  have wz : w ≤ z := min'_le B z (max'_mem B hb)
  rw [Nat.mul_sub_one, ← offDiag_card]
  apply card_le_card_of_injOn code
  · intro p hp
    obtain ⟨a, b, n⟩ := mem_offDiag.mp hp
    refine mem_filter.mpr ⟨?_, ?_⟩
    · unfold code
      split
      · exact mem_product.mpr ⟨add_mem_add (min'_mem _ ha) a, add_mem_add (max'_mem _ hb) b⟩
      · exact mem_product.mpr ⟨add_mem_add (max'_mem _ ha) a, add_mem_add (min'_mem _ hb) b⟩
    intro e
    obtain ⟨x, hx, y, hy, t⟩ := mem_sub.mp e
    have a₁ : u ≤ x := min'_le _ _ hx
    have a₂ : x ≤ v := le_max' _ _ hx
    have b₁ : w ≤ y := min'_le _ _ hy
    have b₂ : y ≤ z := le_max' _ _ hy
    unfold code at t
    split at t <;> dsimp at t <;> omega
  · intro p hp r hr e
    have x := (mem_offDiag.mp hp).2.2
    have y := (mem_offDiag.mp hr).2.2
    unfold code at e
    split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;>
      apply Prod.ext <;> omega

/-- Ordered triangle inequality with arbitrary auxiliary summand. -/
theorem triangle (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty) :
    A.card * B.card + ((A - B).card + C.card) * (C.card - 1) ≤ (A + C).card * (B + C).card := by
  rw [add_mul, ← add_assoc, ← card_product (A + C) (B + C)]
  exact (Nat.add_le_add (inside hc A B) (outside ha hb C)).trans
    (card_filter_add_card_filter_not (s := (A + C) ×ˢ (B + C)) (fun p => p.1 - p.2 ∈ A - B)).le

/-- The two-set specialization, after eliminating B+B. -/
theorem small_sum (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card * (A.card * B.card + ((A - B).card + B.card) * (B.card - 1)) ≤ (A + B).card ^ 3 := by
  have add : A.card * (B + B).card ≤ (A + B).card ^ 2 := by
    have e := pluennecke_ruzsa_inequality_nsmul_add ha B 2
    rw [two_nsmul] at e
    have hp : (0 : ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr ha
    have h : (A.card : ℚ≥0) * (B + B).card ≤ ((A + B).card : ℚ≥0) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left e hp.le).trans ?_
      exact le_of_eq (by field_simp)
    exact_mod_cast h
  refine (Nat.mul_le_mul_left _ (triangle ha hb hb)).trans ?_
  rw [mul_left_comm, pow_succ']
  exact Nat.mul_le_mul_left _ add

private lemma crude (A B : Finset ℤ) : (A - B).card ≤ A.card * B.card := by
  rw [← card_product]
  refine (card_le_card (t := (A ×ˢ B).image fun p => p.1 - p.2) ?_).trans card_image_le
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- A necessary middle range for a violation of the exponent 1.296
with constant K in the small-sum problem. -/
theorem window (ha : A.Nonempty) (hb : B.Nonempty) {K : ℕ}
    (small : (A + B).card ≤ K * A.card)
    (large : K ^ 125 * (A + B).card ^ 162 < (A - B).card ^ 125) :
    (A + B).card ^ 37 < B.card ^ 125 ∧ B.card ^ 125 < (A + B).card ^ 88 := by
  let S := (A + B).card
  let D := (A - B).card
  have hl : K ^ 125 * S ^ 162 < D ^ 125 := large
  have a : A.card ≤ S := by
    obtain ⟨b, hb⟩ := hb
    apply card_le_card_of_injOn (fun x => x + b)
    · exact fun _ hx => add_mem_add hx hb
    · exact fun _ _ _ _ h => add_right_cancel h
  have ht : D ≤ A.card * B.card := crude A B
  have hK : 1 ≤ K := by
    by_contra! e
    have z : K = 0 := by omega
    rw [z, zero_mul] at small
    have := card_pos.mpr ha
    omega
  constructor
  · by_contra! e
    have up : D ^ 125 ≤ (S * B.card) ^ 125 :=
      Nat.pow_le_pow_left (ht.trans (Nat.mul_le_mul_right _ a)) _
    rw [mul_pow] at up
    apply hl.not_ge
    calc
      _ ≤ S ^ 125 * S ^ 37 := up.trans (Nat.mul_le_mul_left _ e)
      _ = S ^ 162 := by rw [← pow_add]
      _ ≤ K ^ 125 * S ^ 162 := Nat.le_mul_of_pos_left _ (pow_pos hK _)
  · by_contra! e
    have main : D * B.card ≤ K * S ^ 2 := by
      apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ha)
      calc
        _ = A.card * (D + D * (B.card - 1)) := by
          have h := card_pos.mpr hb
          rw [add_comm D _, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
        _ ≤ A.card * (A.card * B.card + (D + B.card) * (B.card - 1)) := Nat.mul_le_mul_left _
          (Nat.add_le_add ht (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        _ ≤ S ^ 3 := small_sum ha hb
        _ = S * S ^ 2 := by ring
        _ ≤ K * A.card * S ^ 2 := Nat.mul_le_mul_right _ small
        _ = _ := by ring
    have up := Nat.pow_le_pow_left main 125
    rw [mul_pow, mul_pow, ← pow_mul] at up
    have bound : D ^ 125 * S ^ 88 ≤ K ^ 125 * S ^ 162 * S ^ 88 := by
      rw [mul_assoc, ← pow_add]
      exact (Nat.mul_le_mul_left _ e).trans up
    exact hl.not_ge (Nat.le_of_mul_le_mul_right bound (pow_pos ((card_pos.mpr ha).trans_le a) _))

theorem comparison : 162 * 20486493787 < 125 * 26554427158 ∧
    162 * 718201668337333 < 125 * 936403336675455 := by decide

private lemma interval_add (a b : ℕ) :
    (Icc (0 : ℤ) a + Icc (0 : ℤ) b).card = a + b + 1 := by
  have e : Icc (0 : ℤ) a + Icc (0 : ℤ) b = Icc (0 : ℤ) ((a : ℤ) + b) := by
    ext x
    rw [mem_add, mem_Icc]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [mem_Icc] at hy hz
      omega
    · intro h
      exact ⟨min x a, mem_Icc.mpr (by omega), x - min x a, mem_Icc.mpr (by omega), by omega⟩
  rw [e, Int.card_Icc]
  omega

private lemma interval_sub (a b : ℕ) :
    (Icc (0 : ℤ) a - Icc (0 : ℤ) b).card = a + b + 1 := by
  have e : Icc (0 : ℤ) a - Icc (0 : ℤ) b = Icc (-(b : ℤ)) (a : ℤ) := by
    ext x
    rw [mem_sub, mem_Icc]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [mem_Icc] at hy hz
      omega
    · intro h
      exact ⟨max x 0, mem_Icc.mpr (by omega), max x 0 - x, mem_Icc.mpr (by omega), by omega⟩
  rw [e, Int.card_Icc]
  omega

/-- Equality for intervals of every triple of positive sizes. -/
theorem sharp (a b c : ℕ) :
    let A := Icc (0 : ℤ) a
    let B := Icc (0 : ℤ) b
    let C := Icc (0 : ℤ) c
    A.card * B.card + ((A - B).card + C.card) * (C.card - 1) = (A + C).card * (B + C).card := by
  dsimp only
  rw [interval_add, interval_add, interval_sub]
  have e (k : ℕ) : (Icc (0 : ℤ) k).card = k + 1 := by rw [Int.card_Icc]; omega
  rw [e, e, e, Nat.add_sub_cancel]
  ring

end KatzTao.Integer
