module

public import KatzTao.Growth
public import KatzTao.Tensor

/-! Combine the mixed count with the original projections and remove polynomial losses. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {E : Plane} {M : ℕ}

lemma rich_part (g : Graph E M) (hm : 0 < M) :
    ∃ A : Plane, Graph A M ∧ Rich A M ∧ E.card ≤ 2 * A.card := by
  let n := E.card / (2 * M)
  let A := E.filter fun e => n < (E.filter fun f => f.2 = e.2).card
  have ha : A ⊆ E := filter_subset ..
  have lo : (E \ A).card ≤ n * M :=
    thin_bound E Prod.snd n (E.image Prod.snd) (fun _ he => mem_image_of_mem _ he) g.y
  have h (f : Point → ℝ) := card_le_card (image_mono f ha)
  refine ⟨A, ⟨g.diff.mono (fun _ hx => ha hx), (h _).trans g.x, (h _).trans g.y,
    (h _).trans g.s, (h _).trans g.t⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have hd := (mem_filter.mp he).2
    have hs : E.filter (fun f => f.2 = e.2) ⊆ A.filter (fun f => f.2 = e.2) := by
      intro f hf
      obtain ⟨hh, eq⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh, by rwa [eq]⟩, eq⟩
    have hu := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * M)).mp
      (lt_of_lt_of_le hd (card_le_card hs))
    rw [mul_comm] at hu
    exact (card_le_card ha).trans hu.le
  · have hn : n * (2 * M) ≤ E.card := Nat.div_mul_le_self ..
    nlinarith only [lo, hn, card_sdiff_add_card_eq_card ha]

set_option exponentiation.threshold 5000

theorem reduction {m : ℕ} (g : Graph E M) (hm : 0 < M) (hl : M ≤ E.card) (hr : Rich E M)
    (hm' : 0 < m) (hsize : (32 * M ^ 5) ^ 4 < 2 ^ m) :
    ∃ K : ℕ, K * E.card ^ 4 ≤ 131072 * M ^ 7 ∧
      E.card ^ 10 ≤ 2 ^ 28 * m ^ 30 * K ^ 609 * M ^ 17 := by
  obtain ⟨P, F, q, H, hq, sys, h₂, hhigh, hK⟩ := setup g hm hl
  let K := 64 * q
  have hn := hm.trans_le hl
  have hs : P.card ≤ 32 * M ^ 5 := (Nat.le_mul_of_pos_right _ (pow_pos hn _)).trans h₂
  have hw := combined sys hq rfl g hm hl (Finset.Subset.refl _) hr hm'
    (lt_of_le_of_lt (Nat.pow_le_pow_left hs 4) hsize)
  refine ⟨K, hK, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M ^ 4 * E.card ^ 4 by positivity)
  calc
      _ = (M ^ 4 * E.card ^ 8) * E.card ^ 6 := by ring
      _ ≤ (M ^ 4 * E.card ^ 8) * (K ^ 609 * m ^ 30 * M * P.card ^ 4 * H ^ 4) :=
          Nat.mul_le_mul_left _ hw
      _ = K ^ 609 * m ^ 30 * M * (P.card * E.card ^ 2) ^ 4 * (H * M) ^ 4 := by ring
      _ ≤ K ^ 609 * m ^ 30 * M * (32 * M ^ 5) ^ 4 * (4 * E.card) ^ 4 := by gcongr
      _ = _ := by ring

/-- Apply the constant-removal lemma twice to absorb polynomial losses. -/
lemma remove_polynomial {A B C d : ℕ}
    (h : ∀ n : ℕ, A ^ (n + 1) ≤ C * (n + 1) ^ d * B ^ (n + 1)) : A ≤ B := by
  apply remove_constant (C := 2 ^ d)
  intro n
  apply remove_constant (C := C * (n + 1) ^ d)
  intro m
  have ht := h ((n + 1) * m + n)
  rw [add_assoc, ← Nat.mul_succ, pow_mul, pow_mul B] at ht
  calc
    _ ≤ C * ((n + 1) * (m + 1)) ^ d * (B ^ (n + 1)) ^ (m + 1) := ht
    _ ≤ C * ((n + 1) * 2 ^ (m + 1)) ^ d * (B ^ (n + 1)) ^ (m + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := m + 1)).le) d))
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (m + 1) d,
        pow_mul]; simp only [mul_assoc]

lemma eliminate {L K a b : ℕ} (h₁ : K * L ^ 4 ≤ a * M ^ 7) (h₂ : L ^ 10 ≤ b * K ^ 609 * M ^ 17) :
    L ^ 2446 ≤ (b * a ^ 609) * M ^ 4280 := by
  calc
    _ = L ^ 10 * (L ^ 4) ^ 609 := by rw [← pow_mul, ← pow_add]
    _ ≤ b * K ^ 609 * M ^ 17 * (L ^ 4) ^ 609 := Nat.mul_le_mul_right _ h₂
    _ = b * M ^ 17 * (K * L ^ 4) ^ 609 := by rw [mul_pow]; ac_rfl
    _ ≤ b * M ^ 17 * (a * M ^ 7) ^ 609 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = _ := by
      rw [mul_pow, ← pow_mul, show M ^ 4280 = M ^ 17 * M ^ (7 * 609) by rw [← pow_add]]
      ac_rfl

theorem graph_bound (g : Graph E M) : E.card ^ 1223 ≤ M ^ 2140 := by
  by_cases hm : M = 0
  · have h := Nat.eq_zero_of_le_zero (g.x.trans hm.le)
    have he := image_eq_empty.mp (card_eq_zero.mp h)
    simp [he]
  have h₀ := Nat.pos_of_ne_zero hm
  let u := 21 + 20 * M
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul]
  change E.card ^ 2446 ≤ M ^ 4280
  apply remove_polynomial (C := 2 ^ 2446 * (2 ^ 28 * u ^ 30 * 131072 ^ 609)) (d := 30)
  intro n
  let m := u * (n + 1)
  have hu : 0 < u := by unfold u; positivity
  have hm' : 0 < m := Nat.mul_pos hu (Nat.succ_pos _)
  have hsize : (32 * (M ^ (n + 1)) ^ 5) ^ 4 < 2 ^ m := by
    calc
      _ ≤ (2 ^ 5 * ((2 ^ M) ^ (n + 1)) ^ 5) ^ 4 := Nat.pow_le_pow_left
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le _) _)) _
      _ = 2 ^ ((5 + M * (n + 1) * 5) * 4) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul,
          mul_assoc M]
      _ < _ := by
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        unfold m u
        nlinarith
  obtain ⟨U, h, hU⟩ := power_graph g n
  have hp : 0 < M ^ (n + 1) := pow_pos h₀ _
  obtain ⟨A, gA, hr, hA⟩ := rich_part h hp
  have bound : A.card ^ 2446 ≤ (2 ^ 28 * m ^ 30 * 131072 ^ 609) * (M ^ (n + 1)) ^ 4280 := by
    by_cases hl : M ^ (n + 1) ≤ A.card
    · obtain ⟨K, h₁, h₂⟩ := reduction gA hp hl hr hm' hsize
      exact eliminate h₁ h₂
    exact (Nat.pow_le_pow_left (le_of_not_ge hl) _).trans
      ((Nat.pow_le_pow_right hp (show 2446 ≤ 4280 by decide)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [← pow_mul, ← pow_mul M, Nat.mul_comm 2446, Nat.mul_comm 4280, pow_mul, pow_mul, ← hU]
  calc
    _ ≤ (2 * A.card) ^ 2446 := Nat.pow_le_pow_left hA _
    _ = 2 ^ 2446 * A.card ^ 2446 := mul_pow ..
    _ ≤ 2 ^ 2446 * ((2 ^ 28 * m ^ 30 * 131072 ^ 609) * (M ^ (n + 1)) ^ 4280) :=
        Nat.mul_le_mul_left _ bound
    _ = _ := by
      have rearrange (a b c d e f : ℕ) :
          a * ((b * (c * d) * e) * f) = a * (b * c * e) * d * f := by ac_rfl
      unfold m
      rw [mul_pow]
      exact rearrange ..

/-- The four input projections are x, y, x+y, x+2y. The output is x-y. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 1223 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 2140 := by
  change (diffs E).card ^ 1223 ≤ (scale E) ^ 2140
  obtain ⟨F, _, g, h⟩ := transversal E
  rw [← h]
  exact graph_bound g

theorem strict_gain : 4 * 2140 + 1 = 7 * 1223 := by decide

end

end KatzTao.Mid
