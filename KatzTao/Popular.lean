module

public import KatzTao.Core

/-! Popular half-differences and a counting lemma for rare shifts. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {k w : ℕ}

lemma sum_lower {I J : Type} [DecidableEq J] {A : Finset I} {B : Finset J}
    (f : I → J) (hm : ∀ a ∈ A, f a ∈ B)
    (h : ∀ b ∈ B, w ≤ k * (A.filter fun a => f a = b).card) :
    B.card * w ≤ k * A.card := by
  rw [card_eq_sum_card_fiberwise (f := f) hm, mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma sum_upper {I J : Type} [DecidableEq J] {A : Finset I} {B : Finset J}
    (f : I → J) (hm : ∀ a ∈ A, f a ∈ B)
    (h : ∀ b ∈ B, k * (A.filter fun a => f a = b).card ≤ w) :
    k * A.card ≤ B.card * w := by
  rw [card_eq_sum_card_fiberwise (f := f) hm, mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

/-- Origins whose translate by minus twice the shift stays in the set. -/
def starts (P : Line) (z : ℝ) := P.filter fun a => a - 2 * z ∈ P

/-- At least a 1/k fraction of the points can be shifted by -2z inside P. -/
def popular (P : Line) (k : ℕ) :=
  ((P ×ˢ P).image fun p => (p.1 - p.2) / 2).filter
    fun z => P.card ≤ k * (starts P z).card

variable {P Z Y A : Line} {a z : ℝ}

lemma mem_starts : a ∈ starts P z ↔ a ∈ P ∧ a - 2 * z ∈ P := mem_filter

lemma mem_pop (hp : 0 < P.card) :
    z ∈ popular P k ↔ P.card ≤ k * (starts P z).card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hx : 0 < (starts P z).card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hx
  obtain ⟨h₁, h₂⟩ := mem_starts.mp hx
  exact mem_image.mpr ⟨(x, x - 2 * z), mem_product.mpr ⟨h₁, h₂⟩, by dsimp; ring⟩

lemma pop_pos (hp : 0 < P.card) (hk : 1 ≤ k) : 0 < (popular P k).card := by
  refine card_pos.mpr ⟨0, (mem_pop hp).mpr ?_⟩
  simpa [starts] using Nat.mul_le_mul_right P.card hk

/-- Pairs of an origin and a shift with both endpoints in the set. -/
def links (P Z : Line) := (P ×ˢ Z).filter fun e => e.1 - 2 * e.2 ∈ P

lemma mem_links {e : Point} :
    e ∈ links P Z ↔ e.1 ∈ P ∧ e.2 ∈ Z ∧ e.1 - 2 * e.2 ∈ P := by
  simp [links, and_assoc]

lemma links_sum (P Z : Line) :
    (links P Z).card = ∑ z ∈ Z, (starts P z).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun e he => (mem_links.mp he).2.1 : ∀ e ∈ links P Z, e.2 ∈ Z)]
  apply sum_congr rfl
  intro z hz
  apply card_bij' (fun e _ => e.1) (fun a _ => (a, z))
  · intro e he
    obtain ⟨hm, rfl⟩ := mem_filter.mp he
    exact mem_starts.mpr ⟨(mem_links.mp hm).1, (mem_links.mp hm).2.2⟩
  · intro e he
    exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intro a _
    rfl
  · intro a ha
    exact mem_filter.mpr ⟨mem_links.mpr ⟨(mem_starts.mp ha).1, hz, (mem_starts.mp ha).2⟩, rfl⟩

lemma links_lower (P : Line) (k : ℕ) :
    P.card * (popular P k).card ≤ k * (links P (popular P k)).card := by
  rw [links_sum, mul_sum, mul_comm P.card, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

lemma pop_bound (hp : 0 < P.card) (k : ℕ) :
    (popular P k).card ≤ k * P.card := by
  have h : (links P (popular P k)).card ≤ (P ×ˢ P).card := by
    apply card_le_card_of_injOn (fun e => (e.1, e.1 - 2 * e.2))
    · intro e he
      exact mem_product.mpr ⟨(mem_links.mp he).1, (mem_links.mp he).2.2⟩
    · intro e he f hf eq
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
      exact Prod.ext h₁ (by linarith)
  rw [card_product] at h
  apply Nat.le_of_mul_le_mul_left _ hp
  exact (links_lower P k).trans ((Nat.mul_le_mul_left k h).trans (by rw [mul_left_comm]))

/-- Links starting in the specified subset. -/
def fromSet (P A Z : Line) := (links P Z).filter fun e => e.1 ∈ A

/-- Popular shifts retained after restriction to the subset. -/
def localPop (P A : Line) (k : ℕ) :=
  (popular P k).filter fun z => P.card ≤ k * ((starts P z).filter fun a => a ∈ A).card

/-- With the parameters fixed, a rare shift admits few starting points. -/
lemma rare_count {I J : Type} [DecidableEq J] {T : Finset I} {B : Finset J}
    (hp : 0 < P.card) (key : I → J) (start shift : I → ℝ)
    (hm : ∀ p ∈ T, key p ∈ B)
    (hs : ∀ p ∈ T, start p ∈ A ∧ start p ∈ P ∧ start p - 2 * shift p ∈ P)
    (hf : ∀ p ∈ T, ∀ t ∈ T, key p = key t → shift p = shift t ∧ (start p = start t → p = t)) :
    k * (T.filter fun p => shift p ∉ localPop P A k).card ≤ B.card * P.card := by
  let C := T.filter fun p => shift p ∉ localPop P A k
  refine sum_upper key (fun _ h => hm _ (mem_filter.mp h).1) ?_
  intro b _
  by_cases h : (C.filter fun p => key p = b).Nonempty
  · obtain ⟨p, hp'⟩ := h
    obtain ⟨h₁, rfl⟩ := mem_filter.mp hp'
    obtain ⟨h₂, h₃⟩ := mem_filter.mp h₁
    let U := (starts P (shift p)).filter fun a => a ∈ A
    have hu : k * U.card ≤ P.card := by
      by_contra! he
      exact h₃ (mem_filter.mpr ⟨(mem_pop hp).mpr
        (he.le.trans (Nat.mul_le_mul_left k (card_le_card (filter_subset _ _)))), he.le⟩)
    refine (Nat.mul_le_mul_left k ?_).trans hu
    apply card_le_card_of_injOn start
    · intro t ht
      obtain ⟨ht, he⟩ := mem_filter.mp ht
      have h := (mem_filter.mp ht).1
      obtain ⟨ha, hb, hc⟩ := hs t h
      rw [(hf _ h _ h₂ he).1] at hc
      exact mem_filter.mpr ⟨mem_starts.mpr ⟨hb, hc⟩, ha⟩
    · intro t ht u hu
      obtain ⟨ha, hb⟩ := mem_filter.mp ht
      obtain ⟨hc, hd⟩ := mem_filter.mp hu
      exact (hf t (mem_filter.mp ha).1 u (mem_filter.mp hc).1 (hb.trans hd.symm)).2
  change k * (C.filter fun p => key p = b).card ≤ _
  simp [not_nonempty_iff_eq_empty.mp h]

end

end KatzTao.Mid
