module

public import KatzTao.Fixed.Labels

/-! Paths of overlapping collisions, with fresh colours up to sign. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G] {M D k B : ℕ}
variable {E : Edges G} {R : Finset (State G)}

/-- A list of successive states. -/
abbrev Trail (G : Type) := List (State G)

/-- The sequence of pairs of sums along a trail. -/
abbrev Track (G : Type) := List (G × G)

/-- Values excluded by the states of a trail. -/
def banned : Trail G → Finset G
  | [] => {0}
  | x :: l => insert (colour x) (insert (-colour x) (banned l))

lemma banned_card (l : Trail G) : (banned l).card ≤ 2 * l.length + 1 := by
  induction l with
  | nil => simp [banned]
  | cons x l ih =>
    rw [banned, List.length_cons]
    have h := card_insert_le (-colour x) (banned l)
    exact (card_insert_le _ _).trans (by omega)

/-- Initial state, with the zero state as default for an empty trail. -/
def start (l : Trail G) := l.headD (0, 0, 0)

/-- Read the pair of sums at each step of a trail. -/
def track (l : Trail G) := l.map sums

/-- The integer parameter is the number of joins. The list has k+1 states
and k+2 ordinate positions. The last state in list order may be a loop. -/
def blocks (R : Finset (State G)) : ℕ → Finset (Trail G)
  | 0 => R.image fun x => [x]
  | k + 1 => ((R ×ˢ blocks R k).filter fun p =>
      right p.1 = left (start p.2) ∧ colour p.1 ∉ banned p.2).image fun p => p.1 :: p.2

lemma mem_zero {l : Trail G} : l ∈ blocks R 0 ↔ ∃ x ∈ R, l = [x] := by
  rw [blocks, mem_image]
  simp [eq_comm]

lemma mem_next {l : Trail G} :
    l ∈ blocks R (k + 1) ↔ ∃ x ∈ R, ∃ t ∈ blocks R k,
      right x = left (start t) ∧ colour x ∉ banned t ∧ l = x :: t := by
  rw [blocks, mem_image]
  constructor
  · rintro ⟨⟨x, t⟩, h, rfl⟩
    obtain ⟨h, e, c⟩ := mem_filter.mp h
    exact ⟨x, (mem_product.mp h).1, t, (mem_product.mp h).2, e, c, rfl⟩
  · rintro ⟨x, hx, t, ht, e, c, rfl⟩
    exact ⟨(x, t), mem_filter.mpr ⟨mem_product.mpr ⟨hx, ht⟩, e, c⟩, rfl⟩

lemma shape {l : Trail G} (hl : l ∈ blocks R k) :
    start l ∈ R ∧ l.length = k + 1 := by
  induction k generalizing l with
  | zero =>
    obtain ⟨x, hx, rfl⟩ := mem_zero.mp hl
    exact ⟨hx, rfl⟩
  | succ k ih =>
    obtain ⟨x, hx, t, ht, _, _, rfl⟩ := mem_next.mp hl
    exact ⟨hx, by simp [(ih ht).2]⟩

/-- At a fixed key the next colour identifies the state. -/
lemma extensions (c : Core E R D) {t : Trail G} (ht : t ∈ blocks R k)
    (hb : B + 2 * (k + 1) + 1 ≤ D) :
    B ≤ ((blocks R (k + 1)).filter fun l => l.tail = t).card := by
  let u := left (start t)
  let W := R.filter fun x => right x = u
  have hW : D ≤ W.card := by
    have hu : u ∈ R.image right := by
      exact mem_image.mpr ⟨_, c.symm _ (shape ht).1, rfl⟩
    exact c.r u hu
  have hbad : (W.filter fun x => colour x ∈ banned t).card ≤ 2 * (k + 1) + 1 := by
    rw [← (shape ht).2]
    refine (card_le_card_of_injOn colour ?_ ?_).trans (banned_card t)
    · exact fun x hx => (mem_filter.mp hx).2
    · intro x hx y hy he
      have ex := (mem_filter.mp (mem_filter.mp hx).1).2
      have ey := (mem_filter.mp (mem_filter.mp hy).1).2
      exact edge_inj (ex.trans ey.symm) he
  have hc := card_filter_add_card_filter_not (s := W) (fun x => colour x ∈ banned t)
  have hgood : B ≤ (W.filter fun x => colour x ∉ banned t).card := by omega
  refine hgood.trans (card_le_card_of_injOn (fun x => x :: t) ?_ ?_)
  · intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    obtain ⟨hr, he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_next.mpr ⟨x, hr, t, ht, he, e, rfl⟩, rfl⟩
  · exact fun _ _ _ _ he => (List.cons.inj he).1

theorem block_count (c : Core E R D) (hb : B + 2 * k + 1 ≤ D) :
    R.card * B ^ k ≤ (blocks R k).card := by
  induction k with
  | zero =>
    rw [blocks, card_image_of_injective _ (by intro a b; simp), pow_zero, mul_one]
  | succ k ih =>
    have h := mul_card_image_le_card_of_maps_to (s := blocks R (k + 1))
      (t := blocks R k) (f := List.tail)
      (by intro l hl; obtain ⟨x, _, t, ht, _, _, rfl⟩ := mem_next.mp hl; exact ht)
      B (fun _ ht => extensions c ht hb)
    rw [pow_succ, ← mul_assoc, mul_comm _ B]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans h

end KatzTao.Fixed.Walk
