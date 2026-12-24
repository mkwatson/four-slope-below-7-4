module

public import KatzTao.Fixed.Blocks

/-! Decoding a full ordered track up to a single translation. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G] {M D k : ℕ}
variable {E : Edges G} {R : Finset (State G)} {l r : Trail G}

/-- Tracks realized by blocks of the given length. -/
def tracks (R : Finset (State G)) (k : ℕ) := (blocks R k).image track

omit [DecidableEq G] in
private theorem head_track (l : Trail G) :
    (track l).headD (0, 0) = sums (start l) := by
  cases l <;> simp [track, start, sums]

/-- The first sum pair of an extension must lie in a small set determined
by its tail. This counts labels without assuming independence. -/
theorem tracks_step (g : Graph E M) (c : Core E R D) (k : ℕ) :
    D * (tracks R (k + 1)).card ≤ M * (tracks R k).card := by
  let W (s : Track G) := (tracks R (k + 1)).filter fun a => a.tail = s
  have h (s : Track G) : D * (W s).card ≤ M := by
    let u := enter (s.headD (0, 0))
    refine le_trans (Nat.mul_le_mul_left D (card_le_card_of_injOn
      (fun a => a.headD (0, 0)) ?_ ?_)) (options_bound g c u)
    · intro a ha
      obtain ⟨hm, he⟩ := mem_filter.mp ha
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
      obtain ⟨x, hx, t, _, e, _, rfl⟩ := mem_next.mp hl
      change track t = s at he
      have hlink := (link e).1
      exact mem_filter.mpr ⟨mem_image_of_mem sums hx, by
        change leave (sums x) = enter (s.headD (0, 0))
        rw [← he, head_track, hlink]⟩
    · intro a ha b hb heq
      obtain ⟨hm, he⟩ := mem_filter.mp ha
      obtain ⟨hn, hf⟩ := mem_filter.mp hb
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hn
      obtain ⟨x, _, t, _, _, _, rfl⟩ := mem_next.mp hl
      obtain ⟨y, _, t', _, _, _, rfl⟩ := mem_next.mp hr
      exact congrArg₂ List.cons heq (he.trans hf.symm)
  have ht : (tracks R (k + 1)).card = ∑ s ∈ tracks R k, (W s).card := by
    apply card_eq_sum_card_fiberwise (f := List.tail)
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, t, ht, _, _, rfl⟩ := mem_next.mp hl
    exact mem_image_of_mem track ht
  rw [ht, mul_sum]
  exact (sum_le_sum (fun s _ => h s)).trans (by simp [mul_comm])

theorem track_count (g : Graph E M) (c : Core E R D) (k : ℕ) :
    D ^ k * (tracks R k).card ≤ M ^ (k + 2) := by
  induction k with
  | zero =>
    let S := E.image fun e => e.1 + e.2
    rw [pow_zero, one_mul, zero_add, sq]
    refine (card_le_card (t := (S ×ˢ S).image fun s => [s]) ?_).trans
      (card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul g.s g.s))
    intro a ha
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ha
    obtain ⟨x, hx, rfl⟩ := mem_zero.mp hl
    obtain ⟨h₁, h₂⟩ := mem_states.mp (c.sub hx)
    exact mem_image.mpr ⟨sums x, mem_product.mpr ⟨mem_image.mpr ⟨_, h₁, rfl⟩,
      mem_image.mpr ⟨_, h₂, rfl⟩⟩, rfl⟩
  | succ k ih =>
    rw [pow_succ, mul_assoc, show k + 1 + 2 = k + 2 + 1 by omega, pow_succ M]
    exact (Nat.mul_le_mul_left _ (tracks_step g c k)).trans
      (by rw [mul_left_comm, mul_comm M]; exact Nat.mul_le_mul_right M ih)

/-- Translate a state while preserving its two sums. -/
def move (h : G) (x : State G) : State G := (x.1 - h, x.2.1 + h, x.2.2 + h)

omit [DecidableEq G] in
private theorem step_move {x y : State G} {h : G} (es : sums x = sums y)
    (eh : x.2.1 + h = y.2.1) : move h x = y ∧ x.2.2 + h = y.2.2 := by
  have h₁ := congrArg Prod.fst es
  have h₂ := congrArg Prod.snd es
  simp only [sums] at h₁ h₂
  have hb : x.2.2 + h = y.2.2 := by linear_combination h₂ - h₁ + eh
  exact ⟨Prod.ext (by dsimp [move]; linear_combination h₁ - eh) (Prod.ext eh hb), hb⟩

/-- Equality of the ordered sum pairs leaves precisely one possible shift
between two realisations, the same at every state. -/
theorem common_shift (hl : l ∈ blocks R k) (hr : r ∈ blocks R k) (he : track l = track r)
    {h : G} (hh : (start l).2.1 + h = (start r).2.1) :
    l.map (move h) = r := by
  induction k generalizing l r with
  | zero =>
    obtain ⟨x, _, rfl⟩ := mem_zero.mp hl
    obtain ⟨y, _, rfl⟩ := mem_zero.mp hr
    have hs : sums x = sums y := (List.cons.inj he).1
    exact congrArg (fun z => [z]) (step_move hs hh).1
  | succ k ih =>
    obtain ⟨x, _, t, ht, e, _, rfl⟩ := mem_next.mp hl
    obtain ⟨y, _, u, hu, f, _, rfl⟩ := mem_next.mp hr
    obtain ⟨hs, he'⟩ := List.cons.inj he
    obtain ⟨hx, hb⟩ := step_move (x := x) (y := y) hs hh
    have hh' : (start t).2.1 + h = (start u).2.1 := by
      rw [← (link e).2.2, ← (link f).2.2, hb]
    exact congrArg₂ List.cons hx (ih ht hu he' hh')

/-- Blocks with the specified track. -/
def lifts (R : Finset (State G)) (k : ℕ) (s : Track G) :=
  (blocks R k).filter fun l => track l = s

/-- The projection to the first state has no collisions within one track. -/
theorem lift_cap (g : Graph E M) (c : Core E R D) (k : ℕ) (s : Track G) :
    D * (lifts R k s).card ≤ M := by
  refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn start ?_ ?_)).trans
    (sum_fibre_bound g c (s.headD (0, 0)))
  · intro l hl
    obtain ⟨hm, he⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨(shape hm).1, by rw [← he, head_track]⟩
  · intro l hl r hr he
    obtain ⟨hm, h₁⟩ := mem_filter.mp hl
    obtain ⟨hn, h₂⟩ := mem_filter.mp hr
    have eq := common_shift hm hn (h₁.trans h₂.symm) (h := 0) (by rw [he, add_zero])
    have hz : move (0 : G) = id := by funext x; simp [move]
    simpa [hz] using eq

end KatzTao.Fixed.Walk
