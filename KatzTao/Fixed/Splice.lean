module

public import KatzTao.Fixed.Projection

/-! An integer-coefficient sum-difference bound by splicing rectangles.
The two copies of the same colour subtract twice from the starting coordinate. -/
@[expose] public section

namespace KatzTao.Fixed.Splice
open Finset
open KatzTao.Fixed.Walk

variable {I J : Type} [DecidableEq J]

/-- Ordered pairs of elements with equal keys. -/
def twins (F : Finset I) (k : I → J) :=
  (F ×ˢ F).filter fun p => k p.1 = k p.2

lemma mem_twins {F : Finset I} {k : I → J} {p : I × I} :
    p ∈ twins F k ↔ p.1 ∈ F ∧ p.2 ∈ F ∧ k p.1 = k p.2 := by
  simp [twins, and_assoc]

theorem twins_bound (F : Finset I) (k : I → J) (U : Finset J)
    (h : ∀ i ∈ F, k i ∈ U) :
    F.card ^ 2 ≤ U.card * (twins F k).card := by
  let A (j : J) := F.filter fun i => k i = j
  have hm : ∀ p ∈ twins F k, k p.1 ∈ U := fun p hp => h _ (mem_twins.mp hp).1
  have hsum : (twins F k).card = ∑ j ∈ U, (A j).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : I × I => k p.1) hm]
    apply sum_congr rfl
    intro j _
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_twins, A, mem_product]
    grind
  rw [hsum, card_eq_sum_card_fiberwise (f := k) h]
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) fun j => (A j).card
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using hc

/-- A point in the real plane. -/
abbrev Point := ℝ × ℝ

/-- An ordered pair of points. -/
abbrev Box := Point × Point

noncomputable section

/-- Pairs of points in the graph satisfying the splice condition. -/
def boxes (E : Edges ℝ) := (E ×ˢ E).filter fun p =>
  (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E

lemma mem_boxes {E : Edges ℝ} {p : Box} :
    p ∈ boxes E ↔ p.1 ∈ E ∧ p.2 ∈ E ∧
      (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E := by
  simp [boxes, and_assoc]

theorem boxes_bound (E : Edges ℝ) :
    E.card ^ 4 ≤ (E.image Prod.fst).card ^ 2 * (E.image Prod.snd).card ^ 2 *
      (boxes E).card := by
  let P := twins E Prod.fst
  let k (p : Box) := (p.1.2, p.2.2)
  let T := E.image Prod.snd
  have lo : E.card ^ 2 ≤ (E.image Prod.fst).card * P.card :=
    twins_bound E Prod.fst _ (fun _ h => mem_image_of_mem _ h)
  have mid := twins_bound P k (T ×ˢ T) (by
    intro p hp
    obtain ⟨h₁, h₂, _⟩ := mem_twins.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, h₁, rfl⟩, mem_image.mpr ⟨_, h₂, rfl⟩⟩)
  have up : (twins P k).card ≤ (boxes E).card := by
    apply card_le_card_of_injOn (fun p => (p.1.1, p.2.2))
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨e, f⟩, ⟨g, i⟩⟩⟩ hp
      simp only [mem_coe, P, k, mem_twins, Prod.mk.injEq, mem_boxes] at hp ⊢
      grind only
    · intro p hp q hq he
      simp only [mem_coe, P, k, mem_twins, Prod.mk.injEq] at hp hq he
      exact Prod.ext (Prod.ext he.1 (Prod.ext (by grind only) (by grind only)))
        (Prod.ext (Prod.ext (by grind only) (by grind only)) he.2)
  rw [card_product, ← sq] at mid
  calc
    E.card ^ 4 = (E.card ^ 2) ^ 2 := by ring
    _ ≤ ((E.image Prod.fst).card * P.card) ^ 2 := Nat.pow_le_pow_left lo _
    _ = (E.image Prod.fst).card ^ 2 * P.card ^ 2 := by rw [mul_pow]
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (mid.trans (Nat.mul_le_mul_left _ up))

/-- Ordinate minus abscissa. -/
def shade (p : Point) := p.2 - p.1

/-- Three times the abscissa minus twice the ordinate. -/
def target (p : Point) := 3 * p.1 - 2 * p.2

/-- Coordinates used to identify matching configurations. -/
def tag (p : Box) := (p.1, shade p.2)

/-- Pairs of boxes with a common tag. -/
def forks (E : Edges ℝ) := twins (boxes E) tag

/-- Two boxes meeting at the central point. -/
abbrev Fork := Box × Box

/-- The first outer point of the fork. -/
def base (p : Fork) := p.1.2

/-- The second outer point of the fork. -/
def tip (p : Fork) := p.2.2

/-- The point shared by both boxes. -/
def centre (p : Fork) := p.1.1

lemma fork_data {E : Edges ℝ} {p : Fork} (hp : p ∈ forks E) :
    (centre p, base p) ∈ boxes E ∧ (centre p, tip p) ∈ boxes E ∧
    shade (base p) = shade (tip p) := by
  obtain ⟨h₁, h₂, he⟩ := mem_twins.mp hp
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
  refine ⟨h₁, ?_, e₂⟩
  unfold centre tip
  rw [e₁]
  exact h₂

lemma fork_ext {E : Edges ℝ} {p q : Fork} (hp : p ∈ forks E) (hq : q ∈ forks E)
    (hc : centre p = centre q) (hb : base p = base q) (ht : tip p = tip q) : p = q := by
  have h₁ := (Prod.mk.inj (mem_twins.mp hp).2.2).1
  have h₂ := (Prod.mk.inj (mem_twins.mp hq).2.2).1
  exact Prod.ext (Prod.ext hc hb) (Prod.ext (h₁.symm.trans (hc.trans h₂)) ht)

/-- Three successive differences along an ordered triple of points. -/
def steps (a b c : Point) := (b.2 - a.1, shade b, c.2 - b.1)

/-- Step data from the base to the tip. -/
def fwd (p : Fork) := steps (base p) (centre p) (tip p)

/-- Step data from the tip to the base. -/
def back (p : Fork) := steps (tip p) (centre p) (base p)

/-- Alternating sum of the three steps. -/
def dist3 (r : ℝ × ℝ × ℝ) := r.1 - r.2.1 + r.2.2

lemma steps_dist (a b c : Point) :
    c.1 = a.1 + dist3 (steps a b c) - shade c := by
  unfold dist3 steps shade
  dsimp
  ring

lemma steps_inj {a b c u v w : Point} (ha : a = u)
    (he : steps a b c = steps u v w) (hc : shade c = shade w) :
    b = v ∧ c = w := by
  simp only [steps, shade, Prod.mk.injEq] at he hc
  subst u
  exact ⟨Prod.ext (by linarith) (by linarith), Prod.ext (by linarith) (by linarith)⟩

lemma steps_mem {E : Edges ℝ} {a b c : Point}
    (ha : (b, a) ∈ boxes E) (hc : (b, c) ∈ boxes E) :
    steps a b c ∈ E.image shade ×ˢ (E.image shade ×ˢ E.image shade) := by
  obtain ⟨h, _, _, h₁⟩ := mem_boxes.mp ha
  have h₂ := (mem_boxes.mp hc).2.2.1
  exact mem_product.mpr ⟨mem_image.mpr ⟨_, h₁, rfl⟩,
    mem_product.mpr ⟨mem_image_of_mem _ h, mem_image.mpr ⟨_, h₂, rfl⟩⟩⟩

/-- Record the tip coordinate and the step data of both forks. -/
def record (p : Fork × Fork) := ((tip p.2).1, back p.1, fwd p.2)

lemma recover {E : Edges ℝ} {p : Fork × Fork} (hp : p ∈ twins (forks E) base) :
    target (tip p.1) = (record p).1 - dist3 (record p).2.1 - dist3 (record p).2.2 := by
  obtain ⟨h₁, h₂, he⟩ := mem_twins.mp hp
  have e₁ := (fork_data h₁).2.2
  have e₂ := (fork_data h₂).2.2
  have u := steps_dist (tip p.1) (centre p.1) (base p.1)
  have v := steps_dist (base p.2) (centre p.2) (tip p.2)
  rw [← he] at e₂ v
  change target (tip p.1) = (tip p.2).1 - dist3 (back p.1) - dist3 (fwd p.2)
  unfold back fwd
  rw [← he]
  unfold target
  unfold shade at e₁ e₂ u v
  linarith

theorem record_inj {E : Edges ℝ} (hi : Set.InjOn target E) :
    Set.InjOn record (twins (forks E) base : Set (Fork × Fork)) := by
  intro p hp q hq he
  have eq := (recover hp).trans (by rw [he, ← recover hq])
  obtain ⟨hp₁, hp₂, ep⟩ := mem_twins.mp hp
  obtain ⟨hq₁, hq₂, eq'⟩ := mem_twins.mp hq
  obtain ⟨_, h₁, a⟩ := fork_data hp₁
  obtain ⟨_, h₂, b⟩ := fork_data hq₁
  have et := hi (mem_boxes.mp h₁).2.1 (mem_boxes.mp h₂).2.1 eq
  obtain ⟨_, he⟩ := Prod.mk.inj he
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
  have hs := a.trans ((congrArg shade et).trans b.symm)
  obtain ⟨ec, eb⟩ := steps_inj et e₁ hs
  have ed := ep.symm.trans (eb.trans eq')
  have hs' := (fork_data hp₂).2.2.symm.trans
    ((congrArg shade ed).trans (fork_data hq₂).2.2)
  obtain ⟨ec', et'⟩ := steps_inj ed e₂ hs'
  exact Prod.ext (fork_ext hp₁ hq₁ ec eb et) (fork_ext hp₂ hq₂ ec' ed et')

theorem spliced_bound (E : Edges ℝ) (hi : Set.InjOn target E) :
    E.card ^ 13 ≤ (E.image Prod.fst).card ^ 9 * (E.image Prod.snd).card ^ 8 *
      (E.image shade).card ^ 8 := by
  let A := E.image Prod.fst
  let B := E.image Prod.snd
  let C := E.image shade
  let U := C ×ˢ (C ×ˢ C)
  have h₁ := twins_bound (boxes E) tag (E ×ˢ C) (by
    intro p hp
    obtain ⟨hu, hv, _⟩ := mem_boxes.mp hp
    exact mem_product.mpr ⟨hu, mem_image_of_mem _ hv⟩)
  rw [card_product] at h₁
  have h₂ := twins_bound (forks E) base E (by
    intro p hp
    exact (mem_boxes.mp (fork_data hp).1).2.1)
  have h₃ : (twins (forks E) base).card ≤ (A ×ˢ (U ×ˢ U)).card := by
    refine card_le_card_of_injOn record ?_ (record_inj hi)
    intro p hp
    obtain ⟨h, h', _⟩ := mem_twins.mp hp
    obtain ⟨ha, hb, _⟩ := fork_data h
    obtain ⟨hc, hd, _⟩ := fork_data h'
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_boxes.mp hd).2.1,
      mem_product.mpr ⟨steps_mem hb ha, steps_mem hc hd⟩⟩
  have h₄ : (boxes E).card ^ 4 ≤ E.card ^ 3 * A.card * C.card ^ 8 := calc
    _ = ((boxes E).card ^ 2) ^ 2 := by ring
    _ ≤ (E.card * C.card * (forks E).card) ^ 2 := Nat.pow_le_pow_left h₁ _
    _ = (E.card * C.card) ^ 2 * (forks E).card ^ 2 := mul_pow ..
    _ ≤ (E.card * C.card) ^ 2 * (E.card * (A ×ˢ (U ×ˢ U)).card) :=
      Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_left _ h₃))
    _ = _ := by simp only [U, card_product]; ring
  by_cases hz : E.card = 0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hz) 3)
  change E.card ^ 3 * E.card ^ 13 ≤ E.card ^ 3 * (A.card ^ 9 * B.card ^ 8 * C.card ^ 8)
  calc
    _ = (E.card ^ 4) ^ 4 := by ring
    _ ≤ (A.card ^ 2 * B.card ^ 2 * (boxes E).card) ^ 4 := Nat.pow_le_pow_left (boxes_bound E) _
    _ = (A.card ^ 2 * B.card ^ 2) ^ 4 * (boxes E).card ^ 4 := mul_pow ..
    _ ≤ (A.card ^ 2 * B.card ^ 2) ^ 4 * (E.card ^ 3 * A.card * C.card ^ 8) :=
        Nat.mul_le_mul_left _ h₄
    _ = _ := by ring

end

end KatzTao.Fixed.Splice
