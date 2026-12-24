module

public import KatzTao.Fixed.Direction
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

/-! A common large set for the two collision keys and the pair of sums. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G]

/-- A finite bipartite graph on two copies of the group. -/
abbrev Edges (G : Type) := Finset (G × G)

/-- A common first coordinate and two choices of second coordinate. -/
abbrev State (G : Type) := G × G × G

/-- The two sums at a state. -/
def sums (x : State G) : G × G := (x.1 + x.2.1, x.1 + x.2.2)

/-- Pair the second sloping projection with the first ordinate. -/
def left (x : State G) : G × G := (x.1 + 2 * x.2.2, x.2.1)

/-- Pair the first sloping projection with the second ordinate. -/
def right (x : State G) : G × G := (x.1 + 2 * x.2.1, x.2.2)

/-- Difference of the second and first ordinates. -/
def colour (x : State G) := x.2.2 - x.2.1

/-- Twice the second sum minus the first. -/
def enter (s : G × G) := 2 * s.2 - s.1

/-- Twice the first sum minus the second. -/
def leave (s : G × G) := 2 * s.1 - s.2

/-- Common abscissa plus twice the sum of the ordinates. -/
def level (x : State G) := x.1 + 2 * x.2.1 + 2 * x.2.2

/-- Both points of the state belong to the graph. -/
def Valid (E : Edges G) (x : State G) : Prop :=
  (x.1, x.2.1) ∈ E ∧ (x.1, x.2.2) ∈ E

/-- States obtained from pairs of edges with a common first coordinate. -/
def states (E : Edges G) : Finset (State G) :=
  ((E ×ˢ E).filter fun p => p.1.1 = p.2.1).image fun p => (p.1.1, p.1.2, p.2.2)

omit [CommRing G] in
lemma mem_states {E : Edges G} {x : State G} : x ∈ states E ↔ Valid E x := by
  rcases x with ⟨a, b, c⟩
  constructor
  · intro hx
    obtain ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, h, e⟩ := mem_image.mp hx
    simp only [mem_filter, mem_product, Prod.mk.injEq] at h e
    obtain ⟨⟨h₁, h₂⟩, rfl⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact mem_image.mpr ⟨((a, b), (a, c)), mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩, rfl⟩, rfl⟩

/-- Projection bounds and difference injectivity for the graph. -/
structure Graph (E : Edges G) (M : ℕ) : Prop where
  diff : Set.InjOn (fun e : G × G => e.1 - e.2) E
  x : (E.image Prod.fst).card ≤ M
  y : (E.image Prod.snd).card ≤ M
  s : (E.image (fun e => e.1 + e.2)).card ≤ M
  t : (E.image (fun e => e.1 + 2 * e.2)).card ≤ M

variable {E : Edges G} {M D : ℕ} {R : Finset (State G)}

/-- Cauchy–Schwarz at the first projection. -/
theorem state_count (g : Graph E M) : E.card ^ 2 ≤ M * (states E).card := by
  let A := E.image Prod.fst
  let row (a : G) := E.filter fun e => e.1 = a
  have he : E.card = ∑ a ∈ A, (row a).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) fun _ => mem_image_of_mem _
  have hs : (states E).card =
      ∑ a ∈ A, ((states E).filter fun x => x.1 = a).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst)
      fun x hx => mem_image.mpr ⟨_, (mem_states.mp hx).1, rfl⟩
  have h : ∑ a ∈ A, (row a).card ^ 2 ≤ (states E).card := by
    rw [hs]
    apply sum_le_sum
    intro a _
    rw [sq, ← card_product]
    apply card_le_card_of_injOn (fun p => (a, p.1.2, p.2.2))
    · rintro ⟨⟨b, c⟩, ⟨d, e⟩⟩ hp
      simp only [mem_coe, mem_product, row, mem_filter] at hp
      obtain ⟨⟨h₁, rfl⟩, h₂, rfl⟩ := hp
      exact mem_filter.mpr ⟨mem_states.mpr ⟨h₁, h₂⟩, rfl⟩
    · rintro ⟨⟨b, c⟩, ⟨d, e⟩⟩ hp ⟨⟨f, i⟩, ⟨j, k⟩⟩ hq eq
      simp only [mem_coe, mem_product, row, mem_filter, Prod.mk.injEq] at hp hq eq ⊢
      grind
  rw [he]
  have hc := sum_mul_sq_le_sq_mul_sq A (fun _ => 1) fun a => (row a).card
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at hc
  exact hc.trans (Nat.mul_le_mul g.x h)

private def cost (R : Finset (State G)) :=
  (R.image sums).card + (R.image left).card + (R.image right).card

private theorem cost_le (g : Graph E M) : cost (states E) ≤ 3 * M ^ 2 := by
  let S := E.image fun e => e.1 + e.2
  let T := E.image fun e => e.1 + 2 * e.2
  let Y := E.image Prod.snd
  have hs : ((states E).image sums).card ≤ M ^ 2 := by
    rw [sq]
    refine (card_le_card (t := S ×ˢ S) ?_).trans (by
      rw [card_product]
      exact Nat.mul_le_mul g.s g.s)
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_states.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, h₁, rfl⟩, mem_image.mpr ⟨_, h₂, rfl⟩⟩
  have hk : (T ×ˢ Y).card ≤ M ^ 2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul g.t g.y
  have hl : ((states E).image left).card ≤ M ^ 2 := by
    refine (card_le_card ?_).trans hk
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_states.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, h₂, rfl⟩, mem_image.mpr ⟨_, h₁, rfl⟩⟩
  have hr : ((states E).image right).card ≤ M ^ 2 := by
    refine (card_le_card ?_).trans hk
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_states.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, h₁, rfl⟩, mem_image.mpr ⟨_, h₂, rfl⟩⟩
  unfold cost
  omega

/-- Each nonempty fibre of the reading has cardinality at least `D`. -/
def Thick (R : Finset (State G)) (f : State G → G × G) (D : ℕ) : Prop :=
  ∀ y ∈ R.image f, D ≤ (R.filter fun x => f x = y).card

/-- A family of states with the stipulated density and fibre bounds. -/
structure Dense (E : Edges G) (R : Finset (State G)) (D : ℕ) : Prop where
  sub : R ⊆ states E
  /-- Reference density. -/
  σ : Thick R sums D
  /-- Left fibre threshold. -/
  l : Thick R left D
  /-- Right fibre threshold. -/
  r : Thick R right D

/-- Discard thin classes, charging each lost key once in its own copy.
Maximizing the remaining edge count minus the cost implements all peelings. -/
theorem dense_inside (g : Graph E M) {U : Finset (State G)} (hu : U ⊆ states E) (D : ℕ) :
    ∃ R ⊆ U, Dense E R D ∧ U.card ≤ R.card + 3 * M ^ 2 * D := by
  classical
  let F (t : Finset (State G)) : ℤ := (t.card : ℤ) - (cost t : ℤ) * D
  obtain ⟨r, hr, hmax⟩ := exists_max_image U.powerset F
    ⟨U, mem_powerset_self _⟩
  have hsub := mem_powerset.mp hr
  have thick (f : State G → G × G) (hf : f = sums ∨ f = left ∨ f = right) :
      Thick r f D := by
    intro y hy
    let t := r.filter fun x => f x ≠ y
    have hs : t ⊆ r := filter_subset _ _
    have hm (a : State G → G × G) := card_le_card (image_mono (f := a) hs)
    have hd : (t.image f).card < (r.image f).card := by
      refine card_lt_card ⟨image_mono f hs, ?_⟩
      intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hy)
      exact (mem_filter.mp hx).2 rfl
    have hc : cost t + 1 ≤ cost r := by
      have h₁ := hm sums
      have h₂ := hm left
      have h₃ := hm right
      unfold cost
      rcases hf with rfl | rfl | rfl <;> omega
    have hi := Nat.mul_le_mul_right D hc
    rw [add_mul, one_mul] at hi
    have hsize : (r.filter fun x => f x = y).card + t.card = r.card :=
      card_filter_add_card_filter_not _
    have ht := hmax t (mem_powerset.mpr (hs.trans hsub))
    unfold F at ht
    have hi' : (cost t : ℤ) * D + D ≤ (cost r : ℤ) * D := by exact_mod_cast hi
    omega
  refine ⟨r, hsub, ⟨hsub.trans hu, thick _ (.inl rfl), thick _ (.inr (.inl rfl)),
    thick _ (.inr (.inr rfl))⟩, ?_⟩
  have h₁ := hmax U (mem_powerset_self _)
  unfold F at h₁
  have h₂ := Nat.mul_le_mul_right D (cost_le g)
  have h₃ : (cost (states E) : ℤ) * D ≤ ((3 * M ^ 2 * D : ℕ) : ℤ) := by exact_mod_cast h₂
  have h₄ : 0 ≤ (cost r : ℤ) * D := by positivity
  have hc : cost U ≤ cost (states E) :=
    Nat.add_le_add (Nat.add_le_add (card_le_card (image_mono _ hu))
      (card_le_card (image_mono _ hu))) (card_le_card (image_mono _ hu))
  have h₅ : (cost U : ℤ) * D ≤ (cost (states E) : ℤ) * D := by
    exact_mod_cast Nat.mul_le_mul_right D hc
  omega

theorem exists_dense (g : Graph E M) (D : ℕ) :
    ∃ R, Dense E R D ∧ E.card ^ 2 ≤ M * (R.card + 3 * M ^ 2 * D) := by
  obtain ⟨r, _, c, h⟩ := dense_inside g (Finset.Subset.refl _) D
  exact ⟨r, c, (state_count g).trans (Nat.mul_le_mul_left M h)⟩

/-- Interchange the two ordinates of a state. -/
def flip (x : State G) : State G := (x.1, x.2.2, x.2.1)

/-- A subfamily of states satisfying the pruning bounds. -/
structure Core (E : Edges G) (R : Finset (State G)) (D : ℕ) : Prop extends Dense E R D where
  symm : ∀ x ∈ R, flip x ∈ R

omit [CommRing G] in
private lemma thicken {f g : State G → G × G} (k : G × G → G × G)
    (h : ∀ x, f (flip x) = k (g x)) (a : Thick R f D) (b : Thick R g D) :
    Thick (R ∪ R.image flip) f D := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rcases mem_union.mp hx with hx | hx
  · exact (a _ (mem_image_of_mem _ hx)).trans
      (card_le_card (filter_subset_filter _ subset_union_left))
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    refine (b _ (mem_image_of_mem _ hz)).trans (card_le_card_of_injOn flip ?_ ?_)
    · intro t ht
      obtain ⟨hr, he⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hr), by rw [h, h, he]⟩
    · exact fun _ _ _ _ he => congrArg flip he

theorem core_inside (g : Graph E M) {U : Finset (State G)} (hu : U ⊆ states E)
    (hf : ∀ x ∈ U, flip x ∈ U) (D : ℕ) :
    ∃ R ⊆ U, Core E R D ∧ U.card ≤ R.card + 3 * M ^ 2 * D := by
  obtain ⟨r, hr, c, h⟩ := dense_inside g hu D
  have hsub : r ∪ r.image flip ⊆ U := union_subset hr (image_subset_iff.mpr
    (fun x hx => hf _ (hr hx)))
  refine ⟨r ∪ r.image flip, hsub, ⟨⟨hsub.trans hu, thicken Prod.swap (fun _ => rfl) c.σ c.σ,
    thicken id (fun _ => rfl) c.l c.r, thicken id (fun _ => rfl) c.r c.l⟩, ?_⟩,
    h.trans (Nat.add_le_add_right (card_le_card subset_union_left) _)⟩
  · intro x hx
    rcases mem_union.mp hx with h₁ | h₂
    · exact mem_union_right _ (mem_image_of_mem _ h₁)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h₂
    exact mem_union_left _ ht

theorem exists_core (g : Graph E M) (D : ℕ) :
    ∃ R, Core E R D ∧ E.card ^ 2 ≤ M * (R.card + 3 * M ^ 2 * D) := by
  obtain ⟨r, _, c, h⟩ := core_inside g (Finset.Subset.refl _) (by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_states.mp hx
    exact mem_states.mpr ⟨hb, ha⟩) D
  exact ⟨r, c, (state_count g).trans (Nat.mul_le_mul_left M h)⟩

end KatzTao.Fixed.Walk
