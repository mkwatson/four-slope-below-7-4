module

public import KatzTao.Reduction

/-! Products over the reals and removal of a uniform constant. The argument uses natural powers
throughout. -/
@[expose] public section

namespace KatzTao.Mid
open Finset
noncomputable section
variable {E F : Plane} {M N : ℕ}

/-- Coordinatewise linear combination of two points. -/
def combine (c : ℝ) (p : Box) : Point := (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)

lemma separate (g : Graph E M) (h : Graph F N) :
    ∃ c : ℝ, Set.InjOn (fun p => delta (combine c p)) (E ×ˢ F : Finset Box) := by
  let U := E ×ˢ F
  let ratio (r : Box × Box) :=
    (delta r.2.1 - delta r.1.1) / (delta r.1.2 - delta r.2.2)
  let B := insert 0 ((U ×ˢ U).image ratio)
  obtain ⟨m, _, hm⟩ := exists_max_image B id ⟨0, mem_insert_self _ _⟩
  refine ⟨m + 1, ?_⟩
  intro p hp r hr he
  have eq : (m + 1) * (delta p.2 - delta r.2) = delta r.1 - delta p.1 := by
    simp only [delta, combine] at he ⊢
    linarith
  have h₂ : delta p.2 = delta r.2 := by
    by_contra hh
    have ht : m + 1 = ratio (p, r) := (eq_div_iff (sub_ne_zero.mpr hh)).mpr eq
    have hB : ratio (p, r) ∈ B := mem_insert_of_mem (mem_image_of_mem _
      (mem_product.mpr ⟨hp, hr⟩))
    have hle : ratio (p, r) ≤ m := hm _ hB
    linarith
  have h₁ : delta p.1 = delta r.1 := by rw [h₂, sub_self, mul_zero] at eq; linarith
  exact Prod.ext (g.diff (mem_product.mp hp).1 (mem_product.mp hr).1 h₁)
    (h.diff (mem_product.mp hp).2 (mem_product.mp hr).2 h₂)

lemma product_graph (g : Graph E M) (h : Graph F N) :
    ∃ U : Plane, Graph U (M * N) ∧ U.card = E.card * F.card := by
  obtain ⟨c, hc⟩ := separate g h
  let U := (E ×ˢ F).image (combine c)
  have hin : Set.InjOn (combine c) (E ×ˢ F : Finset Box) := fun _ hp _ hr he =>
    hc hp hr (congrArg delta he)
  have bound (f : Point → ℝ) (hf : ∀ p, f (combine c p) = f p.1 + c * f p.2)
      (he : (E.image f).card ≤ M) (hh : (F.image f).card ≤ N) :
      (U.image f).card ≤ M * N := by
    have hs : U.image f ⊆ ((E.image f) ×ˢ (F.image f)).image (fun z => z.1 + c * z.2) := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hr
      exact mem_image.mpr ⟨(f r.1, f r.2), mem_product.mpr
        ⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂⟩, (hf r).symm⟩
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul he hh
  refine ⟨U, ⟨?_, bound _ (fun _ => rfl) g.x h.x, bound _ (fun _ => rfl) g.y h.y,
    bound sumOf (by intro p; unfold sumOf combine; dsimp; ring) g.s h.s,
    bound twice (by intro p; unfold twice combine; dsimp; ring) g.t h.t⟩,
    (card_image_of_injOn hin).trans (card_product ..)⟩
  intro p hp r hr he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
  exact congrArg (combine c) (hc ha hb he)

lemma power_graph (g : Graph E M) (n : ℕ) :
    ∃ U : Plane, Graph U (M ^ (n + 1)) ∧ U.card = E.card ^ (n + 1) := by
  induction n with
  | zero => simpa using (show ∃ U : Plane, Graph U M ∧ U.card = E.card from ⟨E, g, rfl⟩)
  | succ n ih =>
    obtain ⟨U, h, he⟩ := ih
    obtain ⟨V, hv, ev⟩ := product_graph h g
    refine ⟨V, by rw [pow_succ M]; exact hv, ?_⟩
    rw [ev, he, ← pow_succ]

lemma remove_constant {A B C : ℕ} (h : ∀ n : ℕ, A ^ (n + 1) ≤ C * B ^ (n + 1)) : A ≤ B := by
  by_cases hz : B = 0
  · simpa [hz] using h 0
  have hb : 0 < B := Nat.pos_of_ne_zero hz
  by_contra! ha
  have growth (n : ℕ) : (B + n) * B ^ n ≤ B * A ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = (B + n + 1) * (B ^ n * B) := by rw [pow_succ, ← add_assoc]
        _ ≤ (B + n) * B ^ n * (B + 1) := by nlinarith only [Nat.zero_le (n * B ^ n)]
        _ ≤ B * A ^ n * A := Nat.mul_le_mul ih ha
        _ = _ := by rw [pow_succ, mul_assoc]
  let n := B * C
  have e : (B + (n + 1)) * B ^ (n + 1) ≤ (B * C) * B ^ (n + 1) :=
    (growth (n + 1)).trans ((Nat.mul_le_mul_left B (h n)).trans (mul_assoc ..).symm.le)
  have t := Nat.le_of_mul_le_mul_right e (pow_pos hb _)
  unfold n at t
  omega

end

end KatzTao.Mid
