module

public import KatzTao.Fixed.Core

/-! Three descriptions of one state. The label and an opposite ordinate
decode it. In particular, the number of sum pairs per label is small. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G] {M D : ℕ}
variable {E : Edges G} {R : Finset (State G)} {x y : State G}

omit [DecidableEq G] in
theorem link (h : right x = left y) :
    leave (sums x) = enter (sums y) ∧ level x = level y ∧ x.2.2 = y.2.1 := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. |>.mp h
  unfold leave enter sums level
  dsimp
  exact ⟨by linear_combination h₁ - h₂, by linear_combination h₁ + 2 * h₂, h₂⟩

/-- The original decoding identity in a form reusable across overlaps. -/
theorem decode (g : Graph E M) (hx : Valid E x) (hy : Valid E y)
    (hu : leave (sums x) = leave (sums y)) (hb : x.2.1 = y.2.1) : x = y := by
  simp only [leave, sums] at hu
  have he := g.diff hx.2 hy.2 (by dsimp; linear_combination hu - 2 * hb)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (Prod.ext hb h₂)

theorem label_cap (g : Graph E M) (hr : R ⊆ states E) (u : G) :
    (R.filter fun x => leave (sums x) = u).card ≤ M := by
  refine le_trans (card_le_card_of_injOn (fun x => x.2.1) ?_ ?_) g.y
  · intro x hx
    exact mem_image.mpr ⟨_, (mem_states.mp (hr (mem_filter.mp hx).1)).1, rfl⟩
  · intro x hx y hy hb
    obtain ⟨h₁, e₁⟩ := mem_filter.mp hx
    obtain ⟨h₂, e₂⟩ := mem_filter.mp hy
    exact decode g (mem_states.mp (hr h₁)) (mem_states.mp (hr h₂)) (e₁.trans e₂.symm) hb

/-- Choices consistent with the current label. -/
def options (R : Finset (State G)) (u : G) :=
  (R.image sums).filter fun s => leave s = u

theorem options_bound (g : Graph E M) (c : Core E R D) (u : G) :
    D * (options R u).card ≤ M := by
  refine le_trans (mul_card_image_le_card_of_maps_to (f := sums) ?_ D ?_)
    (label_cap g c.sub u)
  · intro x hx
    obtain ⟨hr, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ hr, he⟩
  · intro s hs
    obtain ⟨hr, he⟩ := mem_filter.mp hs
    refine (c.σ s hr).trans (card_le_card ?_)
    intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h, by rw [e, he]⟩, e⟩

/-- Neither key can concentrate in a small set of sum pairs. -/
theorem sum_fibre_bound (g : Graph E M) (c : Core E R D) (s : G × G) :
    D * (R.filter fun x => sums x = s).card ≤ M := by
  let W := R.filter fun x => sums x = s
  have hi : Set.InjOn (right (G := G)) (W : Set (State G)) := by
    intro x hx y hy he
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have h₁ := congrArg Prod.snd he
    have h₂ := congrArg Prod.fst eq
    have h₃ := congrArg Prod.snd eq
    simp only [right, sums] at h₁ h₂ h₃
    exact Prod.ext (by linear_combination h₃ - h₁)
      (Prod.ext (by linear_combination h₂ - h₃ + h₁) h₁)
  change D * W.card ≤ M
  rw [← card_image_of_injOn hi]
  refine le_trans (mul_card_image_le_card_of_maps_to (f := right)
    (s := R.filter fun x => right x ∈ W.image right) ?_ D ?_) ?_
  · exact fun x hx => (mem_filter.mp hx).2
  · intro k hk
    have hsub : W ⊆ R := filter_subset _ _
    refine (c.r k (image_mono right hsub hk)).trans (card_le_card ?_)
    intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h, e.symm ▸ hk⟩, e⟩
  · refine (card_le_card ?_).trans (label_cap g c.sub (leave s))
    intro x hx
    obtain ⟨h, he⟩ := mem_filter.mp hx
    obtain ⟨y, hy, ey⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨h, ?_⟩
    rw [← (mem_filter.mp hy).2]
    have h₁ := congrArg Prod.fst ey
    have h₂ := congrArg Prod.snd ey
    simp only [right] at h₁ h₂
    simp only [leave, sums]
    linear_combination -h₁ + h₂

omit [DecidableEq G] in
theorem edge_inj (h : right x = right y) (e : colour x = colour y) : x = y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [right, colour] at h₁ h₂ e
  exact Prod.ext (by linear_combination h₁ + 2 * e - 2 * h₂)
    (Prod.ext (by linear_combination h₂ - e) h₂)

end KatzTao.Fixed.Walk
