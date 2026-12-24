module

public import KatzTao.Core
public import KatzTao.Record.Certificate
public import KatzTao.Record.Sampling

/-! A second copy over the label x+y-z, followed by deletion in the two
opposite corners of the box of readings. -/

@[expose] public section

noncomputable section
open Finset Real C3b
namespace KatzTao.Ordered

/-- A pair of box coordinates together with the third reading. -/
abbrev Triple := (ℝ × ℝ) × ℝ

open scoped Classical in
/-- The first two coordinates give an ordinate and a sum. Their difference,
in the order sum minus ordinate, admits a second reading in the last column. -/
def triples (E : Mid.Plane) : Finset Triple :=
  (((E.image Prod.snd) ×ˢ (E.image Mid.sumOf)) ×ˢ E.image Prod.snd).filter fun p =>
    (∃ a b, (a, b) ∈ E ∧ (a, p.1.1) ∈ E ∧ a + b = p.1.2) ∧
    ∃ a z, (a, p.2) ∈ E ∧ (a, z) ∈ E ∧ a + p.2 - z = p.1.2 - p.1.1

variable {E : Mid.Plane} {M : ℕ}

open scoped Classical in
/-- The bottom sum and top ordinate force both letters of the other
reading. The opposite corner has the same property. Their possible
abscissas meet in at most one point. -/
theorem corners (hn : E.Nonempty) (hx : (E.image Prod.fst).card ≤ M)
    (hy : (E.image Prod.snd).card ≤ M) (hs : (E.image Mid.sumOf).card ≤ M) :
    (triples E).card + M ≤ M ^ 3 + 1 := by
  let X := E.image Prod.fst
  let Y := E.image Prod.snd
  let S := E.image Mid.sumOf
  let box := (Y ×ˢ S) ×ˢ Y
  have sub : triples E ⊆ box := filter_subset _ _
  have full : box.card = Y.card * S.card * Y.card := by simp [box]
  have pos : 0 < M := (card_pos.mpr (hn.image Prod.snd)).trans_le hy
  have weak (k : ℕ) (hk : k < M) : k * M * M + M ≤ M ^ 3 + 1 := by
    have t := Nat.mul_le_mul_right (M * M) (show k + 1 ≤ M from hk)
    nlinarith only [t, Nat.mul_le_mul_left M (show 1 ≤ M from pos)]
  rcases hy.eq_or_lt with ey | ly
  case inr =>
    refine (Nat.add_le_add_right ((card_le_card sub).trans (le_of_eq full)) M).trans ?_
    exact (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hy) M).trans
      (weak Y.card ly)
  rcases hs.eq_or_lt with es | ls
  case inr =>
    refine (Nat.add_le_add_right ((card_le_card sub).trans (le_of_eq full)) M).trans ?_
    rw [mul_comm Y.card S.card]
    exact (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hy) hy) M).trans
      (weak S.card ls)
  change Y.card = M at ey
  change S.card = M at es
  rw [ey, es, show M * M * M = M ^ 3 by ring] at full
  by_cases little : M ≤ 1
  · have := (card_le_card sub).trans full.le
    omega
  let u := Y.max' (hn.image Prod.snd)
  let v := Y.min' (hn.image Prod.snd)
  let l := S.min' (hn.image Mid.sumOf)
  let h := S.max' (hn.image Mid.sumOf)
  have du : (u, l) ≠ (v, h) := by
    intro d
    have eq : u = v := (Prod.mk.inj d).1
    apply little
    rw [← ey]
    apply card_le_one.mpr
    intro b hb c hc
    have bu : b ≤ u := le_max' _ _ hb
    have bv : v ≤ b := min'_le _ _ hb
    have cu : c ≤ u := le_max' _ _ hc
    have cv : v ≤ c := min'_le _ _ hc
    linarith
  let ends : Finset (ℝ × ℝ) := {(u, l), (v, h)}
  let D := ends ×ˢ Y
  have dsub : D ⊆ box := by
    refine product_subset_product ?_ Subset.rfl
    refine insert_subset (mem_product.mpr ⟨max'_mem Y (hn.image Prod.snd),
        min'_mem S (hn.image Mid.sumOf)⟩) ?_
    exact singleton_subset_iff.mpr (mem_product.mpr ⟨min'_mem Y (hn.image Prod.snd),
        max'_mem S (hn.image Mid.sumOf)⟩)
  have size : D.card = 2 * M := by simp [D, ends, du, ey]
  let lo := X.filter (fun a => a ≤ h - u)
  let hi := X.filter (fun a => h - u ≤ a)
  have card : lo.card + hi.card ≤ M + 1 := by
    have meet : lo ∩ hi ⊆ {h - u} := by
      intro x hx
      obtain ⟨a, b⟩ := mem_inter.mp hx
      exact mem_singleton.mpr (le_antisymm (mem_filter.mp a).2 (mem_filter.mp b).2)
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add ((card_le_card (union_subset (filter_subset _ _)
        (filter_subset _ _))).trans hx)
      ((card_le_card meet).trans (card_singleton _).le)
  have cut : (triples E ∩ D).card ≤ lo.card + hi.card := by
    let read (p : Triple) := (p.1, p.1.2 - p.2)
    have into : Set.MapsTo read (↑(triples E ∩ D))
        (↑(({(u, l)} ×ˢ lo) ∪ ({(v, h)} ×ˢ hi))) := by
      rintro ⟨⟨c, s⟩, b⟩ hp
      obtain ⟨hp, hd⟩ := mem_inter.mp hp
      obtain ⟨mem, _, a, z, e1, e2, eq⟩ := mem_filter.mp hp
      change a + b - z = s - c at eq
      have ax : a ∈ X := mem_image_of_mem Prod.fst e1
      have by' : b ≤ u := le_max' Y b (mem_image_of_mem Prod.snd e1)
      have zu : z ≤ u := le_max' Y z (mem_image_of_mem Prod.snd e2)
      have vz : v ≤ z := min'_le Y z (mem_image_of_mem Prod.snd e2)
      have al : l ≤ a + b := min'_le S (a + b) (mem_image_of_mem Mid.sumOf e1)
      have ah : a + b ≤ h := le_max' S (a + b) (mem_image_of_mem Mid.sumOf e1)
      have az : a + z ≤ h := le_max' S (a + z) (mem_image_of_mem Mid.sumOf e2)
      have corners : (c, s) = (u, l) ∨ (c, s) = (v, h) := by
        simpa only [ends, mem_insert, mem_singleton] using (mem_product.mp hd).1
      change ((c, s), s - b) ∈ _
      rcases corners with w | w
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj w
        have ha : l - b = a := by linarith only [al, eq, zu]
        rw [ha]
        exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,
          mem_filter.mpr ⟨ax, by linarith only [az, eq, al, zu]⟩⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj w
        have ha : h - b = a := by linarith only [ah, eq, vz]
        rw [ha]
        exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,
          mem_filter.mpr ⟨ax, by linarith only [by', ha]⟩⟩)
    refine (card_le_card_of_injOn read into ?_).trans ((card_union_le _ _).trans ?_)
    · intro i _ j _ d
      obtain ⟨w, y⟩ := Prod.mk.inj d
      change i.1 = j.1 at w
      change i.1.2 - i.2 = j.1.2 - j.2 at y
      rw [w] at y
      exact Prod.ext w (sub_right_inj.mp y)
    · simp
  have joint := card_le_card (union_subset sub dsub)
  have add := card_union_add_card_inter (triples E) D
  omega

open scoped Classical in
/-- Rows 8 and 11 of the seven-vertex certificate have equal weight.
Combining them gives the entropy of a single triple. -/
lemma join_box {F : Mid.Plane} (sub : F ⊆ E) (hn : F.Nonempty)
    {T : FinProb (Mid.Point × Mid.Point)} (h : Copy (uniform F hn) Prod.fst T) :
    ent T (fun i => (i.2.2, i.1.1 + i.1.2)) +
    ent T (fun i => (i.1.1 + i.1.2 - i.2.2, i.1.2)) -
    ent T (fun i => i.1.1 + i.1.2 - i.2.2) ≤ log (triples E).card := by
  let z (i : Mid.Point × Mid.Point) := i.1.1 + i.1.2 - i.2.2
  let f (i : Mid.Point × Mid.Point) := (i.2.2, i.1.1 + i.1.2)
  let g (i : Mid.Point × Mid.Point) := (z i, i.1.2)
  obtain ⟨Q, c⟩ := exists_cond_copy T z
  have hf : Factors T z f := fun _ _ _ _ e =>
    congrArg₂ (· - ·) (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have hg : Factors T z g := fun _ _ _ _ e => (Prod.mk.inj e).1
  have hc := c.ci hf hg
  let k := fun i : (Mid.Point × Mid.Point) × (Mid.Point × Mid.Point) => (f i.1, i.2.1.2)
  have same : ent Q (fun p => (f p.1, g p.2)) ≤ ent Q k := by
    apply ent_le_of_factor
    intro i hi j hj e
    exact Prod.ext (Prod.mk.inj e).1 (Prod.ext ((c.mem i hi).2.2.trans
      ((hf _ (c.mem i hi).1 _ (c.mem j hj).1 (Prod.mk.inj e).1).trans
        (c.mem j hj).2.2.symm)) (Prod.mk.inj e).2)
  change ent T f + ent T g - ent T z ≤ _
  rw [sub_eq_zero.mp hc]
  refine same.trans (ent_bound Q k _ _ ?_ le_rfl)
  intro i hi
  obtain ⟨left, right, eq⟩ := c.mem i hi
  obtain ⟨i1, i2, sameX⟩ := h.mem _ left
  obtain ⟨j1, j2, e⟩ := h.mem _ right
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_image_of_mem Prod.snd (sub i2), mem_image_of_mem Mid.sumOf (sub i1)⟩,
    mem_image_of_mem Prod.snd (sub j1)⟩, ⟨i.1.1.1, i.1.1.2, sub i1, ?_, rfl⟩, i.2.1.1, i.2.2.2,
        sub j1, ?_, eq⟩
  · change i.1.2.1 = i.1.1.1 at sameX
    rw [← sameX]
    exact sub i2
  change i.2.2.1 = i.2.1.1 at e
  rw [← e]
  exact sub j2

end KatzTao.Ordered
