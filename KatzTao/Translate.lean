module

public import KatzTao.Splice

/-! Each pair of translated rows gives all mixed keys on its common columns.
The same row supplies a third column to a graph with a different decoder. -/
@[expose] public section

namespace KatzTao.Splice
open Finset
open KatzTao.Walk
noncomputable section

/-- Coordinates in this section are (s,x). -/
def ord (p : Point) := p.1 - p.2
def dbl (p : Point) := 2*p.1 - p.2
def diff (p : Point) := 2*p.2 - p.1

structure Grid (A : Edges ℝ) (M : ℕ) : Prop where
  inj : Set.InjOn diff A
  s : (A.image Prod.fst).card ≤ M
  x : (A.image Prod.snd).card ≤ M
  y : (A.image ord).card ≤ M
  t : (A.image dbl).card ≤ M

variable {A : Edges ℝ} {M D P : ℕ}

/-- All columns available on both rows. -/
def columns (A : Edges ℝ) (r : Point) :=
  (A.image Prod.snd).filter fun x => (r.1,x) ∈ A ∧ (r.2,x) ∈ A

lemma mem_columns {r : Point} {x : ℝ} :
    x ∈ columns A r ↔ (r.1,x) ∈ A ∧ (r.2,x) ∈ A := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,h.1,rfl⟩,h⟩

def rows (p : Box) := (p.1.1, p.2.1)
abbrev Key := ℝ × ℝ × ℝ
def key (p : Box) : Key := (p.2.1 - p.1.1, ord p.1, dbl (p.1.1,p.2.2))
def keys (A : Edges ℝ) := (boxes A).image key
def ts (A : Edges ℝ) (h y : ℝ) :=
  ((keys A).image fun k => k.2.2).filter fun t => (h,y,t) ∈ keys A
def ys (A : Edges ℝ) (h t : ℝ) :=
  ((keys A).image fun k => k.2.1).filter fun y => (h,y,t) ∈ keys A

lemma mem_ts {h y t : ℝ} : t ∈ ts A h y ↔ (h,y,t) ∈ keys A :=
  ⟨fun h => (mem_filter.mp h).2,
    fun e => mem_filter.mpr ⟨mem_image.mpr ⟨_,e,rfl⟩,e⟩⟩

lemma mem_ys {h y t : ℝ} : y ∈ ys A h t ↔ (h,y,t) ∈ keys A :=
  ⟨fun h => (mem_filter.mp h).2,
    fun e => mem_filter.mpr ⟨mem_image.mpr ⟨_,e,rfl⟩,e⟩⟩

/-- A rectangle is counted here when both ends of its key have short lists. -/
def short (A : Edges ℝ) (P : ℕ) :=
  (boxes A).filter fun p =>
    (ts A (key p).1 (key p).2.1).card ≤ P ∧ (ys A (key p).1 (key p).2.2).card ≤ P

lemma key_count (g : Grid A M) :
    ((short A P).image key).card ≤ M^2 * P := by
  let Y := A.image ord
  let f (k : Key) := (k.2.1,k.2.1+k.1)
  have hy : (Y ×ˢ Y).card ≤ M^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul g.y g.y
  rw [mul_comm]
  refine le_trans (card_le_mul_card_image_of_maps_to (f := f) (t := Y ×ˢ Y) ?_ P ?_)
    (Nat.mul_le_mul_left _ hy)
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨ha,_,_,hd⟩ := mem_boxes.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,ha,rfl⟩,mem_image.mpr ⟨_,hd,by
      simp only [f,key,ord]; ring⟩⟩
  · intro u _
    by_cases h : (((short A P).image key).filter fun k => f k = u).Nonempty
    · obtain ⟨k,hk⟩ := h
      obtain ⟨ha,hb⟩ := mem_filter.mp hk
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      refine le_trans (card_le_card_of_injOn (fun k => k.2.2) ?_ ?_)
        (mem_filter.mp hp).2.1
      · intro l hl
        obtain ⟨hm,he⟩ := mem_filter.mp hl
        have hlk := he.trans hb.symm
        simp only [f,Prod.mk.injEq] at hlk
        rw [mem_coe, mem_ts, ← hlk.1, ← show l.1 = (key p).1 by linarith]
        exact image_mono key (filter_subset _ _) hm
      · intro l hl r hr he
        have h := (mem_filter.mp hl).2.trans (mem_filter.mp hr).2.symm
        simp only [f,Prod.mk.injEq] at h
        exact Prod.ext (by linarith) (Prod.ext h.1 he)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _

lemma narrow_rows (g : Grid A M) :
    ((short A P).filter fun p => (columns A (rows p)).card < D+1).card ≤ M^2 * D^2 := by
  let S := A.image Prod.fst
  have hs : (S ×ˢ S).card ≤ M^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul g.s g.s
  rw [mul_comm]
  refine le_trans (card_le_mul_card_image_of_maps_to (f := rows) (t := S ×ˢ S) ?_ (D^2) ?_)
    (Nat.mul_le_mul_left _ hs)
  · intro p hp
    obtain ⟨ha,hb,_⟩ := mem_boxes.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,ha,rfl⟩, mem_image.mpr ⟨_,hb,rfl⟩⟩
  · intro r _
    by_cases h : (columns A r).card < D+1
    · refine le_trans (card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
        (t := columns A r ×ˢ columns A r) ?_ ?_)
        (by rw [card_product,sq]; exact Nat.mul_le_mul (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ h))
      · intro p hp
        obtain ⟨hm,rfl⟩ := mem_filter.mp hp
        obtain ⟨ha,hb,hc,hd⟩ := mem_boxes.mp (mem_filter.mp (mem_filter.mp hm).1).1
        exact mem_product.mpr ⟨mem_columns.mpr ⟨ha,hd⟩,mem_columns.mpr ⟨hc,hb⟩⟩
      · intro p hp q hq e
        have er := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        obtain ⟨ea,eb⟩ := Prod.mk.inj er
        obtain ⟨ec,ed⟩ := Prod.mk.inj e
        exact Prod.ext (Prod.ext ea ec) (Prod.ext eb ed)
    · apply le_trans _ (Nat.zero_le _)
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,rfl⟩ := mem_filter.mp hp
      exact h (mem_filter.mp hm).2

/-- Choose a third common column for each realization of a fixed key. -/
def fan (A : Edges ℝ) (W : Finset Box) :=
  W.biUnion fun p => (columns A (rows p)).image fun z => (p.1.1,2*p.1.1-z)

lemma fan_source {W : Finset Box} {a : Point}
    (ha : a ∈ fan A W) : (a.1,2*a.1-a.2) ∈ A := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  change (p.1.1,2*p.1.1-(2*p.1.1-z)) ∈ A
  rw [sub_sub_cancel]
  exact (mem_columns.mp hz).1

lemma fan_inj (g : Grid A M) {W : Finset Box} :
    Set.InjOn target (fan A W) := by
  intro a ha b hb he
  unfold target at he
  have ht := g.inj (fan_source ha) (fan_source hb) (by
    simp only [diff]; linarith)
  simp only [Prod.mk.injEq] at ht
  exact Prod.ext ht.1 (by linarith)

lemma first_unique {p q : Box} (he : key p = key q) (h : p.1.1 = q.1.1) : p = q := by
  simp only [key,ord,dbl,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext h (by linarith)) (Prod.ext (by linarith) (by linarith))

lemma fan_lists {W : Finset Box} (hw : W ⊆ boxes A)
    {k : Key} (hk : ∀ p ∈ W, key p = k) {a : Point} (ha : a ∈ fan A W) :
    a.2 ∈ ts A k.1 k.2.1 ∧ shade a ∈ ys A k.1 k.2.2 := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨he,hf,hg,hi⟩ := mem_boxes.mp (hw hp)
  obtain ⟨hu,hv⟩ := mem_columns.mp hz
  rw [← hk p hp, mem_ts, mem_ys]
  refine ⟨mem_image.mpr ⟨(p.1,(p.2.1,z)),mem_boxes.mpr ⟨he,hv,hu,hi⟩,rfl⟩,
    mem_image.mpr ⟨((p.1.1,z),p.2),mem_boxes.mpr ⟨hu,hf,hg,hv⟩,?_⟩⟩
  simp only [key,ord,shade,Prod.mk.injEq,true_and,and_true]
  ring

lemma fan_large {W : Finset Box} {k : Key} (hk : ∀ p ∈ W, key p = k)
    (hd : ∀ p ∈ W, D ≤ (columns A (rows p)).card) :
    D * W.card ≤ (fan A W).card := by
  let f (p : Box) := p.1.1
  have hi : Set.InjOn f W := fun p hp q hq e => first_unique ((hk p hp).trans (hk q hq).symm) e
  rw [← card_image_of_injOn hi]
  refine mul_card_image_le_card_of_maps_to (f := Prod.fst) ?_ D ?_
  · intro a ha
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem f hp
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    refine (hd p hp).trans (card_le_card_of_injOn (fun z => (p.1.1,2*p.1.1-z)) ?_ ?_)
    · intro z hz
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hz⟩,rfl⟩
    · intro z _ w _ he
      have he' : 2*p.1.1-z = 2*p.1.1-w := congrArg Prod.snd he
      linarith

lemma fan_bound (g : Grid A M) {W : Finset Box} (hw : W ⊆ short A P)
    {k : Key} (hk : ∀ p ∈ W, key p = k)
    (hd : ∀ p ∈ W, D ≤ (columns A (rows p)).card) :
    D^13 * W.card^4 ≤ P^16 := by
  by_cases hz : W.card = 0
  · simp [hz]
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  have hh := (mem_filter.mp (hw hp)).2
  rw [hk p hp] at hh
  have hb : W ⊆ boxes A := hw.trans (filter_subset _ _)
  have hs : ((fan A W).image Prod.fst).card ≤ W.card := by
    refine le_trans (card_le_card (t := W.image fun p => p.1.1) ?_) card_image_le
    apply image_subset_iff.mpr
    intro a ha
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ hq
  have ht : ((fan A W).image Prod.snd).card ≤ P :=
    (card_le_card (image_subset_iff.mpr (fun _ ha => (fan_lists hb hk ha).1))).trans hh.1
  have hy : ((fan A W).image shade).card ≤ P :=
    (card_le_card (image_subset_iff.mpr (fun _ ha => (fan_lists hb hk ha).2))).trans hh.2
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hz) 9)
  calc
    W.card^9 * (D^13 * W.card^4) = (D * W.card)^13 := by ring
    _ ≤ (fan A W).card^13 := Nat.pow_le_pow_left (fan_large hk hd) _
    _ ≤ _ := spliced_bound _ (fan_inj g)
    _ ≤ W.card^9 * P^8 * P^8 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_left ht _))
      (Nat.pow_le_pow_left hy _)
    _ = W.card^9 * P^16 := by ring

def wide (A : Edges ℝ) (P D : ℕ) :=
  (short A P).filter fun p => ¬ (columns A (rows p)).card < D

theorem split (g : Grid A M) (P D : ℕ) :
    ∃ W : ℕ, (D+1)^13 * W^4 ≤ P^16 ∧
      (short A P).card ≤ M^2 * D^2 + M^2 * P * W := by
  let R := wide A P (D+1)
  let F (k : Key) := R.filter fun p => key p = k
  let T := (short A P).image key
  have hr : R ⊆ short A P := filter_subset _ _
  have high : ∃ W : ℕ, (D+1)^13 * W^4 ≤ P^16 ∧ R.card ≤ M^2 * P * W := by
    by_cases h : T.Nonempty
    · obtain ⟨k,hk,hm⟩ := exists_max_image T (fun z => (F z).card) h
      refine ⟨(F k).card, fan_bound g ((filter_subset _ _).trans hr)
        (k := k) (fun p hp => (mem_filter.mp hp).2)
        (fun p hp => le_of_not_gt (mem_filter.mp (mem_filter.mp hp).1).2),?_⟩
      rw [mul_comm]
      exact (card_le_mul_card_image_of_maps_to (f := key) (t := T)
        (fun p hp => mem_image_of_mem _ (hr hp)) (F k).card hm).trans
          (Nat.mul_le_mul_left _ (key_count g))
    · have hz : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        h ⟨_,mem_image_of_mem _ (hr hp)⟩)
      exact ⟨0,by simp,by simp [hz]⟩
  obtain ⟨W,hW,hc⟩ := high
  refine ⟨W,hW,?_⟩
  have eq : ((short A P).filter fun p => (columns A (rows p)).card < D+1).card +
      R.card = (short A P).card := card_filter_add_card_filter_not _
  exact eq.symm.le.trans (Nat.add_le_add (narrow_rows g) hc)

end
end KatzTao.Splice
