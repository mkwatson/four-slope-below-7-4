module

public import KatzTao.Symmetric

/-! Two points on the same sum line give a midpoint. Each endpoint
has two descriptions by pairs of controlled readings. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

/-- Record the label together with its auxiliary coordinate. -/
def joint (p : Box) := (delta p.1 + p.2.2, p.2.2)

/-- First difference plus the second ordinate. -/
def plus (p : Box) := delta p.1 + p.2.2

/-- First difference minus the second ordinate. -/
def minus (p : Box) := delta p.1 - p.2.2

variable {E : Plane} {R U : Pairs} {M H D : ℕ}

/-- Every pair comes from the graph and agrees on the designated projection. -/
def ValidPairs (E : Plane) (R : Pairs) := R ⊆ twins E sumOf

lemma joint_inj (g : Graph E M) (h : ValidPairs E R) :
    Set.InjOn joint R := by
  intro p hp r hr he
  obtain ⟨ha, _, hs⟩ := mem_twins.mp (h hp)
  obtain ⟨hb, _, ht⟩ := mem_twins.mp (h hr)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have e : p.1 = r.1 := g.diff ha hb (by unfold delta at h₁; dsimp; linarith)
  unfold sumOf at hs ht
  rw [e] at hs
  exact Prod.ext e (Prod.ext (by linarith) h₂)

lemma joint_cap (g : Graph E M) (h : ValidPairs E R)
    (hd : ∀ e, (R.filter fun p => p.1 = e).card ≤ H) : Cap (R.image joint) H := by
  intro d
  by_cases hn : ((R.image joint).filter fun e => mid e = d).Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    refine le_trans (card_le_card (t := (R.filter fun r => r.1 = p.1).image joint) ?_)
      (card_image_le.trans (hd _))
    intro b hb
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
    have ee : r.1 = p.1 := by
      apply g.diff (mem_twins.mp (h hr)).1 (mem_twins.mp (h hp)).1
      simp only [mid, joint, delta, add_sub_cancel_right] at he hb'
      exact hb'.trans he.symm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hr, ee⟩)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

lemma joint_links (h : ValidPairs E R) :
    R.image joint ⊆ links (R.image plus ∪ R.image minus) (E.image Prod.snd) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  refine mem_links.mpr ⟨mem_union_left _ (mem_image_of_mem plus hp),
    mem_image.mpr ⟨_, (mem_twins.mp (h hp)).2.1, rfl⟩, mem_union_right _ ?_⟩
  exact mem_image.mpr ⟨p, hp, by simp only [joint, minus]; ring⟩

/-- Pairs whose fibre exceeds the cutoff. -/
def heavy {α β : Type} [DecidableEq β] (R : Finset α) (f : α → β) (D : ℕ) :=
  R.filter fun p => D < (R.filter fun r => f r = f p).card

lemma thin_bound {α β : Type} [DecidableEq α] [DecidableEq β] {n : ℕ}
    (R : Finset α) (f : α → β) (D : ℕ) (A : Finset β)
    (ha : ∀ p ∈ R, f p ∈ A) (hm : A.card ≤ n) :
    (R \ heavy R f D).card ≤ D * n := by
  refine le_trans (card_le_mul_card_image_of_maps_to (f := f) (t := A)
    (fun p hp => ha _ (mem_sdiff.mp hp).1) D ?_) (Nat.mul_le_mul_left D hm)
  intro x _
  by_cases hn : ((R \ heavy R f D).filter fun p => f p = x).Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨hw, rfl⟩ := mem_filter.mp hp
    obtain ⟨hr, he⟩ := mem_sdiff.mp hw
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (le_of_not_gt (fun h => he (mem_filter.mpr ⟨hr, h⟩)))
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- For each label it suffices that one heavy key realizes it. The
corresponding second keys are all distinct and determine the label. -/
lemma endpoint_bound (f g : Box → Point) (lab : Box → ℝ) (read : Point → ℝ)
    (A : Plane) (hA : A.card ≤ M ^ 2) (hm : ∀ p ∈ R, g p ∈ A)
    (ha : ∀ p ∈ R, read (g p) = lab p)
    (hb : ∀ p ∈ R, ∀ r ∈ R, f p = f r → lab p = lab r)
    (hi : ∀ p ∈ R, ∀ r ∈ R, f p = f r → g p = g r → p = r)
    (hu : U ⊆ heavy R f D) : (D + 1) * (U.image lab).card ≤ M ^ 2 := by
  let B := A.filter fun a => read a ∈ U.image lab
  refine le_trans (mul_card_image_le_card_of_maps_to (f := read) (s := B)
    (fun _ h => (mem_filter.mp h).2) (D + 1) ?_) ((card_le_card (filter_subset _ _)).trans hA)
  intro z hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
  obtain ⟨hr, hd⟩ := mem_filter.mp (hu hp)
  refine le_trans hd (card_le_card_of_injOn g ?_ ?_)
  · intro r h
    obtain ⟨hr', he⟩ := mem_filter.mp h
    have eq := (ha r hr').trans (hb _ hr' _ hr he)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm _ hr', eq.symm ▸ mem_image_of_mem lab hp⟩, eq⟩
  · intro r h r' h' he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp h
    obtain ⟨h₃, h₄⟩ := mem_filter.mp h'
    exact hi _ h₁ _ h₃ (h₂.trans h₄.symm) he

/-- First ordinate paired with the sloping projection of the second point. -/
def keyA (p : Box) := (p.1.2, twice p.2)

/-- First ordinate paired with the second abscissa. -/
def keyB (p : Box) := (p.1.2, p.2.1)

/-- The two abscissas of the pair. -/
def otherA (p : Box) := (p.1.1, p.2.1)

/-- First abscissa paired with the sloping projection of the second point. -/
def otherB (p : Box) := (p.1.1, twice p.2)

/-- Twice the first reading minus the second. -/
def readPair (p : Point) := 2 * p.1 - p.2

lemma endpointA (g : Graph E M) (h : ValidPairs E R) (hu : U ⊆ heavy R keyA D) :
    (D + 1) * (U.image plus).card ≤ M ^ 2 := by
  refine endpoint_bound keyA otherA plus readPair ((E.image Prod.fst) ×ˢ (E.image Prod.fst))
    (by rw [card_product, sq]; exact Nat.mul_le_mul g.x g.x) ?_ ?_ ?_ ?_ hu
  · intro p hp
    obtain ⟨a, b, _⟩ := mem_twins.mp (h hp)
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, a, rfl⟩, mem_image.mpr ⟨_, b, rfl⟩⟩
  · intro p hp
    have e := (mem_twins.mp (h hp)).2.2
    unfold sumOf at e
    simp only [readPair, otherA, plus, delta]
    linarith
  · intro p hp r hr he
    have e := (mem_twins.mp (h hp)).2.2
    have e' := (mem_twins.mp (h hr)).2.2
    simp only [sumOf, keyA, twice, Prod.mk.injEq] at he e e'
    unfold plus delta
    linarith
  · intro p _ r _ he he'
    simp only [keyA, otherA, twice, Prod.mk.injEq] at he he'
    exact Prod.ext (Prod.ext he'.1 he.1) (Prod.ext he'.2 (by linarith))

lemma endpointB (g : Graph E M) (h : ValidPairs E R) (hu : U ⊆ heavy R keyB D) :
    (D + 1) * (U.image minus).card ≤ M ^ 2 := by
  refine endpoint_bound keyB otherB minus readPair ((E.image Prod.fst) ×ˢ (E.image twice))
    (by rw [card_product, sq]; exact Nat.mul_le_mul g.x g.t) ?_ ?_ ?_ ?_ hu
  · intro p hp
    obtain ⟨a, b, _⟩ := mem_twins.mp (h hp)
    exact mem_product.mpr ⟨mem_image.mpr ⟨_, a, rfl⟩, mem_image.mpr ⟨_, b, rfl⟩⟩
  · intro p hp
    have e := (mem_twins.mp (h hp)).2.2
    unfold sumOf at e
    simp only [readPair, otherB, minus, delta, twice]
    linarith
  · intro p hp r hr he
    have e := (mem_twins.mp (h hp)).2.2
    have e' := (mem_twins.mp (h hr)).2.2
    simp only [sumOf, keyB, Prod.mk.injEq] at he e e'
    unfold minus delta
    linarith
  · intro p _ r _ he he'
    simp only [keyB, otherB, twice, Prod.mk.injEq] at he he'
    exact Prod.ext (Prod.ext he'.1 he.1) (Prod.ext he.2 (by linarith))

/-- Remove both kinds of thin keys from the same set of pairs. Each
surviving label is counted using all original pairs of a heavy key. -/
theorem simultaneous (g : Graph E M) (h : ValidPairs E R) (hm : 0 < M) :
    ∃ U ⊆ R, R.card ≤ 2 * U.card ∧
      (U.image plus ∪ U.image minus).card * R.card ≤ 8 * M ^ 4 := by
  let D := R.card / (4 * M ^ 2)
  let A := heavy R keyA D
  let B := heavy R keyB D
  let U := A ∩ B
  have hr : U ⊆ R := inter_subset_left.trans (filter_subset _ _)
  have hA : (R \ A).card ≤ D * M ^ 2 := by
    refine thin_bound _ _ _ ((E.image Prod.snd) ×ˢ (E.image twice)) ?_
      (by rw [card_product, sq]; exact Nat.mul_le_mul g.y g.t)
    intro p hp
    obtain ⟨ha, hb, _⟩ := mem_twins.mp (h hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
  have hB : (R \ B).card ≤ D * M ^ 2 := by
    refine thin_bound _ _ _ ((E.image Prod.snd) ×ˢ (E.image Prod.fst)) ?_
      (by rw [card_product, sq]; exact Nat.mul_le_mul g.y g.x)
    intro p hp
    obtain ⟨ha, hb, _⟩ := mem_twins.mp (h hp)
    exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
  refine ⟨U, hr, ?_, ?_⟩
  · have hsub : R ⊆ U ∪ ((R \ A) ∪ (R \ B)) := by
      intro p hp
      simp only [U, mem_union, mem_inter, mem_sdiff]
      tauto
    have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have hd : D * (4 * M ^ 2) ≤ R.card := Nat.div_mul_le_self _ _
    nlinarith only [ht, hA, hB, hd]
  · have h₁ := endpointA g h (show U ⊆ heavy R keyA D from inter_subset_left)
    have h₂ := endpointB g h (show U ⊆ heavy R keyB D from inter_subset_right)
    have hx : (D + 1) * (U.image plus ∪ U.image minus).card ≤ 2 * M ^ 2 := by
      refine (Nat.mul_le_mul_left (D + 1) (card_union_le _ _)).trans ?_
      rw [mul_add, two_mul]
      exact Nat.add_le_add h₁ h₂
    have hd : R.card < (D + 1) * (4 * M ^ 2) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 * M ^ 2)).mp (Nat.lt_succ_self _)
    calc
      _ ≤ (U.image plus ∪ U.image minus).card * ((D + 1) * (4 * M ^ 2)) :=
        Nat.mul_le_mul_left _ hd.le
      _ = ((D + 1) * (U.image plus ∪ U.image minus).card) * (4 * M ^ 2) := by ac_rfl
      _ ≤ 2 * M ^ 2 * (4 * M ^ 2) := Nat.mul_le_mul_right _ hx
      _ = _ := by ring

end

end KatzTao.Mid
