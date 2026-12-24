module

public import KatzTao.Fixed.Symmetric

/-! Two dual readings for each of two opposite displacements.
The common coordinate and the displacement are arbitrary independent
linear forms. The output is always x − y. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice Walk
noncomputable section

/-- A finite family of ordered pairs of points. -/
abbrev Pairs := Finset Box

/-- The sum projection. -/
def sumOf (e : Point) := e.1 + e.2

/-- The projection sending `(x, y)` to `x + 2y`. -/
def twice (e : Point) := e.1 + 2 * e.2

/-- Difference of the two coordinates. -/
def delta (e : Point) := e.1 - e.2

/-- Coordinatewise linear combination of two points. -/
def combine (c : ℝ) (p : Box) : Point := (p.1.1 + c * p.2.1, p.1.2 + c * p.2.2)

/-- The reading commutes with linear combination of points. -/
def LinearReading (f : Point → ℝ) :=
  ∀ (c : ℝ) (p : Box), f (combine c p) = f p.1 + c * f p.2

/-- Two linear observations of a point. -/
structure Frame where
  /-- First linear reading. -/
  x : Point → ℝ
  /-- Second linear reading. -/
  z : Point → ℝ
  linX : LinearReading x
  linZ : LinearReading z
  sep : ∀ {p r}, x p = x r → z p = z r → p = r

variable (C : Frame)

/-- Difference corrected by the first reading. -/
def leftRead (a : ℝ) (p : Point) := delta p - a * C.x p

/-- Linear combination of the two frame readings. -/
def rightRead (s a : ℝ) (p : Point) := s * C.z p + a * C.x p

/-- Difference at the first point plus a multiple of the second reading. -/
def label (s : ℝ) (p : Box) := delta p.1 + s * C.z p.2

/-- Left and right readings used to index a pair. -/
def key (s a : ℝ) (p : Box) := (leftRead C a p.1, rightRead C s a p.2)

/-- Record the label together with its auxiliary coordinate. -/
def joint (p : Box) := (label C 1 p, C.z p.2)

/-- Every pair comes from the graph and agrees on the designated projection. -/
def ValidPairs (E : Plane) (R : Pairs) := R ⊆ twins E C.x

/-- The reading assumes at most `M` values on the graph. -/
def Small (E : Plane) (M : ℕ) (f : Point → ℝ) := (E.image f).card ≤ M

/-- Both complementary readings have image size at most `M`. -/
def Dual (E : Plane) (M T : ℕ) (s a : ℝ) :=
  Small E M (leftRead C a) ∧ Small E T (rightRead C s a)

/-- One right reading per sign may have a different budget T. -/
structure Inputs (E : Plane) (M T : ℕ) : Prop where
  base : Small E M C.x
  shift : Small E M C.z
  plus : ∃ a b, a ≠ b ∧ Dual C E M T 1 a ∧ Dual C E M M 1 b
  minus : ∃ a b, a ≠ b ∧ Dual C E M T (-1) a ∧ Dual C E M M (-1) b

/-- Assumptions on the graph and its projection bounds. -/
structure Admissible (E : Plane) (M T : ℕ) : Prop extends Inputs C E M T where
  diff : Set.InjOn delta E

variable {C} {E : Plane} {R U : Pairs} {M T H D : ℕ} {s a b : ℝ}

lemma mid_joint (C : Frame) (p : Box) : mid (joint C p) = delta p.1 := by
  simp [mid, joint, label]

lemma joint_inj (g : Admissible C E M T) (h : ValidPairs C E R) :
    Set.InjOn (joint C) R := by
  intro p hp r hr he
  obtain ⟨ha, _, hs⟩ := mem_twins.mp (h hp)
  obtain ⟨hb, _, ht⟩ := mem_twins.mp (h hr)
  have e : p.1 = r.1 := g.diff ha hb (by simpa only [mid_joint] using congrArg mid he)
  rw [e] at hs
  exact Prod.ext e (C.sep (hs.symm.trans ht) (congrArg Prod.snd he))

lemma joint_cap (g : Admissible C E M T) (h : ValidPairs C E R)
    (hd : ∀ e, (R.filter fun p => p.1 = e).card ≤ H) : Cap (R.image (joint C)) H := by
  intro d
  by_cases hn : ((R.image (joint C)).filter fun e => mid e = d).Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    refine le_trans (card_le_card (t := (R.filter fun r => r.1 = p.1).image (joint C)) ?_)
      (card_image_le.trans (hd _))
    intro b hb
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
    have ee : r.1 = p.1 := by
      apply g.diff (mem_twins.mp (h hr)).1 (mem_twins.mp (h hp)).1
      rw [mid_joint] at he hb'
      exact hb'.trans he.symm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hr, ee⟩)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- Union of the two sets of endpoint labels. -/
def endpoints (C : Frame) (U : Pairs) :=
  U.image (label C 1) ∪ U.image (label C (-1))

lemma joint_links (h : ValidPairs C E R) :
    R.image (joint C) ⊆ links (endpoints C R) (E.image C.z) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  refine mem_links.mpr ⟨mem_union_left _ (mem_image_of_mem _ hp),
    mem_image.mpr ⟨_, (mem_twins.mp (h hp)).2.1, rfl⟩, mem_union_right _ ?_⟩
  exact mem_image.mpr ⟨p, hp, by simp only [joint, label]; ring⟩

/-- Pairs whose fibre exceeds the cutoff. -/
def heavy (R : Pairs) (f : Box → Point) (D : ℕ) :=
  R.filter fun p => D < (R.filter fun r => f r = f p).card

lemma thin_bound (R : Pairs) (f : Box → Point) (D : ℕ) (A : Plane)
    (ha : ∀ p ∈ R, f p ∈ A) (hm : A.card ≤ M * T) :
    (R \ heavy R f D).card ≤ D * (M * T) := by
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

/-- Cartesian product of the two sets of possible readings. -/
def grid (C : Frame) (E : Plane) (s a : ℝ) :=
  E.image (leftRead C a) ×ˢ E.image (rightRead C s a)

lemma grid_bound (hd : Dual C E M T s a) : (grid C E s a).card ≤ M * T := by
  rw [grid, card_product]
  exact Nat.mul_le_mul hd.1 hd.2

lemma mem_grid (h : ValidPairs C E R) (s a : ℝ) : ∀ p ∈ R, key C s a p ∈ grid C E s a := by
  intro p hp
  obtain ⟨ha, hb, _⟩ := mem_twins.mp (h hp)
  exact mem_product.mpr ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩

lemma read_key (h : ValidPairs C E R) (s a : ℝ) (p : Box) (hp : p ∈ R) :
    sumOf (key C s a p) = label C s p := by
  simp only [sumOf, key, leftRead, rightRead, label, (mem_twins.mp (h hp)).2.2]
  ring

/-- The left readings at two distinct parameters determine the common
coordinate and the first output. Either right reading then gives the shift. -/
lemma key_inj (g : Admissible C E M T) (h : ValidPairs C E R) (hs : s ≠ 0) (hab : a ≠ b)
    (p : Box) (hp : p ∈ R) (r : Box) (hr : r ∈ R)
    (e : key C s a p = key C s a r) (f : key C s b p = key C s b r) : p = r := by
  obtain ⟨ha, _, hx⟩ := mem_twins.mp (h hp)
  obtain ⟨hb, _, hy⟩ := mem_twins.mp (h hr)
  simp only [key, leftRead, rightRead, Prod.mk.injEq] at e f
  have he : C.x p.1 = C.x r.1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a - b) * (C.x p.1 - C.x r.1) = 0 by linarith only [e.1,
        f.1])).resolve_left
    exact sub_ne_zero.mpr hab
  have hh : C.x p.2 = C.x r.2 := hx.symm.trans (he.trans hy)
  rw [he, hh] at e
  exact Prod.ext (g.diff ha hb (sub_left_inj.mp e.1))
    (C.sep hh (mul_left_cancel₀ hs (add_right_cancel e.2)))

lemma endpoint (g : Admissible C E M T) (h : ValidPairs C E R) (hs : s ≠ 0)
    (hab : a ≠ b) (hd : Dual C E M M s b) (hu : U ⊆ heavy R (key C s a) D) :
    (D + 1) * (U.image (label C s)).card ≤ M ^ 2 := by
  refine endpoint_bound _ _ _ sumOf _ (by rw [sq]; exact grid_bound hd) (mem_grid h s b)
    (read_key h s b) ?_ (key_inj g h hs hab) hu
  intro p hp r hr he
  rw [← read_key h s a p hp, ← read_key h s a r hr, he]

/-- Remove thin keys for both signs at once. -/
theorem simultaneous (g : Admissible C E M T) (h : ValidPairs C E R) (hm : 0 < M) (ht : 0 < T) :
    ∃ U ⊆ R, R.card ≤ 2 * U.card ∧ (endpoints C U).card * R.card ≤ 8 * M ^ 3 * T := by
  obtain ⟨a, b, hab, ha, hb⟩ := g.plus
  obtain ⟨c, d, hcd, hc, hd⟩ := g.minus
  let D := R.card / (4 * (M * T))
  let A := heavy R (key C 1 a) D
  let B := heavy R (key C (-1) c) D
  let U := A ∩ B
  have hr : U ⊆ R := inter_subset_left.trans (filter_subset _ _)
  have hA : (R \ A).card ≤ D * (M * T) :=
    thin_bound _ _ _ _ (mem_grid h _ _) (grid_bound ha)
  have hB : (R \ B).card ≤ D * (M * T) :=
    thin_bound _ _ _ _ (mem_grid h _ _) (grid_bound hc)
  refine ⟨U, hr, ?_, ?_⟩
  · have hsub : R ⊆ U ∪ ((R \ A) ∪ (R \ B)) := by
      intro p hp
      simp only [U, mem_union, mem_inter, mem_sdiff]
      tauto
    have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have hl : D * (4 * (M * T)) ≤ R.card := Nat.div_mul_le_self _ _
    nlinarith only [ht, hA, hB, hl]
  · have h₁ := endpoint g h one_ne_zero hab hb (D := D) (show U ⊆ A from inter_subset_left)
    have h₂ := endpoint g h (neg_ne_zero.mpr one_ne_zero) hcd hd (D := D)
      (show U ⊆ B from inter_subset_right)
    have hx : (D + 1) * (endpoints C U).card ≤ 2 * M ^ 2 := by
      refine (Nat.mul_le_mul_left (D + 1) (card_union_le _ _)).trans ?_
      rw [mul_add, two_mul]
      exact Nat.add_le_add h₁ h₂
    have hl : R.card < (D + 1) * (4 * (M * T)) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 * (M * T))).mp (Nat.lt_succ_self _)
    calc
      _ ≤ (endpoints C U).card * ((D + 1) * (4 * (M * T))) := Nat.mul_le_mul_left _ hl.le
      _ = ((D + 1) * (endpoints C U).card) * (4 * (M * T)) := by ac_rfl
      _ ≤ 2 * M ^ 2 * (4 * (M * T)) := Nat.mul_le_mul_right _ hx
      _ = _ := by ring

end

end KatzTao.Fixed.Mid
