module

public import KatzTao.Fixed.Splice

/-! Popular half-differences of a finite set and the two Cauchy–Schwarz
steps used to count configurations. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice
noncomputable section

/-- A finite subset of the real line. -/
abbrev Line := Finset ℝ

/-- A finite set of points in the plane. -/
abbrev Plane := Finset Point

/-- Origins whose translate by minus twice the shift stays in the set. -/
def starts (P : Line) (z : ℝ) := P.filter fun a => a - 2 * z ∈ P

/-- At least a 1/k fraction of the points can be shifted by -2z inside P. -/
def popular (P : Line) (k : ℕ) :=
  ((P ×ˢ P).image fun p => (p.1 - p.2) / 2).filter
    fun z => P.card ≤ k * (starts P z).card

variable {P Z Y : Line} {k : ℕ} {a z : ℝ}

lemma mem_starts : a ∈ starts P z ↔ a ∈ P ∧ a - 2 * z ∈ P := mem_filter

lemma mem_pop (hp : 0 < P.card) :
    z ∈ popular P k ↔ P.card ≤ k * (starts P z).card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hx : 0 < (starts P z).card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hx
  obtain ⟨h₁, h₂⟩ := mem_starts.mp hx
  exact mem_image.mpr ⟨(x, x - 2 * z), mem_product.mpr ⟨h₁, h₂⟩, by dsimp; ring⟩

lemma pop_pos (hp : 0 < P.card) (hk : 1 ≤ k) : 0 < (popular P k).card := by
  refine card_pos.mpr ⟨0, (mem_pop hp).mpr ?_⟩
  simpa [starts] using Nat.mul_le_mul_right P.card hk

/-- Pairs of an origin and a shift with both endpoints in the set. -/
def links (P Z : Line) := (P ×ˢ Z).filter fun e => e.1 - 2 * e.2 ∈ P

lemma mem_links {e : Point} :
    e ∈ links P Z ↔ e.1 ∈ P ∧ e.2 ∈ Z ∧ e.1 - 2 * e.2 ∈ P := by
  simp [links, and_assoc]

lemma links_sum (P Z : Line) :
    (links P Z).card = ∑ z ∈ Z, (starts P z).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun e he => (mem_links.mp he).2.1 : ∀ e ∈ links P Z, e.2 ∈ Z)]
  apply sum_congr rfl
  intro z hz
  apply card_bij' (fun e _ => e.1) (fun a _ => (a, z))
  · intro e he
    obtain ⟨hm, rfl⟩ := mem_filter.mp he
    exact mem_starts.mpr ⟨(mem_links.mp hm).1, (mem_links.mp hm).2.2⟩
  · intro e he
    exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intro a _
    rfl
  · intro a ha
    exact mem_filter.mpr ⟨mem_links.mpr ⟨(mem_starts.mp ha).1, hz, (mem_starts.mp ha).2⟩, rfl⟩

lemma links_lower (P : Line) (k : ℕ) :
    P.card * (popular P k).card ≤ k * (links P (popular P k)).card := by
  rw [links_sum, mul_sum, mul_comm P.card, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

lemma pop_bound (hp : 0 < P.card) (k : ℕ) :
    (popular P k).card ≤ k * P.card := by
  have h : (links P (popular P k)).card ≤ (P ×ˢ P).card := by
    apply card_le_card_of_injOn (fun e => (e.1, e.1 - 2 * e.2))
    · intro e he
      exact mem_product.mpr ⟨(mem_links.mp he).1, (mem_links.mp he).2.2⟩
    · intro e he f hf eq
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
      exact Prod.ext h₁ (by linarith)
  rw [card_product] at h
  apply Nat.le_of_mul_le_mul_left _ hp
  exact (links_lower P k).trans ((Nat.mul_le_mul_left k h).trans (by rw [mul_left_comm]))

/-- The first twin shares its initial vertex. The second shares one
shift and the other endpoint. -/
abbrev Fan := Point × Point

/-- Two fans with the same tag. -/
abbrev Square := Fan × Fan

/-- Pairs of links with a common origin. -/
def fans (P Z : Line) := twins (links P Z) Prod.fst

/-- Coordinates used to identify matching configurations. -/
def tag (f : Fan) := (f.1.2, f.2.1 - 2 * f.2.2)

/-- Pairs of fans that agree on their tag. -/
def squares (P Z : Line) := twins (fans P Z) tag

/-- Initial abscissa of the square. -/
def origin (s : Square) := s.1.1.1

/-- First shift at the initial origin. -/
def u (s : Square) := s.1.1.2

/-- Second shift at the initial origin. -/
def v (s : Square) := s.1.2.2

/-- Second shift of the opposite fan. -/
def t (s : Square) := s.2.2.2

/-- Endpoint reached by the second shift. -/
def c (s : Square) := origin s - 2 * v s

/-- Membership and matching conditions for a square. -/
structure Data (P Z : Line) (s : Square) : Prop where
  base : origin s ∈ P
  hu : u s ∈ Z
  hv : v s ∈ Z
  ht : t s ∈ Z
  left : origin s - 2 * u s ∈ P
  corner : c s ∈ P
  far : c s + 2 * t s - 2 * u s ∈ P

lemma data_of {s : Square} (hs : s ∈ squares P Z) : Data P Z s := by
  obtain ⟨hf, hg, he⟩ := mem_twins.mp hs
  obtain ⟨h₁, h₂, e⟩ := mem_twins.mp hf
  obtain ⟨h₃, h₄, e'⟩ := mem_twins.mp hg
  obtain ⟨hu, hc⟩ := Prod.mk.inj he
  refine ⟨(mem_links.mp h₁).1, (mem_links.mp h₁).2.1, (mem_links.mp h₂).2.1,
    (mem_links.mp h₄).2.1, (mem_links.mp h₁).2.2, ?_, ?_⟩
  · unfold c origin v
    rw [e]
    exact (mem_links.mp h₂).2.2
  · have hh : c s + 2 * t s - 2 * u s = s.2.1.1 - 2 * s.2.1.2 := by
      unfold c origin v t u
      rw [e, hc, hu, e']
      ring
    rw [hh]
    exact (mem_links.mp h₃).2.2

lemma square_ext {s r : Square} (hs : s ∈ squares P Z) (hr : r ∈ squares P Z)
    (ha : origin s = origin r) (hu : u s = u r) (hv : v s = v r) (ht : t s = t r) :
    s = r := by
  obtain ⟨hf, hg, he⟩ := mem_twins.mp hs
  obtain ⟨hf', hg', he'⟩ := mem_twins.mp hr
  have e := (mem_twins.mp hf).2.2
  have e' := (mem_twins.mp hf').2.2
  have b := (mem_twins.mp hg).2.2
  have b' := (mem_twins.mp hg').2.2
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj he'
  unfold origin at ha
  unfold u at hu
  unfold v at hv
  unfold t at ht
  have h : s.1.2.1 = r.1.2.1 := e.symm.trans (ha.trans e')
  have a : s.2.2.1 = r.2.2.1 := by linarith
  exact Prod.ext (Prod.ext (Prod.ext ha hu) (Prod.ext h hv))
    (Prod.ext (Prod.ext (b.trans (a.trans b'.symm)) (h₁.symm.trans (hu.trans h₃)))
      (Prod.ext a ht))

/-- Test the first new shift before forming the second pair of twins. -/
def selected (P Z : Line) (m : ℕ) :=
  (fans P Z).filter fun f => f.2.2 - f.1.2 ∈ popular P m

/-- Squares formed from the selected fans. -/
def kept (P Z : Line) (m : ℕ) := twins (selected P Z m) tag

lemma kept_sub (P Z : Line) (m : ℕ) : kept P Z m ⊆ squares P Z := by
  intro s hs
  obtain ⟨hf, hg, he⟩ := mem_twins.mp hs
  exact mem_twins.mpr ⟨(mem_filter.mp hf).1, (mem_filter.mp hg).1, he⟩

lemma selected_lower (hp : 0 < P.card) (hk : 1 ≤ k) :
    (links P (popular P k)).card ^ 2 ≤
      2 * P.card * (selected P (popular P k) (2 * k ^ 2)).card := by
  let Z := popular P k
  let m := 2 * k ^ 2
  let B := (fans P Z).filter fun f => f.2.2 - f.1.2 ∉ popular P m
  have hb : m * B.card ≤ (Z ×ˢ Z).card * P.card := by
    let sh (f : Fan) := (f.1.2, f.2.2)
    have hm : ∀ f ∈ B, sh f ∈ Z ×ˢ Z := by
      intro f hf
      obtain ⟨h₁, h₂, _⟩ := mem_twins.mp (mem_filter.mp hf).1
      exact mem_product.mpr ⟨(mem_links.mp h₁).2.1, (mem_links.mp h₂).2.1⟩
    rw [card_eq_sum_card_fiberwise (f := sh) hm, mul_sum, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    rintro ⟨i, j⟩ _
    by_cases h : j - i ∈ popular P m
    · have e : (B.filter fun f => sh f = (i, j)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf', he⟩ := mem_filter.mp hf
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        exact (mem_filter.mp hf').2 (by rw [h₁, h₂]; exact h)
      rw [e, card_empty, mul_zero]
      exact Nat.zero_le _
    · refine le_trans (Nat.mul_le_mul_left m ?_)
        (le_of_not_ge fun he => h ((mem_pop hp).mpr he))
      apply card_le_card_of_injOn (fun f => f.1.1 - 2 * i)
      · intro f hf
        obtain ⟨hf', he⟩ := mem_filter.mp hf
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        obtain ⟨ha, hb, e⟩ := mem_twins.mp (mem_filter.mp hf').1
        have eq : f.1.1 - 2 * i - 2 * (j - i) = f.2.1 - 2 * f.2.2 := by linarith
        apply mem_starts.mpr
        rw [eq, ← h₁]
        exact ⟨(mem_links.mp ha).2.2, (mem_links.mp hb).2.2⟩
      · intro f hf g hg he
        obtain ⟨a, b⟩ := Prod.mk.inj ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
        have e := (mem_twins.mp (mem_filter.mp (mem_filter.mp hf).1).1).2.2
        have e' := (mem_twins.mp (mem_filter.mp (mem_filter.mp hg).1).1).2.2
        exact Prod.ext (Prod.ext (by linarith) a) (Prod.ext (by linarith) b)
  rw [card_product] at hb
  have ht : (links P Z).card ^ 2 ≤ P.card * (fans P Z).card :=
    twins_bound _ _ _ fun _ h => (mem_links.mp h).1
  have he : (selected P Z m).card + B.card = (fans P Z).card :=
    card_filter_add_card_filter_not _
  have h₁ : 2 * P.card * B.card ≤ (links P Z).card ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k ^ 2 by positivity)
    calc
      _ = m * B.card * P.card := by unfold m; ring
      _ ≤ Z.card * Z.card * P.card * P.card := Nat.mul_le_mul_right _ hb
      _ = (P.card * Z.card) ^ 2 := by ring
      _ ≤ (k * (links P Z).card) ^ 2 := Nat.pow_le_pow_left (links_lower P k) _
      _ = _ := by rw [mul_pow]
  rw [← he] at ht
  change (links P Z).card ^ 2 ≤ 2 * P.card * (selected P Z m).card
  nlinarith only [ht, h₁]

lemma square_lower (hp : 0 < P.card) (hk : 1 ≤ k) :
    (links P (popular P k)).card * (popular P k).card ^ 2 ≤
      4 * k ^ 3 * (kept P (popular P k) (2 * k ^ 2)).card := by
  let Z := popular P k
  let m := 2 * k ^ 2
  have hz : 0 < Z.card := pop_pos hp hk
  have ht : (selected P Z m).card ^ 2 ≤ (Z.card * P.card) * (kept P Z m).card := by
    rw [← card_product]
    apply twins_bound
    intro f hf
    obtain ⟨h, h', _⟩ := mem_twins.mp (mem_filter.mp hf).1
    exact mem_product.mpr ⟨(mem_links.mp h).2.1, (mem_links.mp h').2.2⟩
  let L := (links P Z).card
  change L * Z.card ^ 2 ≤ 4 * k ^ 3 * (kept P Z m).card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card ^ 3 * Z.card by positivity)
  calc
    _ = (P.card * Z.card) ^ 3 * L := by ring
    _ ≤ (k * L) ^ 3 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (links_lower P k) _)
    _ = k ^ 3 * (L ^ 2) ^ 2 := by ring
    _ ≤ k ^ 3 * (2 * P.card * (selected P Z m).card) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (selected_lower hp hk) _)
    _ = k ^ 3 * ((2 * P.card) ^ 2 * (selected P Z m).card ^ 2) := by rw [mul_pow]
    _ ≤ k ^ 3 * ((2 * P.card) ^ 2 * ((Z.card * P.card) * (kept P Z m).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    _ = _ := by ring

end

end KatzTao.Fixed.Mid
