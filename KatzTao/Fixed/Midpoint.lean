module

public import KatzTao.Fixed.Popular

/-! The midpoint of an oriented pair can be read from two further
half-differences and the shared data of a square. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice
noncomputable section

variable {P Z Y : Line} {F : Plane} {k l q W H : ℕ}

/-- Edges with a fixed first coordinate. -/
def row (F : Plane) (a : ℝ) := F.filter fun e => e.1 = a

/-- Midpoint of the segment from `x` to `x - 2y`. -/
def mid (e : Point) := e.1 - e.2

/-- Uniform bound on the sizes of the midpoint fibres. -/
def Cap (F : Plane) (H : ℕ) := ∀ d, (F.filter fun e => mid e = d).card ≤ H

/-- Hypotheses for the midpoint count. -/
structure System (P Y : Line) (F : Plane) (W q H : ℕ) : Prop where
  pos : 0 < P.card
  size : Y.card ≤ W
  sub : F ⊆ links P Y
  deg : ∀ a ∈ P, W ≤ q * (row F a).card
  cap : Cap F H

lemma sum_lower {I J : Type} [DecidableEq J] {A : Finset I} {B : Finset J}
    (f : I → J) (hm : ∀ a ∈ A, f a ∈ B)
    (h : ∀ b ∈ B, W ≤ q * (A.filter fun a => f a = b).card) :
    B.card * W ≤ q * A.card := by
  rw [card_eq_sum_card_fiberwise (f := f) hm, mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma sum_upper {I J : Type} [DecidableEq J] {A : Finset I} {B : Finset J}
    (f : I → J) (hm : ∀ a ∈ A, f a ∈ B)
    (h : ∀ b ∈ B, q * (A.filter fun a => f a = b).card ≤ W) :
    q * A.card ≤ B.card * W := by
  rw [card_eq_sum_card_fiberwise (f := f) hm, mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

/-- A matched configuration with an extra ordinate. -/
abbrev Trial := Square × ℝ

/-- All matched configurations with an ordinate from the graph. -/
def trials (P Z : Line) (F : Plane) :=
  ((squares P Z) ×ˢ (F.image Prod.snd)).filter fun p => (origin p.1, p.2) ∈ F

lemma mem_trials {p : Trial} :
    p ∈ trials P Z F ↔ p.1 ∈ squares P Z ∧ (origin p.1, p.2) ∈ F := by
  refine ⟨fun h => ⟨(mem_product.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1, ?_⟩, h.2⟩⟩
  exact mem_image.mpr ⟨_, h.2, rfl⟩

/-- Initial difference of the two shifts. -/
def first (p : Trial) := v p.1 - u p.1

/-- Final shift determined by the trial. -/
def last (p : Trial) := u p.1 + v p.1 - t p.1 - p.2

/-- Trials selected by the initial difference. -/
def marked (P Z : Line) (F : Plane) (m : ℕ) :=
  (trials P Z F).filter fun p => first p ∈ popular P m

lemma trials_lower (g : System P Y F W q H) (hk : 1 ≤ k) :
    (links P (popular P k)).card * (popular P k).card ^ 2 * W ≤
    4 * q * k ^ 3 * (marked P (popular P k) F (2 * k ^ 2)).card := by
  let Z := popular P k
  let m := 2 * k ^ 2
  let T := (marked P Z F m).filter fun p => p.1 ∈ kept P Z m
  have h : (kept P Z m).card * W ≤ q * T.card := by
    refine sum_lower Prod.fst (fun _ h => (mem_filter.mp h).2) ?_
    intro s hs
    have hsq := kept_sub P Z m hs
    refine (g.deg _ (data_of hsq).base).trans (Nat.mul_le_mul_left q ?_)
    apply card_le_card_of_injOn (fun e => (s, e.2))
    · intro e he
      obtain ⟨ha, hb⟩ := mem_filter.mp he
      have h₁ : first (s, e.2) ∈ popular P m :=
        (mem_filter.mp (mem_twins.mp hs).1).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_trials.mpr
        ⟨hsq, by dsimp; rw [← hb]; exact ha⟩, h₁⟩, hs⟩, rfl⟩
    · intro e he f hf heq
      exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) (Prod.mk.inj heq).2
  calc
    _ ≤ (4 * k ^ 3 * (kept P Z m).card) * W := Nat.mul_le_mul_right _ (square_lower g.pos hk)
    _ = 4 * k ^ 3 * ((kept P Z m).card * W) := mul_assoc ..
    _ ≤ 4 * k ^ 3 * (q * (marked P Z F m).card) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))))
    _ = _ := by ac_rfl

/-- The four shift parameters of a trial. -/
def shifts (p : Trial) := (u p.1, v p.1, t p.1, p.2)

/-- Trials whose final shift lies in the exceptional set. -/
def rare (P Z : Line) (F : Plane) (l : ℕ) :=
  (trials P Z F).filter fun p => last p ∉ popular P l

/-- Holding the shifts fixed leaves only the starting point. The last
reading has to be represented between two translates of that point. -/
lemma rare_bound (g : System P Y F W q H) (Z : Line) (l : ℕ) :
    l * (rare P Z F l).card ≤ P.card * Z.card ^ 3 * W := by
  have h : l * (rare P Z F l).card ≤ (Z ×ˢ (Z ×ˢ (Z ×ˢ Y))).card * P.card := by
    refine sum_upper shifts ?_ ?_
    · intro p hp
      obtain ⟨hs, he⟩ := mem_trials.mp (mem_filter.mp hp).1
      have d := data_of hs
      exact mem_product.mpr ⟨d.hu, mem_product.mpr ⟨d.hv, mem_product.mpr
        ⟨d.ht, (mem_links.mp (g.sub he)).2.1⟩⟩⟩
    · rintro ⟨i, j, m, y⟩ _
      by_cases hz : i + j - m - y ∈ popular P l
      · have h₁ : ((rare P Z F l).filter fun p => shifts p = (i, j, m, y)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hm, he⟩ := mem_filter.mp hp
          simp only [shifts, Prod.mk.injEq] at he
          apply (mem_filter.mp hm).2
          simp only [last, he.1, he.2.1, he.2.2.1, he.2.2.2]
          exact hz
        rw [h₁, card_empty, mul_zero]
        exact Nat.zero_le _
      refine le_trans (Nat.mul_le_mul_left l ?_) (le_of_not_ge
        fun h => hz ((mem_pop g.pos).mpr h))
      apply card_le_card_of_injOn (fun p => origin p.1 - 2 * y)
      · intro p hp
        obtain ⟨hm, he⟩ := mem_filter.mp hp
        obtain ⟨hs, hy⟩ := mem_trials.mp (mem_filter.mp hm).1
        have d := data_of hs
        simp only [shifts, Prod.mk.injEq] at he
        have heq : origin p.1 - 2 * y - 2 * (i + j - m - y) = c p.1 + 2 * t p.1 - 2 * u p.1 := by
          unfold c
          linarith
        apply mem_starts.mpr
        rw [heq, ← he.2.2.2]
        exact ⟨(mem_links.mp (g.sub hy)).2.2, d.far⟩
      · intro p hp p' hp' eq
        have he := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        simp only [shifts, Prod.mk.injEq] at he
        exact Prod.ext (square_ext (mem_trials.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          (mem_trials.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
          (by linarith) he.1 he.2.1 he.2.2.1) he.2.2.2
  simp only [card_product] at h
  exact h.trans (by
    calc
      _ = P.card * Z.card ^ 3 * Y.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ g.size)

/-- The first two entries together specify a link. Subtracting the
second from the first and adding both remaining entries gives a-y. -/
def code (p : Trial) := ((c p.1 + 2 * t p.1, t p.1), first p, last p)

/-- Point read from the initial abscissa and the added ordinate. -/
def point (p : Trial) := (origin p.1, p.2)

/-- Trials satisfying the required conditions on the shifts. -/
def good (P Z : Line) (F : Plane) (m l : ℕ) :=
  (trials P Z F).filter fun p => first p ∈ popular P m ∧ last p ∈ popular P l

lemma recover (p : Trial) :
    mid (point p) = (code p).1.1 - (code p).1.2 + (code p).2.1 + (code p).2.2 := by
  simp only [mid, point, code, c, first, last]
  ring

lemma good_bound (g : System P Y F W q H) (Z : Line) (m l : ℕ) :
    (good P Z F m l).card ≤ (links P Z).card * (popular P m).card * (popular P l).card * H := by
  refine le_trans (card_le_mul_card_image_of_maps_to (s := good P Z F m l)
    (t := links P Z ×ˢ (popular P m ×ˢ popular P l)) (f := code) ?_ H ?_)
    (by simp only [card_product]; exact le_of_eq (by ring))
  · intro p hp
    obtain ⟨h, h₁, h₂⟩ := mem_filter.mp hp
    have hs := (mem_trials.mp h).1
    have d := data_of hs
    have hc : c p.1 + 2 * t p.1 ∈ P := by
      obtain ⟨hf, hg, he⟩ := mem_twins.mp hs
      have e := (mem_twins.mp hf).2.2
      have he' := (Prod.mk.inj he).2
      unfold c origin v t
      rw [e, he', sub_add_cancel]
      exact (mem_links.mp (mem_twins.mp hg).2.1).1
    refine mem_product.mpr ⟨mem_links.mpr ⟨hc, d.ht, ?_⟩, mem_product.mpr ⟨h₁, h₂⟩⟩
    change c p.1 + 2 * t p.1 - 2 * t p.1 ∈ P
    rw [add_sub_cancel_right]
    exact d.corner
  · intro k _
    refine le_trans (card_le_card_of_injOn point ?_ ?_)
      (g.cap (k.1.1 - k.1.2 + k.2.1 + k.2.2))
    · intro p hp
      obtain ⟨h, e⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_trials.mp (mem_filter.mp h).1).2, by rw [recover, e]⟩
    · intro p hp r hr eq
      have he := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
      simp only [point, code, c, first, Prod.mk.injEq] at he eq
      exact Prod.ext (square_ext (mem_trials.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        (mem_trials.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
        eq.1 (by linarith) (by linarith) he.1.2) eq.2

end

end KatzTao.Fixed.Mid
