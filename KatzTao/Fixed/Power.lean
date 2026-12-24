module

public import KatzTao.Fixed.Reduction

/-! Products over the reals and removal of a uniform multiplicative
constant. The argument uses natural powers throughout. -/
@[expose] public section

namespace KatzTao.Fixed.Mid
open Finset Splice Walk
noncomputable section
variable {E F : Plane} {M N T V : ℕ}

variable {C : Frame}

lemma Inputs.transfer (g : Inputs C E M T)
    (h : ∀ f, LinearReading f → Small E M f → Small F N f)
    (k : ∀ f, LinearReading f → Small E T f → Small F V f) : Inputs C F N V := by
  have step {U W : ℕ} (t : ∀ f, LinearReading f → Small E U f → Small F W f)
      (s a : ℝ) (hs : Dual C E M U s a) : Dual C F N W s a := by
    refine ⟨h _ ?_ hs.1, t _ ?_ hs.2⟩
    · intro c p
      unfold leftRead
      rw [C.linX c p]
      simp only [delta, combine]
      ring
    · intro c p
      unfold rightRead
      rw [C.linX c p, C.linZ c p]
      ring
  obtain ⟨a, b, hab, ha, hb⟩ := g.plus
  obtain ⟨i, j, hij, hi, hj⟩ := g.minus
  exact ⟨h _ C.linX g.base, h _ C.linZ g.shift,
    ⟨a, b, hab, step k _ _ ha, step h _ _ hb⟩, ⟨i, j, hij, step k _ _ hi, step h _ _ hj⟩⟩

lemma separate (g : Set.InjOn delta E) (h : Set.InjOn delta F) :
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
  exact Prod.ext (g (mem_product.mp hp).1 (mem_product.mp hr).1 h₁)
    (h (mem_product.mp hp).2 (mem_product.mp hr).2 h₂)

/-- Preserve all linear projection estimates, including the very same
dual parameters, on taking powers. -/
lemma product_graph (g : Set.InjOn delta E) (h : Set.InjOn delta F) :
    ∃ U : Plane, Set.InjOn delta U ∧ U.card = E.card * F.card ∧
      ∀ f, LinearReading f → (U.image f).card ≤ (E.image f).card * (F.image f).card := by
  obtain ⟨c, hc⟩ := separate g h
  let U := (E ×ˢ F).image (combine c)
  have hin : Set.InjOn (combine c) (E ×ˢ F : Finset Box) := fun _ hp _ hr he =>
    hc hp hr (congrArg delta he)
  refine ⟨U, ?_, (card_image_of_injOn hin).trans (card_product ..), ?_⟩
  · intro p hp r hr he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
    exact congrArg (combine c) (hc ha hb he)
  · intro f hf
    have hs : U.image f ⊆ ((E.image f) ×ˢ (F.image f)).image (fun z => z.1 + c * z.2) := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨h₁, h₂⟩ := mem_product.mp hr
      exact mem_image.mpr ⟨(f r.1, f r.2), mem_product.mpr
        ⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂⟩, (hf c r).symm⟩
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    rw [card_product]

lemma power_graph (g : Admissible C E M T) (n : ℕ) :
    ∃ U : Plane, Admissible C U (M ^ (n + 1)) (T ^ (n + 1)) ∧ U.card = E.card ^ (n + 1) := by
  have aux (k : ℕ) : ∃ U : Plane, Set.InjOn delta U ∧ U.card = E.card ^ (k + 1) ∧
      ∀ f, LinearReading f → (U.image f).card ≤ (E.image f).card ^ (k + 1) := by
    induction k with
    | zero => exact ⟨E, g.diff, by simp, fun _ _ => by simp⟩
    | succ k ih =>
      obtain ⟨U, h, he, hu⟩ := ih
      obtain ⟨V, hv, ev, hw⟩ := product_graph h g.diff
      refine ⟨V, hv, ?_, ?_⟩
      · rw [ev, he, ← pow_succ]
      · intro f hf
        rw [pow_succ]
        exact (hw f hf).trans (Nat.mul_le_mul_right _ (hu f hf))
  obtain ⟨U, h, he, hu⟩ := aux n
  have bound (A : ℕ) (f : Point → ℝ) (hf : LinearReading f) (hm : Small E A f) :
      Small U (A ^ (n + 1)) f := (hu _ hf).trans (Nat.pow_le_pow_left hm _)
  exact ⟨U, ⟨g.toInputs.transfer (bound M) (bound T), h⟩, he⟩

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

/-- Eliminate the inverse density with the exponents left symbolic.
The two equalities express cancellation of L and M respectively. -/
lemma eliminate {L K p n d a b : ℕ} (hm : 0 < M) (hl : M ≤ L)
    (ha : a + n = 4 * d + 2 * p) (hb : b + (p + 2 * n) = 6 * d + 4 * p)
    (h₁ : K * L ^ 4 ≤ 32768 * M ^ 6 * T)
    (h₂ : M ^ (p + 2 * n) * L ^ (2 * p) ≤ K ^ d * (32 * M ^ 4 * T) ^ p * (4 * L) ^ n) :
    L ^ a ≤ (32768 ^ d * 32 ^ p * 4 ^ n) * (M ^ b * T ^ (d + p)) := by
  have hn := hm.trans_le hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M ^ (p + 2 * n) * L ^ n by positivity)
  calc
    _ = (M ^ (p + 2 * n) * L ^ (2 * p)) * (L ^ 4) ^ d := by
      rw [mul_assoc, ← pow_add L n, add_comm n a, ha, ← pow_mul L 4]
      ring
    _ ≤ (K ^ d * (32 * M ^ 4 * T) ^ p * (4 * L) ^ n) * (L ^ 4) ^ d := Nat.mul_le_mul_right _ h₂
    _ = (K * L ^ 4) ^ d * (32 * M ^ 4 * T) ^ p * (4 * L) ^ n := by
      rw [mul_pow K]
      ring
    _ ≤ (32768 * M ^ 6 * T) ^ d * (32 * M ^ 4 * T) ^ p * (4 * L) ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _))
    _ = _ := by
      have hM : (M ^ 6) ^ d * (M ^ 4) ^ p = M ^ b * M ^ (p + 2 * n) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← hb, pow_add]
      simp only [mul_pow]
      rw [pow_add T]
      calc
        _ = ((M ^ 6) ^ d * (M ^ 4) ^ p) * (32768 ^ d * 32 ^ p * 4 ^ n * L ^ n * (T ^ d * T ^
            p)) := by ring
        _ = _ := by rw [hM]; ring

theorem graph_bound {p n d a b : ℕ} (est : Estimate p n d)
    (ha : a + n = 4 * d + 2 * p) (hb : b + (p + 2 * n) = 6 * d + 4 * p)
    (ha₀ : a ≠ 0) (hab : a ≤ b) (g : Admissible C E M T) :
    E.card ^ a ≤ M ^ b * T ^ (d + p) := by
  by_cases he : E.card = 0
  · rw [he, zero_pow ha₀]
    exact Nat.zero_le _
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
  have hm : 0 < M := (card_pos.mpr ⟨C.x x, mem_image_of_mem _ hx⟩).trans_le g.base
  have ht : 0 < T := by
    obtain ⟨u, _, _, hu, _⟩ := g.plus
    exact (card_pos.mpr ⟨rightRead C 1 u x, mem_image_of_mem _ hx⟩).trans_le hu.2
  by_cases hl : E.card ≤ M
  · exact (Nat.pow_le_pow_left hl _).trans
      ((Nat.pow_le_pow_right hm hab).trans (Nat.le_mul_of_pos_right _ (pow_pos ht _)))
  apply remove_constant (C := 32768 ^ d * 32 ^ p * 4 ^ n)
  intro i
  obtain ⟨U, h, hU⟩ := power_graph g i
  have hu : M ^ (i + 1) ≤ U.card := by
    rw [hU]
    exact Nat.pow_le_pow_left (le_of_not_ge hl) _
  obtain ⟨K, h₁, h₂⟩ := reduction est h (pow_pos hm _) (pow_pos ht _) hu
  have he' := eliminate (pow_pos hm _) hu ha hb h₁ h₂
  rw [hU, ← pow_mul, ← pow_mul M, ← pow_mul T, Nat.mul_comm (i + 1) a,
    Nat.mul_comm (i + 1) b, Nat.mul_comm (i + 1) (d + p), pow_mul, pow_mul M, pow_mul T,
        ← mul_pow] at he'
  exact he'

theorem weighted_bound {p n d a b : ℕ} (est : Estimate p n d)
    (ha : a + n = 4 * d + 2 * p) (hb : b + (p + 2 * n) = 6 * d + 4 * p)
    (ha₀ : a ≠ 0) (hab : a ≤ b) (g : Inputs C E M T) :
    (E.image delta).card ^ a ≤ M ^ b * T ^ (d + p) := by
  obtain ⟨F, hs, h, he⟩ := transversal E
  have small (A : ℕ) (f : Point → ℝ) (_ : LinearReading f) (hf : Small E A f) :
      Small F A f := (card_le_card (image_mono f hs)).trans hf
  have hi : Admissible C F M T := ⟨g.transfer (small M) (small T), h.diff⟩
  change (diffs E).card ^ a ≤ _
  rw [← he]
  exact graph_bound est ha hb ha₀ hab hi

set_option exponentiation.threshold 330000

/-- Any two dual pairs for each sign suffice. No injectivity assumption
is imposed on the input set. -/
theorem paired_bound (g : Inputs C E M M) : (E.image delta).card ^ 184183 ≤ M ^ 322306 := by
  have h := weighted_bound (a := 184183) (b := 276118) midpoint_bound
    rfl rfl (by decide) (by decide) g
  rw [← pow_add] at h
  exact h

lemma Small.mul {f g : Point → ℝ} (h : Small E M f) (c : ℝ)
    (he : ∀ p, g p = c * f p) : Small E M g := by
  have hs : E.image g ⊆ (E.image f).image (fun x => c * x) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_, mem_image_of_mem _ hp, (he p).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans h)

/-- A symmetric six-reading family. X, Z and the four forms
d ± X, Z ± X all have at most M values. -/
theorem symmetric_six (C : Frame) (hx : Small E M C.x) (hz : Small E M C.z)
    (hl : Small E M fun p => delta p - C.x p)
    (hr : Small E M fun p => delta p + C.x p)
    (hp : Small E M fun p => C.z p + C.x p)
    (hm : Small E M fun p => C.z p - C.x p) :
    (E.image delta).card ^ 184183 ≤ M ^ 322306 := by
  have ha : Small E M (leftRead C 1) := hl.mul 1 (by intro p; unfold leftRead; ring)
  have hb : Small E M (leftRead C (-1)) := hr.mul 1 (by intro p; unfold leftRead; ring)
  refine paired_bound (C := C) ⟨hx, hz,
    ⟨1, -1, by norm_num, ⟨ha, ?_⟩, ⟨hb, ?_⟩⟩,
    ⟨1, -1, by norm_num, ⟨ha, ?_⟩, ⟨hb, ?_⟩⟩⟩
  · exact hp.mul 1 (by intro p; unfold rightRead; ring)
  · exact hm.mul 1 (by intro p; unfold rightRead; ring)
  · exact hm.mul (-1) (by intro p; unfold rightRead; ring)
  · exact hp.mul (-1) (by intro p; unfold rightRead; ring)

/-- The frame with the sum as its first reading. -/
def sumFrame : Frame where
  x := sumOf
  z := Prod.snd
  linX := by intro c p; simp only [sumOf, combine]; ring
  linZ := by intro c p; rfl
  sep := by
    intro p r e f
    unfold sumOf at e
    exact Prod.ext (by linarith) f

/-- The four input projections are x, y, x+y, x+2y. The output is x-y. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 184183 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 322306 := by
  let M := scale E
  have hx : Small E M Prod.fst := (le_max_left _ _).trans (le_max_left _ _)
  have hy : Small E M Prod.snd := (le_max_right _ _).trans (le_max_left _ _)
  have hs : Small E M sumOf := (le_max_left _ _).trans (le_max_right _ _)
  have ht : Small E M twice := (le_max_right _ _).trans (le_max_right _ _)
  refine symmetric_six sumFrame hs hy ?_ ?_ ?_ ?_
  · exact hy.mul (-2) (by intro p; simp only [sumFrame, delta, sumOf]; ring)
  · exact hx.mul 2 (by intro p; simp only [sumFrame, delta, sumOf]; ring)
  · exact ht.mul 1 (by intro p; simp only [sumFrame, twice, sumOf]; ring)
  · exact hx.mul (-1) (by intro p; simp only [sumFrame, sumOf]; ring)

theorem strict_gain : 4 * 322306 + 57 = 7 * 184183 := by decide

end

end KatzTao.Fixed.Mid
