module

public import KatzTao.Fixed.Power
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.CharZero.Infinite

/-! Fixed slope systems. Each result counts distinct differences of an
arbitrary finite set, without a constant. -/
@[expose] public section
namespace KatzTao.Mid
open Finset KatzTao.Fixed.Splice KatzTao.Fixed.Mid
noncomputable section
set_option exponentiation.threshold 330000

/-- With common coordinate x the dual slopes of ±s/b are 1/(b−1)
and −1/(b+1). Writing the forms without division covers coincidences too. -/
theorem six_slope (E : Finset (ℝ × ℝ)) (b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => (1 - b) * p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => (1 + b) * p.1 - p.2).card ≤ M)
    (h₃ : (E.image fun p => b * p.1 + s * p.2).card ≤ M)
    (h₄ : (E.image fun p => b * p.1 - s * p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 184183 ≤ M ^ 322306 := by
  let C : Frame := {
    x := fun p => b * p.1
    z := fun p => s * p.2
    linX := by intro c p; simp only [combine]; ring
    linZ := by intro c p; simp only [combine]; ring
    sep := by
      intro p r e f
      exact Prod.ext (mul_left_cancel₀ hb e) (mul_left_cancel₀ hs f) }
  refine symmetric_six C (Small.mul hx b fun _ => rfl) (Small.mul hy s fun _ => rfl) ?_ ?_ ?_ ?_
  · exact Small.mul h₁ 1 (by intro p; simp only [C, delta]; ring)
  · exact Small.mul h₂ 1 (by intro p; simp only [C, delta]; ring)
  · exact Small.mul h₃ 1 (by intro p; simp only [C]; ring)
  · exact Small.mul h₄ (-1) (by intro p; simp only [C]; ring)

/-- The same fixed slopes in every real vector space, as in the
formulation of SD in Katz–Tao (2002), Definition 3.1. -/
theorem six_vector {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (E : Finset (V × V)) (b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => (1 - b) • p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => (1 + b) • p.1 - p.2).card ≤ M)
    (h₃ : (E.image fun p => b • p.1 + s • p.2).card ≤ M)
    (h₄ : (E.image fun p => b • p.1 - s • p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 184183 ≤ M ^ 322306 := by
  let D := E.image fun p => p.1 - p.2
  let I := (D ×ˢ D).filter fun p => p.1 ≠ p.2
  let v (i : ↥I) := i.val.1 - i.val.2
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v
    (fun i => sub_ne_zero.mpr (mem_filter.mp i.property).2)
  have hi : Set.InjOn f D := by
    intro x hx y hy eq
    by_contra h
    have hh := hf ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, h⟩⟩
    exact hh (show f (x - y) = 0 by rw [map_sub, eq, sub_self])
  let proj (p : V × V) : Point := (f p.1, f p.2)
  let G := E.image proj
  have image_eq (g : V × V → V) (r : Point → ℝ) (he : ∀ p, r (proj p) = f (g p)) :
      G.image r = (E.image g).image f := by
    unfold G
    rw [image_image, image_image]
    exact congrArg (fun k => E.image k) (funext he)
  have bound {g : V × V → V} (hg : (E.image g).card ≤ M)
      (r : Point → ℝ) (he : ∀ p, r (proj p) = f (g p)) : (G.image r).card ≤ M := by
    rw [image_eq g r he]
    exact card_image_le.trans hg
  have he : (G.image delta).card = D.card := by
    rw [image_eq (fun p => p.1 - p.2) delta (fun p => (map_sub f p.1 p.2).symm)]
    exact card_image_of_injOn hi
  change D.card ^ 184183 ≤ _
  rw [← he]
  refine six_slope G b s hb hs M (bound hx _ fun _ => rfl)
    (bound hy _ fun _ => rfl) (bound h₁ _ ?_) (bound h₂ _ ?_) (bound h₃ _ ?_) (bound h₄ _ ?_)
  all_goals intro p; simp [proj, smul_eq_mul]

/-- The degeneration b = 1 needs only five input slopes. -/
theorem five_slope (E : Finset (ℝ × ℝ)) (s : ℝ) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => 2 * p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => p.1 + s * p.2).card ≤ M)
    (h₃ : (E.image fun p => p.1 - s * p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 184183 ≤ M ^ 322306 := by
  refine six_slope E 1 s one_ne_zero hs M hx hy ?_ ?_ ?_ ?_
  · exact Small.mul hy (-1) (by intro p; ring)
  · exact Small.mul h₁ 1 (by intro p; ring)
  · exact Small.mul h₂ 1 (by intro p; ring)
  · exact Small.mul h₃ 1 (by intro p; ring)

/-- The input slopes 0, ∞, 1/2, −1/4, 5/3, −5/3 are six distinct slopes
in Katz–Tao (2002), Theorem 3.3. -/
theorem six_example (E : Finset (ℝ × ℝ)) :
    (E.image fun p => p.1 - p.2).card ^ 184183 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (max (E.image fun p => 2 * p.1 + p.2).card (E.image fun p => 4 * p.1 - p.2).card)
          (max (E.image fun p => 3 * p.1 + 5 * p.2).card
               (E.image fun p => 3 * p.1 - 5 * p.2).card))) ^ 322306 := by
  refine six_slope E 3 5 (by norm_num) (by norm_num) _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · refine Small.mul (f := fun p => 2 * p.1 + p.2) ?_ (-1) (by intro p; ring)
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine Small.mul (f := fun p => 4 * p.1 - p.2) ?_ 1 (by intro p; ring)
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- In coordinates x − t(x−y), scale t by 24 for the six-slope example
and by 15 for the five-slope example s=4. A copy of the four-slope system
with the same output must contain i, j, (i+j)/2 and (i+2j)/3. -/
def NoFour (T : Finset ℝ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, (i + j) / 2 ∈ T → (i + 2 * j) / 3 ∈ T → i = j

theorem six_no_four : NoFour {-8, 0, 8, 15, 24, 60} := by
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with h | h | h | h | h | h <;> subst i <;>
    rcases hj with h | h | h | h | h | h <;> subst j <;> norm_num

theorem five_no_four : NoFour {-15, 0, 12, 15, 20} := by
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with h | h | h | h | h <;> subst i <;>
    rcases hj with h | h | h | h | h <;> subst j <;> norm_num

end

end KatzTao.Mid
