module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Count collisions and take one point per output value. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {I J : Type} [DecidableEq J]

/-- Ordered pairs of elements with equal keys. -/
def twins (F : Finset I) (k : I → J) :=
  (F ×ˢ F).filter fun p => k p.1 = k p.2

lemma mem_twins {F : Finset I} {k : I → J} {p : I × I} :
    p ∈ twins F k ↔ p.1 ∈ F ∧ p.2 ∈ F ∧ k p.1 = k p.2 := by
  simp [twins, and_assoc]

theorem twins_bound (F : Finset I) (k : I → J) (U : Finset J)
    (h : ∀ i ∈ F, k i ∈ U) :
    F.card ^ 2 ≤ U.card * (twins F k).card := by
  let A (j : J) := F.filter fun i => k i = j
  have hm : ∀ p ∈ twins F k, k p.1 ∈ U := fun p hp => h _ (mem_twins.mp hp).1
  have hsum : (twins F k).card = ∑ j ∈ U, (A j).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : I × I => k p.1) hm]
    apply sum_congr rfl
    intro j _
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_twins, A, mem_product]
    grind
  rw [hsum, card_eq_sum_card_fiberwise (f := k) h]
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) fun j => (A j).card
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using hc

/-- A point in the real plane. -/
abbrev Point := ℝ × ℝ

/-- An ordered pair of points. -/
abbrev Box := Point × Point

/-- A finite subset of the real line. -/
abbrev Line := Finset ℝ

/-- A finite set of points in the plane. -/
abbrev Plane := Finset Point

/-- A finite family of ordered pairs of points. -/
abbrev Pairs := Finset Box

/-- The sum projection. -/
def sumOf (e : Point) := e.1 + e.2

/-- The projection sending `(x, y)` to `x + 2y`. -/
def twice (e : Point) := e.1 + 2 * e.2

/-- Difference of the two coordinates. -/
def delta (e : Point) := e.1 - e.2

/-- Projection bounds and difference injectivity for the graph. -/
structure Graph (E : Plane) (M : ℕ) : Prop where
  diff : Set.InjOn (fun e : Point => e.1 - e.2) E
  x : (E.image Prod.fst).card ≤ M
  y : (E.image Prod.snd).card ≤ M
  s : (E.image (fun e => e.1 + e.2)).card ≤ M
  t : (E.image (fun e => e.1 + 2 * e.2)).card ≤ M

/-- Set of differences realized by the graph. -/
def diffs (E : Plane) := E.image fun e => e.1 - e.2

/-- Largest cardinality among the specified projections. -/
def scale (E : Plane) :=
  max (max (E.image Prod.fst).card (E.image Prod.snd).card)
    (max (E.image fun e => e.1 + e.2).card (E.image fun e => e.1 + 2 * e.2).card)

theorem transversal (E : Plane) :
    ∃ F ⊆ E, Graph F (scale E) ∧ F.card = (diffs E).card := by
  let d (e : ℝ × ℝ) := e.1 - e.2
  have h : Set.SurjOn d (E : Set (ℝ × ℝ)) (diffs E) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact ⟨e, he, rfl⟩
  obtain ⟨F, hs, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ h
  have hs' : F ⊆ E := hs
  have hm (f : ℝ × ℝ → ℝ) := card_le_card (image_mono f hs')
  refine ⟨F, hs', ⟨hi, ?_, ?_, ?_, ?_⟩, (card_image_of_injOn hi).symm.trans (congrArg card he)⟩
  · exact (hm _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hm _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hm _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hm _).trans ((le_max_right _ _).trans (le_max_right _ _))

end

end KatzTao.Mid
