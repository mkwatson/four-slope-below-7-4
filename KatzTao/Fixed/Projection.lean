module

public import KatzTao.Fixed.Mass
public import Mathlib.Data.Set.Finite.Basic

/-! Specialization to arbitrary finite real point sets. The multiplicity
hypothesis can also be checked on any one transversal of the differences. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset

noncomputable section
variable {E : Edges ℝ} {k H M : ℕ}

/-- Set of differences realized by the graph. -/
def diffs (E : Edges ℝ) := E.image fun e => e.1 - e.2

/-- Largest cardinality among the specified projections. -/
def scale (E : Edges ℝ) :=
  max (max (E.image Prod.fst).card (E.image Prod.snd).card)
    (max (E.image fun e => e.1 + e.2).card (E.image fun e => e.1 + 2 * e.2).card)

theorem transversal (E : Edges ℝ) :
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

theorem projection_bound (E : Edges ℝ) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts (states E) k s).card ≤ H) :
    (diffs E).card ^ (4 * k + 2) ≤ (14 * (k + 1)) ^ (2 * k + 1) * (scale E) ^ (7 * k + 3) * H := by
  obtain ⟨F, hs, g, he⟩ := transversal E
  have hv : states F ⊆ states E := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_states.mp hx
    exact mem_states.mpr ⟨hs hl, hs hr⟩
  rw [← he]
  exact conditional g hH fun s =>
    (card_le_card (filter_subset_filter _ (blocks_mono hv k))).trans (hh s)

theorem two_joins (E : Edges ℝ) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts (states E) 2 s).card ≤ H) :
    (diffs E).card ^ 10 ≤ 42 ^ 5 * (scale E) ^ 17 * H :=
  projection_bound E hH hh

/-- Explicit subcritical example of the conditional bound. The input
hypothesis H^5 ≤ M^2 is a restriction on translation multiplicities. -/
theorem sparse_two_joins (E : Edges ℝ) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts (states E) 2 s).card ≤ H) (hs : H ^ 5 ≤ (scale E) ^ 2) :
    (diffs E).card ^ 50 ≤ 42 ^ 25 * (scale E) ^ 87 := by
  calc
    _ = ((diffs E).card ^ 10) ^ 5 := by rw [← pow_mul]
    _ ≤ (42 ^ 5 * (scale E) ^ 17 * H) ^ 5 := Nat.pow_le_pow_left (two_joins E hH hh) _
    _ = (42 ^ 25 * (scale E) ^ 85) * H ^ 5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (42 ^ 25 * (scale E) ^ 85) * (scale E) ^ 2 := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [mul_assoc, ← pow_add]

end

end KatzTao.Fixed.Walk
