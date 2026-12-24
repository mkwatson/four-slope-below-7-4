module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
For a fixed invariant the four permitted projections involve at most two
vertices, with coefficients invertible mod 3 after dropping zeros. This
restriction is preserved by telescoping two endpoint potentials.
-/
@[expose] public section

namespace KatzTao.Fixed
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Allowed homogeneous part of a scalar observation. -/
structure Read (I : Type) where
  /-- First coordinate index. -/
  i : I
  /-- Second coordinate index. -/
  j : I
  /-- Coefficient of the first coordinate. -/
  a : ℤ
  /-- Coefficient of the second coordinate. -/
  b : ℤ
  ha : a = 0 ∨ ¬ (3 : ℤ) ∣ a
  hb : b = 0 ∨ ¬ (3 : ℤ) ∣ b

/-- Evaluate the two-coordinate linear form. -/
def Read.eval (q : Read I) (x : I → ℤ) : ℤ := q.a * x q.i + q.b * x q.j

/-- Evaluate the indexed collection of linear forms. -/
def readings (q : J → Read I) : (I → ℤ) →ₗ[ℤ] (J → ℤ) where
  toFun x j := (q j).eval x
  map_add' x y := by funext j; simp [Read.eval]; ring
  map_smul' c x := by funext j; simp [Read.eval]; ring

private theorem primitive (L : (I → ℤ) →ₗ[ℤ] (J → ℤ))
    (h : Fintype.card J < Fintype.card I) :
    ∃ x : I → ℤ, L x = 0 ∧ ∃ i, ¬ (3 : ℤ) ∣ x i := by
  classical
  have hn : ¬ Function.Injective L := by
    intro hi
    exact h.not_ge (card_le_of_injective ℤ L hi)
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hn
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  let P (n : ℕ) := ∃ z : I → ℤ, L z = 0 ∧ ∃ k, z k ≠ 0 ∧ (z k).natAbs = n
  have hp : ∃ n, P n :=
    ⟨_, x - y, by rw [map_sub, he, sub_self], i, sub_ne_zero.mpr hi, rfl⟩
  obtain ⟨z, hz, k, hk, heq⟩ := Nat.find_spec hp
  refine ⟨z, hz, ?_⟩
  by_contra! hd
  choose w hw using hd
  have hz' : z = (3 : ℤ) • w := by funext l; simpa using hw l
  have hw' : L w = 0 := by
    rw [hz', map_smul] at hz
    funext l
    have he' := congrFun hz l
    simp at he' ⊢
    omega
  have hk' := hw k
  have hmin := Nat.find_min' hp (m := (w k).natAbs) ⟨w, hw', k, by omega, rfl⟩
  omega

private def cut (x : ℤ) : ℤ := if (3 : ℤ) ∣ x then 0 else x

private lemma cut_mul {a : ℤ} (ha : a = 0 ∨ ¬ (3 : ℤ) ∣ a) (x : ℤ) :
    cut (a * x) = a * cut x := by
  rcases ha with rfl | ha
  · simp [cut]
  · simp [cut, Int.prime_three.dvd_mul, ha, mul_ite]

omit [Fintype I] in
private lemma cut_row (r : Read I) (x : I → ℤ) (hr : r.eval x = 0) :
    r.eval (fun i => cut (x i)) = 0 := by
  unfold Read.eval at hr ⊢
  rw [← cut_mul r.ha, ← cut_mul r.hb, eq_neg_of_add_eq_zero_left hr]
  simp [cut]
  split <;> simp

/-- A direction invisible to the observations which never kills a target
difference unless it also fixes both incident values. -/
theorem direction (q : J → Read I) (h : Fintype.card J < Fintype.card I) :
    ∃ d : I → ℤ, (∃ i, d i ≠ 0) ∧ (∀ j, (q j).eval d = 0) ∧
      ∀ i k, 3 * d i + 2 * d k = 0 → d i = 0 ∧ d k = 0 := by
  obtain ⟨x, hx, i, hi⟩ := primitive (readings q) h
  refine ⟨fun k => cut (x k), ⟨i, ?_⟩, fun j => cut_row _ x (congrFun hx j), ?_⟩
  · simp only [cut, ite_eq_right hi]
    omega
  · intro j k he
    change 3 * cut (x j) + 2 * cut (x k) = 0 at he
    change cut (x j) = 0 ∧ cut (x k) = 0
    by_cases hk : (3 : ℤ) ∣ x k
    · have ek : cut (x k) = 0 := by simp [cut, hk]
      exact ⟨by omega, ek⟩
    · have ek : cut (x k) = x k := by simp [cut, hk]
      omega

/-- A single integer functional can separate any prescribed finite family
of integer vectors. Only the equalities included in that family are needed. -/
theorem separate (s : Finset (I → ℤ)) :
    ∃ f : (I → ℤ) →ₗ[ℤ] ℤ, Set.InjOn f s := by
  classical
  suffices ∀ t : Finset I, ∃ f : (I → ℤ) →ₗ[ℤ] ℤ,
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → ∀ i ∈ t, x i = y i by
    obtain ⟨f, hf⟩ := this univ
    exact ⟨f, fun x hx y hy he => funext fun i => hf x hx y hy he i (mem_univ _)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨g, hg⟩ := ih
    let bad : Finset ℤ := (s ×ˢ s).image fun a => (g a.1 - g a.2) / (a.2 i - a.1 i)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    refine ⟨g + c • LinearMap.proj i, ?_⟩
    intro x hx y hy he
    change g x + c * x i = g y + c * y i at he
    have hi : x i = y i := by
      by_contra hn
      apply hc
      apply mem_image.mpr
      refine ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, ?_⟩
      change (g x - g y) / (y i - x i) = c
      rw [show g x - g y = c * (y i - x i) by linarith]
      exact Int.mul_ediv_cancel _ (sub_ne_zero.mpr (Ne.symm hn))
    rw [hi] at he
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hg _ hx _ hy (add_right_cancel he) j hj

end KatzTao.Fixed
