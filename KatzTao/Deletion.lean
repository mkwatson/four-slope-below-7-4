module

public import KatzTao.Join

/-! Delete impossible readings of a sum before charging its entropy. -/

@[expose] public section

noncomputable section
open C3b Finset Real
namespace KatzTao.Flow

/-- Use the same classical equality on pairs as in the conditional copy construction. -/
local instance (priority := 2000) eqChoice (α β : Type) : DecidableEq (α × β) :=
  fun _ _ => Classical.propDecidable _

variable {Ω α β γ : Type} {P : FinProb Ω}

open scoped Classical in
/-- Probability of an event under the finite law. -/
def prob (P : FinProb Ω) (E : Ω → Prop) : ℝ := P.avg fun i => if E i then 1 else 0

lemma prob_nonneg (P : FinProb Ω) (E : Ω → Prop) : 0 ≤ prob P E := by
  unfold prob
  refine le_trans (P.avg_const 0).ge ?_
  exact P.avg_mono fun _ _ _ => by split <;> norm_num

lemma prob_mono {E F : Ω → Prop} (h : ∀ i ∈ P.supp, E i → F i) :
    prob P E ≤ prob P F := by
  apply P.avg_mono
  intro i hi _
  by_cases e : E i
  · simp [e, h i hi e]
  simp only [ite_eq_right e]
  split <;> norm_num

open scoped Classical in
/-- The missing product mass of any forbidden rectangle is a lower bound
for mutual information, in nats. -/
theorem delete_rectangle (u : Ω → α) (s : Ω → β) (A : α → Prop) (B : β → Prop)
    (no : ∀ i ∈ P.supp, A (u i) → ¬ B (s i)) :
    ent P (u ⋈ₑ s) + prob P (fun i => A (u i)) * prob P (fun i => B (s i)) ≤
      ent P u + ent P s := by
  let f := u ⋈ₑ s
  let q (p : α × β) := P.push u p.1 * P.push s p.2
  let U := P.supp.image u
  let S := P.supp.image s
  have total : ∑ p ∈ U ×ˢ S, q p = 1 := by
    simp only [q, sum_product, ← mul_sum, U, S, P.push_total, mul_one]
  have missing : ∑ p ∈ U.filter A ×ˢ S.filter B, q p =
      prob P (fun i => A (u i)) * prob P (fun i => B (s i)) := by
    rw [sum_product]
    simp only [q, ← mul_sum, ← sum_mul]
    unfold prob
    rw [← P.group u (fun x => if A x then 1 else 0),
        ← P.group s (fun x => if B x then 1 else 0)]
    simp [U, S, sum_filter]
  have bound : ∑ p ∈ P.supp.image f, q p +
      prob P (fun i => A (u i)) * prob P (fun i => B (s i)) ≤ 1 := by
    have dis : Disjoint (P.supp.image f) (U.filter A ×ˢ S.filter B) := by
      apply disjoint_left.mpr
      intro p hp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact no i hi (mem_filter.mp (mem_product.mp h).1).2 (mem_filter.mp (mem_product.mp h).2).2
    rw [← missing, ← sum_union dis, ← total]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ =>
      mul_nonneg (P.push_nonneg _ _) (P.push_nonneg _ _))
    refine union_subset ?_ (product_subset_product (filter_subset _ _) (filter_subset _ _))
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_image_of_mem _ hi⟩
  have info : ent P f - (ent P u + ent P s) ≤
      ∑ p ∈ P.supp.image f, q p - 1 := by
    rw [ent_avg, ent_avg, ent_avg, ← P.avg_add, ← P.avg_sub]
    let g := fun i => q (f i) / P.push f (f i)
    have avg : P.avg g ≤ ∑ p ∈ P.supp.image f, q p := by
      unfold g
      rw [← P.group f (fun p => q p / P.push f p)]
      apply sum_le_sum
      intro p _
      rcases (P.push_nonneg f p).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact mul_nonneg (P.push_nonneg _ _) (P.push_nonneg _ _)
      rw [mul_div_cancel₀ _ h.ne']
    refine le_trans ?_ (sub_le_sub avg (le_refl (1 : ℝ)))
    rw [← P.avg_const 1, ← P.avg_sub]
    apply P.avg_mono
    intro i hi wi
    have hu := P.push_pos u i hi wi
    have hs := P.push_pos s i hi wi
    have hf := P.push_pos f i hi wi
    have t := log_le_sub_one_of_pos (div_pos (mul_pos hu hs) hf)
    rw [log_div (mul_pos hu hs).ne' hf.ne', log_mul hu.ne' hs.ne'] at t
    change -log (P.push f (f i)) - (-log (P.push u (u i)) + -log (P.push s (s i))) ≤
      P.push u (u i) * P.push s (s i) / P.push f (f i) - 1
    linarith only [t]
  change ent P f + _ ≤ _
  linarith only [bound, info]

open scoped Classical in
/-- Two conditionally independent samples fall in a common event
at least as often as two independent samples do. -/
theorem copy_square {z : Ω → γ} {Q : FinProb (Ω × Ω)} (h : Copy P z Q)
    (E : Ω → Prop) :
    (prob P E) ^ 2 ≤ prob Q (fun p => E p.1 ∧ E p.2) := by
  let f i := (z i, decide (E i))
  let d t := P.push f (t, true)
  let m := prob P E
  let r t := Q.push (fun p => (f p.1, f p.2)) ((t, true), (t, true))
  have hz : Factors P z f := fun _ _ _ _ e => (Prod.mk.inj e).1
  have cell (t : γ) : 2 * m * d t - m ^ 2 * P.push z t ≤ r t := by
    by_cases a : ∃ i ∈ P.supp, f i = (t, true)
    · obtain ⟨i, hi, e⟩ := a
      have k := h.joint f f hz hz i hi i hi rfl
      have et : z i = t := (Prod.mk.inj e).1
      rw [e, et] at k
      unfold r
      rw [k]
      rcases (P.push_nonneg z t).eq_or_lt with b | b
      · have le : d t ≤ P.push z t := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => P.nonneg j)
          intro j hj
          exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (Prod.mk.inj (mem_filter.mp hj).2).1⟩
        have zero : d t = 0 := le_antisymm (le.trans b.ge) (P.push_nonneg _ _)
        simp [zero, ← b]
      apply (le_div_iff₀ b).mpr
      change _ ≤ d t * d t
      nlinarith only [sq_nonneg (d t - m * P.push z t)]
    · have zero : d t = 0 := by
        apply sum_eq_zero
        intro i hi
        exact (a ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩).elim
      rw [zero, mul_zero, zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (P.push_nonneg _ _))).trans
        (Q.push_nonneg _ _)
  let T := P.supp.image z
  have dm : ∑ t ∈ T, d t = m := by
    unfold d
    simp_rw [FinProb.push_indicator]
    unfold FinProb.avg
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single_of_mem (z i) (mem_image_of_mem _ hi)]
    · simp [f]
    intro j _ ne
    simp [f, Ne.symm ne]
  have rr : ∑ t ∈ T, r t ≤ prob Q (fun p => E p.1 ∧ E p.2) := by
    unfold r
    simp_rw [FinProb.push_indicator]
    unfold prob FinProb.avg
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    rw [sum_eq_single_of_mem (z p.1) (mem_image_of_mem z (h.mem p hp).1)]
    · simp [f, (h.mem p hp).2.2]
    intro j _ ne
    simp [f, Ne.symm ne]
  have sum := (sum_le_sum fun t (_ : t ∈ T) => cell t).trans rr
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, dm, show ∑ t ∈ T, P.push z t = 1 from
    P.push_total z] at sum
  change m ^ 2 ≤ _
  linarith only [sum]

/-- The row order stays fixed. A total at most twice the cut deletes
every sum whose possible ordinates are above twice the cut minus lo. -/
structure Cut (P : FinProb Ω) (x y : Ω → ℝ) where
  /-- Lower endpoint of the cut. -/
  lo : ℝ
  /-- Threshold of the cut. -/
  cut : ℝ
  /-- Sums excluded by the cut. -/
  removed : ℝ → Prop
  lower : ∀ i ∈ P.supp, lo ≤ y i
  delete : ∀ i ∈ P.supp, removed (x i + y i) → 2 * cut < lo + y i

/-- Mass charged to the cut. -/
def Cut.loss {x y : Ω → ℝ} (K : Cut P x y) :=
  (prob P fun i => y i ≤ K.cut) ^ 2 * prob P (fun i => K.removed (x i + y i))

lemma Cut.pos {x y : Ω → ℝ} (K : Cut P x y) : 0 ≤ K.loss :=
  mul_nonneg (sq_nonneg _) (prob_nonneg _ _)

end KatzTao.Flow
