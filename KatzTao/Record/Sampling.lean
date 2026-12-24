module

public import KatzTao.Record.Entropy

/-! Random selector reduction. Rather than summing over the product of all the
conditional laws we derandomise, one difference at a time. The supporting linear
functional (cross entropy at the original marginals) majorises entropy by Gibbs.
Its minimum on a fibre is at most the cost of every sample from that fibre. -/

@[expose] public section

noncomputable section
namespace C3b
open Finset Real
universe u

variable {Ω G : Type u} [AddCommGroup G]

/-- Negative logarithm of the probability of the observed value. -/
def cost (P : FinProb Ω) (f : Ω → G) (x : G) := -log (P.push f x)

open scoped Classical in
omit [AddCommGroup G] in
lemma selected_cost (P : FinProb Ω) (f : Ω → G) (r : Ω → Ω)
    (hr : ∀ i ∈ P.supp, 0 < P.w i → r i ∈ P.supp ∧ 0 < P.w (r i)) :
    ent P (fun i => f (r i)) ≤ P.avg (fun i => cost P f (f (r i))) := by
  apply gibbs P _ (P.push f) (P.push_nonneg _)
  · intro i hi hp
    exact P.push_pos f _ (hr i hi hp).1 (hr i hi hp).2
  · have hzero (a : G) (ha : a ∉ P.supp.image f) : P.push f a = 0 := by
      apply sum_eq_zero
      intro x hx
      exact False.elim (ha (mem_image.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩))
    rw [← P.push_total f]
    let A := P.supp.image fun i => f (r i)
    calc
      _ ≤ ∑ a ∈ A ∪ P.supp.image f, P.push f a :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => P.push_nonneg _ _)
      _ = _ := (sum_subset subset_union_right fun i _ hi => hzero i hi).symm

open scoped Classical in
/-- A single selector for arbitrary objectives on a difference fibre. -/
lemma pick_diff (P : FinProb Ω) (X Y : Ω → G) (C : Ω → ℝ) :
    ∃ r : Ω → Ω,
      (∀ i ∈ P.supp, 0 < P.w i → r i ∈ P.supp ∧ 0 < P.w (r i)) ∧
      (∀ i ∈ P.supp, ∀ j ∈ P.supp, X (r i) - Y (r i) = X (r j) - Y (r j) →
         X (r i) = X (r j) ∧ Y (r i) = Y (r j)) ∧
      ent P (fun i => (X (r i), Y (r i))) = ent P (fun i => X i - Y i) ∧
      P.avg (fun i => C (r i)) ≤ P.avg C := by
  let D i := X i - Y i
  let B (d : G) := P.supp.filter fun i => D i = d
  let A (d : G) := (B d).filter fun i => 0 < P.w i
  have ex (d : G) : ∃ i : Ω, (B d).Nonempty → i ∈ B d ∧
      ∀ j ∈ B d, 0 < P.w j → 0 < P.w i ∧ C i ≤ C j := by
    by_cases a : (A d).Nonempty
    · obtain ⟨i, h, m⟩ := exists_min_image (A d) C a
      exact ⟨i, fun _ => ⟨(mem_filter.mp h).1, fun j hj p =>
        ⟨(mem_filter.mp h).2, m j (mem_filter.mpr ⟨hj, p⟩)⟩⟩⟩
    by_cases b : (B d).Nonempty
    · obtain ⟨i, h⟩ := b
      exact ⟨i, fun _ => ⟨h, fun j hj p => False.elim (a ⟨j, mem_filter.mpr ⟨hj, p⟩⟩)⟩⟩
    obtain ⟨i, _⟩ := P.image_nonempty id
    exact ⟨i, fun h => False.elim (b h)⟩
  choose pick h using ex
  let r i := pick (D i)
  have mem (i) (hi : i ∈ P.supp) : i ∈ B (D i) := mem_filter.mpr ⟨hi, rfl⟩
  have spec (i) (hi : i ∈ P.supp) := h (D i) ⟨i, mem i hi⟩
  have hd (i) (hi : i ∈ P.supp) : D (r i) = D i := (mem_filter.mp (spec i hi).1).2
  have hr (i) (hi : i ∈ P.supp) (hp : 0 < P.w i) : r i ∈ P.supp ∧ 0 < P.w (r i) :=
    ⟨(mem_filter.mp (spec i hi).1).1, ((spec i hi).2 i (mem i hi) hp).1⟩
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro i hi j hj e
    change D (r i) = D (r j) at e
    rw [hd i hi, hd j hj] at e
    simp [r, e]
  · apply ent_eq_of_equiv
    intro i hi j hj
    change (X (r i), Y (r i)) = (X (r j), Y (r j)) ↔ D i = D j
    constructor
    · intro e
      rw [← hd i hi, ← hd j hj]
      exact congrArg (fun p : G × G => p.1 - p.2) e
    intro e; simp [r, e]
  · exact P.avg_mono fun i hi hp => ((spec i hi).2 i (mem i hi) hp).2

open scoped Classical in
/-- Uniform sampling of the difference set. -/
def uniform (s : Finset Ω) (h : s.Nonempty) : FinProb Ω where
  supp := s
  w x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg := by intro x; split <;> positivity
  total := by
    have e : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [sum_congr rfl (g := fun _ : Ω => (s.card : ℝ)⁻¹) (fun i hi => by simp [hi])]
    simp [e]
  outside := by intro i hi; simp [hi]

open scoped Classical in
lemma uniform_id (s : Finset Ω) (h : s.Nonempty) : ent (uniform s h) id = log s.card := by
  have he := ent_eq_log_card_uniform (uniform s h) id
  simp only [uniform, image_id] at he
  apply he
  intro x hx
  have hs : s.filter (fun y => y = x) = {x} := by ext i; simp; grind
  simp [FinProb.push, hs, hx]

open scoped Classical in
omit [AddCommGroup G] in
lemma ent_bound (P : FinProb Ω) (f : Ω → G) (s : Finset G) (m : ℕ)
    (hf : ∀ x ∈ P.supp, f x ∈ s) (hs : s.card ≤ m) : ent P f ≤ log m := by
  apply (ent_le_log_card P f).trans
  apply log_le_log
  · exact_mod_cast card_pos.mpr (P.image_nonempty f)
  exact_mod_cast le_trans (card_le_card (image_subset_iff.mpr hf)) hs

end C3b
