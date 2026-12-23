module

public import KatzTao.Translate

/-! Quantitative alternative for the four projections. -/
@[expose] public section
namespace KatzTao.Splice
open Finset
open KatzTao.Walk
noncomputable section

variable {A E : Edges ℝ} {M P : ℕ}

private theorem root_cut (P : ℕ) :
    ∃ D : ℕ, D^21 ≤ P^20 ∧ P^20 < (D+1)^21 := by
  have ex : ∃ n : ℕ, P^20 < n^21 :=
    ⟨P+1, (Nat.pow_lt_pow_left (Nat.lt_succ_self P) (by decide : 20 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (Nat.succ_pos P) (by decide : 20 ≤ 21))⟩
  have h := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro he
    rw [he] at h
    simp at h
  refine ⟨Nat.find ex - 1, le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

private theorem balance {D W : ℕ} (hd : P^20 < (D+1)^21)
    (hw : (D+1)^13 * W^4 ≤ P^16) : (P*W)^21 ≤ P^40 := by
  by_cases hp : P = 0
  · simp [hp]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hp) 176)
  calc
    P^176 * ((P*W)^21)^4 = (P^20)^13 * (W^4)^21 := by ring
    _ ≤ ((D+1)^21)^13 * (W^4)^21 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd.le _)
    _ = ((D+1)^13 * W^4)^21 := by rw [mul_pow, ← pow_mul (D+1), ← pow_mul (D+1)]
    _ ≤ (P^16)^21 := Nat.pow_le_pow_left hw _
    _ = P^176 * (P^40)^4 := by ring

/-- A bound on the actual number of rectangles for which both lists are short. -/
theorem short_bound (g : Grid A M) (P : ℕ) :
    (short A P).card^21 ≤ 2^21 * M^42 * P^40 := by
  obtain ⟨D,hd,hd'⟩ := root_cut P
  obtain ⟨W,hw,hs⟩ := split g P D
  let U := max (D^2) (P*W)
  have hu : U^21 ≤ P^40 := by
    rcases le_total (D^2) (P*W) with h | h
    · rw [show U = P*W from max_eq_right h]
      exact balance hd' hw
    · rw [show U = D^2 from max_eq_left h]
      calc
        _ = (D^21)^2 := by ring
        _ ≤ (P^20)^2 := Nat.pow_le_pow_left hd _
        _ = _ := by ring
  have hc : (short A P).card ≤ 2 * M^2 * U := by
    apply hs.trans
    rw [mul_assoc (M^2) P W]
    have h₁ : D^2 ≤ U := le_max_left _ _
    have h₂ : P*W ≤ U := le_max_right _ _
    exact (Nat.add_le_add (Nat.mul_le_mul_left (M^2) h₁)
      (Nat.mul_le_mul_left (M^2) h₂)).trans (by ring_nf; exact le_rfl)
  calc
    _ ≤ (2 * M^2 * U)^21 := Nat.pow_le_pow_left hc _
    _ = 2^21 * M^42 * U^21 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

/-- Changing coordinates retains the two graph parameters. -/
def grid (E : Edges ℝ) := E.image fun e => (e.1+e.2,e.1)

lemma grid_size (E : Edges ℝ) : (grid E).card = E.card := by
  apply card_image_of_injOn
  intro a _ b _ he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext he.2 (by linarith)

lemma grid_ok (g : Graph E M) : Grid (grid E) M := by
  constructor
  · intro u hu v hv e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    simp only [diff] at e
    have eq := g.diff ha hb (by dsimp; linarith)
    rw [eq]
  · simpa [grid,image_image,Function.comp_def] using g.s
  · simpa [grid,image_image,Function.comp_def] using g.x
  · simpa [grid,image_image,Function.comp_def,ord] using g.y
  · refine le_trans (card_le_card ?_) g.t
    apply image_subset_iff.mpr
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨a,ha,by simp only [dbl]; ring⟩

theorem many_boxes (g : Graph E M) :
    E.card^4 ≤ M^4 * (boxes (grid E)).card := by
  have h := boxes_bound (grid E)
  rw [grid_size] at h
  exact h.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul
    (Nat.pow_le_pow_left (grid_ok g).s 2) (Nat.pow_le_pow_left (grid_ok g).x 2)).trans
    (by ring_nf; exact le_rfl)))

def crowded (A : Edges ℝ) (P : ℕ) := boxes A \ short A P

/-- Either the exponent improves or over half the rectangles have a long
list of mixed partners at one of their two ends. -/
theorem dichotomy (g : Graph E M) (P : ℕ) :
    E.card^84 ≤ 2^42 * M^126 * P^40 ∨
    (boxes (grid E)).card < 2 * (crowded (grid E) P).card := by
  by_cases h : (boxes (grid E)).card ≤ 2 * (short (grid E) P).card
  · left
    calc
      _ = (E.card^4)^21 := by ring
      _ ≤ (M^4 * (2 * (short (grid E) P).card))^21 :=
        Nat.pow_le_pow_left ((many_boxes g).trans (Nat.mul_le_mul_left _ h)) _
      _ = (M^4 * 2)^21 * (short (grid E) P).card^21 := by ring
      _ ≤ (M^4 * 2)^21 * (2^21 * M^42 * P^40) :=
        Nat.mul_le_mul_left _ (short_bound (grid_ok g) P)
      _ = _ := by ring
  · right
    have hh : short (grid E) P ⊆ boxes (grid E) := filter_subset _ _
    rw [crowded,card_sdiff_of_subset hh]
    omega

theorem real_alternative (E : Edges ℝ) (P : ℕ) :
    (diffs E).card^84 ≤ 2^42 * (scale E)^126 * P^40 ∨
    ∃ F ⊆ E, Graph F (scale E) ∧ F.card = (diffs E).card ∧
      (boxes (grid F)).card < 2 * (crowded (grid F) P).card := by
  obtain ⟨F,hs,g,hf⟩ := transversal E
  rcases dichotomy g P with h | h
  · exact .inl (hf ▸ h)
  · exact .inr ⟨F,hs,g,hf,h⟩

end
end KatzTao.Splice
