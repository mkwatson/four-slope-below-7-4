module

public import KatzTao.Fixed.Growth

/-! Remove low-degree vertices using both orientations of each
midpoint. Only the original orientation counts towards the objective. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice
noncomputable section

variable {P Y : Line} {F : Plane} {W H q : ℕ}

/-- Reverse the segment by changing its origin and negating the shift. -/
def rev (p : Point) : Point := (p.1 - 2 * p.2, -p.2)

/-- The family together with all its reversals. -/
def both (F : Plane) := F ∪ F.image rev

/-- Segments whose two endpoints lie in the chosen subset. -/
def inside (F : Plane) (A : Line) := F.filter fun e => e.1 ∈ A ∧ (rev e).1 ∈ A

lemma rev_rev (p : Point) : rev (rev p) = p := by
  simp only [rev, Prod.ext_iff, neg_neg]
  exact ⟨by ring, trivial⟩

lemma cap_both (h : Cap F H) : Cap (both F) (2 * H) := by
  intro d
  let U := F.filter fun e => mid e = d
  have h₁ : ((both F).filter fun e => mid e = d) ⊆ U ∪ U.image rev := by
    intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h, hm⟩)
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h
    have ht : mid f = mid (rev f) := by simp only [mid, rev]; ring
    exact mem_union_right _ (mem_image_of_mem rev (mem_filter.mpr ⟨hf, ht.trans hm⟩))
  refine (card_le_card h₁).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (h d) (card_image_le.trans (h d))

lemma vertex_loss (F : Plane) (A : Line) (x : ℝ) :
    (inside F A).card ≤ (inside F (A.erase x)).card + 2 * (row (both (inside F A)) x).card := by
  let U := row (both (inside F A)) x
  have hs : inside F A ⊆ inside F (A.erase x) ∪ (U ∪ U.image rev) := by
    intro e he
    obtain ⟨hf, h₁, h₂⟩ := mem_filter.mp he
    by_cases hx : e.1 = x
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ he, hx⟩))
    by_cases hy : (rev e).1 = x
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨rev e, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ he), hy⟩, rev_rev e⟩))
    exact mem_union_left _ (mem_filter.mpr
      ⟨hf, mem_erase.mpr ⟨hx, h₁⟩, mem_erase.mpr ⟨hy, h₂⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)

lemma reduce (hs : F ⊆ links P Y) (hc : Cap F H) (hy : 2 * Y.card ≤ W)
    (hq : P.card * W < q * F.card) :
    ∃ A ⊆ P, System A (Y ∪ Y.image Neg.neg) (both (inside F A)) W (2 * q) (2 * H) := by
  let f (A : Line) : ℤ := ((q * (inside F A).card : ℕ) : ℤ) - ((A.card * W : ℕ) : ℤ)
  obtain ⟨A, ha, hm⟩ := exists_max_image P.powerset f ⟨P, mem_powerset_self _⟩
  have hsub := mem_powerset.mp ha
  have hfull : inside F P = F := by
    apply filter_true_of_mem
    intro e he
    have h := mem_links.mp (hs he)
    exact ⟨h.1, h.2.2⟩
  have hp := hm P (mem_powerset_self _)
  unfold f at hp
  rw [hfull] at hp
  have hne : 0 < A.card := by
    by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hz : (inside F A).card = 0 := by simp [inside, he]
    rw [hz, mul_zero] at hp
    omega
  refine ⟨A, hsub, hne, ?_, ?_, ?_, cap_both ?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add le_rfl card_image_le).trans
      (by rw [← two_mul]; exact hy))
  · intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨he, ha, hb⟩ := mem_filter.mp h
      exact mem_links.mpr ⟨ha, mem_union_left _ (mem_links.mp (hs he)).2.1, hb⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨he, h₁, h₂⟩ := mem_filter.mp he
    have h₃ : (rev (rev e)).1 ∈ A := by rwa [rev_rev]
    exact mem_links.mpr ⟨h₂, mem_union_right _ (mem_image_of_mem Neg.neg
      (mem_links.mp (hs he)).2.1), h₃⟩
  · intro a ha
    have h := hm (A.erase a) (mem_powerset.mpr ((erase_subset _ _).trans hsub))
    unfold f at h
    have h₁ : A.card * W = (A.erase a).card * W + W := by
      rw [← card_erase_add_one ha, add_mul, one_mul]
    have h₂ := Nat.mul_le_mul_left q (vertex_loss F A a)
    rw [mul_add, ← mul_assoc, mul_comm q 2] at h₂
    omega
  · exact fun d => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hc d)

theorem symmetric_bound {p n d : ℕ} (est : Estimate p n d) (hs : F ⊆ links P Y) (hc : Cap F H)
    (hy : 2 * Y.card ≤ W)
    (hf : 0 < F.card) :
    ∃ K : ℕ, K * F.card ≤ 64 * P.card * W ∧
      W ^ (p + n) ≤ K ^ d * P.card ^ p * (2 * H) ^ n := by
  let q := P.card * W / F.card + 1
  have hq : P.card * W < q * F.card :=
    (Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self _)
  have hb : F.card ≤ P.card * W := by
    have h := card_le_card (hs.trans (filter_subset _ _))
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨A, ha, g⟩ := reduce hs hc hy hq
  refine ⟨32 * q, ?_, ?_⟩
  · have h₁ : q * F.card ≤ P.card * W + P.card * W := by
      unfold q
      rw [add_mul, one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hb
    calc
      _ = 32 * (q * F.card) := mul_assoc ..
      _ ≤ 32 * (P.card * W + P.card * W) := Nat.mul_le_mul_left 32 h₁
      _ = _ := by ring
  · have hK : 0 < 2 * q := Nat.mul_pos (by decide) (Nat.succ_pos _)
    exact (est g hK (show 16 * (2 * q) ≤ 32 * q by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card ha) _)))

end

end KatzTao.Fixed.Mid
