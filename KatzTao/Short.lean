module

public import KatzTao.Tensor

/-! A standalone proof below 7/4. No second pairing or dyadic split. -/
@[expose] public section
namespace KatzTao.Short
open Finset KatzTao.Mid
noncomputable section

variable {P Y : Line} {F E : Plane} {k W M q H K : ℕ}

lemma seed (g : System P Y F W q H) : W ≤ 2 * q * (popular P (2 * q)).card := by
  have lo : P.card * W ≤ q * F.card :=
    sum_lower Prod.fst (fun _ h => (mem_links.mp (g.sub h)).1) g.deg
  let Z := localPop P P (2 * q)
  let A := F.filter fun p => p.2 ∈ Z
  let B := F.filter fun p => p.2 ∉ Z
  have h₁ : A.card ≤ P.card * (popular P (2 * q)).card := by
    rw [← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨ha, hb⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_links.mp (g.sub ha)).1, (mem_filter.mp hb).1⟩
  have h₂ : 2 * q * B.card ≤ W * P.card := by
    refine le_trans (rare_count g.pos Prod.snd Prod.fst Prod.snd ?_ ?_ ?_)
      (Nat.mul_le_mul_right _ g.size)
    · exact fun _ h => (mem_links.mp (g.sub h)).2.1
    · intro e he
      obtain ⟨ha, _, hb⟩ := mem_links.mp (g.sub he)
      exact ⟨ha, ha, hb⟩
    · exact fun _ _ _ _ he => ⟨he, fun h => Prod.ext h he⟩
  have he : A.card + B.card = F.card := card_filter_add_card_filter_not _
  rw [← he] at lo
  apply Nat.le_of_mul_le_mul_left _ g.pos
  nlinarith only [lo, h₂, Nat.mul_le_mul_left q h₁]

/-- Cardinality estimate for popular shifts at each positive threshold. -/
def Stage (P : Line) (W K H d n a b : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → (popular P k).card ^ d * W ^ n ≤
    K ^ a * (2 * k) ^ b * P.card ^ d * H ^ n

lemma advance (g : System P Y F W q H) (hq : 0 < q) (hc : 16 * q ≤ K)
    {d n a b : ℕ} (ih : Stage P W K H d n a b) :
    Stage P W K H (2 * d) (2 * n + d) (2 * a + b + d) (6 * b + 3 * d) := by
  intro k hk
  let Z := popular P k
  let J := (links P Z).card
  have hp := g.pos
  have hz : 0 < Z.card := pop_pos hp hk
  have h := links_lower P k
  have hj : 0 < J := Nat.pos_of_ne_zero fun he => by
    change _ ≤ k * J at h
    rw [he, mul_zero] at h
    exact (Nat.mul_pos hp hz).not_ge h
  have lo : J * Z.card ≤ k * (fans P Z (links P Z)).card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    change P.card * Z.card ≤ k * J at h
    nlinarith only [Nat.mul_le_mul_left J h, Nat.mul_le_mul_left k (fan_square P Z)]
  let r := 2 * k * k
  let s := 8 * q * k ^ 2 * k ^ 2
  have hh : Z.card ^ 2 * W ≤ K * (2 * k) ^ 3 * (popular P r).card * (popular P s).card * H := by
    rw [sq Z.card]
    refine (grow_pair g (Finset.Subset.refl _) hz hj hk lo h).trans ?_
    have hw : 8 * q * k ^ 2 * k ≤ K * (2 * k) ^ 3 :=
      (show 8 * q * k ^ 2 * k = 8 * q * k ^ 3 by ring).le.trans
        (Nat.mul_le_mul (by omega : 8 * q ≤ K) (Nat.pow_le_pow_left (by omega : k ≤ 2 * k) 3))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw))
  have hr : 2 * r * (2 * s) ≤ K * (2 * k) ^ 6 := by
    refine le_trans ?_ (Nat.mul_le_mul_right ((2 * k) ^ 6) hc)
    unfold r s
    ring_nf
    gcongr
    all_goals norm_num
  have pair : ((popular P r).card * (popular P s).card) ^ d * W ^ (2 * n) ≤
      K ^ (2 * a) * (K * (2 * k) ^ 6) ^ b * P.card ^ (2 * d) * H ^ (2 * n) := by
    refine le_trans (b := K ^ (2 * a) * (2 * r * (2 * s)) ^ b * P.card ^ (2 * d) * H ^ (2 * n)) ?_
        (by gcongr)
    have hv := Nat.mul_le_mul (ih r (by change 0 < r; unfold r; positivity))
      (ih s (by change 0 < s; unfold s; positivity))
    simp only [mul_pow]
    convert hv using 1 <;> ring_nf
  calc
    _ = (Z.card ^ 2 * W) ^ d * W ^ (2 * n) := by unfold Z; ring
    _ ≤ (K * (2 * k) ^ 3 * (popular P r).card * (popular P s).card * H) ^ d * W ^ (2 * n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh d)
    _ = (K * (2 * k) ^ 3 * H) ^ d * (((popular P r).card * (popular P s).card) ^ d * W ^ (2 * n)) :=
        by
      simp only [mul_pow]; ring
    _ ≤ (K * (2 * k) ^ 3 * H) ^ d * (K ^ (2 * a) * (K * (2 * k) ^ 6) ^ b * P.card ^ (2 * d) * H ^ (2
        * n)) :=
      Nat.mul_le_mul_left _ pair
    _ = _ := by generalize 2 * k = x; simp only [mul_pow]; ring

set_option exponentiation.threshold 18000

lemma five (g : System P Y F W q H) (hq : 0 < q) (hc : 16 * q ≤ K) :
    W ^ 7 ≤ K ^ 1064 * P.card ^ 2 * H ^ 5 := by
  have h₀ : Stage P W K H 1 0 0 1 := by
    intro k _
    simp only [pow_zero, pow_one, one_mul, mul_one]
    exact (pop_bound g.pos k).trans (Nat.mul_le_mul_right _ (by omega))
  have h₁ := advance g hq hc h₀
  have h₂ := advance g hq hc h₁
  have h₃ := advance g hq hc h₂
  have h₄ := advance g hq hc h₃
  have h₅ : Stage P W K H 32 80 3408 13584 := advance g hq hc h₄
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  calc
    _ = W ^ 32 * W ^ 80 := by ring
    _ ≤ (K * (popular P (2 * q)).card) ^ 32 * W ^ 80 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        ((seed g).trans (Nat.mul_le_mul_right _ (by omega : 2 * q ≤ K))) 32)
    _ = K ^ 32 * ((popular P (2 * q)).card ^ 32 * W ^ 80) := by rw [mul_pow, mul_assoc]
    _ ≤ K ^ 32 * (K ^ 3408 * (2 * (2 * q)) ^ 13584 * P.card ^ 32 * H ^ 80) :=
      Nat.mul_le_mul_left _ (h₅ _ (by omega : 1 ≤ 2 * q))
    _ ≤ K ^ 32 * (K ^ 3408 * K ^ 13584 * P.card ^ 32 * H ^ 80) := by gcongr; omega
    _ = _ := by ring

/-- Eliminate the inverse-density parameter without estimating roots. -/
lemma eliminate {L K a b : ℕ} (hm : 0 < M) (hl : M ≤ L)
    (h₁ : K * L ^ 4 ≤ a * M ^ 7) (h₂ : M ^ 2 ≤ b * K ^ 1064 * L) :
    L ^ 4255 ≤ (b * a ^ 1064) * M ^ 7446 := by
  have hn := hm.trans_le hl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M ^ 2 * L by positivity)
  calc
    _ = M ^ 2 * (L ^ 4) ^ 1064 := by
      rw [mul_assoc, ← pow_mul, ← pow_succ']
    _ ≤ (b * K ^ 1064 * L) * (L ^ 4) ^ 1064 := Nat.mul_le_mul_right _ h₂
    _ = b * L * (K * L ^ 4) ^ 1064 := by rw [mul_pow]; ac_rfl
    _ ≤ b * L * (a * M ^ 7) ^ 1064 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = _ := by
      rw [mul_pow, ← pow_mul]
      rw [show M ^ (7 * 1064) = M ^ 2 * M ^ 7446 by rw [← pow_add]]
      ac_rfl

lemma graph_bound (g : Graph E M) : E.card ^ 4255 ≤ M ^ 7446 := by
  by_cases hl : E.card ≤ M
  · by_cases hz : M = 0
    · have hzero := Nat.eq_zero_of_le_zero (hl.trans hz.le)
      simp [hz, hzero]
    exact (Nat.pow_le_pow_left hl _).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide))
  have hm : 0 < M := Nat.pos_of_ne_zero fun hz => by
    have he := image_eq_empty.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (g.x.trans hz.le)))
    simp [he] at hl
  apply remove_constant (C := 1048576 * 131072 ^ 1064)
  intro n
  obtain ⟨U, h, hU⟩ := power_graph g n
  have hu : M ^ (n + 1) ≤ U.card := by rw [hU]; exact Nat.pow_le_pow_left (le_of_not_ge hl) _
  have hp : 0 < M ^ (n + 1) := pow_pos hm _
  obtain ⟨P, F, q, H, hq, sys, hn, hh, hk⟩ := setup h hp hu
  let B := M ^ (n + 1)
  let K := 64 * q
  have hw : B ^ 7 ≤ K ^ 1064 * P.card ^ 2 * H ^ 5 :=
    (Nat.pow_le_pow_left (by omega : B ≤ 2 * B) _).trans
      (five sys hq (by unfold K; omega))
  have hc : B ^ 2 ≤ 1048576 * K ^ 1064 * U.card := by
    have hpos := hp.trans_le hu
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B ^ 10 * U.card ^ 4 by unfold B; positivity)
    calc
      _ = B ^ 5 * U.card ^ 4 * B ^ 7 := by ring
      _ ≤ B ^ 5 * U.card ^ 4 * (K ^ 1064 * P.card ^ 2 * H ^ 5) := Nat.mul_le_mul_left _ hw
      _ = K ^ 1064 * (P.card * U.card ^ 2) ^ 2 * (H * B) ^ 5 := by ring
      _ ≤ K ^ 1064 * (32 * B ^ 5) ^ 2 * (4 * U.card) ^ 5 := by gcongr
      _ = _ := by ring
  have ht := eliminate hp hu hk hc
  change U.card ^ 4255 ≤ _ * (M ^ (n + 1)) ^ 7446 at ht
  rw [hU, ← pow_mul, ← pow_mul, Nat.mul_comm (n + 1) 4255, Nat.mul_comm (n + 1) 7446,
    pow_mul, pow_mul] at ht
  exact ht

/-- The four input projections are x, y, x+y, x+2y. The output is x-y. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 4255 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 7446 := by
  change (diffs E).card ^ 4255 ≤ (scale E) ^ 7446
  obtain ⟨F, _, g, h⟩ := transversal E
  rw [← h]
  exact graph_bound g

theorem strict_gain : 4 * 7446 + 1 = 7 * 4255 := by decide

end

end KatzTao.Short
