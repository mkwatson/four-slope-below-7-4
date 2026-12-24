module

public import KatzTao.Fixed.Midpoint

/-! The first popularity denominator grows quadratically and the second
quartically. Give the first branch one more iteration than the second. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice
noncomputable section

variable {P Y : Line} {F : Plane} {k q W H K : ℕ}

/-- A shift with denominator k gives two more shifts with denominators
2k² and 8qk⁴. The same link count occurs on both sides and cancels. -/
lemma growth (g : System P Y F W q H)
    (hk : 1 ≤ k) (hK : 16 * q ≤ K) :
    (popular P k).card ^ 2 * W ≤
      K * k ^ 3 * (popular P (2 * k ^ 2)).card * (popular P (8 * q * k ^ 4)).card * H := by
  let Z := popular P k
  let L := (links P Z).card
  let m := 2 * k ^ 2
  let l := 8 * q * k ^ 4
  let A := (good P Z F m l).card
  let B := (rare P Z F l).card
  have hsub : marked P Z F m ⊆ good P Z F m l ∪ rare P Z F l := by
    intro p hp
    obtain ⟨ht, hf⟩ := mem_filter.mp hp
    by_cases hh : last p ∈ popular P l
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, hf, hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht, hh⟩)
  have hlo : L * Z.card ^ 2 * W ≤ 4 * q * k ^ 3 * (A + B) :=
    (trials_lower g hk).trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _
        _)))
  have hr : 8 * q * k ^ 3 * B ≤ L * Z.card ^ 2 * W := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = l * B := by unfold l; ring
      _ ≤ P.card * Z.card ^ 3 * W := rare_bound g Z l
      _ = P.card * Z.card * Z.card ^ 2 * W := by ring
      _ ≤ k * L * Z.card ^ 2 * W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (links_lower P k))
      _ = _ := by ring
  have hx : L * Z.card ^ 2 * W ≤ 8 * q * k ^ 3 * A := by
    nlinarith only [hlo, hr]
  have hp := g.pos
  have hz : 0 < Z.card := pop_pos hp hk
  have hL : 0 < L := by
    have ht : 0 < k * L := lt_of_lt_of_le (Nat.mul_pos hp hz) (links_lower P k)
    exact Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ht; exact (lt_irrefl _ ht))
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ = L * Z.card ^ 2 * W := by rw [← mul_assoc]
    _ ≤ 8 * q * k ^ 3 * A := hx
    _ ≤ K * k ^ 3 * (L * (popular P m).card * (popular P l).card * H) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 8 * q ≤ K)) (good_bound g Z m l)
    _ = _ := by unfold m l; ac_rfl

lemma seed (g : System P Y F W q H) (hk : 4 * q ≤ K) :
    W ≤ K * (popular P K).card := by
  have hn := g.pos
  have lo : P.card * W ≤ q * F.card :=
    sum_lower Prod.fst (fun _ h => (mem_links.mp (g.sub h)).1) g.deg
  let A := F.filter fun p => p.2 ∈ popular P K
  let B := F.filter fun p => p.2 ∉ popular P K
  have h : A.card + B.card = F.card := card_filter_add_card_filter_not _
  have ha : A.card ≤ P.card * (popular P K).card := by
    rw [← card_product]
    apply card_le_card
    intro e he
    obtain ⟨he, he'⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨(mem_links.mp (g.sub he)).1, he'⟩
  have hb : K * B.card ≤ W * P.card := by
    refine le_trans (sum_upper Prod.snd (B := Y) ?_ ?_) (Nat.mul_le_mul_right _ g.size)
    · intro e he
      exact (mem_links.mp (g.sub (mem_filter.mp he).1)).2.1
    · intro z _
      by_cases hz : z ∈ popular P K
      · have e : (B.filter fun e => e.2 = z) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨hm, he⟩ := mem_filter.mp ha
          exact (mem_filter.mp hm).2 (he.symm ▸ hz)
        simp [e]
      · refine le_trans (Nat.mul_le_mul_left K ?_) (le_of_not_ge
          (fun h => hz ((mem_pop hn).mpr h)))
        apply card_le_card_of_injOn Prod.fst
        · intro e he
          obtain ⟨hm, rfl⟩ := mem_filter.mp he
          have hh := mem_links.mp (g.sub (mem_filter.mp hm).1)
          exact mem_starts.mpr ⟨hh.1, hh.2.2⟩
        · intro e he f hf eq
          exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  rw [← h] at lo
  have h₁ := (Nat.mul_le_mul_right B.card hk).trans hb
  have h₂ := Nat.mul_le_mul hk ha
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [lo, h₁, h₂, Nat.zero_le (P.card * W)]

/-- Each split takes a geometric mean. The power p clears the dyadic
denominators in the chosen tree. -/
def Stage (P : Line) (K W H p n a b : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → (popular P k).card ^ p * W ^ n ≤
    K ^ a * (2 * k) ^ b * P.card ^ p * H ^ n

/-- The two children may use different bounds. The factor two in 2k
keeps the coefficient of the quadratic branch independent of K. -/
lemma advance (g : System P Y F W q H) (hq : 0 < q) (hK : 16 * q ≤ K)
    {p i u v j r s n a b : ℕ} (lo : Stage P K W H p i u v) (hi : Stage P K W H p j r s)
    (hn : 2 * n = p + i + j) (ha : 2 * a = p + u + r + s) (hb : 2 * b = 3 * p + 2 * v + 4 * s) :
    Stage P K W H p n a b := by
  intro k hk
  let x := 2 * k ^ 2
  let y := 8 * q * k ^ 4
  let R := (popular P x).card
  let S := (popular P y).card
  have hx : 2 * x = (2 * k) ^ 2 := by unfold x; ring
  have hy : 2 * y ≤ K * (2 * k) ^ 4 := by
    calc
      _ = 16 * q * k ^ 4 := by unfold y; ring
      _ ≤ K * (2 * k) ^ 4 := Nat.mul_le_mul hK (Nat.pow_le_pow_left (by omega) _)
  have h₁ : R ^ p * W ^ i ≤ K ^ u * ((2 * k) ^ 2) ^ v * P.card ^ p * H ^ i := by
    rw [← hx]
    exact lo x (by unfold x; change 0 < _; positivity)
  have h₂ : S ^ p * W ^ j ≤ K ^ r * (K * (2 * k) ^ 4) ^ s * P.card ^ p * H ^ j :=
    (hi y (by unfold y; change 0 < _; positivity)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _))))
  have h₃ : (popular P k).card ^ 2 * W ≤ K * (2 * k) ^ 3 * R * S * H :=
    (growth g hk hK).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = ((popular P k).card ^ 2 * W) ^ p * W ^ i * W ^ j := by
      rw [mul_pow _ _ 2, ← pow_mul W, mul_comm n 2, hn, mul_pow _ W p, ← pow_mul, ← pow_mul]
      ring
    _ ≤ (K * (2 * k) ^ 3 * R * S * H) ^ p * W ^ i * W ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₃ _))
    _ = K ^ p * (2 * k) ^ (3 * p) * H ^ p * (R ^ p * W ^ i) * (S ^ p * W ^ j) := by
      generalize 2 * k = z
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ K ^ p * (2 * k) ^ (3 * p) * H ^ p *
        (K ^ u * ((2 * k) ^ 2) ^ v * P.card ^ p * H ^ i) *
        (K ^ r * (K * (2 * k) ^ 4) ^ s * P.card ^ p * H ^ j) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂
    _ = _ := by
      rw [mul_pow K ((2 * k) ^ 4), mul_pow _ (H ^ n), mul_pow _ (P.card ^ p),
        mul_pow _ ((2 * k) ^ b), ← pow_mul K a, ← pow_mul (2 * k) b, ← pow_mul H n,
        mul_comm a 2, mul_comm b 2, mul_comm n 2, ha, hb, hn]
      generalize 2 * k = z
      simp only [← pow_mul]
      ring

/-- The uniform growth inequality for the specified parameters. -/
def Estimate (p n d : ℕ) : Prop :=
  ∀ ⦃P Y : Line⦄ ⦃F : Plane⦄ ⦃W q H K : ℕ⦄, System P Y F W q H → 0 < q →
    16 * q ≤ K → W ^ (p + n) ≤ K ^ d * P.card ^ p * H ^ n

lemma start_tree (g : System P Y F W q H) (K p : ℕ) : Stage P K W H p 0 0 p := by
  intro k _
  simp only [pow_zero, mul_one, one_mul]
  rw [← mul_pow]
  exact Nat.pow_le_pow_left ((pop_bound g.pos k).trans (Nat.mul_le_mul_right _ (by omega))) _

lemma finish_tree {p n a b : ℕ} (g : System P Y F W q H) (hq : 0 < q) (hk : 16 * q ≤ K)
    (hs : Stage P K W H p n a b) :
    W ^ (p + n) ≤ K ^ (p + a + b) * P.card ^ p * H ^ n := by
  have hK : 1 ≤ 4 * q := by omega
  let Z := (popular P (4 * q)).card
  have hz : W ≤ K * Z := (seed g (le_refl (4 * q))).trans (Nat.mul_le_mul_right _ (by omega))
  have h : Z ^ p * W ^ n ≤ K ^ a * K ^ b * P.card ^ p * H ^ n :=
    (hs _ hK).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * (4 * q) ≤ K) _))))
  calc
    _ = W ^ p * W ^ n := pow_add ..
    _ ≤ (K * Z) ^ p * W ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz _)
    _ = K ^ p * (Z ^ p * W ^ n) := by rw [mul_pow, mul_assoc]
    _ ≤ K ^ p * (K ^ a * K ^ b * P.card ^ p * H ^ n) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]

set_option exponentiation.threshold 50000 in
theorem midpoint_bound : Estimate 128 313 46060 := by
  intro P Y F W q H K g hq hk
  have h0 := start_tree g K 128
  have h1 : Stage P K W H 128 64 128 576 :=
    advance g hq hk h0 h0 rfl rfl rfl
  have h2 : Stage P K W H 128 96 192 1024 :=
    advance g hq hk h1 h0 rfl rfl rfl
  have h3 : Stage P K W H 128 144 512 2368 :=
    advance g hq hk h2 h1 rfl rfl rfl
  have h4 : Stage P K W H 128 184 928 4608 :=
    advance g hq hk h3 h2 rfl rfl rfl
  have h5 : Stage P K W H 128 228 1968 9536 :=
    advance g hq hk h4 h3 rfl rfl rfl
  have h6 : Stage P K W H 128 270 3816 18944 :=
    advance g hq hk h5 h4 rfl rfl rfl
  have h7 : Stage P K W H 128 313 7724 38208 :=
    advance g hq hk h6 h5 rfl rfl rfl
  exact finish_tree g hq hk h7

set_option exponentiation.threshold 47000000 in
theorem deep_bound : Estimate 4096 16839 46976660 := by
  intro P Y F W q H K g hq hk
  have h0 := start_tree g K 4096
  have h1 : Stage P K W H 4096 2048 4096 18432 :=
    advance g hq hk h0 h0 rfl rfl rfl
  have h2 : Stage P K W H 4096 3072 6144 32768 :=
    advance g hq hk h1 h0 rfl rfl rfl
  have h3 : Stage P K W H 4096 4608 16384 75776 :=
    advance g hq hk h2 h1 rfl rfl rfl
  have h4 : Stage P K W H 4096 5888 29696 147456 :=
    advance g hq hk h3 h2 rfl rfl rfl
  have h5 : Stage P K W H 4096 7296 62976 305152 :=
    advance g hq hk h4 h3 rfl rfl rfl
  have h6 : Stage P K W H 4096 8640 122112 606208 :=
    advance g hq hk h5 h4 rfl rfl rfl
  have h7 : Stage P K W H 4096 10016 247168 1222656 :=
    advance g hq hk h6 h5 rfl rfl rfl
  have h8 : Stage P K W H 4096 11376 489792 2441216 :=
    advance g hq hk h7 h6 rfl rfl rfl
  have h9 : Stage P K W H 4096 12744 981856 4892672 :=
    advance g hq hk h8 h7 rfl rfl rfl
  have h10 : Stage P K W H 4096 14108 1958480 9781248 :=
    advance g hq hk h9 h8 rfl rfl rfl
  have h11 : Stage P K W H 4096 15474 3918552 19572736 :=
    advance g hq hk h10 h9 rfl rfl rfl
  have h12 : Stage P K W H 4096 16839 7831188 39141376 :=
    advance g hq hk h11 h10 rfl rfl rfl
  exact finish_tree g hq hk h12

end

end KatzTao.Fixed.Mid
