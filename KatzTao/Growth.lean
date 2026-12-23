module

public import KatzTao.Midpoint

/-! Five iterations using two popularity thresholds at each step. Only positive integer
denominators enter the argument. -/
@[expose] public section
namespace KatzTao.Mid
open Finset Splice
noncomputable section

variable {P Y : Line} {F : Plane} {k q W H K : ℕ}

/-- A shift with denominator k gives two more shifts with denominators
2k² and 8qk⁴. The same link count occurs on both sides and cancels. -/
lemma growth (g : System P Y F W q H)
    (hk : 1 ≤ k) (hK : 16*q ≤ K) :
    (popular P k).card^2 * W ≤
      K * k^3 * (popular P (2*k^2)).card * (popular P (8*q*k^4)).card * H := by
  let Z := popular P k
  let L := (links P Z).card
  let m := 2*k^2
  let l := 8*q*k^4
  let A := (good P Z F m l).card
  let B := (rare P Z F l).card
  have hsub : marked P Z F m ⊆ good P Z F m l ∪ rare P Z F l := by
    intro p hp
    obtain ⟨ht,hf⟩ := mem_filter.mp hp
    by_cases hh : last p ∈ popular P l
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hf,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,hh⟩)
  have hlo : L * Z.card^2 * W ≤ 4*q*k^3 * (A+B) :=
    (trials_lower g hk).trans (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _)))
  have hr : 8*q*k^3*B ≤ L * Z.card^2 * W := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = l * B := by unfold l; ring
      _ ≤ P.card * Z.card^3 * W := rare_bound g Z l
      _ = P.card * Z.card * Z.card^2 * W := by ring
      _ ≤ k * L * Z.card^2 * W :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (links_lower P k))
      _ = _ := by ring
  have hx : L * Z.card^2 * W ≤ 8*q*k^3*A := by
    nlinarith only [hlo,hr]
  have hp := g.pos
  have hz : 0 < Z.card := pop_pos hp hk
  have hL : 0 < L := by
    have ht : 0 < k * L := lt_of_lt_of_le (Nat.mul_pos hp hz) (links_lower P k)
    exact Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; exact (lt_irrefl _ ht))
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ = L * Z.card^2 * W := by rw [← mul_assoc]
    _ ≤ 8*q*k^3*A := hx
    _ ≤ K*k^3*(L * (popular P m).card * (popular P l).card * H) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 8*q ≤ K)) (good_bound g Z m l)
    _ = _ := by unfold m l; ac_rfl

lemma seed (g : System P Y F W q H) (hk : 4*q ≤ K) :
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
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨(mem_links.mp (g.sub he)).1,he'⟩
  have hb : K * B.card ≤ W * P.card := by
    refine le_trans (sum_upper Prod.snd (B := Y) ?_ ?_) (Nat.mul_le_mul_right _ g.size)
    · intro e he
      exact (mem_links.mp (g.sub (mem_filter.mp he).1)).2.1
    · intro z _
      by_cases hz : z ∈ popular P K
      · have e : (B.filter fun e => e.2 = z) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨hm,he⟩ := mem_filter.mp ha
          exact (mem_filter.mp hm).2 (he.symm ▸ hz)
        simp [e]
      · refine le_trans (Nat.mul_le_mul_left K ?_) (le_of_not_ge
          (fun h => hz ((mem_pop hn).mpr h)))
        apply card_le_card_of_injOn Prod.fst
        · intro e he
          obtain ⟨hm,rfl⟩ := mem_filter.mp he
          have hh := mem_links.mp (g.sub (mem_filter.mp hm).1)
          exact mem_starts.mpr ⟨hh.1,hh.2.2⟩
        · intro e he f hf eq
          exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  rw [← h] at lo
  have h₁ := (Nat.mul_le_mul_right B.card hk).trans hb
  have h₂ := Nat.mul_le_mul hk ha
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [lo,h₁,h₂,Nat.zero_le (P.card*W)]

/-- A uniform bound at every denominator. The fourth power keeps
all the exponents integral when two different denominators are paired. -/
def Stage (P : Line) (K W H n a b : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → (popular P k).card^4 * W^(2*n) ≤
    K^a * k^(2*b) * P.card^4 * H^(2*n)

lemma advance (g : System P Y F W q H) (hq : 0 < q) (hK : 16*q ≤ K)
    {n a b : ℕ} (ih : Stage P K W H n a b) :
    Stage P K W H (n+1) (a+b+2) (3*b+3) := by
  intro k hk
  let r := 2*k^2
  let s := 8*q*k^4
  let R := (popular P r).card
  let S := (popular P s).card
  have hrs : r*s ≤ K*k^6 := by
    calc
      _ = 16*q*k^6 := by unfold r s; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  have hpair : R^2*S^2*W^(2*n) ≤ K^a * (r*s)^b * P.card^4 * H^(2*n) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (R^4*W^(2*n)) * (S^4*W^(2*n)) := by ring
      _ ≤ (K^a*r^(2*b)*P.card^4*H^(2*n)) * (K^a*s^(2*b)*P.card^4*H^(2*n)) :=
        Nat.mul_le_mul (ih r (by unfold r; change 0 < _; positivity))
          (ih s (by unfold s; change 0 < _; positivity))
      _ = _ := by rw [mul_pow r]; ring
  have hpair' : R^2*S^2*W^(2*n) ≤ K^a * (K*k^6)^b * P.card^4 * H^(2*n) :=
    hpair.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrs _))))
  calc
    _ = ((popular P k).card^2 * W)^2 * W^(2*n) := by ring
    _ ≤ (K*k^3*R*S*H)^2 * W^(2*n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (growth g hk hK) _)
    _ = K^2*k^6*H^2 * (R^2*S^2*W^(2*n)) := by ring
    _ ≤ K^2*k^6*H^2 * (K^a * (K*k^6)^b * P.card^4 * H^(2*n)) :=
      Nat.mul_le_mul_left _ hpair'
    _ = _ := by rw [mul_pow K (k^6)]; ring

set_option exponentiation.threshold 3000 in
theorem midpoint_bound (g : System P Y F W q H) (hq : 0 < q) (hk : 16*q ≤ K) :
    W^7 ≤ K^1064 * P.card^2 * H^5 := by
  have hK : 1 ≤ K := by omega
  have h₀ : Stage P K W H 0 0 2 := by
    intro k _
    simpa only [mul_zero,pow_zero,mul_one,one_mul,mul_pow] using
      Nat.pow_le_pow_left (pop_bound g.pos k) 4
  have h₁ := advance g hq hk h₀
  have h₂ := advance g hq hk h₁
  have h₃ := advance g hq hk h₂
  have h₄ := advance g hq hk h₃
  have h₅ : Stage P K W H 5 426 849 := advance g hq hk h₄
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = W^4*W^10 := by ring
    _ ≤ (K * (popular P K).card)^4 * W^10 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (seed g (by omega : 4*q ≤ K)) _)
    _ = K^4 * ((popular P K).card^4 * W^10) := by rw [mul_pow, mul_assoc]
    _ ≤ K^4 * (K^426 * K^1698 * P.card^4 * H^10) := Nat.mul_le_mul_left _ (h₅ K hK)
    _ = _ := by ring

end
end KatzTao.Mid
