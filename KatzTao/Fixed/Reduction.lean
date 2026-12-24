module

public import KatzTao.Fixed.SameSum

/-! A choice of partners on common fibres with a uniform cap for each
first point. The two endpoint estimates then give a bound with a
constant independent of the input. -/
@[expose] public section
namespace KatzTao.Fixed.Mid
open Finset Splice Walk
noncomputable section

variable {C : Frame} {E : Plane} {M T : ℕ}

/-- Use exactly H partners at each point on a fibre of size at
least H. Dropping smaller lines costs at most half the points. -/
lemma select_pairs (g : Admissible C E M T) (hm : 0 < M) (hl : M ≤ E.card) :
    ∃ (R : Pairs) (H : ℕ), ValidPairs C E R ∧
      (∀ e, (R.filter fun p => p.1 = e).card ≤ H) ∧
      E.card ^ 2 ≤ 4 * M * R.card ∧ 2 * H * M ≤ 4 * E.card := by
  let n := E.card / (2 * M)
  let H := n + 1
  let S (e : Point) := E.filter fun f => C.x f = C.x e
  let A := E.filter fun e => H ≤ (S e).card
  have lo : (E \ A).card ≤ n * M := by
    refine le_trans (card_le_mul_card_image_of_maps_to (f := C.x) (t := E.image C.x)
      (fun e he => mem_image_of_mem _ (mem_sdiff.mp he).1) n ?_) (Nat.mul_le_mul_left _ g.base)
    intro s _
    by_cases h : ((E \ A).filter fun e => C.x e = s).Nonempty
    · obtain ⟨e, he⟩ := h
      obtain ⟨hx, rfl⟩ := mem_filter.mp he
      obtain ⟨he', hn⟩ := mem_sdiff.mp hx
      have ht : (S e).card ≤ n := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨he', h⟩))
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans ht
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  have hA : A ⊆ E := filter_subset _ _
  have hn : n * (2 * M) ≤ E.card := Nat.div_mul_le_self _ _
  have high : E.card ≤ 2 * A.card := by
    have he := card_sdiff_add_card_eq_card hA
    nlinarith only [lo, hn, he]
  have hC : ∀ e, ∃ C ⊆ S e, C.card ≤ H ∧ (e ∈ A → H ≤ C.card) := by
    intro e
    by_cases he : e ∈ A
    · obtain ⟨C, hc, eq⟩ := exists_subset_card_eq (mem_filter.mp he).2
      exact ⟨C, hc, eq.le, fun _ => eq.ge⟩
    exact ⟨∅, empty_subset _, Nat.zero_le _, fun h => (he h).elim⟩
  choose C sub cap deg using hC
  let R : Pairs := (A ×ˢ E).filter fun p => p.2 ∈ C p.1
  have hr : ∀ p ∈ R, p.1 ∈ A ∧ p.2 ∈ C p.1 := by
    intro p hp
    exact ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hsize : H * A.card ≤ R.card := by
    refine mul_card_image_le_card_of_maps_to (f := Prod.fst) (fun p h => (hr p h).1) H ?_
    intro e he
    refine (deg _ he).trans (card_le_card_of_injOn (fun f => (e, f)) ?_ ?_)
    · intro f hf
      have h := (mem_filter.mp (sub e hf)).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨he, h⟩, hf⟩, rfl⟩
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).2
  refine ⟨R, H, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨ha, hc⟩ := hr p hp
    obtain ⟨hf, he⟩ := mem_filter.mp (sub _ hc)
    exact mem_twins.mpr ⟨hA ha, hf, he.symm⟩
  · intro e
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (cap e)
    · intro p hp
      obtain ⟨hx, rfl⟩ := mem_filter.mp hp
      exact (hr _ hx).2
    · intro p hp r hr' eq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr').2.symm) eq
  · have hu : E.card < H * (2 * M) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * M)).mp (Nat.lt_succ_self _)
    calc
      _ = E.card * E.card := sq _
      _ ≤ H * (2 * M) * (2 * A.card) := Nat.mul_le_mul hu.le high
      _ = 4 * M * (H * A.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  · unfold H
    nlinarith only [hn, hl]

/-- K captures the cost of passing to a subgraph with high minimum
degree. The first inequality bounds this cost and the second uses it. -/
theorem reduction {p n d : ℕ} (est : Estimate p n d) (g : Admissible C E M T)
    (hm : 0 < M) (ht : 0 < T) (hl : M ≤ E.card) :
    ∃ K : ℕ, K * E.card ^ 4 ≤ 32768 * M ^ 6 * T ∧
      M ^ (p + 2 * n) * E.card ^ (2 * p) ≤ K ^ d * (32 * M ^ 4 * T) ^ p * (4 * E.card) ^ n := by
  obtain ⟨R, H, h, hcap, hlow, hhigh⟩ := select_pairs g hm hl
  obtain ⟨U, hu, hu', hp⟩ := simultaneous g h hm ht
  let P := endpoints C U
  let F := U.image (joint C)
  have hv : ValidPairs C E U := hu.trans h
  have he : F.card = U.card := card_image_of_injOn (joint_inj g hv)
  have hc : Cap F H := joint_cap g hv (fun e =>
    (card_le_card (filter_subset_filter _ hu)).trans (hcap e))
  have h₁ : E.card ^ 2 ≤ 8 * M * F.card := by
    rw [he]
    exact hlow.trans ((Nat.mul_le_mul_left (4 * M) hu').trans (by ring_nf; exact le_rfl))
  have h₂ : P.card * E.card ^ 2 ≤ 32 * M ^ 4 * T := by
    calc
      _ ≤ P.card * (4 * M * R.card) := Nat.mul_le_mul_left P.card hlow
      _ = 4 * M * (P.card * R.card) := by ac_rfl
      _ ≤ 4 * M * (8 * M ^ 3 * T) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have hn := hm.trans_le hl
  have hf : 0 < F.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at h₁
    exact (not_lt_of_ge h₁) (by positivity)
  obtain ⟨K, hK, hw⟩ := symmetric_bound est (joint_links hv) hc (Nat.mul_le_mul_left 2 g.shift) hf
  change K * F.card ≤ 64 * P.card * (2 * M) at hK
  refine ⟨K, ?_, ?_⟩
  · calc
      _ = K * E.card ^ 2 * E.card ^ 2 := by ring
      _ ≤ K * (8 * M * F.card) * E.card ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K h₁)
      _ = 8 * M * (K * F.card) * E.card ^ 2 := by ac_rfl
      _ ≤ 8 * M * (64 * P.card * (2 * M)) * E.card ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
      _ = 1024 * M ^ 2 * (P.card * E.card ^ 2) := by ring
      _ ≤ 1024 * M ^ 2 * (32 * M ^ 4 * T) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring
  · have h₃ : M ^ (p + n) ≤ K ^ d * P.card ^ p * (2 * H) ^ n :=
      (Nat.pow_le_pow_left (by omega : M ≤ 2 * M) _).trans hw
    calc
      _ = (M ^ n * E.card ^ (2 * p)) * M ^ (p + n) := by
        rw [mul_comm _ (M ^ (p + n)), ← mul_assoc, ← pow_add]
        ring
      _ ≤ (M ^ n * E.card ^ (2 * p)) * (K ^ d * P.card ^ p * (2 * H) ^ n) :=
          Nat.mul_le_mul_left _ h₃
      _ = K ^ d * (P.card * E.card ^ 2) ^ p * (2 * H * M) ^ n := by
        rw [mul_pow P.card, mul_pow (2 * H), ← pow_mul E.card]
        ring
      _ ≤ K ^ d * (32 * M ^ 4 * T) ^ p * (4 * E.card) ^ n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
          (Nat.pow_le_pow_left hhigh _)

end

end KatzTao.Fixed.Mid
