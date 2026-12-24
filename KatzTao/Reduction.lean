module

public import KatzTao.SameSum

/-! A choice of partners on sum lines with a uniform cap for each
first point. The two endpoint estimates then give a bound with a
constant independent of the input. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {E : Plane} {M : ℕ}

/-- Use exactly H partners at each point on a sum line of size at
least H. Dropping smaller lines costs at most half the points. -/
lemma select_pairs (g : Graph E M) (hm : 0 < M) (hl : M ≤ E.card) :
    ∃ (R : Pairs) (H : ℕ), ValidPairs E R ∧
      (∀ e, (R.filter fun p => p.1 = e).card ≤ H) ∧
      E.card ^ 2 ≤ 4 * M * R.card ∧ 2 * H * M ≤ 4 * E.card := by
  let n := E.card / (2 * M)
  let H := n + 1
  let S (e : Point) := E.filter fun f => sumOf f = sumOf e
  let A := E.filter fun e => H ≤ (S e).card
  have lo : (E \ A).card ≤ n * M :=
    thin_bound E sumOf n (E.image sumOf) (fun _ he => mem_image_of_mem _ he) g.s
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

/-- The entire reduction from a graph to an oriented midpoint system. -/
theorem setup (g : Graph E M) (hm : 0 < M) (hl : M ≤ E.card) :
    ∃ (A : Line) (G : Plane) (q B : ℕ), 0 < q ∧
      System A (E.image Prod.snd ∪ (E.image Prod.snd).image Neg.neg) G (2 * M) q B ∧
      A.card * E.card ^ 2 ≤ 32 * M ^ 5 ∧ B * M ≤ 4 * E.card ∧
      64 * q * E.card ^ 4 ≤ 131072 * M ^ 7 := by
  obtain ⟨R, H, h, hcap, hlow, hhigh⟩ := select_pairs g hm hl
  obtain ⟨U, hu, hu', hp⟩ := simultaneous g h hm
  let P := U.image plus ∪ U.image minus
  let F := U.image joint
  have hv : ValidPairs E U := hu.trans h
  have he : F.card = U.card := card_image_of_injOn (joint_inj g hv)
  have hc : Cap F H := joint_cap g hv (fun e =>
    (card_le_card (filter_subset_filter _ hu)).trans (hcap e))
  have h₁ : E.card ^ 2 ≤ 8 * M * F.card := by
    rw [he]
    exact hlow.trans ((Nat.mul_le_mul_left (4 * M) hu').trans (by ring_nf; exact le_rfl))
  have h₂ : P.card * E.card ^ 2 ≤ 32 * M ^ 5 := by
    calc
      _ ≤ P.card * (4 * M * R.card) := Nat.mul_le_mul_left P.card hlow
      _ = 4 * M * (P.card * R.card) := by ac_rfl
      _ ≤ 4 * M * (8 * M ^ 4) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have hn := hm.trans_le hl
  have hf : 0 < F.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at h₁
    exact (not_lt_of_ge h₁) (by positivity)
  obtain ⟨A, G, q, ha, hq, hK, sys⟩ := high_degree g (joint_links hv) hc hf
  let K := 64 * q
  refine ⟨A, G, q, 2 * H, hq, sys, (Nat.mul_le_mul_right _ (card_le_card ha)).trans h₂, hhigh, ?_⟩
  calc
      _ = K * E.card ^ 2 * E.card ^ 2 := by ring
      _ ≤ K * (8 * M * F.card) * E.card ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K h₁)
      _ = 8 * M * (K * F.card) * E.card ^ 2 := by ac_rfl
      _ ≤ 8 * M * (256 * P.card * (2 * M)) * E.card ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
      _ = 4096 * M ^ 2 * (P.card * E.card ^ 2) := by ring
      _ ≤ 4096 * M ^ 2 * (32 * M ^ 5) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring

end

end KatzTao.Mid
