module

public import KatzTao.Fixed.Tracks

/-! A quantitative alternative for every fixed positive number of joins.
The bound for short translation fibres counts discarded paths. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G] {M D B k H : ℕ}
variable {E : Edges G} {R : Finset (State G)}

/-- Blocks with few lifts of their track. -/
def scarce (R : Finset (State G)) (k H : ℕ) :=
  (blocks R k).filter fun l => (lifts R k (track l)).card ≤ H

/-- Blocks outside the scarce class. -/
def rich (R : Finset (State G)) (k H : ℕ) :=
  (blocks R k).filter fun l => ¬ (lifts R k (track l)).card ≤ H

/-- Controls every set of paths carrying at most H copies per ordered track. -/
theorem thin_count (g : Graph E M) (c : Core E R D)
    {W : Finset (Trail G)} (hs : W ⊆ blocks R k)
    (hh : ∀ s, (W.filter fun l => track l = s).card ≤ H) :
    D ^ k * W.card ≤ H * M ^ (k + 2) := by
  have h₁ := card_le_mul_card_image_of_maps_to (f := track) (t := tracks R k)
    (s := W) (fun _ hl => mem_image_of_mem track (hs hl)) H (fun s _ => hh s)
  refine (Nat.mul_le_mul_left _ h₁).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left H (track_count g c k)

theorem scarce_count (g : Graph E M) (c : Core E R D) (k H : ℕ) :
    D ^ k * (scarce R k H).card ≤ H * M ^ (k + 2) := by
  apply thin_count g c (filter_subset _ _)
  intro s
  by_cases h : (lifts R k s).card ≤ H
  · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans h
  · have hz : ((scarce R k H).filter fun l => track l = s).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      obtain ⟨hm, rfl⟩ := mem_filter.mp hl
      exact h (mem_filter.mp hm).2
    exact hz.le.trans (Nat.zero_le _)

lemma seeded (g : Graph E M) (hB : 7 * M ^ 3 * B ≤ E.card ^ 2) :
    ∃ R, Core E R (2 * B) ∧ M ^ 2 * B ≤ R.card := by
  obtain ⟨r, c, h⟩ := exists_core g (2 * B)
  refine ⟨r, c, ?_⟩
  by_cases hm : M = 0
  · simp [hm]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
  nlinarith only [hB, h]

theorem rich_in_core (g : Graph E M) {r : Finset (State G)}
    (c : Core E r (2 * B)) (hr : M ^ 2 * B ≤ r.card)
    (hk : 2 * k + 1 ≤ B) (hh : 2 * H * M ^ k ≤ (2 * B) ^ k * B ^ (k + 1)) :
    M ^ 2 * B ^ (k + 1) ≤ (blocks r k).card ∧
    (blocks r k).card ≤ 2 * (rich r k H).card ∧
    (2 * B) * (rich r k H).card ≤ M * ((rich r k H).image track).card := by
  have low : M ^ 2 * B ^ (k + 1) ≤ (blocks r k).card := by
    rw [pow_succ' B k, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hr).trans (block_count c (by omega))
  refine ⟨low, ?_, ?_⟩
  · have hu : (2 * B) ^ k * (2 * (scarce r k H).card) ≤ (2 * B) ^ k * (blocks r k).card := calc
      _ = 2 * ((2 * B) ^ k * (scarce r k H).card) := by ring
      _ ≤ 2 * (H * M ^ (k + 2)) := Nat.mul_le_mul_left _ (scarce_count g c k H)
      _ = 2 * H * M ^ k * M ^ 2 := by rw [pow_add]; ring
      _ ≤ (2 * B) ^ k * B ^ (k + 1) * M ^ 2 := Nat.mul_le_mul_right _ hh
      _ = (2 * B) ^ k * (M ^ 2 * B ^ (k + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ low
    have hu' := Nat.le_of_mul_le_mul_left hu (pow_pos (by omega : 0 < 2 * B) _)
    have hsum : (scarce r k H).card + (rich r k H).card = (blocks r k).card :=
      card_filter_add_card_filter_not _
    omega
  · let W := rich r k H
    have he : W.card = ∑ s ∈ W.image track, (W.filter fun l => track l = s).card :=
      card_eq_sum_card_fiberwise (f := track) fun _ => mem_image_of_mem _
    change 2 * B * W.card ≤ M * (W.image track).card
    rw [he, mul_sum]
    refine (sum_le_sum (g := fun _ => M) ?_).trans (by simp [mul_comm])
    intro s _
    have hs : W ⊆ blocks r k := filter_subset _ _
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hs))).trans
      (lift_cap g c k s)

/-- For a block near the critical scale at least half the paths have many
lifts, and the lifts cannot concentrate on too few tracks. -/
theorem alternative (g : Graph E M) (hB : 7 * M ^ 3 * B ≤ E.card ^ 2)
    (hk : 2 * k + 1 ≤ B) (hh : 2 * H * M ^ k ≤ (2 * B) ^ k * B ^ (k + 1)) :
    ∃ R, Core E R (2 * B) ∧ M ^ 2 * B ≤ R.card ∧
      M ^ 2 * B ^ (k + 1) ≤ (blocks R k).card ∧
      (blocks R k).card ≤ 2 * (rich R k H).card ∧
      (2 * B) * (rich R k H).card ≤ M * ((rich R k H).image track).card := by
  obtain ⟨r, c, hr⟩ := seeded g hB
  exact ⟨r, c, hr, rich_in_core g c hr hk hh⟩

theorem blocks_mono {S : Finset (State G)} (h : R ⊆ S) (k : ℕ) :
    blocks R k ⊆ blocks S k := by
  induction k with
  | zero => rw [blocks, blocks]; exact image_mono _ h
  | succ k ih =>
    intro l hl
    obtain ⟨x, hx, t, ht, he, hc, rfl⟩ := mem_next.mp hl
    exact mem_next.mpr ⟨x, h hx, t, ih ht, he, hc, rfl⟩

/-- The multiplicity argument also works inside any swap-closed family. -/
theorem conditional_inside (g : Graph E M) {U : Finset (State G)}
    (hu : U ⊆ states E) (hf : ∀ x ∈ U, flip x ∈ U)
    {N : ℕ} (hn : N ≤ M * U.card) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts U k s).card ≤ H) :
    N ^ (2 * k + 1) ≤ (14 * (k + 1)) ^ (2 * k + 1) * M ^ (7 * k + 3) * H := by
  by_cases hm : M = 0
  · simp [hm] at hn
    simp [hn]
  have hm := Nat.pos_of_ne_zero hm
  let B := N / (7 * M ^ 3)
  have hd : 0 < 7 * M ^ 3 := by positivity
  have hfloor : 7 * M ^ 3 * B ≤ N := Nat.mul_div_le _ _
  have hlt : N < 7 * M ^ 3 * (B + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self B)
  have hw : ∃ W : ℕ, N ≤ 14 * (k + 1) * M ^ 3 * W ∧ W ^ (2 * k + 1) ≤ M ^ k * H := by
    by_cases hk : 2 * k + 1 ≤ B
    · obtain ⟨r, hru, c, hc⟩ := core_inside g hu hf (2 * B)
      have hr : M ^ 2 * B ≤ r.card := by
        apply Nat.le_of_mul_le_mul_left _ hm
        nlinarith only [hfloor, hn, Nat.mul_le_mul_left M hc]
      have hl : M ^ 2 * B ^ (k + 1) ≤ (blocks r k).card := by
        rw [pow_succ' B k, ← mul_assoc]
        exact (Nat.mul_le_mul_right _ hr).trans (block_count c (by omega))
      have hcap : (2 * B) ^ k * (blocks r k).card ≤ H * M ^ (k + 2) := by
        refine thin_count g c (Finset.Subset.refl _) fun s => ?_
        exact (card_le_card (filter_subset_filter _ (blocks_mono hru k))).trans (hh s)
      refine ⟨B, hlt.le.trans ?_, ?_⟩
      · have hB : B + 1 ≤ 2 * (k + 1) * B := by nlinarith
        exact (Nat.mul_le_mul_left (7 * M ^ 3) hB).trans (by ring_nf; exact le_rfl)
      · apply Nat.le_of_mul_le_mul_right _ (pow_pos hm 2)
        calc
          B ^ (2 * k + 1) * M ^ 2 = B ^ k * (M ^ 2 * B ^ (k + 1)) := by
            rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]; ring
          _ ≤ (2 * B) ^ k * (blocks r k).card :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) hl
          _ ≤ H * M ^ (k + 2) := hcap
          _ = M ^ k * H * M ^ 2 := by rw [pow_add]; ring
    · refine ⟨1, hlt.le.trans ?_, ?_⟩
      · exact (Nat.mul_le_mul_left (7 * M ^ 3) (show B + 1 ≤ 2 * (k + 1) by omega)).trans
          (by ring_nf; exact le_rfl)
      · rw [one_pow]
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨W, he, hW⟩ := hw
  calc
    N ^ (2 * k + 1) ≤ (14 * (k + 1) * M ^ 3 * W) ^ (2 * k + 1) := Nat.pow_le_pow_left he _
    _ = (14 * (k + 1)) ^ (2 * k + 1) * (M ^ 3) ^ (2 * k + 1) * W ^ (2 * k + 1) := by
      rw [mul_pow, mul_pow (14 * (k + 1))]
    _ ≤ (14 * (k + 1)) ^ (2 * k + 1) * (M ^ 3) ^ (2 * k + 1) * (M ^ k * H) :=
      Nat.mul_le_mul_left _ hW
    _ = (14 * (k + 1)) ^ (2 * k + 1) * M ^ (7 * k + 3) * H := by
      rw [← pow_mul, ← mul_assoc, mul_assoc _ (M ^ (3 * (2 * k + 1))), ← pow_add,
        show 3 * (2 * k + 1) + k = 7 * k + 3 by omega]

/-- The exact polynomial obstruction if *every* track has at most H lifts.
For k = 2 this has the form |E|^10 ≤ 42^5 M^17 H. -/
theorem conditional (g : Graph E M) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts (states E) k s).card ≤ H) :
    E.card ^ (4 * k + 2) ≤ (14 * (k + 1)) ^ (2 * k + 1) * M ^ (7 * k + 3) * H := by
  have h := conditional_inside g (Finset.Subset.refl _) (by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_states.mp hx
    exact mem_states.mpr ⟨hb, ha⟩) (state_count g) hH hh
  rwa [← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega] at h

end KatzTao.Fixed.Walk
