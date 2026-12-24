module

public import KatzTao.Record.Selector

/-! Public results. Entropies use the natural logarithm. Neither doubling injectivity
nor an order, topology, or finiteness hypothesis on the ambient group is required. -/

@[expose] public section

namespace C3b
open Finset Real
universe u

variable {Ω G : Type u} [AddCommGroup G]

/-- Average the certificate with its reflection in the diagonal. -/
theorem weighted_entropy_inequality_diff_inj (P : FinProb Ω) (X Y : Ω → G)
    (hi : DiffInj P X Y) :
    2985125 * ent P (fun i => (X i, Y i)) ≤
    2049363 * ent P X + 2049363 * ent P Y + 1336856 * ent P (fun i => X i + Y i) := by
  have hr : DiffInj P Y X := by
    intro i a j b e
    exact (hi i a j b (by simpa only [neg_sub] using congrArg Neg.neg e)).symm
  have h := certificate P Y X hr
  have swap : ent P (fun i => (Y i, X i)) = ent P (fun i => (X i, Y i)) := by
    apply ent_eq_of_equiv; intro i _ j _; simp [and_comm]
  rw [swap, show (fun i => Y i + X i) = (fun i => X i + Y i) from funext fun _ => add_comm _ _] at h
  linarith only [h, certificate P X Y hi]

/-- Entropy formulation with no restriction on the joint law. -/
theorem weighted_entropy_inequality (P : FinProb Ω) (X Y : Ω → G) :
    2985125 * ent P (fun i => X i - Y i) ≤
    2049363 * ent P X + 2049363 * ent P Y + 1336856 * ent P (fun i => X i + Y i) := by
  obtain ⟨U, V, hi, he, h⟩ := select_difference P X Y
  rw [← he]
  exact (weighted_entropy_inequality_diff_inj P U V hi).trans h

theorem weighted_entropy_inequality_universal (P : FinProb (G × G)) :
    2985125 * ent P (fun p => p.1 - p.2) ≤ 2049363 * ent P Prod.fst +
    2049363 * ent P Prod.snd + 1336856 * ent P (fun p => p.1 + p.2) :=
  weighted_entropy_inequality P Prod.fst Prod.snd

/-- Both integer-power and real-power forms, for every finite set in any abelian group. -/
theorem c_all_abelian_upper_bound [DecidableEq G] (E : Finset (G × G)) :
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ^ (2985125 : ℕ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ (5435582 : ℕ) ∧
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ ((5435582 : ℝ) / 2985125) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [image_empty, card_empty, Nat.cast_zero, zero_pow (by norm_num : 2985125 ≠ 0)]
    exact ⟨by positivity, by positivity⟩
  let D := E.image fun p => p.1 - p.2
  let M := max (max (E.image Prod.fst).card (E.image Prod.snd).card)
    (E.image (fun p => p.1 + p.2)).card
  have hd : D.Nonempty := hE.image _
  let P := uniform D hd
  have exists_pick (d : G) : ∃ p : G × G, d ∈ D → p ∈ E ∧ p.1 - p.2 = d := by
    by_cases h : d ∈ D
    · obtain ⟨p, hp, e⟩ := mem_image.mp h
      exact ⟨p, fun _ => ⟨hp, e⟩⟩
    exact ⟨(0, 0), fun a => False.elim (h a)⟩
  choose pick hp using exists_pick
  let X d := (pick d).1
  let Y d := (pick d).2
  have hxy : ent P (fun d => X d - Y d) = log D.card := by
    refine Eq.trans ?_ (uniform_id D hd)
    apply ent_eq_of_equiv; intro d a e b; simp [X, Y, (hp d a).2, (hp e b).2]
  have hx : ent P X ≤ log M := ent_bound P X (E.image Prod.fst) M
    (fun d a => mem_image_of_mem _ (hp d a).1) (le_max_of_le_left (le_max_left _ _))
  have hy : ent P Y ≤ log M := ent_bound P Y (E.image Prod.snd) M
    (fun d a => mem_image_of_mem _ (hp d a).1) (le_max_of_le_left (le_max_right _ _))
  have hs : ent P (fun d => X d + Y d) ≤ log M :=
    ent_bound P _ (E.image fun p => p.1 + p.2) M
      (fun d a => mem_image_of_mem _ (hp d a).1) (le_max_right _ _)
  have h := weighted_entropy_inequality P X Y
  rw [hxy] at h
  have b : 2985125 * log D.card ≤ 5435582 * log M := by linarith only [h, hx, hy, hs]
  have posD : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hd
  have posM : (0 : ℝ) < M := by
    exact_mod_cast (card_pos.mpr (hE.image fun p => p.1 + p.2)).trans_le
      (show (E.image fun p => p.1 + p.2).card ≤ M from le_max_right _ _)
  constructor
  · apply (log_le_log_iff (pow_pos posD _) (pow_pos posM _)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact b
  · apply (log_le_log_iff posD (rpow_pos_of_pos posM _)).mp
    rw [log_rpow posM]
    linarith only [b]

/-- The restricted difference set in `constants/3b.md`, including empty `G`. -/
theorem c3b_real_upper_bound (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (h : G ⊆ A ×ˢ B) :
    ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
      ((max (max A.card B.card) (G.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^
        ((5435582 : ℝ) / 2985125) := by
  refine (c_all_abelian_upper_bound G).2.trans (rpow_le_rpow (by positivity) ?_ (by norm_num))
  have a : G.image Prod.fst ⊆ A := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).1
  have b : G.image Prod.snd ⊆ B := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).2
  exact Nat.cast_le.mpr (max_le_max (max_le_max (card_le_card a) (card_le_card b)) le_rfl)

theorem strict_improvement_over_prior_records :
    (5435582 : ℚ) / 2985125 < 1002539 / 550576 ∧
    (1002539 : ℚ) / 550576 - 5435582 / 2985125 = 249011 / 126426014000 ∧
    (5435582 : ℚ) / 2985125 < 122 / 67 ∧
    (5435582 : ℚ) / 2985125 < 209357544569848128 / 114631769327023765 := by
  norm_num

end C3b
