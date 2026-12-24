module

public import KatzTao.ThreeImproved

/-! Two exchanges in the seven-vertex inequality. -/

@[expose] public section

noncomputable section
namespace C3b.Cuts
open Finset Real
universe u

variable {Ω G : Type u} [AddCommGroup G]

theorem fromZY : Admissible.{u} 661296 13583600 13516288 16560 := by
  have a : Valid.{u} 15 120 120 1 := by
    have h : Valid.{u} _ _ _ _ := iterate zhangYeung.{u} (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) 14
    norm_num [raiseBy] at h
    exact @h
  have b : Valid.{u} 1924 14766 14222 138 := by
    have e : Valid.{u} _ _ _ _ := exchange a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h : Valid.{u} _ _ _ _ := iterate e (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) 11
    norm_num [raiseBy] at h
    exact @h
  have e : Valid.{u} _ _ _ _ := exchange b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h : Valid.{u} _ _ _ _ := iterate e (by norm_num) (by norm_num) (by norm_num) (by norm_num) 37
  norm_num [raiseBy] at h
  exact ⟨@h, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Using Zhang–Yeung in row 56 after two exchanges already improves Tilt. -/
theorem zy_bound (P : FinProb Ω) (X Y : Ω → G) (hi : DiffInj P X Y) {m : ℝ}
    (hx : ent P X ≤ m) (hy : ent P Y ≤ m) (hs : ent P (fun i => X i + Y i) ≤ m) :
    769822417 * ent P (fun i => (X i, Y i)) ≤ 1401761357 * m := by
  have h := graph fromZY P X Y hi
  norm_num at h
  linarith only [hx, hy, hs, h]

/-- E₁₅ has the same first and last coordinates as the first stage of fromZY.
Both middle coordinates are one unit smaller. -/
theorem twice : Admissible.{u} 656464 13484345 13417525 16439 := by
  have a : Valid.{u} 15 119 119 1 := by
    intro Ω α β γ δ P A B C D
    have h := ek_nonneg 15 (by decide) P A B C D
    unfold E poly at h
    unfold value form
    norm_num at h
    linarith only [h]
  have b : Valid.{u} 1910 14658 14118 137 := by
    have e : Valid.{u} _ _ _ _ := exchange a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h : Valid.{u} _ _ _ _ := iterate e (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) 11
    norm_num [raiseBy] at h
    exact @h
  have e : Valid.{u} _ _ _ _ := exchange b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h : Valid.{u} _ _ _ _ := iterate e (by norm_num) (by norm_num) (by norm_num) (by norm_num) 37
  norm_num [raiseBy] at h
  exact ⟨@h, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem certificate (P : FinProb Ω) (X Y : Ω → G) (hi : DiffInj P X Y) :
    48908630875 * ent P (fun i => (X i, Y i)) ≤
    33577438546 * ent P X + 33576553032 * ent P Y + 21903208200 * ent P (fun i => X i + Y i) := by
  have h := graph twice P X Y hi
  norm_num at h
  exact h

lemma select_difference (P : FinProb Ω) (X Y : Ω → G) :
    ∃ U V : Ω → G, DiffInj P U V ∧
      ent P (fun i => (U i, V i)) = ent P (fun i => X i - Y i) ∧
      33576995789 * ent P U + 33576995789 * ent P V + 21903208200 * ent P (fun i => U i + V i) ≤
      33576995789 * ent P X + 33576995789 * ent P Y + 21903208200 * ent P (fun i => X i + Y i) := by
  let S i := X i + Y i
  let C i := 33576995789 * cost P X (X i) + 33576995789 * cost P Y (Y i) + 21903208200 * cost P S (S
      i)
  obtain ⟨r, hr, hi, he, ec⟩ := pick_diff P X Y C
  refine ⟨fun i => X (r i), fun i => Y (r i), hi, he, ?_⟩
  unfold C at ec
  simp only [FinProb.avg_add, FinProb.avg_mul] at ec
  change 33576995789 * ent P (fun i => X (r i)) + 33576995789 * ent P (fun i => Y (r i)) +
      21903208200 * ent P (fun i => S (r i)) ≤
      33576995789 * ent P X + 33576995789 * ent P Y + 21903208200 * ent P S
  have ex' (f : Ω → G) : P.avg (fun i => cost P f (f i)) = ent P f := (ent_avg P f).symm
  rw [ex' X, ex' Y, ex' S] at ec
  exact le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (selected_cost P X r hr) (by norm_num))
    (mul_le_mul_of_nonneg_left (selected_cost P Y r hr) (by norm_num)))
    (mul_le_mul_of_nonneg_left (selected_cost P S r hr) (by norm_num))) ec

/-- Average the certificate with its reflection in the diagonal. -/
theorem weighted_entropy_inequality_diff_inj (P : FinProb Ω) (X Y : Ω → G)
    (hi : DiffInj P X Y) :
    48908630875 * ent P (fun i => (X i, Y i)) ≤
    33576995789 * ent P X + 33576995789 * ent P Y + 21903208200 * ent P (fun i => X i + Y i) := by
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
    48908630875 * ent P (fun i => X i - Y i) ≤
    33576995789 * ent P X + 33576995789 * ent P Y + 21903208200 * ent P (fun i => X i + Y i) := by
  obtain ⟨U, V, hi, he, h⟩ := select_difference P X Y
  rw [← he]
  exact (weighted_entropy_inequality_diff_inj P U V hi).trans h

theorem weighted_entropy_inequality_universal (P : FinProb (G × G)) :
    48908630875 * ent P (fun p => p.1 - p.2) ≤ 33576995789 * ent P Prod.fst +
    33576995789 * ent P Prod.snd + 21903208200 * ent P (fun p => p.1 + p.2) :=
  weighted_entropy_inequality P Prod.fst Prod.snd

/-- Both integer-power and real-power forms, for every finite set in any abelian group. -/
theorem c_all_abelian_upper_bound [DecidableEq G] (E : Finset (G × G)) :
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ^ (48908630875 : ℕ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ (89057199778 : ℕ) ∧
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ ((89057199778 : ℝ) / 48908630875) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [image_empty, card_empty, Nat.cast_zero, zero_pow (by norm_num : 48908630875 ≠ 0)]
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
  have b : 48908630875 * log D.card ≤ 89057199778 * log M := by linarith only [h, hx, hy, hs]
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
        ((89057199778 : ℝ) / 48908630875) := by
  refine (c_all_abelian_upper_bound G).2.trans (rpow_le_rpow (by positivity) ?_ (by norm_num))
  have a : G.image Prod.fst ⊆ A := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).1
  have b : G.image Prod.snd ⊆ B := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).2
  exact Nat.cast_le.mpr (max_le_max (max_le_max (card_le_card a) (card_le_card b)) le_rfl)

theorem gain : 89057199778 * 769822417 < 1401761357 * 48908630875 ∧
    1401761357 * 283559003 < 516329538 * 769822417 := by decide

end C3b.Cuts
