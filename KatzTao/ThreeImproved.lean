module

public import KatzTao.Record.Public
public import KatzTao.TripleBound
public import KatzTao.Record.Sampling

@[expose] public section
noncomputable section
namespace C3b.Tilt
open Finset Real
universe u

variable {Ω G : Type u} [AddCommGroup G]

lemma select_difference (P : FinProb Ω) (X Y : Ω → G) :
    ∃ U V : Ω → G, DiffInj P U V ∧
      ent P (fun i => (U i, V i)) = ent P (fun i => X i - Y i) ∧
      194670349 * ent P U + 194670349 * ent P V + 126988840 * ent P (fun i => U i + V i) ≤
      194670349 * ent P X + 194670349 * ent P Y + 126988840 * ent P (fun i => X i + Y i) := by
  let S i := X i + Y i
  let C i := 194670349 * cost P X (X i) + 194670349 * cost P Y (Y i) + 126988840 * cost P S (S i)
  obtain ⟨r, hr, hi, he, ec⟩ := pick_diff P X Y C
  refine ⟨fun i => X (r i), fun i => Y (r i), hi, he, ?_⟩
  unfold C at ec
  simp only [FinProb.avg_add, FinProb.avg_mul] at ec
  change 194670349 * ent P (fun i => X (r i)) + 194670349 * ent P (fun i => Y (r i)) +
      126988840 * ent P (fun i => S (r i)) ≤
      194670349 * ent P X + 194670349 * ent P Y + 126988840 * ent P S
  have ex' (f : Ω → G) : P.avg (fun i => cost P f (f i)) = ent P f := (ent_avg P f).symm
  rw [ex' X, ex' Y, ex' S] at ec
  exact le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (selected_cost P X r hr) (by norm_num))
    (mul_le_mul_of_nonneg_left (selected_cost P Y r hr) (by norm_num)))
    (mul_le_mul_of_nonneg_left (selected_cost P S r hr) (by norm_num))) ec

/-- Average the certificate with its reflection in the diagonal. -/
theorem weighted_entropy_inequality_diff_inj (P : FinProb Ω) (X Y : Ω → G)
    (hi : DiffInj P X Y) :
    283559003 * ent P (fun i => (X i, Y i)) ≤
    194670349 * ent P X + 194670349 * ent P Y + 126988840 * ent P (fun i => X i + Y i) := by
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
    283559003 * ent P (fun i => X i - Y i) ≤
    194670349 * ent P X + 194670349 * ent P Y + 126988840 * ent P (fun i => X i + Y i) := by
  obtain ⟨U, V, hi, he, h⟩ := select_difference P X Y
  rw [← he]
  exact (weighted_entropy_inequality_diff_inj P U V hi).trans h

theorem weighted_entropy_inequality_universal (P : FinProb (G × G)) :
    283559003 * ent P (fun p => p.1 - p.2) ≤ 194670349 * ent P Prod.fst +
    194670349 * ent P Prod.snd + 126988840 * ent P (fun p => p.1 + p.2) :=
  weighted_entropy_inequality P Prod.fst Prod.snd

/-- Both integer-power and real-power forms, for every finite set in any abelian group. -/
theorem c_all_abelian_upper_bound [DecidableEq G] (E : Finset (G × G)) :
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ^ (283559003 : ℕ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ (516329538 : ℕ) ∧
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤
      ((max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (E.image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ^ ((516329538 : ℝ) / 283559003) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [image_empty, card_empty, Nat.cast_zero, zero_pow (by norm_num : 283559003 ≠ 0)]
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
  have b : 283559003 * log D.card ≤ 516329538 * log M := by linarith only [h, hx, hy, hs]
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
        ((516329538 : ℝ) / 283559003) := by
  refine (c_all_abelian_upper_bound G).2.trans (rpow_le_rpow (by positivity) ?_ (by norm_num))
  have a : G.image Prod.fst ⊆ A := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).1
  have b : G.image Prod.snd ⊆ B := image_subset_iff.mpr fun _ h' => (mem_product.mp (h h')).2
  exact Nat.cast_le.mpr (max_le_max (max_le_max (card_le_card a) (card_le_card b)) le_rfl)

theorem gain : 516329538 * 2985125 < 5435582 * 283559003 := by decide

end C3b.Tilt

namespace KatzTao.Ordered
open Finset Real C3b

set_option exponentiation.threshold 320000000 in
/-- A power inequality retaining the size of the reachable triple set. -/
theorem tilted_power (E : Mid.Plane) :
    (E.image Mid.delta).card ^ 283559003 ≤
      (E.image Prod.fst).card ^ 194672914 * (E.image Prod.snd).card ^ 143869246 *
      (E.image Mid.sumOf).card ^ 101589571 * (triples E).card ^ 25399269 := by
  rcases E.eq_empty_or_nonempty with e | hn
  · rw [e, image_empty, card_empty, zero_pow (by decide : 283559003 ≠ 0)]
    exact Nat.zero_le _
  obtain ⟨F, sub, g, hF⟩ := Mid.transversal E
  change F.card = (E.image Mid.delta).card at hF
  rw [← hF]
  have ne : F.Nonempty := card_pos.mp (by rw [hF]; exact card_pos.mpr (hn.image _))
  let P := uniform F ne
  have hi : DiffInj P Prod.fst Prod.snd :=
    fun _ hh _ hk e => Prod.ext_iff.mp (g.diff hh hk e)
  obtain ⟨T, h, c⟩ := Tilt.certificate_join P _ _ hi
  have xy : ent P (fun p => (p.1, p.2)) = log F.card := uniform_id F ne
  have small (f : Mid.Point → ℝ) : ent P f ≤ log (E.image f).card :=
    ent_bound P _ _ _ (fun _ hi => mem_image_of_mem _ (sub hi)) le_rfl
  have j := join_box sub ne h
  have yy := Flow.sub T (fun i => i.1.2) (fun i => i.2.2)
  rw [h.entL Prod.snd, h.entR Prod.snd] at yy
  have z := small (fun p => p.1 + p.2)
  have pos (f : Mid.Point → ℝ) : (0 : ℝ) < (E.image f).card :=
    by exact_mod_cast card_pos.mpr (hn.image _)
  have x := pos Prod.fst
  have y := pos Prod.snd
  have s := pos Mid.sumOf
  have n : (0 : ℝ) < (triples E).card := by exact_mod_cast card_pos.mpr (triples_nonempty hn)
  have d : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr ne
  have main : (F.card : ℝ) ^ 283559003 ≤
      ((E.image Prod.fst).card : ℝ) ^ 194672914 * ((E.image Prod.snd).card : ℝ) ^ 143869246 *
      ((E.image Mid.sumOf).card : ℝ) ^ 101589571 * ((triples E).card : ℝ) ^ 25399269 := by
    apply (log_le_log_iff (pow_pos d _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_ofNat]
    unfold Mid.sumOf
    rw [xy] at c
    change ent T (fun i => (i.1.2, i.2.2)) ≤ ent P Prod.snd + ent P Prod.snd at yy
    linarith only [c, small Prod.fst, small Prod.snd, z, yy, j]
  exact_mod_cast main

set_option exponentiation.threshold 550000000 in
/-- Deleting opposite corners gives strictness at the improved exponent. -/
theorem strict_tilted {E : Mid.Plane} {M : ℕ} (hn : E.Nonempty) (hm : 1 < M)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image Mid.sumOf).card ≤ M) :
    (E.image Mid.delta).card ^ 283559003 ≤ M ^ 440131731 * (M ^ 3 + 1 - M) ^ 25399269 ∧
    M ^ 440131731 * (M ^ 3 + 1 - M) ^ 25399269 < M ^ 516329538 := by
  have h := corners hn hx hy hs
  have e : (triples E).card ≤ M ^ 3 + 1 - M := by omega
  constructor
  · refine (tilted_power E).trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left e _))
    rw [show M ^ 440131731 = M ^ 194672914 * M ^ 143869246 * M ^ 101589571 by
      rw [← pow_add, ← pow_add]]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx _)
      (Nat.pow_le_pow_left hy _)) (Nat.pow_le_pow_left hs _)
  · have mp : 0 < M := by omega
    have hp : 0 < M ^ 3 := pow_pos mp _
    calc
      _ < M ^ 440131731 * (M ^ 3) ^ 25399269 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (by omega) (by decide)) (pow_pos mp _)
      _ = _ := by rw [← pow_mul, ← pow_add]

end KatzTao.Ordered
