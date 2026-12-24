module

public import KatzTao.Three
public import KatzTao.Ordered
public import KatzTao.Box

@[expose] public section
noncomputable section
open C3b Finset Real
namespace KatzTao.Ordered

set_option exponentiation.threshold 2000000 in
/-- Conditional comparison with the earlier three-input calculation. -/
theorem three_conditional (E : Finset (ℝ × ℝ)) (M : ℕ)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image fun p => p.1 + p.2).card ≤ M)
    (ht : (E.image fun p => p.1 + 2 * p.2).card ^ 250 ≤ M ^ 321) :
    (E.image fun p => p.1 - p.2).card ^ 750250 ≤ M ^ 1366034 := by
  let L := (E.image Mid.delta).card
  let T := (E.image Mid.twice).card
  have u : L ^ 3001 ≤ M ^ 4496 * T ^ 754 := by
    refine (weighted_four E).trans ?_
    have k : M ^ 4496 = M ^ 1522 * M ^ 1479 * M ^ 1495 := by rw [← pow_add, ← pow_add]
    rw [k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
      (Nat.pow_le_pow_left hs _))
  calc
    _ = (L ^ 3001) ^ 250 := by change (L ^ 750250) = _; rw [← pow_mul]
    _ ≤ (M ^ 4496 * T ^ 754) ^ 250 := Nat.pow_le_pow_left u _
    _ = (M ^ 4496) ^ 250 * (T ^ 250) ^ 754 := by
      rw [mul_pow, ← pow_mul T, ← pow_mul T, mul_comm 250]
    _ ≤ (M ^ 4496) ^ 250 * (M ^ 321) ^ 754 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]

theorem comparison : 321 * 596 > 765 * 250 ∧ 1366034 * 1014392 < 1847051 * 750250 ∧
    1366034 * 2985125 < 5435582 * 750250 := by decide

open Three

/-- The fraction of the M by M by M box deleted by the row test. -/
def missing (E : Mid.Plane) (M : ℕ) := 1 - ((triples E).card : ℝ) / (M : ℝ) ^ 3

theorem missing_pos {E : Mid.Plane} {M : ℕ} (hn : E.Nonempty)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image Mid.sumOf).card ≤ M) (hm : 1 < M) : 0 < missing E M := by
  have h := corners hn hx hy hs
  have pos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  apply sub_pos.mpr
  apply (div_lt_one (by positivity : (0 : ℝ) < (M : ℝ) ^ 3)).mpr
  exact_mod_cast (show (triples E).card < M ^ 3 by omega)

open scoped Classical in
lemma triples_nonempty {E : Mid.Plane} (hn : E.Nonempty) : (triples E).Nonempty := by
  obtain ⟨⟨a, b⟩, e⟩ := hn
  exact ⟨((b, a + b), b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨mem_image_of_mem Prod.snd e, mem_image_of_mem Mid.sumOf e⟩, mem_image_of_mem Prod.snd e⟩,
    ⟨a, b, e, e, rfl⟩, a, b, e, e, rfl⟩⟩

set_option exponentiation.threshold 3200000 in
/-- A power inequality retaining the size of the reachable triple set. -/
theorem three_power (E : Mid.Plane) :
    (E.image Mid.delta).card ^ 2985125 ≤
      (E.image Prod.fst).card ^ 2049390 * (E.image Prod.snd).card ^ 1514562 *
      (E.image Mid.sumOf).card ^ 1069469 * (triples E).card ^ 267387 := by
  rcases E.eq_empty_or_nonempty with e | hn
  · rw [e, image_empty, card_empty, zero_pow (by decide : 2985125 ≠ 0)]
    exact Nat.zero_le _
  obtain ⟨F, sub, g, hF⟩ := Mid.transversal E
  change F.card = (E.image Mid.delta).card at hF
  rw [← hF]
  have ne : F.Nonempty := card_pos.mp (by rw [hF]; exact card_pos.mpr (hn.image _))
  let P := uniform F ne
  have hi : DiffInj P Prod.fst Prod.snd :=
    fun _ hh _ hk e => Prod.ext_iff.mp (g.diff hh hk e)
  obtain ⟨T, h, c⟩ := certificate_join P _ _ hi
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
  have main : (F.card : ℝ) ^ 2985125 ≤
      ((E.image Prod.fst).card : ℝ) ^ 2049390 * ((E.image Prod.snd).card : ℝ) ^ 1514562 *
      ((E.image Mid.sumOf).card : ℝ) ^ 1069469 * ((triples E).card : ℝ) ^ 267387 := by
    apply (log_le_log_iff (pow_pos d _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_ofNat]
    unfold Mid.sumOf
    rw [xy] at c
    change ent T (fun i => (i.1.2, i.2.2)) ≤ ent P Prod.snd + ent P Prod.snd at yy
    linarith only [c, small Prod.fst, small Prod.snd, z, yy, j]
  exact_mod_cast main

/-- In addition to the earlier diagonal saving, delete the missing triples.
The fourth projection is unrestricted. -/
theorem three_slope {E : Mid.Plane} {M : ℕ} (hn : E.Nonempty)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image Mid.sumOf).card ≤ M) :
    ((E.image Mid.delta).card : ℝ) + saving M +
      267387 / 2985125 * (E.image Mid.delta).card * missing E M ≤ (M : ℝ) ^ exponent := by
  obtain ⟨F, sub, g, hF⟩ := Mid.transversal E
  change F.card = (E.image Mid.delta).card at hF
  have pos := card_pos.mpr (hn.image Mid.delta)
  rw [← hF] at pos ⊢
  have ne := card_pos.mp pos
  let P := uniform F ne
  have hi : DiffInj P Prod.fst Prod.snd :=
    fun _ hh _ hk e => Prod.ext_iff.mp (g.diff hh hk e)
  obtain ⟨T, h, c⟩ := certificate_join P _ _ hi
  have xy : ent P (fun p => (p.1, p.2)) = log F.card := uniform_id F ne
  let A := (F.image Prod.fst).card
  have x : ent P Prod.fst ≤ log A :=
    ent_bound P _ (F.image Prod.fst) _ (fun p hp => mem_image_of_mem _ hp) le_rfl
  have y : ent P Prod.snd ≤ log M :=
    ent_bound P _ _ _ (fun p hp => mem_image_of_mem _ (sub hp)) hy
  have z : ent P (fun p => p.1 + p.2) ≤ log M :=
    ent_bound P _ _ _ (fun p hp => mem_image_of_mem Mid.sumOf (sub hp)) hs
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (card_pos.mpr (hn.image Prod.fst)).trans_le hx
  have hm : 0 < (M : ℝ) := by linarith
  have k := discount ne h ((card_le_card (image_mono Prod.snd sub)).trans hy) (ratio_ge_one hM)
  have j := join_box sub ne h
  have hU : (F.card : ℝ) ≤ (M : ℝ) ^ exponent := by
    rw [hF]
    exact (c_all_abelian_upper_bound E).2.trans
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (max_le (max_le hx hy) hs)) (by norm_num))
  have nn := triples_nonempty hn
  have ht : (0 : ℝ) < (triples E).card := by exact_mod_cast card_pos.mpr nn
  have cut : log (triples E).card + missing E M ≤ 3 * log M := by
    have e := log_le_sub_one_of_pos (div_pos ht (pow_pos hm 3))
    rw [log_div ht.ne' (pow_pos hm 3).ne', log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    unfold missing
    linarith only [e]
  apply from_log_gain (A := A) (g := missing E M)
      (by unfold missing; exact sub_le_self _ (by positivity)) hM
    (by exact_mod_cast card_pos.mpr (ne.image Prod.fst))
    (by exact_mod_cast (card_le_card (image_mono Prod.fst sub)).trans hx)
    (by exact_mod_cast pos) hU
  rw [xy] at c
  unfold A at *
  linarith only [x, y, z, c, k, j, cut]

end KatzTao.Ordered
