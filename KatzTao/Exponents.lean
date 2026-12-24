module

public import KatzTao.FourFlow
public import KatzTao.Record.Sampling

@[expose] public section
noncomputable section
open C3b Real Finset
namespace KatzTao.Flow
set_option exponentiation.threshold 2000

/-- The four weights apply to any joint distribution, by minimizing the
weighted sum of information contents separately in each difference fibre. -/
theorem weighted_entropy {Ω : Type} (P : FinProb Ω) (X Y : Ω → ℝ) :
    1702 * ent P (fun i => X i - Y i) ≤
      857 * ent P X + 845 * ent P Y + 849 * ent P (fun i => X i + Y i) +
        427 * ent P (fun i => X i + 2 * Y i) := by
  let S i := X i + Y i
  let T i := X i + 2 * Y i
  let C i := 857 * cost P X (X i) + 845 * cost P Y (Y i) +
    849 * cost P S (S i) + 427 * cost P T (T i)
  obtain ⟨r, hr, hi, he, ec⟩ := pick_diff P X Y C
  rw [← he]
  refine (weighted_injective P (X ∘ r) (Y ∘ r) hi le_rfl le_rfl le_rfl le_rfl).trans ?_
  unfold C at ec
  simp only [FinProb.avg_add, FinProb.avg_mul] at ec
  have eq (f : Ω → ℝ) : P.avg (fun i => cost P f (f i)) = ent P f := (ent_avg P f).symm
  rw [eq X, eq Y, eq S, eq T] at ec
  exact le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (selected_cost P X r hr) (by norm_num))
    (mul_le_mul_of_nonneg_left (selected_cost P Y r hr) (by norm_num)))
    (mul_le_mul_of_nonneg_left (selected_cost P S r hr) (by norm_num)))
    (mul_le_mul_of_nonneg_left (selected_cost P T r hr) (by norm_num))) ec

/-- The cardinality theorem with separate projection sizes. -/
theorem weighted_four (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 1702 ≤
      (E.image Prod.fst).card ^ 857 * (E.image Prod.snd).card ^ 845 *
      (E.image (fun p => p.1 + p.2)).card ^ 849 *
      (E.image (fun p => p.1 + 2 * p.2)).card ^ 427 := by
  obtain ⟨F, hs, g, h⟩ := Mid.transversal E
  change (Mid.diffs E).card ^ 1702 ≤ _
  rw [← h]
  rcases F.eq_empty_or_nonempty with he | he
  · simp [he]
  let P := uniform F he
  have small (f : ℝ × ℝ → ℝ) : ent P f ≤ log (E.image f).card :=
    ent_bound P f _ _ (fun _ hi => mem_image_of_mem _ (hs hi)) le_rfl
  have e := weighted_injective P Prod.fst Prod.snd
    (fun _ hi _ hj eq => Prod.ext_iff.mp (g.diff hi hj eq))
    (small _) (small _) (small _) (small _)
  have u : ent P (Prod.fst ⋈ₑ Prod.snd) = log F.card := uniform_id F he
  rw [u] at e
  have hf : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr he
  have pos (f : ℝ × ℝ → ℝ) : (0 : ℝ) < (E.image f).card := by
    exact_mod_cast card_pos.mpr ((he.mono hs).image f)
  have a := pos Prod.fst
  have b := pos Prod.snd
  have c := pos (fun p => p.1 + p.2)
  have d := pos (fun p => p.1 + 2 * p.2)
  have r : (F.card : ℝ) ^ 1702 ≤
      ((E.image Prod.fst).card : ℝ) ^ 857 * ((E.image Prod.snd).card : ℝ) ^ 845 *
      ((E.image (fun p => p.1 + p.2)).card : ℝ) ^ 849 *
      ((E.image (fun p => p.1 + 2 * p.2)).card : ℝ) ^ 427 := by
    apply (log_le_log_iff (pow_pos hf _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_ofNat]
    exact e
  exact_mod_cast r

/-- Four inputs. The only sampling needed is uniform sampling of a transversal. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 851 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 1489 := by
  change (Mid.diffs E).card ^ 851 ≤ (Mid.scale E) ^ 1489
  obtain ⟨F, _, g, h⟩ := Mid.transversal E
  rw [← h]
  rcases F.eq_empty_or_nonempty with he | he
  · simp [he]
  let P := uniform F he
  have small (f : ℝ × ℝ → ℝ) (hh : (F.image f).card ≤ Mid.scale E) :
      ent P f ≤ log (Mid.scale E) :=
    ent_bound P f _ _ (fun _ hi => mem_image_of_mem _ hi) hh
  have e := entropy P Prod.fst Prod.snd
    (fun _ hi _ hj eq => Prod.ext_iff.mp (g.diff hi hj eq))
    (small _ g.x) (small _ g.y) (small _ g.s) (small _ g.t)
  have u : ent P (Prod.fst ⋈ₑ Prod.snd) = log F.card := uniform_id F he
  rw [u] at e
  have hf : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr he
  have hm : (0 : ℝ) < Mid.scale E := by
    exact_mod_cast (card_pos.mpr (he.image Prod.fst)).trans_le g.x
  have r : (F.card : ℝ) ^ 851 ≤ (Mid.scale E : ℝ) ^ 1489 := by
    apply (log_le_log_iff (pow_pos hf _) (pow_pos hm _)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact e
  exact_mod_cast r

theorem gain : 4 * 1489 + 1 = 7 * 851 ∧ 1489 * 1223 < 2140 * 851 := by decide

set_option exponentiation.threshold 2000000 in
/-- Conditional comparison with the earlier three-input calculation. -/
theorem three_conditional (E : Finset (ℝ × ℝ)) (M : ℕ)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image fun p => p.1 + p.2).card ≤ M)
    (ht : (E.image fun p => p.1 + 2 * p.2).card ^ 596 ≤ M ^ 765) :
    (E.image fun p => p.1 - p.2).card ^ 1014392 ≤ M ^ 1847051 := by
  let L := (E.image Mid.delta).card
  let T := (E.image Mid.twice).card
  have u : L ^ 1702 ≤ M ^ 2551 * T ^ 427 := by
    refine (weighted_four E).trans ?_
    have k : M ^ 2551 = M ^ 857 * M ^ 845 * M ^ 849 := by rw [← pow_add, ← pow_add]
    rw [k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
      (Nat.pow_le_pow_left hs _))
  calc
    _ = (L ^ 1702) ^ 596 := by change (L ^ 1014392) = _; rw [← pow_mul]
    _ ≤ (M ^ 2551 * T ^ 427) ^ 596 := Nat.pow_le_pow_left u _
    _ = (M ^ 2551) ^ 596 * (T ^ 596) ^ 427 := by
      rw [mul_pow, ← pow_mul T, ← pow_mul T, mul_comm 596]
    _ ≤ (M ^ 2551) ^ 596 * (M ^ 765) ^ 427 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]

theorem comparison :
    1847051 * 27996800957 < 50979016515 * 1014392 ∧
    1847051 * 2985125 < 5435582 * 1014392 := by decide

end KatzTao.Flow
