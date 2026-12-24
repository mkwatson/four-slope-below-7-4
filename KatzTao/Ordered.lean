module

public import KatzTao.Exponents
public import KatzTao.Tree

@[expose] public section
noncomputable section
open C3b Real Finset
namespace KatzTao.Ordered
open Flow

set_option exponentiation.threshold 6000

variable {Ω : Type}

/-- Use any lower cut in the ordinates and any upper cut by applying the
same definition to their negatives. -/
theorem with_deletion (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {i m s t : ℝ} (hx : ent P X ≤ i) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ s)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ t)
    (K : Cut P X Y) (L : Cut P (fun j => -X j) (fun j => -Y j)) :
    3001 * ent P (X ⋈ₑ Y) + 8 * K.loss + 6 * L.loss ≤ 1522 * i + 1479 * m + 1495 * s + 754 * t := by
  obtain ⟨A, B, F, same, mem⟩ := marked P X Y diff hx hy hs ht
  let U : Cut F.F.D.P F.x F.y := ⟨K.lo, K.cut, K.removed, by
    intro j hj
    obtain ⟨k, hk, _, b⟩ := mem j hj
    exact b.symm ▸ K.lower k hk, by
    intro j hj
    obtain ⟨k, hk, a, b⟩ := mem j hj
    rw [a, b]
    exact K.delete k hk⟩
  let V : Cut F.reverse.F.D.P F.reverse.x F.reverse.y := ⟨L.lo, L.cut, L.removed, by
    intro j hj
    obtain ⟨k, hk, _, b⟩ := mem j hj
    change L.lo ≤ -F.y j
    rw [b]
    exact L.lower k hk, by
    intro j hj
    obtain ⟨k, hk, a, b⟩ := mem j hj
    change L.removed (-F.x j + -F.y j) → 2 * L.cut < L.lo + -F.y j
    rw [a, b]
    exact L.delete k hk⟩
  have transfer (p : ℝ → ℝ → Prop) :
      prob F.F.D.P (fun j => p (F.x j) (F.y j)) = prob P (fun j => p (X j) (Y j)) := by
    classical
    exact same (fun z => if p z.1 z.2 then 1 else 0)
  have a : U.loss = K.loss := by
    exact congrArg₂ (· * ·) (congrArg (· ^ (2 : ℕ)) (transfer (fun _ y => y ≤ K.cut)))
      (transfer (fun x y => K.removed (x + y)))
  have b : V.loss = L.loss := by
    exact congrArg₂ (· * ·) (congrArg (· ^ (2 : ℕ)) (transfer (fun _ y => -y ≤ L.cut)))
      (transfer (fun x y => L.removed (-x + -y)))
  rw [← a, ← b]
  exact tree F rfl rfl U V

theorem weighted_injective (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {i m s t : ℝ} (hx : ent P X ≤ i) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ s)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ t) :
    3001 * ent P (X ⋈ₑ Y) ≤ 1522 * i + 1479 * m + 1495 * s + 754 * t := by
  obtain ⟨_, _, F, _⟩ := marked P X Y diff hx hy hs ht
  have h := tree F rfl rfl F.emptyCut F.reverse.emptyCut
  linarith only [h, F.emptyCut.pos, F.reverse.emptyCut.pos]

theorem entropy (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {m : ℝ} (hx : ent P X ≤ m) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ m)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ m) :
    3001 * ent P (X ⋈ₑ Y) ≤ 5250 * m := by
  linarith only [weighted_injective P X Y diff hx hy hs ht]

/-- The four weights apply to any joint distribution, by minimizing the
weighted sum of information contents separately in each difference fibre. -/
theorem weighted_entropy {Ω : Type} (P : FinProb Ω) (X Y : Ω → ℝ) :
    3001 * ent P (fun i => X i - Y i) ≤
      1522 * ent P X + 1479 * ent P Y + 1495 * ent P (fun i => X i + Y i) +
        754 * ent P (fun i => X i + 2 * Y i) := by
  let S i := X i + Y i
  let T i := X i + 2 * Y i
  let C i := 1522 * cost P X (X i) + 1479 * cost P Y (Y i) +
    1495 * cost P S (S i) + 754 * cost P T (T i)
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
    (E.image (fun p => p.1 - p.2)).card ^ 3001 ≤
      (E.image Prod.fst).card ^ 1522 * (E.image Prod.snd).card ^ 1479 *
      (E.image (fun p => p.1 + p.2)).card ^ 1495 *
      (E.image (fun p => p.1 + 2 * p.2)).card ^ 754 := by
  obtain ⟨F, hs, g, h⟩ := Mid.transversal E
  change (Mid.diffs E).card ^ 3001 ≤ _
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
  have r : (F.card : ℝ) ^ 3001 ≤
      ((E.image Prod.fst).card : ℝ) ^ 1522 * ((E.image Prod.snd).card : ℝ) ^ 1479 *
      ((E.image (fun p => p.1 + p.2)).card : ℝ) ^ 1495 *
      ((E.image (fun p => p.1 + 2 * p.2)).card : ℝ) ^ 754 := by
    apply (log_le_log_iff (pow_pos hf _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_ofNat]
    exact e
  exact_mod_cast r

/-- Four inputs. The only sampling needed is uniform sampling of a transversal. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 3001 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 5250 := by
  change (Mid.diffs E).card ^ 3001 ≤ (Mid.scale E) ^ 5250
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
  have r : (F.card : ℝ) ^ 3001 ≤ (Mid.scale E : ℝ) ^ 5250 := by
    apply (log_le_log_iff (pow_pos hf _) (pow_pos hm _)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact e
  exact_mod_cast r

theorem gain : 4 * 5250 + 7 = 7 * 3001 ∧ 5250 * 851 < 1489 * 3001 := by decide

end KatzTao.Ordered
