module

public import KatzTao.Triangle

/-!
# The four-slope inequality

The two entropy estimates for a collision contain the same cross term with opposite
signs. We keep both outputs until we can cancel it. The seven pairings in
`collisionTree` give the coefficients of the weighted inequality.
-/

@[expose] public section
noncomputable section
open C3b Real Finset
namespace KatzTao.Flow
variable {A B C D : Law} {l m n q : ℝ}

/-- Retain the short output. The other output has nonnegative deficit. -/
private theorem shortPair (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hb : B.H ≤ n) (hc : C.H ≤ n) :
    ∃ I : Edge B C, I.cost n ≤ U.cost n + V.cost n ∧
      I.deficit n + (l - n) ≤
        U.deficit n + V.deficit n + 2 * U.cost n + 2 * V.cost n + q := by
  obtain ⟨I, J, hi, _, _, h⟩ := transport_joint F U V hc
  exact ⟨I, hi, by linarith only [h, hi, J.free hb F.right]⟩

private theorem closePair (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hb : B.H ≤ n) (hc : C.H ≤ n) :
    l - n ≤ U.deficit n + V.deficit n + 2 * U.cost n + 2 * V.cost n + q := by
  obtain ⟨I, _, h⟩ := shortPair F U V hb hc
  linarith only [h, I.free hb hc]

set_option maxHeartbeats 1500000

theorem collisionTree {x y s t : ℝ} (F : Marked A B l y n q (x + s))
    (hn : n = 2 * x + y + s + t - 2 * l) (hq : q = n + y + s - 2 * l)
    (K : Cut F.F.D.P F.x F.y)
    (L : Cut F.reverse.F.D.P F.reverse.x F.reverse.y) :
    2553 * l + 8 * K.loss + 6 * L.loss ≤ 1298 * x + 1255 * y + 1271 * s + 642 * t := by
  have ha := F.F.left
  have hb := F.F.right
  have start : F.F.D.cost n ≤ q ∧ F.F.D.deficit n ≤ n - y + q := by
    simp only [Edge.cost, Edge.deficit]
    constructor <;> linarith only [F.F.seed, F.F.short]
  obtain ⟨i₂, g₄, a₂, b₄, _, _, h₁⟩ := triangleFork F F.F.D hb K
  obtain ⟨i₃, g₆, a₃, b₆, _, _, h₂⟩ := triangleFork F.reverse i₂ hb L
  obtain ⟨i₄, g₈, a₄, b₈, _, _, h₃⟩ := triangleFork F i₃ hb K
  obtain ⟨i₅, g₁₀, a₅, b₁₀, _, _, h₄⟩ := triangleFork F g₄ hb K
  obtain ⟨i₅', g₁₀', a₅', b₁₀', _, _, h₄'⟩ := triangleFork F.reverse i₄ hb L
  obtain ⟨i₆, g₁₂, a₆, b₁₂, _, _, h₅⟩ := triangleFork F.reverse i₅ hb L
  obtain ⟨i₆', g₁₂', a₆', b₁₂', _, _, h₅'⟩ := triangleFork F i₅' hb K
  have leaves : g₆.deficit n + g₈.deficit n + g₁₀.deficit n + g₁₀'.deficit n +
      i₆.deficit n + i₆'.deficit n + g₁₂.deficit n + g₁₂'.deficit n +
      4 * K.loss + 3 * L.loss ≤ n - y + 77 * q + 7 * (x - y) := by
    linarith only [hq, start.1, start.2, a₂, b₄, h₁, a₃, b₆, h₂, a₄, b₈, h₃, a₅, b₁₀, h₄,
      a₅', b₁₀', h₄', a₆, h₅, a₆', h₅']
  obtain ⟨u, cu, du⟩ := shortPair F.F.flip g₆ g₆ ha ha
  obtain ⟨v, cv, dv⟩ := shortPair F.F.flip g₈.reverse g₈.reverse ha ha
  obtain ⟨z, cz, dz⟩ := shortPair F.F i₆ g₁₀ hb hb
  obtain ⟨r, cr, dr⟩ := shortPair F.F.flip i₆' g₁₀' hb ha
  have one := closePair F.F u v ha ha
  have two := closePair F.F.flip g₁₂ z ha hb
  have three := closePair F.F.flip g₁₂'.reverse r ha ha
  have tail : 11 * (l - n) ≤ 2 * (g₆.deficit n + g₈.deficit n + g₁₀.deficit n +
      g₁₀'.deficit n + i₆.deficit n + i₆'.deficit n + g₁₂.deficit n +
      g₁₂'.deficit n) + 475 * q := by
    linarith only [one, two, three, du, dv, dz, dr, cu, cv, cz, cr, (g₈.reversed n).1,
      (g₈.reversed n).2, (g₁₂'.reversed n).1, (g₁₂'.reversed n).2, start.1,
      a₂, b₄, a₃, b₆, a₄, b₈, a₅, b₁₀, a₅', b₁₀', a₆, b₁₂, a₆', b₁₂']
  linarith only [hn, hq, leaves, tail]

end KatzTao.Flow

namespace KatzTao.Double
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
    2553 * ent P (X ⋈ₑ Y) + 8 * K.loss + 6 * L.loss ≤ 1298 * i + 1255 * m + 1271 * s + 642 * t := by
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
  exact collisionTree F rfl rfl U V

theorem weighted_injective (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {i m s t : ℝ} (hx : ent P X ≤ i) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ s)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ t) :
    2553 * ent P (X ⋈ₑ Y) ≤ 1298 * i + 1255 * m + 1271 * s + 642 * t := by
  obtain ⟨_, _, F, _⟩ := marked P X Y diff hx hy hs ht
  have h := collisionTree F rfl rfl F.emptyCut F.reverse.emptyCut
  linarith only [h, F.emptyCut.pos, F.reverse.emptyCut.pos]

theorem entropy (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {m : ℝ} (hx : ent P X ≤ m) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ m)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ m) :
    2553 * ent P (X ⋈ₑ Y) ≤ 4466 * m := by
  linarith only [weighted_injective P X Y diff hx hy hs ht]

/-- The four weights apply to any joint distribution, by minimizing the
weighted sum of information contents separately in each difference fibre. -/
theorem weighted_entropy {Ω : Type} (P : FinProb Ω) (X Y : Ω → ℝ) :
    2553 * ent P (fun i => X i - Y i) ≤
      1298 * ent P X + 1255 * ent P Y + 1271 * ent P (fun i => X i + Y i) +
        642 * ent P (fun i => X i + 2 * Y i) := by
  let S i := X i + Y i
  let T i := X i + 2 * Y i
  let C i := 1298 * cost P X (X i) + 1255 * cost P Y (Y i) +
    1271 * cost P S (S i) + 642 * cost P T (T i)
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
    (E.image (fun p => p.1 - p.2)).card ^ 2553 ≤
      (E.image Prod.fst).card ^ 1298 * (E.image Prod.snd).card ^ 1255 *
      (E.image (fun p => p.1 + p.2)).card ^ 1271 *
      (E.image (fun p => p.1 + 2 * p.2)).card ^ 642 := by
  obtain ⟨F, hs, g, h⟩ := Mid.transversal E
  change (Mid.diffs E).card ^ 2553 ≤ _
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
  have r : (F.card : ℝ) ^ 2553 ≤
      ((E.image Prod.fst).card : ℝ) ^ 1298 * ((E.image Prod.snd).card : ℝ) ^ 1255 *
      ((E.image (fun p => p.1 + p.2)).card : ℝ) ^ 1271 *
      ((E.image (fun p => p.1 + 2 * p.2)).card : ℝ) ^ 642 := by
    apply (log_le_log_iff (pow_pos hf _) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_ofNat]
    exact e
  exact_mod_cast r

/-- Four inputs. The only sampling needed is uniform sampling of a transversal. -/
theorem four_slope (E : Finset (ℝ × ℝ)) :
    (E.image (fun p => p.1 - p.2)).card ^ 2553 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (E.image (fun p => p.1 + p.2)).card
          (E.image (fun p => p.1 + 2 * p.2)).card)) ^ 4466 := by
  change (Mid.diffs E).card ^ 2553 ≤ (Mid.scale E) ^ 4466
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
  have r : (F.card : ℝ) ^ 2553 ≤ (Mid.scale E : ℝ) ^ 4466 := by
    apply (log_le_log_iff (pow_pos hf _) (pow_pos hm _)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact e
  exact_mod_cast r

theorem gain : 4 * 4466 + 7 = 7 * 2553 ∧ 4466 * 2945 < 5152 * 2553 := by decide

end KatzTao.Double
