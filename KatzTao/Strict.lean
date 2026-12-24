module

public import KatzTao.Double

/-! The two extreme cuts give a uniform finite correction. -/

@[expose] public section

noncomputable section
open C3b Finset Real
namespace KatzTao.Ordered
open Flow

variable {Ω : Type} {M : ℕ}

/-- A letter of mass less than seven eighths of uniform costs entropy.
Test against weights 9 on that letter and 10 elsewhere. -/
private lemma regular (P : FinProb Ω) (f : Ω → ℝ) (hM : 1 < M)
    (hc : (P.supp.image f).card ≤ M) :
    ent P f + 1 / (360 * (M : ℝ)) ≤ log M ∨
    (P.supp.image f).card = M ∧
    ∀ a ∈ P.supp.image f, 7 / (8 * (M : ℝ)) ≤ prob P (fun i => f i = a) := by
  have hm : 1 < (M : ℝ) := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith
  have inv : 0 < 1 / (M : ℝ) := by positivity
  by_cases large : ent P f + 1 / (360 * (M : ℝ)) ≤ log M
  · exact Or.inl large
  right
  have full : (P.supp.image f).card = M := by
    by_contra ne
    have h : ((P.supp.image f).card : ℝ) + 1 ≤ M := by exact_mod_cast lt_of_le_of_ne hc ne
    have p : (0 : ℝ) < (P.supp.image f).card := by exact_mod_cast card_pos.mpr (P.image_nonempty f)
    have d := log_le_sub_one_of_pos (div_pos p hp)
    rw [log_div p.ne' hp.ne'] at d
    have e := (div_le_one hp).mpr h
    rw [add_div] at e
    apply large
    rw [show 1 / (360 * (M : ℝ)) = 1 / (M : ℝ) / 360 by ring]
    linarith only [ent_le_log_card P f, d, e, inv]
  refine ⟨full, ?_⟩
  intro a ha
  let Z := (M : ℝ) - 1 / 10
  let w (x : ℝ) := (1 - if x = a then 1 / 10 else 0) / Z
  have hz : 0 < Z := by unfold Z; linarith
  have hw (x) : 0 < w x := div_pos (by split <;> norm_num) hz
  have total : ∑ x ∈ P.supp.image f, w x ≤ 1 := by
    unfold w
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one, sum_ite_eq', ite_eq_left ha, full]
    simpa [Z, div_eq_mul_inv] using (div_self hz.ne').le
  have h := gibbs P f w (fun x => (hw x).le) (fun _ _ _ => hw _) total
  have avg : P.avg (fun i => -log (w (f i))) ≤
      log Z + (1 / 9) * prob P (fun i => f i = a) := by
    unfold prob
    rw [← P.avg_mul, ← P.avg_const (log Z), ← P.avg_add]
    apply P.avg_mono
    intro i _ _
    unfold w
    split
    · have eq : 1 - (1 : ℝ) / 10 = (10 / 9 : ℝ)⁻¹ := by norm_num
      rw [eq, log_div (by norm_num) hz.ne', log_inv]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)]
    · rw [sub_zero, log_div one_ne_zero hz.ne', log_one]
      linarith
  have norm := log_le_sub_one_of_pos (div_pos hz hp)
  rw [log_div hz.ne' hp.ne', show Z / (M : ℝ) - 1 =
      -(1 / (M : ℝ)) / 10 by unfold Z; field_simp; ring] at norm
  rw [show 1 / (360 * (M : ℝ)) = 1 / (M : ℝ) / 360 by ring] at large
  rw [show 7 / (8 * (M : ℝ)) = 7 * (1 / (M : ℝ)) / 8 by ring]
  linarith only [large, h, avg, norm]

/-- Two distinct translates of a full sumset cannot both fit inside X. -/
private lemma hole {X S : Finset ℝ} (hne : X.Nonempty)
    (hx : X.card ≤ M) (hs : S.card = M) {l u : ℝ} (lt : l < u) :
    ∃ s ∈ S, s - l ∉ X ∨ s - u ∉ X := by
  by_contra! no
  have sub : S.image (fun s => s - u) ⊆ X := by
    intro x h
    obtain ⟨s, ms, rfl⟩ := mem_image.mp h
    exact (no s ms).2
  have eq : S.image (fun s => s - u) = X := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn (by intro i _ j _ e; exact sub_left_inj.mp e), hs]
    exact hx
  have last : X.max' hne ∈ S.image (fun s => s - u) := by rw [eq]; exact max'_mem X hne
  obtain ⟨s, h, e⟩ := mem_image.mp last
  have b := le_max' X _ (no s h).1
  linarith only [b, e, lt]

end KatzTao.Ordered

namespace KatzTao.Double
open Flow
variable {Ω : Type} {M : ℕ}

set_option maxHeartbeats 850000

/-- For every nontrivial scale one may keep a numerical deletion term. -/
theorem strict_entropy (P : FinProb Ω) (X Y : Ω → ℝ) (hm : 1 < M)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    (hx : (P.supp.image X).card ≤ M) (hy : (P.supp.image Y).card ≤ M)
    (hs : (P.supp.image fun i => X i + Y i).card ≤ M)
    (ht : (P.supp.image fun i => X i + 2 * Y i).card ≤ M) :
    2553 * ent P (X ⋈ₑ Y) + 4 / (M : ℝ) ^ 3 ≤ 4466 * log M := by
  let S i := X i + Y i
  have small (f : Ω → ℝ) (h : (P.supp.image f).card ≤ M) :
      ent P f ≤ log M :=
    ent_bound P f _ _ (fun i hi => mem_image_of_mem _ hi) h
  have x := small X hx
  have y := small Y hy
  have z := small S hs
  have t := small _ ht
  have raw := weighted_injective P X Y diff x le_rfl le_rfl t
  have one : 1 < (M : ℝ) := by exact_mod_cast hm
  have mp : 0 < (M : ℝ) := by linarith
  have two : 2 ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M from hm)
  have gap : 4 / (M : ℝ) ^ 3 ≤ 1255 * (1 / (360 * (M : ℝ))) := by
    field_simp
    nlinarith only [two, sq_nonneg ((M : ℝ) - 2)]
  rcases Ordered.regular P Y hm hy with smallY|⟨fullY, py⟩
  · unfold S at z
    linarith only [smallY, gap, raw, z]
  rcases Ordered.regular P S hm hs with smallS|⟨fullS, ps⟩
  · unfold S at smallS z
    linarith only [smallS, gap, raw, y, z]
  let B := P.supp.image Y
  let A := P.supp.image X
  let l := B.min' (P.image_nonempty Y)
  let u := B.max' (P.image_nonempty Y)
  have ml : l ∈ B := min'_mem _ _
  have mu : u ∈ B := max'_mem _ _
  have low (i) (hi : i ∈ P.supp) : l ≤ Y i := min'_le _ _ (mem_image_of_mem _ hi)
  have high (i) (hi : i ∈ P.supp) : Y i ≤ u := le_max' _ _ (mem_image_of_mem _ hi)
  have lt : l < u := by
    by_contra! ne
    have card : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      linarith only [low i hi, low j hj, high i hi, high j hj, ne]
    exact hm.not_ge (fullY ▸ card)
  let K : Cut P X Y := ⟨l, l, (fun s => s - l ∉ A), low, by
    intro i hi h
    have a : X i ∈ A := mem_image_of_mem _ hi
    have e : Y i ≠ l := fun he => h (by rwa [he, add_sub_cancel_right])
    linarith only [(low i hi).lt_of_ne e.symm]⟩
  let L : Cut P (fun i => -X i) (fun i => -Y i) :=
    ⟨-u, -u, (fun s => -s - u ∉ A), fun i hi => neg_le_neg (high i hi), by
      intro i hi h
      have a : X i ∈ A := mem_image_of_mem _ hi
      have e : Y i ≠ u := fun he => h (by rwa [show -(-X i + -Y i) - u = X i by rw [he]; ring])
      linarith only [(high i hi).lt_of_ne e]⟩
  have main := with_deletion P X Y diff x y z t K L
  obtain ⟨s, h, miss⟩ := Ordered.hole (P.image_nonempty X) hx fullS lt
  let r := 7 / (8 * (M : ℝ))
  have rp : 0 ≤ r := by unfold r; positivity
  have save : 4 / (M : ℝ) ^ 3 ≤ 6 * (r ^ 2 * r) := by
    unfold r
    field_simp
    norm_num
  rcases miss with h₁ | h₂
  · have a : r ≤ prob P (fun i => Y i ≤ K.cut) :=
      (py l ml).trans (prob_mono fun i _ eq => le_of_eq eq)
    have b : r ≤ prob P (fun i => K.removed (X i + Y i)) := by
      refine (ps s h).trans (prob_mono ?_)
      intro i _ e
      change S i - l ∉ A
      rwa [e]
    have e : r ^ 2 * r ≤ K.loss := mul_le_mul (pow_le_pow_left₀ rp a _) b rp (sq_nonneg _)
    linarith only [main, e, save, K.pos, L.pos]
  · have a : r ≤ prob P (fun i => -Y i ≤ L.cut) :=
      (py u mu).trans (prob_mono fun i _ eq => neg_le_neg (le_of_eq eq.symm))
    have b : r ≤ prob P (fun i => L.removed (-X i + -Y i)) := by
      refine (ps s h).trans (prob_mono ?_)
      intro i _ e
      change -(-X i + -Y i) - u ∉ A
      rwa [show -(-X i + -Y i) = S i by unfold S; ring, e]
    have e : r ^ 2 * r ≤ L.loss := mul_le_mul (pow_le_pow_left₀ rp a _) b rp (sq_nonneg _)
    linarith only [main, e, save, K.pos]

theorem strict_four {E : Mid.Plane} (hn : E.Nonempty) (hm : 1 < Mid.scale E) :
    2553 * log (Mid.diffs E).card + 4 / (Mid.scale E : ℝ) ^ 3 ≤ 4466 * log (Mid.scale E) := by
  obtain ⟨F, _, g, h⟩ := Mid.transversal E
  have he : F.Nonempty := card_pos.mp (h.symm ▸ card_pos.mpr (hn.image _))
  let P := uniform F he
  have e := strict_entropy P Prod.fst Prod.snd hm
    (fun _ hi _ hj eq => Prod.ext_iff.mp (g.diff hi hj eq)) g.x g.y g.s g.t
  have u : ent P (Prod.fst ⋈ₑ Prod.snd) = log F.card := uniform_id F he
  rwa [u, h] at e

end KatzTao.Double

namespace KatzTao.Triangle
open Flow
variable {Ω : Type} {M : ℕ}

/-- For every nontrivial scale one may keep a numerical deletion term. -/
theorem strict_entropy (P : FinProb Ω) (X Y : Ω → ℝ) (hm : 1 < M)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    (hx : (P.supp.image X).card ≤ M) (hy : (P.supp.image Y).card ≤ M)
    (hs : (P.supp.image fun i => X i + Y i).card ≤ M)
    (ht : (P.supp.image fun i => X i + 2 * Y i).card ≤ M) :
    2945 * ent P (X ⋈ₑ Y) + 4 / (M : ℝ) ^ 3 ≤ 5152 * log M := by
  have gap := Double.strict_entropy P X Y hm diff hx hy hs ht
  have nonneg : 0 ≤ log M := log_nonneg (by exact_mod_cast hm.le)
  have pos : (0 : ℝ) ≤ 4 / (M : ℝ) ^ 3 := by positivity
  linarith only [gap, nonneg, pos]

theorem strict_four {E : Mid.Plane} (hn : E.Nonempty) (hm : 1 < Mid.scale E) :
    2945 * log (Mid.diffs E).card + 4 / (Mid.scale E : ℝ) ^ 3 ≤ 5152 * log (Mid.scale E) := by
  obtain ⟨F, _, g, h⟩ := Mid.transversal E
  have he : F.Nonempty := card_pos.mp (h.symm ▸ card_pos.mpr (hn.image _))
  let P := uniform F he
  have e := strict_entropy P Prod.fst Prod.snd hm
    (fun _ hi _ hj eq => Prod.ext_iff.mp (g.diff hi hj eq)) g.x g.y g.s g.t
  have u : ent P (Prod.fst ⋈ₑ Prod.snd) = log F.card := uniform_id F he
  rwa [u, h] at e

end KatzTao.Triangle

namespace KatzTao.Ordered
open Flow
variable {Ω : Type} {M : ℕ}

/-- For every nontrivial scale one may keep a numerical deletion term. -/
theorem strict_entropy (P : FinProb Ω) (X Y : Ω → ℝ) (hm : 1 < M)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    (hx : (P.supp.image X).card ≤ M) (hy : (P.supp.image Y).card ≤ M)
    (hs : (P.supp.image fun i => X i + Y i).card ≤ M)
    (ht : (P.supp.image fun i => X i + 2 * Y i).card ≤ M) :
    3001 * ent P (X ⋈ₑ Y) + 4 / (M : ℝ) ^ 3 ≤ 5250 * log M := by
  have gap := Triangle.strict_entropy P X Y hm diff hx hy hs ht
  have nonneg : 0 ≤ log M := log_nonneg (by exact_mod_cast hm.le)
  have pos : (0 : ℝ) ≤ 4 / (M : ℝ) ^ 3 := by positivity
  linarith only [gap, nonneg, pos]

theorem strict_four {E : Mid.Plane} (hn : E.Nonempty) (hm : 1 < Mid.scale E) :
    3001 * log (Mid.diffs E).card + 4 / (Mid.scale E : ℝ) ^ 3 ≤ 5250 * log (Mid.scale E) := by
  obtain ⟨F, _, g, h⟩ := Mid.transversal E
  have he : F.Nonempty := card_pos.mp (h.symm ▸ card_pos.mpr (hn.image _))
  let P := uniform F he
  have e := strict_entropy P Prod.fst Prod.snd hm
    (fun _ hi _ hj eq => Prod.ext_iff.mp (g.diff hi hj eq)) g.x g.y g.s g.t
  have u : ent P (Prod.fst ⋈ₑ Prod.snd) = log F.card := uniform_id F he
  rwa [u, h] at e

end KatzTao.Ordered
