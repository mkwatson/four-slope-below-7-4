module

public import KatzTao.Tree
public import KatzTao.Slopes
public import KatzTao.Record.Sampling

/-! The six projections give a bridge even in the absence of a mark. -/

@[expose] public section

noncomputable section
open C3b Real Finset
namespace KatzTao.Six
open Flow

variable {A B : Law} {l m n q : ℝ}

private def Stage (_F : Bridge A B l m n q) (i u v : ℝ) : Prop :=
  ∀ (Y Z : Law), (Y = A ∨ Y = B) → (Z = A ∨ Z = B) → ∀ U : Edge Y Z,
    i * (l - n) ≤ 128 * U.deficit n + u * q + v * U.cost n

private lemma left (F : Bridge A B l m n q) {Y : Law} (hy : Y = A ∨ Y = B) : Y.H ≤ n := by
  rcases hy with rfl | rfl
  · exact F.left
  · exact F.right

private lemma advance (F : Bridge A B l m n q) {i u v j r s : ℝ}
    (lo : Stage F i u v) (hi : Stage F j r s) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    Stage F ((128 + i + j) / 2) ((128 + s + u + r) / 2) ((640 + 2 * v + 4 * s) / 2) := by
  intro Y Z hy hz U
  obtain ⟨D, ⟨G⟩, hd⟩ : ∃ D, Nonempty (Bridge Y D l m n q) ∧ (D = A ∨ D = B) := by
    rcases hy with rfl | rfl
    · exact ⟨_, ⟨F⟩, Or.inr rfl⟩
    · exact ⟨_, ⟨F.flip⟩, Or.inl rfl⟩
  obtain ⟨I, J, ci, cj, h⟩ := transport G U U (left F hz)
  linarith only [lo _ _ hz hz I, hi _ _ hz hd J, mul_le_mul_of_nonneg_left ci hv,
    mul_le_mul_of_nonneg_left cj hs, cj, h]

theorem bridge (F : Bridge A B l m n q) :
    313 * (l - n) ≤ 128 * (n - m + q) + 32583 * q := by
  have h0 : Stage F 0 0 0 := by
    intro Y Z hy hz U
    linarith only [U.free (left F hy) (left F hz)]
  have h1 : Stage F 64 64 320 := by
    have next := advance F h0 h0 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h2 : Stage F 96 96 640 := by
    have next := advance F h1 h0 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h3 : Stage F 144 304 1600 := by
    have next := advance F h2 h1 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h4 : Stage F 184 584 3200 := by
    have next := advance F h3 h2 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h5 : Stage F 228 1308 6720 := by
    have next := advance F h4 h3 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h6 : Stage F 270 2610 13440 := by
    have next := advance F h5 h4 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have h7 : Stage F 313 5383 27200 := by
    have next := advance F h6 h5 (by norm_num) (by norm_num)
    norm_num at next
    exact next
  have w := h7 _ _ (Or.inl rfl) (Or.inr rfl) F.D
  unfold Edge.deficit Edge.cost at w
  linarith only [w, F.seed, F.short]

variable {Ω : Type} {P : FinProb Ω}

/-- The two letters force the common coordinate onto opposite sides of a cut. -/
def Gap (P : FinProb Ω) (X U V : Ω → ℝ) (g : ℝ) : Prop :=
  ∃ (t : ℝ) (L R : ℝ → Prop), (∀ i ∈ P.supp, L (U i) → X i ≤ t) ∧
    (∀ i ∈ P.supp, R (V i) → t < X i) ∧
    g ≤ prob P (fun i => L (U i)) * prob P (fun i => R (V i))

lemma empty (P : FinProb Ω) (X U V : Ω → ℝ) : Gap P X U V 0 :=
  ⟨0, fun _ => False, fun _ => False, fun _ _ h => h.elim, fun _ _ h => h.elim,
    mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)⟩

private lemma delete {X U V : Ω → ℝ} {g : ℝ} (G : Gap P X U V g)
    {Q : FinProb (Ω × Ω)} (h : Copy P X Q) :
    ent Q (fun i => (U i.1, V i.2)) + g ≤ ent P U + ent P V := by
  obtain ⟨t, L, R, hl, hr, hg⟩ := G
  have miss := delete_rectangle (P := Q) (fun i => U i.1) (fun i => V i.2) L R (by
    intro i hi a b
    have v := hr _ (h.mem _ hi).2.1 b
    rw [(h.mem _ hi).2.2] at v
    exact v.not_ge (hl _ (h.mem _ hi).1 a))
  classical
  have le : prob Q (fun i => L (U i.1)) = prob P (fun i => L (U i)) :=
    h.left (fun i => if L (U i) then 1 else 0)
  have re : prob Q (fun i => R (V i.2)) = prob P (fun i => R (V i)) :=
    h.right (fun i => if R (V i) then 1 else 0)
  rw [le, re, h.entL U, h.entR V] at miss
  exact (add_le_add le_rfl hg).trans miss

set_option maxHeartbeats 1600000

theorem entropy (P : FinProb Ω) (D X Z : Ω → ℝ)
    (hd : ∀ i ∈ P.supp, ∀ j ∈ P.supp, D i = D j → X i = X j ∧ Z i = Z j)
    (hz : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i = X j → Z i = Z j → D i = D j)
    (hx : ent P X ≤ m) (hv : ent P Z ≤ m)
    (hl : ent P (fun p => D p - X p) ≤ m) (hr : ent P (fun p => D p + X p) ≤ m)
    (hp : ent P (fun p => Z p + X p) ≤ m) (hm : ent P (fun p => Z p - X p) ≤ m)
    {g : ℝ}
    (gp : Gap P X (fun p => D p - X p) (fun p => Z p + X p) g)
    (gm : Gap P X (fun p => D p - X p) (fun p => Z p - X p) g) :
    132039 * ent P D + 33152 * g ≤ 231054 * m := by
  let l := ent P D
  let n := 5 * m - 2 * l - g
  let q := n + 2 * m - 2 * l
  obtain ⟨Q, h⟩ := exists_cond_copy P X
  let d (i : Ω × Ω) := D i.1
  let z (i : Ω × Ω) := Z i.2
  let a (i : Ω × Ω) := d i + z i
  let b (i : Ω × Ω) := d i - z i
  let T (i : Ω × Ω) := (D i.1, D i.2)
  have f : Factors P X D := fun i u j v e => (hd i u j v e).1
  have large : 2 * l - m ≤ ent Q T := by
    have eq : l + l - ent P X - ent Q T = 0 := h.ci f f
    linarith only [eq, hx]
  have recover (i) (hi : i ∈ Q.supp) (j) (hj : j ∈ Q.supp)
      (e : d i = d j) (k : z i = z j) : T i = T j :=
    Prod.ext e (hz _ (h.mem i hi).2.1 _ (h.mem j hj).2.1
      ((h.mem _ hi).2.2.trans (((hd _ (h.mem _ hi).1 _ (h.mem _ hj).1 e).1).trans
        (h.mem _ hj).2.2.symm)) k)
  let U (i : Ω × Ω) := (D i.1 - X i.1, Z i.2 + X i.2)
  let V (i : Ω × Ω) := (D i.1 + X i.1, Z i.2 - X i.2)
  let W (i : Ω × Ω) := (D i.1 - X i.1, Z i.2 - X i.2)
  let Y (i : Ω × Ω) := (D i.1 + X i.1, Z i.2 + X i.2)
  have bound (L R : Ω → ℝ) (hL : ent P L ≤ m) (hR : ent P R ≤ m) :
      ent Q (fun i => (L i.1, R i.2)) ≤ m + m := by
    have t := sub Q (fun i => L i.1) (fun i => R i.2)
    rw [h.entL L, h.entR R] at t
    exact t.trans (add_le_add hL hR)
  have ha : ent Q a ≤ n := by
    have s : ent Q T + ent Q a ≤ ent Q U + ent Q V := by
      apply shared
      · intro i hi j hj e
        simp only [U, Prod.mk.injEq] at e
        unfold a d z
        linarith only [e.1, e.2, (h.mem _ hi).2.2, (h.mem _ hj).2.2]
      · intro i hi j hj e
        simp only [V, Prod.mk.injEq] at e
        unfold a d z
        linarith only [e.1, e.2, (h.mem _ hi).2.2, (h.mem _ hj).2.2]
      · intro i hi j hj e
        simp only [pair, U, V, Prod.mk.injEq] at e
        apply recover i hi j hj <;> dsimp only [d, z] <;>
          linarith only [e.1.1, e.2.1, e.1.2, e.2.2]
    have u : ent Q U + g ≤ m + m := (delete gp h).trans (add_le_add hl hp)
    have v : ent Q V ≤ m + m := bound _ _ hr hm
    unfold n
    linarith only [u, v, s, large]
  have hb : ent Q b ≤ n := by
    have s : ent Q T + ent Q b ≤ ent Q W + ent Q Y := by
      apply shared
      · intro i hi j hj e
        simp only [W, Prod.mk.injEq] at e
        unfold b d z
        linarith only [e.1, e.2, (h.mem _ hi).2.2, (h.mem _ hj).2.2]
      · intro i hi j hj e
        simp only [Y, Prod.mk.injEq] at e
        unfold b d z
        linarith only [e.1, e.2, (h.mem _ hi).2.2, (h.mem _ hj).2.2]
      · intro i hi j hj e
        simp only [pair, W, Y, Prod.mk.injEq] at e
        apply recover i hi j hj <;> dsimp only [d, z] <;>
          linarith only [e.1.1, e.2.1, e.1.2, e.2.2]
    have u : ent Q W + g ≤ m + m := (delete gm h).trans (add_le_add hl hm)
    have v : ent Q Y ≤ m + m := bound _ _ hr hp
    unfold n
    linarith only [u, v, s, large]
  let A : Law := ⟨_, Q, a⟩
  let B : Law := ⟨_, Q, b⟩
  let E : Edge A B := ⟨_, Q, a, b, fun _ => rfl, fun _ => rfl⟩
  have seed : n + m - q ≤ E.J := by
    refine le_trans (b := 2 * l - m) (by unfold q; linarith) (large.trans (ent_le_of_factor ?_))
    intro i hi j hj e
    change (a i, b i) = (a j, b j) at e
    simp only [a, b, Prod.mk.injEq] at e
    apply recover i hi j hj <;> linarith only [e.1, e.2]
  have sh : E.S ≤ m := by
    refine le_trans (ent_le_of_factor ?_) ((h.entR Z).le.trans hv)
    intro i _ j _ e
    change a i - b i = a j - b j
    change z i = z j at e
    unfold a b
    linarith only [e]
  have mid : ent Q (fun i => a i + b i) = l := by
    refine Eq.trans ?_ (h.entL D)
    apply ent_eq_of_equiv
    intro i _ j _
    change a i + b i = a j + b j ↔ d i = d j
    unfold a b
    constructor <;> intro e <;> linarith only [e]
  have res := bridge (A := A) (B := B) (l := l) (m := m) (n := n) (q := q)
    ⟨E, ha, hb, seed, sh, mid⟩
  unfold q n l at res
  linarith only [res]

open KatzTao.Fixed.Splice KatzTao.Fixed.Mid
set_option exponentiation.threshold 100000

theorem six_slope (E : Finset (ℝ × ℝ)) (b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => (1 - b) * p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => (1 + b) * p.1 - p.2).card ≤ M)
    (h₃ : (E.image fun p => b * p.1 + s * p.2).card ≤ M)
    (h₄ : (E.image fun p => b * p.1 - s * p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 44013 ≤ M ^ 77018 := by
  let D (p : ℝ × ℝ) := p.1 - p.2
  let X (p : ℝ × ℝ) := b * p.1
  let Z (p : ℝ × ℝ) := s * p.2
  have onto : Set.SurjOn D (E : Set (ℝ × ℝ)) (E.image D) := by
    intro t ht
    obtain ⟨p, hp, e⟩ := mem_image.mp ht
    exact ⟨p, hp, e⟩
  obtain ⟨F, sub, inj, im⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  have eq : (E.image D).card = F.card := by rw [← im, card_image_of_injOn inj]
  change (E.image D).card ^ 44013 ≤ _
  rw [eq]
  rcases F.eq_empty_or_nonempty with he | he
  · simp [he]
  let P := uniform F he
  have small (f : ℝ × ℝ → ℝ) (h : (E.image f).card ≤ M) :
      ent P f ≤ log M :=
    ent_bound P f _ M (fun _ hi => mem_image_of_mem _ (sub hi)) h
  have hX : ent P X ≤ log M := small _ (Small.mul hx b fun _ => rfl)
  have hZ : ent P Z ≤ log M := small _ (Small.mul hy s fun _ => rfl)
  have hl : ent P (fun i => D i - X i) ≤ log M :=
    small _ (Small.mul h₁ 1 (by intro i; unfold D X; ring))
  have hr : ent P (fun i => D i + X i) ≤ log M :=
    small _ (Small.mul h₂ 1 (by intro i; unfold D X; ring))
  have hp : ent P (fun i => Z i + X i) ≤ log M :=
    small _ (Small.mul h₃ 1 (by intro i; unfold Z X; ring))
  have hm : ent P (fun i => Z i - X i) ≤ log M :=
    small _ (Small.mul h₄ (-1) (by intro i; unfold Z X; ring))
  have e := entropy P D X Z
    (fun _ hi _ hj e => ⟨congrArg X (inj hi hj e), congrArg Z (inj hi hj e)⟩)
    (fun _ _ _ _ e f => congrArg D (Prod.ext (mul_left_cancel₀ hb e) (mul_left_cancel₀ hs f)))
    hX hZ hl hr hp hm (empty _ _ _ _) (empty _ _ _ _)
  have u : ent P D = log F.card := by
    refine Eq.trans ?_ (uniform_id F he)
    exact ent_eq_of_equiv fun i hi j hj => ⟨fun e => inj hi hj e, fun e => congrArg D e⟩
  rw [u] at e
  have hf : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr he
  have hM : (0 : ℝ) < M := by
    exact_mod_cast (card_pos.mpr ((he.mono sub).image Prod.fst)).trans_le hx
  have r : (F.card : ℝ) ^ 44013 ≤ (M : ℝ) ^ 77018 := by
    apply (log_le_log_iff (pow_pos hf _) (pow_pos hM _)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [e]
  exact_mod_cast r

/-- The same fixed slopes in every real vector space, as in the
formulation of SD in Katz–Tao (2002), Definition 3.1. -/
theorem six_vector {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (E : Finset (V × V)) (b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => (1 - b) • p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => (1 + b) • p.1 - p.2).card ≤ M)
    (h₃ : (E.image fun p => b • p.1 + s • p.2).card ≤ M)
    (h₄ : (E.image fun p => b • p.1 - s • p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 44013 ≤ M ^ 77018 := by
  let D := E.image fun p => p.1 - p.2
  let I := (D ×ˢ D).filter fun p => p.1 ≠ p.2
  let v (i : ↥I) := i.val.1 - i.val.2
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v
    (fun i => sub_ne_zero.mpr (mem_filter.mp i.property).2)
  have hi : Set.InjOn f D := by
    intro x hx y hy eq
    by_contra h
    have hh := hf ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, h⟩⟩
    exact hh (show f (x - y) = 0 by rw [map_sub, eq, sub_self])
  let proj (p : V × V) : Point := (f p.1, f p.2)
  let G := E.image proj
  have image_eq (g : V × V → V) (r : Point → ℝ) (he : ∀ p, r (proj p) = f (g p)) :
      G.image r = (E.image g).image f := by
    unfold G
    rw [image_image, image_image]
    exact congrArg (fun k => E.image k) (funext he)
  have bound {g : V × V → V} (hg : (E.image g).card ≤ M)
      (r : Point → ℝ) (he : ∀ p, r (proj p) = f (g p)) : (G.image r).card ≤ M := by
    rw [image_eq g r he]
    exact card_image_le.trans hg
  have he : (G.image delta).card = D.card := by
    rw [image_eq (fun p => p.1 - p.2) delta (fun p => (map_sub f p.1 p.2).symm)]
    exact card_image_of_injOn hi
  change D.card ^ 44013 ≤ _
  rw [← he]
  refine six_slope G b s hb hs M (bound hx _ fun _ => rfl)
    (bound hy _ fun _ => rfl) (bound h₁ _ ?_) (bound h₂ _ ?_) (bound h₃ _ ?_) (bound h₄ _ ?_)
  all_goals intro p; simp [proj, smul_eq_mul]

/-- The degeneration b = 1 needs only five input slopes. -/
theorem five_slope (E : Finset (ℝ × ℝ)) (s : ℝ) (hs : s ≠ 0)
    (M : ℕ) (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (h₁ : (E.image fun p => 2 * p.1 - p.2).card ≤ M)
    (h₂ : (E.image fun p => p.1 + s * p.2).card ≤ M)
    (h₃ : (E.image fun p => p.1 - s * p.2).card ≤ M) :
    (E.image fun p => p.1 - p.2).card ^ 44013 ≤ M ^ 77018 := by
  refine six_slope E 1 s one_ne_zero hs M hx hy ?_ ?_ ?_ ?_
  · exact Small.mul hy (-1) (by intro p; ring)
  · exact Small.mul h₁ 1 (by intro p; ring)
  · exact Small.mul h₂ 1 (by intro p; ring)
  · exact Small.mul h₃ 1 (by intro p; ring)

/-- The input slopes 0, ∞, 1/2, −1/4, 5/3, −5/3 are six distinct slopes
in Katz–Tao (2002), Theorem 3.3. -/
theorem six_example (E : Finset (ℝ × ℝ)) :
    (E.image fun p => p.1 - p.2).card ^ 44013 ≤
      (max (max (E.image Prod.fst).card (E.image Prod.snd).card)
        (max (max (E.image fun p => 2 * p.1 + p.2).card (E.image fun p => 4 * p.1 - p.2).card)
          (max (E.image fun p => 3 * p.1 + 5 * p.2).card
               (E.image fun p => 3 * p.1 - 5 * p.2).card))) ^ 77018 := by
  refine six_slope E 3 5 (by norm_num) (by norm_num) _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · refine Small.mul (f := fun p => 2 * p.1 + p.2) ?_ (-1) (by intro p; ring)
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine Small.mul (f := fun p => 4 * p.1 - p.2) ?_ 1 (by intro p; ring)
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem gain : 77018 * 184183 < 322306 * 44013 := by decide

end KatzTao.Six
