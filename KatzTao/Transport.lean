module

public import KatzTao.Channel

/-! Pair two possibly different channels with the same origin. The joining
keys are the first displacement and the second endpoint. -/

@[expose] public section

noncomputable section
open C3b
namespace KatzTao.Flow
variable {A B C D : Law} {l m n q : ℝ}

set_option maxHeartbeats 2200000

theorem transport_joint (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hc : C.H ≤ n) :
    ∃ (I : Edge B C) (J : Edge B D),
      I.cost n ≤ U.cost n + V.cost n ∧
      J.cost n ≤ 2 * U.cost n + 2 * V.cost n + q ∧
      I.deficit n + J.deficit n + (l - n) ≤
        U.deficit n + V.deficit n + U.cost n + J.cost n ∧
      I.deficit n + J.deficit n + (l - n) ≤
        U.deficit n + V.deficit n + U.cost n + V.cost n + I.cost n + q := by
  obtain ⟨P, h⟩ := glue (same U.fst V.fst)
  let a (p : U.Ω × V.Ω) := U.a p.1
  let d (p : U.Ω × V.Ω) := U.b p.1
  let c (p : U.Ω × V.Ω) := V.b p.2
  let u := fun p => a p - d p
  let v := fun p => a p - c p
  let T := a ⋈ₑ d ⋈ₑ c
  have ha : SameLaw P a A.P A.x := chain (h.left.map U.a) U.fst
  have hd : SameLaw P d B.P B.x := chain (h.left.map U.b) U.snd
  have he : SameLaw P c C.P C.x := chain (h.right.map V.b) V.snd
  have hu : ent P u = U.S := h.entL (fun p => U.a p - U.b p)
  have hv : ent P v = V.S := ent_eq_of_same_law
    (lawEq (fun i hi => congrArg (fun t => t - c i) (h.mem i hi).2.2.symm)
      (h.right.map (fun p => V.a p - V.b p)))
  have hV : ent P (a ⋈ₑ c) = V.J := ent_eq_of_same_law
    (lawEq (f := fun p => (V.a p.2, V.b p.2)) (fun i hi => Prod.ext (h.mem i hi).2.2.symm rfl)
      (h.right.map (V.a ⋈ₑ V.b)))
  have hT : U.J + V.J - A.H - ent P T = 0 := by
    have h₀ := h.ci (f := U.a ⋈ₑ U.b) (g := V.a ⋈ₑ V.b)
      (fun _ _ _ _ w => (Prod.mk.inj w).1) (fun _ _ _ _ w => (Prod.mk.inj w).1)
    have ht : ent P (fun p => ((U.a p.1, U.b p.1), V.a p.2, V.b p.2)) = ent P T := by
      apply ent_eq_of_equiv
      intro i hi j hj
      simp only [T, pair, a, c, d, (h.mem i hi).2.2, (h.mem j hj).2.2, Prod.mk.injEq]
      exact ⟨fun z => ⟨z.1.1, z.1.2, z.2.2⟩, fun z => ⟨⟨z.1, z.2.1⟩, z.1, z.2.2⟩⟩
    rw [← ht, ← U.left]
    exact h₀
  let I : Edge B C := ⟨_, P, d, c, hd, he⟩
  have first : ent P T + I.S ≤ I.J + (U.S + V.S) := by
    rw [← hu, ← hv]
    refine le_trans ?_ (add_le_add le_rfl (sub P u v))
    apply shiftBound d c T (u ⋈ₑ v)
    · intro i _ j _ w
      simp only [u, v, pair, Prod.mk.injEq] at w
      linarith only [w.1, w.2]
    · intro i _ j _ w
      simp only [T, u, v, pair, Prod.mk.injEq] at w ⊢
      exact ⟨by linarith only [w.1.1, w.2.1], w.1⟩
  obtain ⟨Q, r⟩ := exists_cond_copy P (u ⋈ₑ c)
  let W := fun p : (U.Ω × V.Ω) × (U.Ω × V.Ω) => (T p.1, T p.2)
  have low : 2 * ent P T - (U.S + C.H) ≤ ent Q W := by
    have ht : Factors P (u ⋈ₑ c) T := by
      intro i _ j _ w
      simp only [T, pair, Prod.mk.injEq] at w
      exact Prod.ext (congrArg₂ (· - ·) w.1 w.2.1) w.2.2
    have hr : ent P T + ent P T - ent P (u ⋈ₑ c) - ent Q W = 0 := r.ci ht ht
    have h₁ : ent P c = C.H := ent_eq_of_same_law he
    linarith only [hr, sub P u c, h₁, hu]
  let o := fun p : (U.Ω × V.Ω) × (U.Ω × V.Ω) => a p.1
  have ho : SameLaw Q o A.P A.x := chain (r.left.map a) ha
  obtain ⟨R, j⟩ := glue (same ho F.D.fst)
  let Z := ((U.Ω × V.Ω) × (U.Ω × V.Ω)) × F.D.Ω
  let f := fun p : Z => d p.1.2
  let e := fun p : Z => F.D.b p.2
  let Y := fun p : Z => (W p.1, (F.D.a p.2, F.D.b p.2))
  let J : Edge B D := ⟨_, R, f, e, chain (j.left.map (fun p => d p.2)) (chain (r.right.map d) hd),
    chain (j.right.map F.D.b) F.D.snd⟩
  have yy : ent Q W + F.D.J - A.H - ent R Y = 0 := by
    rw [show A.H = ent Q o from (ent_eq_of_same_law ho).symm]
    exact j.ci (f := W) (g := F.D.a ⋈ₑ F.D.b) (fun _ _ _ _ w => (Prod.mk.inj
      (Prod.mk.inj w).1).1) (fun _ _ _ _ w => (Prod.mk.inj w).1)
  have data (p : Z) (hp : p ∈ R.supp) :
      a p.1.2 - d p.1.2 = a p.1.1 - d p.1.1 ∧ c p.1.2 = c p.1.1 ∧
        F.D.a p.2 = a p.1.1 := by
    obtain ⟨h₁, _, h₂⟩ := j.mem p hp
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj (r.mem _ h₁).2.2
    exact ⟨h₃, h₄, h₂⟩
  let K := fun p : Z => (u p.1.1, v p.1.1, v p.1.2, F.D.a p.2 - F.D.b p.2)
  have key : ent R K ≤ U.S + (V.S + (V.S + m)) := by
    let H := fun p : Z => F.D.a p.2 - F.D.b p.2
    have ht : ent R H ≤ m := (j.entR (fun p => F.D.a p - F.D.b p)).le.trans F.short
    have x : ent R (fun p => u p.1.1) = U.S := (j.entL (fun p => u p.1)).trans ((r.entL u).trans hu)
    have y : ent R (fun p => v p.1.1) = V.S := (j.entL (fun p => v p.1)).trans ((r.entL v).trans hv)
    have z : ent R (fun p => v p.1.2) = V.S := (j.entL (fun p => v p.2)).trans ((r.entR v).trans hv)
    refine (sub R (fun p => u p.1.1) (fun p => (v p.1.1, v p.1.2, H p))).trans (add_le_add x.le ?_)
    refine (sub R (fun p => v p.1.1) (fun p => (v p.1.2, H p))).trans (add_le_add y.le ?_)
    exact (sub R (fun p => v p.1.2) H).trans (add_le_add z.le ht)
  have second : ent R Y + J.S ≤ J.J + ent R K := by
    apply shiftBound f e Y K
    · intro i hi k hk w
      obtain ⟨iu, ic, ia⟩ := data i hi
      obtain ⟨ku, kc, ka⟩ := data k hk
      simp only [K, u, v, Prod.mk.injEq] at w
      unfold f e
      linarith only [iu, ic, ia, ku, kc, ka, w.1, w.2.1, w.2.2.1, w.2.2.2]
    · intro i hi k hk w
      obtain ⟨iu, ic, ia⟩ := data i hi
      obtain ⟨ku, kc, ka⟩ := data k hk
      simp only [K, Y, W, T, u, v, f, e, pair, Prod.mk.injEq] at w ⊢
      have hf := w.1.1
      have hw := w.1.2
      have w₁ := w.2.1
      have w₂ := w.2.2.1
      have w₃ := w.2.2.2.1
      have w₄ := w.2.2.2.2
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, hf, ?_⟩, ?_, hw⟩ <;>
        linarith only [iu, ic, ia, ku, kc, ka, hf, hw, w₁, w₂, w₃, w₄]
  let O := fun p : Z => (a p.1.2, c p.1.2)
  let G := fun p : Z => (d p.1.1, c p.1.1)
  let H := fun p : Z => f p - e p
  let code := (O ⋈ₑ G) ⋈ₑ H
  let M := fun p : Z => F.D.a p.2 + F.D.b p.2
  let L := fun p : Z => (F.D.a p.2, F.D.b p.2)
  have cost : ent R (O ⋈ₑ G) + C.H ≤ V.J + I.J := by
    have cc : ent R (fun p => c p.1.1) = C.H :=
      (j.entL (fun p => c p.1)).trans ((r.entL c).trans (ent_eq_of_same_law he))
    have co : ent R O = V.J := (j.entL (fun p => (a p.2, c p.2))).trans ((r.entR (a ⋈ₑ c)).trans hV)
    have cg : ent R G = I.J := (j.entL (fun p => (d p.1, c p.1))).trans (r.entL (d ⋈ₑ c))
    rw [← cc, ← co, ← cg]
    refine shared ?_ (fun _ _ _ _ w => (Prod.mk.inj w).2) (fun _ _ _ _ w => w)
    intro i hi k hk w
    exact (data i hi).2.1.symm.trans ((Prod.mk.inj w).2.trans (data k hk).2.1)
  have read : ent R Y + l ≤ ent R code + F.D.J := by
    have hl : ent R L = F.D.J := j.entR (F.D.a ⋈ₑ F.D.b)
    have hm : ent R M = l := (j.entR (fun p => F.D.a p + F.D.b p)).trans F.mid
    refine (add_le_add le_rfl hm.ge).trans (le_trans ?_ (add_le_add le_rfl hl.le))
    apply shared
    · intro i hi k hk w
      obtain ⟨iu, _, ia⟩ := data i hi
      obtain ⟨ku, _, ka⟩ := data k hk
      simp only [code, O, G, H, f, e, pair, Prod.mk.injEq] at w
      unfold M
      linarith only [iu, ia, ku, ka, w.1.1.1, w.1.2.1, w.2]
    · intro i _ k _ w
      exact congrArg₂ (· + ·) (Prod.mk.inj w).1 (Prod.mk.inj w).2
    · intro i hi k hk w
      obtain ⟨_, _, ia⟩ := data i hi
      obtain ⟨_, _, ka⟩ := data k hk
      simp only [code, O, G, H, L, Y, W, T, f, e, pair, Prod.mk.injEq] at w ⊢
      exact ⟨⟨⟨ia.symm.trans (w.2.1.trans ka), w.1.1.2⟩,
        w.1.1.1.1, by linarith only [w.1.2, w.2.2], w.1.1.1.2⟩, w.2⟩
  have last : ent R code ≤ ent R (O ⋈ₑ G) + J.S := sub R (O ⋈ₑ G) H
  -- Read the same collision twice. In the second reading the two
  -- displacements (f-e, a-e) are available on both sides.
  have improved : I.deficit n + J.deficit n + (l - n) ≤
      U.deficit n + V.deficit n + U.cost n + V.cost n + I.cost n + q := by
    let AF (p : Z) := (a p.1.1, f p)
    let BZ (p : Z) := (a p.1.2, d p.1.1)
    let D₀ (p : Z) := (a p.1.1, a p.1.2, d p.1.1, e p)
    let E₀ (p : Z) := (L p, f p)
    let h₀ (p : Z) := F.D.a p.2 - e p
    let j₀ (p : Z) := f p - c p.1.2
    let v₀ (p : Z) := v p.1.1
    let S := v₀ ⋈ₑ j₀ ⋈ₑ h₀
    have flip : ent R AF = ent R BZ := by
      refine (j.entL (fun p => (a p.1, d p.2))).trans (Eq.trans ?_
        (j.entL (fun p => (a p.2, d p.1))).symm)
      exact ent_eq_of_same_law (r.swap.map (fun p => (a p.2, d p.1)))
    have y₁ : ent R Y + ent R AF ≤ ent R (fun p => W p.1) + ent R E₀ := by
      apply shared
      all_goals
        intro i hi k hk eq
        obtain ⟨iu, ic, ia⟩ := data i hi
        obtain ⟨ku, kc, ka⟩ := data k hk
        simp only [AF, W, T, E₀, Y, L, f, pair, Prod.mk.injEq] at eq ⊢
        grind only
    have y₂ : ent R Y + ent R (H ⋈ₑ h₀) ≤ ent R D₀ + ent R S := by
      apply shared
      all_goals
        intro i hi k hk eq
        obtain ⟨iu, ic, ia⟩ := data i hi
        obtain ⟨ku, kc, ka⟩ := data k hk
        simp only [Y, W, T, H, h₀, D₀, S, v₀, j₀, v, f, e, pair, Prod.mk.injEq] at eq ⊢
        grind only
    have d₀ : ent R D₀ + ent R M ≤ ent R L + ent R (BZ ⋈ₑ H) := by
      apply shared
      all_goals
        intro i hi k hk eq
        obtain ⟨iu, ic, ia⟩ := data i hi
        obtain ⟨ku, kc, ka⟩ := data k hk
        simp only [D₀, M, L, BZ, H, f, e, pair, Prod.mk.injEq] at eq ⊢
        grind only
    have e₀ : ent R E₀ + ent R H ≤ ent R (f ⋈ₑ e) + ent R (H ⋈ₑ h₀) := by
      apply shared
      all_goals
        intro i hi k hk eq
        simp only [E₀, L, H, h₀, f, e, pair, Prod.mk.injEq] at eq ⊢
        grind only
    have s₀ : ent R S ≤ V.S + I.S + m := by
      have hu₀ : ent R v₀ = V.S := (j.entL (fun t => v t.1)).trans ((r.entL v).trans hv)
      have hi₀ : ent R j₀ = I.S :=
        (j.entL (fun t => d t.2 - c t.2)).trans (r.entR (fun t => d t - c t))
      have hh₀ : ent R h₀ ≤ m := (j.entR (fun t => F.D.a t - F.D.b t)).le.trans F.short
      linarith only [hu₀, hi₀, hh₀, sub R v₀ (j₀ ⋈ₑ h₀), sub R j₀ h₀,
        show ent R S = ent R (v₀ ⋈ₑ j₀ ⋈ₑ h₀) from rfl]
    rw [show ent R (fun p => W p.1) = ent Q W from j.entL W] at y₁
    rw [show ent R L = F.D.J from j.entR (F.D.a ⋈ₑ F.D.b),
      show ent R M = l from (j.entR (fun t => F.D.a t + F.D.b t)).trans F.mid] at d₀
    rw [show ent R (f ⋈ₑ e) = J.J from rfl] at e₀
    have twice : 2 * ent R Y + l ≤ ent Q W + F.D.J + J.J + V.S + I.S + m := by
      linarith only [y₁, y₂, d₀, e₀, s₀, flip, sub R BZ H]
    simp only [Edge.cost, Edge.deficit]
    linarith only [twice, yy, hT, low, F.seed, F.left, hc]
  refine ⟨I, J, ?_, ?_, ?_, improved⟩ <;> simp only [Edge.cost, Edge.deficit] <;>
    linarith only [first, hT, low, yy, key, second, cost, read, last, F.seed, F.left, hc]

theorem transport (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hc : C.H ≤ n) :
    ∃ (I : Edge B C) (J : Edge B D),
      I.cost n ≤ U.cost n + V.cost n ∧
      J.cost n ≤ 2 * U.cost n + 2 * V.cost n + q ∧
      I.deficit n + J.deficit n + (l - n) ≤
        U.deficit n + V.deficit n + U.cost n + J.cost n := by
  obtain ⟨I, J, ci, cj, h, _⟩ := transport_joint F U V hc
  exact ⟨I, J, ci, cj, h⟩

end KatzTao.Flow
