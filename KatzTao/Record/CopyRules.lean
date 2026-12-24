module

public import KatzTao.Record.NonShannonCuts

/-! Four-variable inequalities with independent coefficients.
The first coordinate multiplies the Ingleton expression. The other three
multiply I(A;B|C), I(A;C|B), I(B;C|A), respectively. -/

@[expose] public section

noncomputable section
namespace C3b.Cuts
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
universe u

variable {Ω α β γ δ : Type u}

/-- Linear combination of entropy coordinates in the copy inequality. -/
def form (k p q r a b c ab ac bc abc ad bd abd cd : ℝ) : ℝ :=
  k * (ab - a - b + (ac + bc - c - abc) + ad + bd - abd + c - cd) +
  p * (ac + bc - c - abc) + q * (ab + bc - b - abc) + r * (ab + ac - a - abc)

/-- Evaluate the copy inequality on the given random variables. -/
def value (k p q r : ℝ) (P : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (D : Ω → δ) :=
  form k p q r (ent P A) (ent P B) (ent P C) (ent P fun x => (A x, B x))
    (ent P fun x => (A x, C x)) (ent P fun x => (B x, C x)) (ent P fun x => (A x, B x, C x))
    (ent P fun x => (A x, D x)) (ent P fun x => (B x, D x)) (ent P fun x => (A x, B x, D x))
    (ent P fun x => (C x, D x))

/-- The inequality holds for every finite joint law. -/
def Valid (k p q r : ℝ) : Prop :=
  ∀ {Ω α β γ δ : Type u} (P : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (D : Ω → δ), 0 ≤ value k p q r P A B C D

/-- One copy of C over (A,B). The eleven inequalities below are conditional
mutual informations on that extended law. Bit order is A B C D C'. -/
theorem zhangYeung : Valid.{u} 1 1 1 1 := by
  intro Ω α β γ δ P A B C D
  obtain ⟨R, cp⟩ := exists_cond_copy P (fun i => (A i, B i))
  let a (i : Ω × Ω) := A i.1
  let b (i : Ω × Ω) := B i.1
  let c (i : Ω × Ω) := C i.1
  let d (i : Ω × Ω) := D i.1
  let w (i : Ω × Ω) := C i.2
  let h1 := ent R (fun i => (a i))
  let h2 := ent R (fun i => (b i))
  let h3 := ent R (fun i => (a i, b i))
  let h4 := ent R (fun i => (c i))
  let h5 := ent R (fun i => (a i, c i))
  let h6 := ent R (fun i => (b i, c i))
  let h7 := ent R (fun i => (a i, b i, c i))
  let h9 := ent R (fun i => (a i, d i))
  let h10 := ent R (fun i => (b i, d i))
  let h11 := ent R (fun i => (a i, b i, d i))
  let h12 := ent R (fun i => (c i, d i))
  let h14 := ent R (fun i => (b i, c i, d i))
  let h15 := ent R (fun i => (a i, b i, c i, d i))
  let h16 := ent R (fun i => (w i))
  let h17 := ent R (fun i => (a i, w i))
  let h18 := ent R (fun i => (b i, w i))
  let h20 := ent R (fun i => (c i, w i))
  let h21 := ent R (fun i => (a i, c i, w i))
  let h22 := ent R (fun i => (b i, c i, w i))
  let h23 := ent R (fun i => (a i, b i, c i, w i))
  let h24 := ent R (fun i => (d i, w i))
  let h25 := ent R (fun i => (a i, d i, w i))
  let h26 := ent R (fun i => (b i, d i, w i))
  let h27 := ent R (fun i => (a i, b i, d i, w i))
  let h28 := ent R (fun i => (c i, d i, w i))
  let h30 := ent R (fun i => (b i, c i, d i, w i))
  let h31 := ent R (fun i => (a i, b i, c i, d i, w i))
  have cp16 : h16 = h4 := by
    refine Eq.trans ?_ ((cp.entR (fun i => (C i))).trans (cp.entL (fun i => (C i))).symm)
    rfl
  have cp17 : h17 = h5 := by
    refine Eq.trans ?_ ((cp.entR (fun i => (A i, C i))).trans (cp.entL (fun i => (A i, C i))).symm)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (cp.mem x hx).2.2; have v := (cp.mem y hy).2.2
    simp only [a, w, Prod.mk.injEq] at u v ⊢; grind only
  have cp18 : h18 = h6 := by
    refine Eq.trans ?_ ((cp.entR (fun i => (B i, C i))).trans (cp.entL (fun i => (B i, C i))).symm)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (cp.mem x hx).2.2; have v := (cp.mem y hy).2.2
    simp only [b, w, Prod.mk.injEq] at u v ⊢; grind only
  have ci : h15 + h7 - h3 - h31 = 0 := by
    have e := cp.ci (f := fun i => (A i, B i, C i, D i)) (g := fun i => (A i, B i, C i))
      (by intro i _ j _ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      (by intro i _ j _ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
    have hj : h31 = ent R (fun i => ((A i.1, B i.1, C i.1, D i.1), A i.2, B i.2, C i.2)) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (cp.mem x hx).2.2; have v := (cp.mem y hy).2.2
      simp only [a, b, c, d, w, Prod.mk.injEq] at u v ⊢; grind only
    rw [hj, show h15 = _ from cp.entL (fun i => (A i, B i, C i, D i)),
      show h7 = _ from cp.entL (fun i => (A i, B i, C i)), show h3 = _ from cp.entL (fun i => (A i,
          B i))]
    exact e
  have s0 : 0 ≤ h25 + h26 - h24 - h27 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s1 : 0 ≤ h21 + h22 - h20 - h23 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s2 : 0 ≤ h15 + h30 - h14 - h31 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s3 : 0 ≤ h14 + h28 - h12 - h30 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s4 : 0 ≤ h20 + h24 - h16 - h28 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s5 : 0 ≤ h15 + h27 - h11 - h31 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s6 : 0 ≤ h6 + h18 - h2 - h22 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s7 : 0 ≤ h5 + h17 - h1 - h21 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s8 : 0 ≤ h15 + h23 - h7 - h31 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s9 : 0 ≤ h10 + h18 - h2 - h26 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have s10 : 0 ≤ h9 + h17 - h1 - h25 := by
    apply submod_join <;> intro i _ j _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have law : value 1 1 1 1 P A B C D = form 1 1 1 1 h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 := by
    unfold value
    rw [show h1 = _ from cp.entL (fun i => (A i)),
      show h2 = _ from cp.entL (fun i => (B i)),
      show h4 = _ from cp.entL (fun i => (C i)),
      show h3 = _ from cp.entL (fun i => (A i, B i)),
      show h5 = _ from cp.entL (fun i => (A i, C i)),
      show h6 = _ from cp.entL (fun i => (B i, C i)),
      show h7 = _ from cp.entL (fun i => (A i, B i, C i)),
      show h9 = _ from cp.entL (fun i => (A i, D i)),
      show h10 = _ from cp.entL (fun i => (B i, D i)),
      show h11 = _ from cp.entL (fun i => (A i, B i, D i)),
      show h12 = _ from cp.entL (fun i => (C i, D i))]
  rw [law]
  unfold form
  linear_combination 3 * ci + 2 * cp18 + 2 * cp17 - cp16 +
    s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10

private theorem stepSum (k p q r : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    h29 h31 : ℝ)
    (r0 : h22 + h15 - h6 - h31 = 0)
    (r1 : h22 - h7 = 0)
    (r2 : h20 - h5 = 0)
    (r3 : h18 - h3 = 0)
    (r4 : h16 - h1 = 0)
    (r11 : 0 ≤ h25 + h26 - h24 - h27)
    (r35 : 0 ≤ h13 + h28 - h12 - h29)
    (r39 : 0 ≤ h5 + h20 - h4 - h21)
    (r40 : 0 ≤ h3 + h18 - h2 - h19)
    (r58 : 0 ≤ h15 + h29 - h13 - h31)
    (r69 : 0 ≤ h20 + h24 - h16 - h28)
    (r74 : 0 ≤ h15 + h27 - h11 - h31)
    (r82 : 0 ≤ h15 + h23 - h7 - h31)
    (r87 : 0 ≤ h10 + h18 - h2 - h26)
    (r88 : 0 ≤ h9 + h17 - h1 - h25)
    : 0 ≤ form (k + r) (p + k + r) (q + k + r) r h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 - form k p q r
        h17 h18 h20 h19 h21 h22 h23 h25 h26 h27 h28 := by
  unfold form
  linear_combination
    (p + q + 3 * k + 3 * r) * r0 - (2 * k + 3 * r) * r1 + (k + 2 * r) * r2 + (k + 2 * r) * r3 - r *
        r4
    + r * r11 + (k + r) * r35 + (p + k + r) * r39 + (q + k + r) * r40 + (k + r) * r58
    + r * r69 + (k + r) * r74 + (p + q + k + r) * r82 + (k + r) * r87 + (k + r) * r88

/-- Add one copy of A over (B,C). No integrality condition on the coefficients. -/
theorem step {k p q r : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    ∃ P1 : FinProb (Ω × Ω), Copy P0 (fun x => (B x, C x)) P1 ∧
      value k p q r P1 (fun x => (A x.1, A x.2)) (fun x => (B x.1, A x.2))
        (fun x => (C x.1, A x.2)) (fun x => D x.1) ≤ value (k + r) (p + k + r)
            (q + k + r) r P0 A B C D := by
  obtain ⟨P1, c1⟩ := exists_cond_copy P0 (fun x => (B x, C x))
  refine ⟨P1, c1, ?_⟩
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x, B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x, C x))
  let h6 := ent P0 (fun x => (B x, C x))
  let h7 := ent P0 (fun x => (A x, B x, C x))
  let h9 := ent P0 (fun x => (A x, D x))
  let h10 := ent P0 (fun x => (B x, D x))
  let h11 := ent P0 (fun x => (A x, B x, D x))
  let h12 := ent P0 (fun x => (C x, D x))
  let h13 := ent P0 (fun x => (A x, C x, D x))
  let h15 := ent P0 (fun x => (A x, B x, C x, D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1, A x.2))
  let h18 := ent P1 (fun x => (B x.1, A x.2))
  let h19 := ent P1 (fun x => (A x.1, B x.1, A x.2))
  let h20 := ent P1 (fun x => (C x.1, A x.2))
  let h21 := ent P1 (fun x => (A x.1, C x.1, A x.2))
  let h22 := ent P1 (fun x => (B x.1, C x.1, A x.2))
  let h23 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2))
  let h24 := ent P1 (fun x => (D x.1, A x.2))
  let h25 := ent P1 (fun x => (A x.1, D x.1, A x.2))
  let h26 := ent P1 (fun x => (B x.1, D x.1, A x.2))
  let h27 := ent P1 (fun x => (A x.1, B x.1, D x.1, A x.2))
  let h28 := ent P1 (fun x => (C x.1, D x.1, A x.2))
  let h29 := ent P1 (fun x => (A x.1, C x.1, D x.1, A x.2))
  let h31 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := Eq.trans (c1.entL (fun x => (A x))) (rfl)
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := Eq.trans (c1.entL (fun x => (B x))) (rfl)
  have e3_1 : ent P1 (fun x => (A x.1, B x.1)) = h3 := Eq.trans (c1.entL (fun x => (A x, B x)))
      (rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := Eq.trans (c1.entL (fun x => (C x))) (rfl)
  have e5_1 : ent P1 (fun x => (A x.1, C x.1)) = h5 := Eq.trans (c1.entL (fun x => (A x, C x)))
      (rfl)
  have e7_1 : ent P1 (fun x => (A x.1, B x.1, C x.1)) = h7 := Eq.trans (c1.entL (fun x => (A x, B x,
      C x))) (rfl)
  have e9_1 : ent P1 (fun x => (A x.1, D x.1)) = h9 := Eq.trans (c1.entL (fun x => (A x, D x)))
      (rfl)
  have e10_1 : ent P1 (fun x => (B x.1, D x.1)) = h10 := Eq.trans (c1.entL (fun x => (B x, D x)))
      (rfl)
  have e11_1 : ent P1 (fun x => (A x.1, B x.1, D x.1)) = h11 := Eq.trans (c1.entL (fun x => (A x,
      B x, D x))) (rfl)
  have e12_1 : ent P1 (fun x => (C x.1, D x.1)) = h12 := Eq.trans (c1.entL (fun x => (C x, D x)))
      (rfl)
  have e13_1 : ent P1 (fun x => (A x.1, C x.1, D x.1)) = h13 := Eq.trans (c1.entL (fun x => (A x,
      C x, D x))) (rfl)
  have e15_1 : ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1)) = h15 := Eq.trans (c1.entL (fun x =>
      (A x, B x, C x, D x))) (rfl)
  have r0 : h22 + h15 - h6 - h31 = 0 := by
    have H := c1.ci (f := (fun x => (A x, B x, C x, D x))) (g := (fun x => (A x, B x, C x)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h22 = ent P0 (fun x => (A x, B x, C x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x, B x, C x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h31 = ent P1 (fun x => ((A x.1, B x.1, C x.1, D x.1), (A x.2, B x.2, C x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r1 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r2 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, C x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r3 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) (rfl))
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r11 : 0 ≤ h25 + h26 - h24 - h27 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r35 : 0 ≤ h13 + h28 - h12 - h29 := by
    rw [← e13_1, ← e12_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r39 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r40 : 0 ≤ h3 + h18 - h2 - h19 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r58 : 0 ≤ h15 + h29 - h13 - h31 := by
    rw [← e15_1, ← e13_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r69 : 0 ≤ h20 + h24 - h16 - h28 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r74 : 0 ≤ h15 + h27 - h11 - h31 := by
    rw [← e15_1, ← e11_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r82 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r87 : 0 ≤ h10 + h18 - h2 - h26 := by
    rw [← e10_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r88 : 0 ≤ h9 + h17 - h1 - h25 := by
    rw [← e9_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have result := stepSum k p q r hk hp hq hr h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h15 h16 h17 h18
      h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h31
    r0 r1 r2 r3 r4 r11 r35 r39 r40 r58 r69 r74 r82 r87 r88
  have f1 : ent P1 (fun x => ((A x.1, A x.2))) = h17 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f2 : ent P1 (fun x => ((B x.1, A x.2))) = h18 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f4 : ent P1 (fun x => ((C x.1, A x.2))) = h20 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
  have f3 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2))) = h19 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f5 : ent P1 (fun x => ((A x.1, A x.2), (C x.1, A x.2))) = h21 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f6 : ent P1 (fun x => ((B x.1, A x.2), (C x.1, A x.2))) = h22 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f7 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2), (C x.1, A x.2))) = h23 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f9 : ent P1 (fun x => ((A x.1, A x.2), D x.1)) = h25 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f10 : ent P1 (fun x => ((B x.1, A x.2), D x.1)) = h26 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f11 : ent P1 (fun x => ((A x.1, A x.2), (B x.1, A x.2), D x.1)) = h27 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  have f12 : ent P1 (fun x => ((C x.1, A x.2), D x.1)) = h28 := by
    apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
  unfold value
  rw [f1, f2, f4, f3, f5, f6, f7, f9, f10, f11, f12]
  exact sub_nonneg.mp result

/-- Coefficient after the prescribed number of copy steps. -/
def raiseBy (n : ℕ) (k r : ℝ) : ℝ := n * k + n * (n + 1 : ℝ) / 2 * r

theorem iterate {k p q r : ℝ} (h : Valid.{u} k p q r)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (n : ℕ) :
    Valid.{u} (k + n * r) (p + raiseBy n k r) (q + raiseBy n k r) r := by
  induction n with
  | zero => simp only [raiseBy, Nat.cast_zero, zero_mul, zero_div, add_zero]; exact @h
  | succ n ih =>
    have ha : 0 ≤ raiseBy n k r := by unfold raiseBy; positivity
    have hb : 0 ≤ k + n * r := by positivity
    have e : raiseBy (n + 1) k r = raiseBy n k r + (k + n * r) + r := by
      unfold raiseBy; push_cast; ring
    rw [e, show k + ((n + 1 : ℕ) : ℝ) * r = k + n * r + r by push_cast; ring,
      show p + (raiseBy n k r + (k + n * r) + r) = p + raiseBy n k r + (k + n * r) + r by ring,
      show q + (raiseBy n k r + (k + n * r) + r) = q + raiseBy n k r + (k + n * r) + r by ring]
    intro Ω α β γ δ P A B C D
    obtain ⟨Q, _, hQ⟩ := step hb (add_nonneg hp ha) (add_nonneg hq ha) hr P A B C D
    exact (ih Q _ _ _ _).trans hQ

end C3b.Cuts
