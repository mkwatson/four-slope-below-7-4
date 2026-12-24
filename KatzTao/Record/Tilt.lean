module

public import KatzTao.Record.Exchange

/-! An asymmetric refinement of the four-variable inequalities.
The copy pattern and mask order are those of NonShannonCuts.
Recover the original weights by combining the exchange of E₂₂ with E₄. -/

@[expose] public section

noncomputable section
namespace C3b.Tilt
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
universe u

variable {Ω α β γ δ : Type u}

/-- The tilted linear combination of entropy coordinates. -/
def tilt (k a b c ab ac bc abc ad bd abd cd : ℝ) : ℝ :=
  poly k a b c ab ac bc abc ad bd abd cd +
    1076 / 285 * (ac + bc - c - abc) - 8 / 95 * (ab + bc - b - abc)

/-- The tilted entropy functional on four observations. -/
def T (k : ℕ) (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :=
  tilt k (ent P A) (ent P B) (ent P C) (ent P fun x => (A x, B x))
    (ent P fun x => (A x, C x)) (ent P fun x => (B x, C x)) (ent P fun x => (A x, B x, C x))
    (ent P fun x => (A x, D x)) (ent P fun x => (B x, D x)) (ent P fun x => (A x, B x, D x))
    (ent P fun x => (C x, D x))

theorem base (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ T 3 P0 A B C D := by
  have hh : Cuts.Valid.{u} 22 252 252 1 := by
    intro Ω α β γ δ P A B C D
    have h := ek_nonneg 22 (by decide) P A B C D
    unfold E poly at h
    unfold Cuts.value Cuts.form
    norm_num at h
    linarith only [h]
  have hx := Cuts.exchange hh (by norm_num) (by norm_num) (by norm_num) (by norm_num) P0 A B C D
  have hy := ek_nonneg 4 (by decide) P0 A B C D
  unfold Cuts.value Cuts.form at hx
  unfold E poly at hy
  unfold T tilt poly
  norm_num at hx hy ⊢
  linarith only [hx, hy]

theorem lift_step (k : ℕ) (hk : 4 ≤ k) (P0 : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (D : Ω → δ) :
    ∃ P1 : FinProb (Ω × Ω), Copy P0 (fun x => (B x, C x)) P1 ∧
      T (k - 1) P1 (fun x => (A x.1, A x.2)) (fun x => (B x.1, A x.2))
        (fun x => (C x.1, A x.2)) (fun x => D x.1) ≤ T k P0 A B C D := by
  have ha : (4 : ℝ) ≤ k := by exact_mod_cast hk
  let t := ((k : ℝ) - 1) * k / 2 - 1
  have hb : 0 ≤ t + 1076 / 285 := by unfold t; nlinarith
  have hc : 0 ≤ t - 8 / 95 := by unfold t; nlinarith
  obtain ⟨P1, c1, h⟩ := Cuts.step (by linarith : 0 ≤ (k : ℝ) - 1) hb hc (by norm_num : (0 : ℝ) ≤ 1)
    P0 A B C D
  refine ⟨P1, c1, ?_⟩
  unfold T tilt poly
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  unfold Cuts.value Cuts.form t at h
  linear_combination h

theorem valid (k : ℕ) (hk : 3 ≤ k) (P : FinProb Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (D : Ω → δ) : 0 ≤ T k P A B C D := by
  induction k, hk using Nat.le_induction generalizing Ω α β γ P A B C D with
  | base => exact base P A B C D
  | succ k hk ih =>
    obtain ⟨Q, _, h⟩ := lift_step (k + 1) (by omega) P A B C D
    exact (ih Q _ _ _ _).trans h

theorem forty (P : FinProb Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    0 ≤ T 40 P A B C D := valid 40 (by decide) P A B C D

end C3b.Tilt
