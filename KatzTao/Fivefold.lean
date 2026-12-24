module

public import KatzTao.Join
public import KatzTao.Record.Sampling
public import KatzTao.Integer

/-! Follow the entropy of successive sums of independent ordinates.
The copied ordinate is taken over the old partial sum. -/

@[expose] public section

noncomputable section
namespace KatzTao.Integer
open C3b Flow Real Finset
open scoped Pointwise

variable {Ω : Type} {A B : Finset ℤ} {P : FinProb Ω}

private lemma marginal {α β γ : Type} (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ent P X + ent P Z ≤ ent P (X ⋈ₑ Z)) (f : Factors P Y X) :
    ent P Y + ent P Z ≤ ent P (Y ⋈ₑ Z) := by
  have a : ent P (X ⋈ₑ Z) + ent P Y ≤ ent P X + ent P (Y ⋈ₑ Z) := by
    refine shared f (fun _ _ _ _ e => (Prod.mk.inj e).1) ?_
    intro i _ j _ e
    exact Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
  linarith only [h, a]

private lemma combine {α : Type} (X : Ω → α) (Z : Ω → ℤ) (Y : Ω → ℤ)
    (h : ent P X + ent P (Z ⋈ₑ Y) ≤ ent P (X ⋈ₑ Z ⋈ₑ Y)) :
    ent P X + ent P (fun i => Z i + Y i) ≤ ent P (X ⋈ₑ fun i => Z i + Y i) := by
  let S i := Z i + Y i
  have a : ent P (X ⋈ₑ Z ⋈ₑ Y) + ent P S ≤ ent P (Z ⋈ₑ Y) + ent P (X ⋈ₑ S) := by
    apply shared
    · intro i _ j _ e
      exact congrArg₂ (· + ·) (Prod.mk.inj e).1 (Prod.mk.inj e).2
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
    · intro i _ j _ e
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj e).2).1 (Prod.mk.inj e).1
  change ent P X + ent P S ≤ ent P (X ⋈ₑ S)
  linarith only [h, a]

private lemma growth (X Y Z : Ω → ℤ)
    (h : ent P X + ent P Y + ent P Z ≤ ent P (X ⋈ₑ Z ⋈ₑ Y)) :
    ent P (fun i => X i + (Z i + Y i)) + ent P X ≤
      ent P (fun i => X i + Z i) + ent P (fun i => X i + Y i) := by
  let S i := X i + (Z i + Y i)
  let U i := X i + Z i
  let V i := X i + Y i
  have a : ent P (X ⋈ₑ Z ⋈ₑ Y) + ent P S ≤ ent P (U ⋈ₑ Y) + ent P (V ⋈ₑ Z) := by
    apply shared
    · intro i _ j _ e
      simp only [pair, U, Prod.mk.injEq] at e
      unfold S
      omega
    · intro i _ j _ e
      simp only [pair, V, Prod.mk.injEq] at e
      unfold S
      omega
    · intro i _ j _ e
      simp only [pair, U, V, Prod.mk.injEq] at e ⊢
      omega
  change ent P S + ent P X ≤ ent P U + ent P V
  linarith only [h, a, sub P U Y, sub P V Z]

private def Layer (A B : Finset ℤ) (d x l u : ℝ) (k : ℕ) : Prop :=
  ∃ (Ω : Type) (P : FinProb Ω) (X Y Z : Ω → ℤ),
    (∀ i ∈ P.supp, X i ∈ A ∧ Y i ∈ B ∧ Z i ∈ k • B) ∧
    (∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j → X i = X j ∧ Y i = Y j) ∧
    ent P (X ⋈ₑ Y) = d ∧ ent P X = x ∧
    d + ent P Z ≤ ent P ((X ⋈ₑ Y) ⋈ₑ Z) ∧
    l ≤ ent P Z ∧ ent P (fun i => X i + Z i) ≤ u

set_option maxHeartbeats 1500000

private lemma next {d x l u : ℝ} {k : ℕ} (h : Layer A B d x l u k) :
    Layer A B d x (l + d - u) (u + log (A + B).card - x) (k + 1) := by
  obtain ⟨Ω, P, X, Y, Z, m, hi, hd, hx, ind, lo, up⟩ := h
  have lower : l + d - u ≤ ent P (fun i => Z i + Y i) := by
    let U i := X i + Z i
    let V i := Z i + Y i
    have a : ent P ((X ⋈ₑ Y) ⋈ₑ Z) ≤ ent P (U ⋈ₑ V) := by
      apply ent_le_of_factor
      intro i u j v e
      simp only [pair, U, V, Prod.mk.injEq] at e
      obtain ⟨a, b⟩ := hi i u j v (by omega)
      exact Prod.ext (Prod.ext a b) (show Z i = Z j by omega)
    change ent P U ≤ _ at up
    change _ ≤ ent P V
    linarith only [ind, lo, up, a, sub P U V]
  rw [← hd] at ind
  have xi := marginal (X ⋈ₑ Y) X Z ind (fun _ _ _ _ e => (Prod.mk.inj e).1)
  have yi := marginal (X ⋈ₑ Y) Y Z ind (fun _ _ _ _ e => (Prod.mk.inj e).2)
  obtain ⟨Q, r⟩ := exists_cond_copy P Z
  let U (i : Ω × Ω) := X i.1
  let V (i : Ω × Ω) := Y i.1
  let W (i : Ω × Ω) := Z i.1
  let R (i : Ω × Ω) := Y i.2
  have split {α : Type} (F : Ω → α)
      (hh : ent P F + ent P Z ≤ ent P (F ⋈ₑ Z)) :
      ent Q (fun i => F i.1) + ent Q R + ent Q W ≤ ent Q ((fun i => F i.1) ⋈ₑ W ⋈ₑ R) := by
    have c := r.ci (f := F ⋈ₑ Z) (g := Y ⋈ₑ Z)
      (fun _ _ _ _ e => (Prod.mk.inj e).2) (fun _ _ _ _ e => (Prod.mk.inj e).2)
    have a : ent Q (fun i => ((F i.1, Z i.1), Y i.2, Z i.2)) ≤
        ent Q ((fun i => F i.1) ⋈ₑ W ⋈ₑ R) := by
      apply ent_le_of_factor
      intro i hi j hj e
      simp only [pair, W, R, Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1 e.2.1) (Prod.ext e.2.2
        ((r.mem i hi).2.2.trans (e.2.1.trans (r.mem j hj).2.2.symm)))
    unfold R W at *
    rw [r.entL F, r.entR Y, r.entL Z]
    linarith only [a, c, hh, yi]
  have sz : ent Q (fun i => W i + R i) = ent P (fun i => Z i + Y i) := by
    refine Eq.trans ?_ (r.entR (fun i => Z i + Y i))
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [W, R, (r.mem i hi).2.2, (r.mem j hj).2.2]
  have du : ent Q (U ⋈ₑ V) = d := (r.entL (X ⋈ₑ Y)).trans hd
  have xu : ent Q U = x := (r.entL X).trans hx
  refine ⟨_, Q, U, V, (fun i => W i + R i), ?_, ?_, du, xu, ?_, lower.trans sz.ge, ?_⟩
  · intro i hi
    have a := m _ (r.mem _ hi).1
    have b := m _ (r.mem _ hi).2.1
    rw [succ_nsmul]
    exact ⟨a.1, a.2.1, add_mem_add a.2.2 b.2.1⟩
  · exact fun i a j b => hi _ (r.mem i a).1 _ (r.mem j b).1
  · rw [← du]
    apply combine
    have hh : ent Q (U ⋈ₑ V) + ent Q R + ent Q W ≤ ent Q ((U ⋈ₑ V) ⋈ₑ W ⋈ₑ R) :=
      split (X ⋈ₑ Y) ind
    linarith only [hh, sub Q W R]
  · have su : ent Q (fun i => U i + W i) ≤ u := (r.entL (fun i => X i + Z i)).le.trans up
    have sr : ent Q (fun i => U i + R i) ≤ log (A + B).card :=
      ent_bound Q _ _ _ (fun i hi =>
        add_mem_add (m _ (r.mem i hi).1).1 (m _ (r.mem i hi).2.1).2.1) le_rfl
    linarith only [growth U R W (split X xi), su, sr, xu]

private lemma finish {d x l u : ℝ} {k : ℕ} (h : Layer A B d x l u k) :
    l ≤ log (k • B).card := by
  obtain ⟨Ω, P, X, Y, Z, m, _, _, _, _, lo, _⟩ := h
  exact lo.trans (ent_bound P _ _ _ (fun i hi => (m i hi).2.2) le_rfl)

/-- The fivefold sumset enters before any small-sum assumption. -/
theorem fivefold (ha : A.Nonempty) (hb : B.Nonempty) :
    (A - B).card ^ 10 ≤ (A + B).card ^ 10 * B.card ^ 5 * (5 • B).card := by
  let D := A - B
  have hn : D.Nonempty := ha.sub hb
  let P := uniform D hn
  have pick (i : ℤ) : ∃ x y, i ∈ D → x ∈ A ∧ y ∈ B ∧ x - y = i := by
    by_cases h : i ∈ D
    · obtain ⟨a, u, b, v, e⟩ := mem_sub.mp h
      exact ⟨a, b, fun _ => ⟨u, v, e⟩⟩
    · exact ⟨0, 0, fun e => (h e).elim⟩
  choose X Y h using pick
  let Z (_ : ℤ) := (0 : ℤ)
  have inj (i) (hi : i ∈ P.supp) (j) (hj : j ∈ P.supp) (e : X i - Y i = X j - Y j) : i = j :=
    (h i hi).2.2.symm.trans (e.trans (h j hj).2.2)
  have xy : ent P (X ⋈ₑ Y) = log D.card := by
    refine Eq.trans ?_ (uniform_id D hn)
    apply ent_eq_of_equiv
    intro i hi j hj
    exact ⟨fun e => inj i hi j hj (congrArg₂ (· - ·) (Prod.mk.inj e).1 (Prod.mk.inj e).2),
      fun e => congrArg (X ⋈ₑ Y) e⟩
  have z : ent P Z = 0 := ent_const _
  have start : Layer A B (log D.card) (ent P X) 0 (ent P X) 0 := by
    refine ⟨_, P, X, Y, Z, ?_, ?_, xy, rfl, ?_, z.ge, ?_⟩
    · intro i hi
      exact ⟨(h i hi).1, (h i hi).2.1, by simp [Z]⟩
    · intro i hi j hj e
      have a := inj i hi j hj e
      exact ⟨congrArg _ a, congrArg _ a⟩
    · rw [z, add_zero, ← xy]
      exact ent_le_of_factor (fun _ _ _ _ e => (Prod.mk.inj e).1)
    · simp [Z]
  have e := finish (next (next (next (next (next start)))))
  have by' : ent P Y ≤ log B.card := ent_bound P _ _ _ (fun i hi => (h i hi).2.1) le_rfl
  have a : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hn
  have b : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  have c : (0 : ℝ) < (A + B).card := by exact_mod_cast card_pos.mpr (ha.add hb)
  have f : (0 : ℝ) < (5 • B).card := by exact_mod_cast card_pos.mpr (show (5 • B).Nonempty from
      hb.nsmul)
  have res : (D.card : ℝ) ^ 10 ≤ ((A + B).card : ℝ) ^ 10 * (B.card : ℝ) ^ 5 * (5 • B).card := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow]
    norm_num only [Nat.cast_ofNat] at *
    linarith only [e, by', xy, sub P X Y]
  exact_mod_cast res

end KatzTao.Integer
