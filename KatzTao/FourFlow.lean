module

public import KatzTao.Cross
public import KatzTao.Transport
public import KatzTao.Core

/-! A finite-law four-slope theorem. No trimming, limit or power argument. -/

@[expose] public section

noncomputable section
open C3b Real Finset
namespace KatzTao.Flow

set_option maxHeartbeats 1300000

theorem iterate {A B : Law} {l x y s t n q : ℝ} (F : Marked A B l y n q (x + s))
    (hn : n = 2 * x + y + s + t - 2 * l) (hq : q = n + y + s - 2 * l) :
    1702 * l ≤ 857 * x + 845 * y + 849 * s + 427 * t := by
  obtain ⟨U, c₁, d₁⟩ := cross F F.F.D
  obtain ⟨V, c₂, d₂⟩ := cross F U
  obtain ⟨I, J, ci, cj, ij⟩ := transport F.F V V F.F.right
  obtain ⟨G, H, _, ch, gh⟩ := transport F.F.flip I J F.F.right
  have dg := G.free F.F.right F.F.right
  have dh := H.free F.F.right F.F.left
  have seed : F.F.D.cost n ≤ q := by
    unfold Edge.cost
    linarith only [F.F.seed, F.F.short]
  have start : F.F.D.deficit n ≤ n - y + q := by
    unfold Edge.deficit
    linarith only [F.F.seed]
  linarith only [c₁, d₁, c₂, d₂, ci, cj, ij, ch, gh, dg, dh, seed, start, hn, hq]

variable {Ω : Type}

/-- Expose the marked law and its link to the original support. -/
theorem marked (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {i m s₀ t₀ : ℝ} (hx : ent P X ≤ i) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ s₀)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ t₀) :
    let l := ent P (X ⋈ₑ Y)
    let n := 2 * i + m + s₀ + t₀ - 2 * l
    let q := n + m + s₀ - 2 * l
    ∃ (A B : Law) (F : Marked A B l m n q (i + s₀)),
      SameLaw F.F.D.P (F.x ⋈ₑ F.y) P (X ⋈ₑ Y) ∧
      ∀ j ∈ F.F.D.P.supp, ∃ k ∈ P.supp, F.x j = X k ∧ F.y j = Y k := by
  let l := ent P (X ⋈ₑ Y)
  let n := 2 * i + m + s₀ + t₀ - 2 * l
  let q := n + m + s₀ - 2 * l
  obtain ⟨Q, h⟩ := exists_cond_copy P (fun p => X p + Y p)
  let x := fun p : Ω × Ω => X p.1
  let y := fun p : Ω × Ω => Y p.1
  let r := fun p : Ω × Ω => X p.2
  let z := fun p : Ω × Ω => Y p.2
  let t := fun p : Ω × Ω => r p + 2 * z p
  let a := fun p : Ω × Ω => x p - y p + z p
  let b := fun p : Ω × Ω => x p - y p - z p
  let T := (x ⋈ₑ y) ⋈ₑ r ⋈ₑ z
  have sum (i) (hi : i ∈ Q.supp) : r i + z i = x i + y i := (h.mem _ hi).2.2
  have key : Factors P (fun p => X p + Y p) (X ⋈ₑ Y) := by
    intro i _ j _ w
    exact congrArg₂ (· + ·) (Prod.mk.inj w).1 (Prod.mk.inj w).2
  have large : 2 * l - s₀ ≤ ent Q T := by
    have eq : l + l - ent P (fun p => X p + Y p) - ent Q T = 0 := h.ci key key
    linarith only [eq, hs]
  have hx' : ent Q x ≤ i := (h.entL X).le.trans hx
  have hy' : ent Q y ≤ m := (h.entL Y).le.trans hy
  have hr' : ent Q r ≤ i := (h.entR X).le.trans hx
  have hz' : ent Q z ≤ m := (h.entR Y).le.trans hy
  have ht' : ent Q t ≤ t₀ := (h.entR (fun p => X p + 2 * Y p)).le.trans ht
  have ha : ent Q a ≤ n := by
    have hc : ent Q T + ent Q a ≤ ent Q (y ⋈ₑ t) + ent Q (x ⋈ₑ r) := by
      apply shared
      · intro i hi j hj w
        simp only [pair, t, Prod.mk.injEq] at w
        unfold a
        linarith only [w.1, w.2, sum i hi, sum j hj]
      · intro i hi j hj w
        simp only [pair, Prod.mk.injEq] at w
        unfold a
        linarith only [w.1, w.2, sum i hi, sum j hj]
      · intro i _ j _ w
        simp only [pair, Prod.mk.injEq, t, T] at w ⊢
        exact ⟨⟨w.2.1, w.1.1⟩, w.2.2, by linarith only [w.1.2, w.2.2]⟩
    unfold n
    linarith only [large, hc, sub Q y t, sub Q x r, hx', hy', hr', ht']
  have hb : ent Q b ≤ n := by
    have hc : ent Q T + ent Q b ≤ ent Q (y ⋈ₑ r) + ent Q (x ⋈ₑ t) := by
      apply shared
      · intro i hi j hj w
        simp only [pair, Prod.mk.injEq] at w
        unfold b
        linarith only [w.1, w.2, sum i hi, sum j hj]
      · intro i hi j hj w
        simp only [pair, t, Prod.mk.injEq] at w
        unfold b
        linarith only [w.1, w.2, sum i hi, sum j hj]
      · intro i _ j _ w
        simp only [pair, Prod.mk.injEq, t, T] at w ⊢
        exact ⟨⟨w.2.1, w.1.1⟩, w.1.2, by linarith only [w.1.2, w.2.2]⟩
    unfold n
    linarith only [large, hc, sub Q y r, sub Q x t, hx', hy', hr', ht']
  have recov : Factors Q (x ⋈ₑ y) (fun p => a p + b p) := by
    intro i hi j hj w
    unfold a b at w
    have eq : x i - y i = x j - y j := by linarith only [w]
    exact Prod.ext_iff.mpr (diff _ (h.mem _ hi).1 _ (h.mem _ hj).1 eq)
  have mid : ent Q (fun p => a p + b p) = l := by
    refine Eq.trans ?_ (h.entL (X ⋈ₑ Y))
    apply ent_eq_of_equiv
    intro i hi j hj
    refine ⟨recov i hi j hj, ?_⟩
    change (x i, y i) = (x j, y j) → _
    intro w
    unfold a b
    rw [(Prod.mk.inj w).1, (Prod.mk.inj w).2]
    ring
  have seed : n + m - q ≤ ent Q (a ⋈ₑ b) := by
    refine le_trans (b := 2 * l - s₀) (by unfold n q; linarith) (large.trans (ent_le_of_factor ?_))
    intro i hi j hj w
    have hxy := recov i hi j hj (congrArg₂ (· + ·) (Prod.mk.inj w).1 (Prod.mk.inj w).2)
    have ha := (Prod.mk.inj w).1
    unfold a at ha
    have hz : z i = z j := by linarith only [ha, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
    exact Prod.ext hxy (Prod.ext (by linarith only [sum i hi, sum j hj, hz,
      (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]) hz)
  have short : ent Q (fun p => a p - b p) ≤ m := by
    refine le_trans (ent_le_of_factor ?_) hz'
    intro i _ j _ w
    change a i - b i = a j - b j
    unfold a b
    rw [w]
    ring
  obtain ⟨R, j⟩ := exists_cond_copy Q z
  let A : Law := ⟨_, Q, a⟩
  let B : Law := ⟨_, Q, b⟩
  let D : Edge A B := ⟨_, R, fun p => a p.1, fun p => b p.1, j.left.map a, j.left.map b⟩
  let F : Bridge A B l m n q :=
    ⟨D, ha, hb, seed.trans (j.entL (a ⋈ₑ b)).ge,
     (j.entL (fun p => a p - b p)).le.trans short, (j.entL (fun p => a p + b p)).trans mid⟩
  refine ⟨A, B, ⟨F, fun p => r p.2, fun p => z p.2, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    change b i.1 = a i.1 - 2 * z i.2
    rw [(j.mem _ hi).2.2]
    unfold a b
    ring
  · intro i hi k hk w
    exact diff _ (h.mem _ (j.mem _ hi).2.1).2.1 _ (h.mem _ (j.mem _ hk).2.1).2.1 w
  · exact (j.entR (r ⋈ₑ z)).trans (h.entR (X ⋈ₑ Y))
  · exact add_le_add ((j.entR r).le.trans hr')
      ((j.entR (fun p => r p + z p)).le.trans ((h.entR (fun p => X p + Y p)).le.trans hs))
  · have hk : Factors Q z (a ⋈ₑ b) := by
      intro i _ k _ w
      simp only [pair, Prod.mk.injEq, a, b] at w
      linarith only [w.1, w.2]
    have eq := j.ci hk (g := r ⋈ₑ z) (fun _ _ _ _ w => (Prod.mk.inj w).2)
    have hrz : ent Q (r ⋈ₑ z) = l := h.entR (X ⋈ₑ Y)
    have rec' : Factors R (fun p => ((a p.1, b p.1), r p.2, z p.2))
        (fun p => (a p.1, r p.2, z p.2)) := by
      intro i hi k hk w
      simp only [Prod.mk.injEq] at w ⊢
      refine ⟨⟨w.1, ?_⟩, w.2⟩
      have hz := (j.mem _ hi).2.2
      have hz' := (j.mem _ hk).2.2
      have ha := w.1
      unfold a at ha
      unfold b
      linarith only [hz, hz', ha, w.2.2]
    change n + l - q ≤ ent R (fun p => (a p.1, r p.2, z p.2))
    apply le_trans _ (ent_le_of_factor rec')
    change ent Q (a ⋈ₑ b) + ent Q (r ⋈ₑ z) - ent Q z -
      ent R (fun p => ((a p.1, b p.1), r p.2, z p.2)) = 0 at eq
    linarith only [eq, seed, hz', hrz]
  · exact chain (j.right.map (r ⋈ₑ z)) (h.right.map (X ⋈ₑ Y))
  · intro p hp
    exact ⟨p.2.2, (h.mem _ (j.mem p hp).2.1).2.1, rfl, rfl⟩

theorem weighted_injective (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {i m s₀ t₀ : ℝ} (hx : ent P X ≤ i) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ s₀)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ t₀) :
    1702 * ent P (X ⋈ₑ Y) ≤ 857 * i + 845 * m + 849 * s₀ + 427 * t₀ := by
  obtain ⟨_, _, F, _⟩ := marked P X Y diff hx hy hs ht
  exact iterate F rfl rfl

theorem entropy (P : FinProb Ω) (X Y : Ω → ℝ)
    (diff : ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j →
      X i = X j ∧ Y i = Y j)
    {m : ℝ} (hx : ent P X ≤ m) (hy : ent P Y ≤ m)
    (hs : ent P (fun p => X p + Y p) ≤ m)
    (ht : ent P (fun p => X p + 2 * Y p) ≤ m) :
    851 * ent P (X ⋈ₑ Y) ≤ 1489 * m := by
  linarith only [weighted_injective P X Y diff hx hy hs ht]

end KatzTao.Flow
