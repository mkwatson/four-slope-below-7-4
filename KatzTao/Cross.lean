module

public import KatzTao.Channel
public import KatzTao.Deletion

/-! Keep the short path in the crossing and delete impossible readings. -/

@[expose] public section

noncomputable section
open C3b
namespace KatzTao.Flow

variable {A B Z : Law} {l m n q w : ℝ}

set_option maxHeartbeats 900000

/-- The cut obtained without discarding any marked values. -/
def Marked.emptyCut (F : Marked A B l m n q w) : Cut F.F.D.P F.x F.y where
  lo := (F.F.D.P.supp.image F.y).min' (F.F.D.P.image_nonempty _)
  cut := 0
  removed := fun _ => False
  lower := fun _ hi => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  delete := fun _ _ e => e.elim

open scoped Classical in
/-- The displacements along the two short sides determine the third. -/
theorem triangleFork (F : Marked A B l m n q w) (D : Edge A Z) (hz : Z.H ≤ n)
    (cut : Cut F.F.D.P F.x F.y) :
    ∃ (I : Edge B Z) (G : Edge A B),
      I.cost n ≤ D.cost n + q ∧ G.cost n ≤ 2 * D.cost n + 2 * q ∧
      I.deficit n + G.deficit n + cut.loss ≤ D.deficit n + (n - 2 * l + w) + 2 * q + G.cost n ∧
      2 * G.deficit n + cut.loss ≤ D.deficit n + (n - 2 * l + w) + 2 * q + G.cost n ∧
      I.deficit n + G.deficit n + cut.loss ≤
        D.deficit n + (n - 2 * l + w) + 2 * q + D.cost n + I.cost n := by
  let L := F.F.D
  obtain ⟨P, h⟩ := glue (same D.fst L.fst)
  let a (p : D.Ω × L.Ω) := D.a p.1
  let c (p : D.Ω × L.Ω) := D.b p.1
  let x (p : D.Ω × L.Ω) := F.x p.2
  let v (p : D.Ω × L.Ω) := F.y p.2
  let e (p : D.Ω × L.Ω) := L.b p.2
  let U := a ⋈ₑ c
  let V := x ⋈ₑ v
  let T := U ⋈ₑ V
  have hc : ent P c = Z.H := (h.entL D.b).trans D.right
  have hx : ent P x = ent L.P F.x := h.entR F.x
  have hv : ent P V = l := (h.entR (F.x ⋈ₑ F.y)).trans F.size
  have hs : ent P (fun p => x p + v p) = ent L.P (fun p => F.x p + F.y p) :=
    h.entR (fun p => F.x p + F.y p)
  have step (p) (hp : p ∈ P.supp) : e p = a p - 2 * v p :=
    (F.step _ (h.mem p hp).2.1).trans (congrArg (fun t => t - 2 * v p) (h.mem p hp).2.2)
  have eqT : D.J + ent L.P (L.a ⋈ₑ F.x ⋈ₑ F.y) - A.H - ent P T = 0 := by
    rw [← D.left]
    have ht := h.ci (f := D.a ⋈ₑ D.b) (g := L.a ⋈ₑ F.x ⋈ₑ F.y)
      (fun _ _ _ _ w => (Prod.mk.inj w).1) (fun _ _ _ _ w => (Prod.mk.inj w).1)
    have he : ent P (fun p => ((D.a p.1, D.b p.1), L.a p.2, F.x p.2, F.y p.2)) = ent P T := by
      apply ent_eq_of_equiv
      intro i hi j hj
      simp only [T, U, V, pair, a, c, x, v, (h.mem i hi).2.2, (h.mem j hj).2.2, Prod.mk.injEq]
      exact ⟨fun z => ⟨z.1, z.2.2⟩, fun z => ⟨z.1, z.1.1, z.2⟩⟩
    rw [← he]
    exact ht
  obtain ⟨R, r⟩ := exists_cond_copy P (c ⋈ₑ x)
  let W := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => (T p.1, T p.2)
  have low : 2 * ent P T - (Z.H + ent P x) ≤ ent R W := by
    have hf : Factors P (c ⋈ₑ x) T := by
      intro i _ j _ w
      simp only [T, U, V, pair, Prod.mk.injEq] at w
      exact Prod.ext w.1.2 w.2.1
    have hr : ent P T + ent P T - ent P (c ⋈ₑ x) - ent R W = 0 := r.ci hf hf
    linarith only [hr, sub P c x, hc]
  let b := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => a p.2
  let z := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => e p.1
  let G : Edge A B := ⟨_, R, b, z,
    chain (r.right.map a) (chain (h.left.map D.a) D.fst),
    chain (r.left.map e) (chain (h.right.map L.b) L.snd)⟩
  let u := fun p : D.Ω × L.Ω => a p - c p
  let K := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => ((u p.1, u p.2), V p.1, V p.2)
  have ke : ent R K ≤ 2 * D.S + 2 * l - ent P x := by
    have hvv : ent R (fun p => (V p.1, V p.2)) + ent R (fun p => x p.1) ≤
        ent R (fun p => V p.1) + ent R (fun p => V p.2) := by
      refine shared (fun _ _ _ _ w => (Prod.mk.inj w).1) ?_ (fun _ _ _ _ w => w)
      intro i hi j hj w
      exact ((Prod.mk.inj (r.mem i hi).2.2).2.symm.trans
        ((Prod.mk.inj w).1.trans (Prod.mk.inj (r.mem j hj).2.2).2))
    rw [r.entL x, r.entL V, r.entR V, hv] at hvv
    have hu := sub R (fun p => u p.1) (fun p => u p.2)
    rw [r.entL u, r.entR u, show ent P u = D.S from h.entL (fun p => D.a p - D.b p)] at hu
    have hk : ent R K ≤ ent R (fun p => (u p.1, u p.2)) + ent R (fun p => (V p.1, V p.2)) :=
      sub R _ _
    change ent R K ≤ ent R ((fun p => u p.1) ⋈ₑ (fun p => u p.2)) +
      ent R (fun p => (V p.1, V p.2)) at hk
    linarith only [hu, hk, hvv]
  have cond : ent R W + G.S ≤ G.J + ent R K := by
    apply shiftBound b z W K
    · intro i hi j hj w
      have ic := (Prod.mk.inj (r.mem i hi).2.2).1
      have jc := (Prod.mk.inj (r.mem j hj).2.2).1
      simp only [K, u, V, pair, Prod.mk.injEq] at w
      simp only [b, z, step _ (r.mem i hi).1, step _ (r.mem j hj).1]
      linarith only [ic, jc, w.1.1, w.1.2, w.2.1.2]
    · intro i hi j hj w
      have ic := (Prod.mk.inj (r.mem i hi).2.2).1
      have jc := (Prod.mk.inj (r.mem j hj).2.2).1
      simp only [K, b, z, u, pair, Prod.mk.injEq] at w
      simp only [W, T, U, pair, Prod.mk.injEq]
      exact ⟨⟨⟨by linarith only [ic, jc, w.1.1, w.2.1.1, w.2.1.2],
        by linarith only [ic, jc, w.1.1, w.2.1.2]⟩, w.2.2.1⟩,
        ⟨w.1.1, by linarith only [w.1.1, w.2.1.2]⟩, w.2.2.2⟩
  let C := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => (U p.2, b p, z p)
  let J := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => a p.1 - e p.2
  let S := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => x p.2 + v p.2
  have costC : ent R C + A.H ≤ D.J + G.J := by
    have hC : ent R C + ent R b ≤ ent R (fun p => U p.2) + ent R (b ⋈ₑ z) :=
      shared (fun _ _ _ _ w => (Prod.mk.inj w).1)
        (fun _ _ _ _ w => (Prod.mk.inj w).1) (fun _ _ _ _ w => w)
    rw [show ent R b = A.H from G.left, r.entR U, show ent P U = D.J from h.entL (D.a ⋈ₑ D.b)] at hC
    exact hC
  have costJ : ent R J = G.S := ent_eq_of_same_law
    (r.swap.map (fun p => b p - z p))
  have costS : ent P x + ent R S ≤ w := by
    rw [hx, show ent R S = ent L.P (fun p => F.x p + F.y p) from
      (r.entR (fun p => x p + v p)).trans hs]
    exact F.tests
  have decode : Factors R W (C ⋈ₑ J ⋈ₑ S) := by
    intro i hi j hj w
    have vi := r.mem i hi
    have vj := r.mem j hj
    obtain ⟨ic, ix⟩ := Prod.mk.inj vi.2.2
    obtain ⟨jc, jx⟩ := Prod.mk.inj vj.2.2
    simp only [C, J, S, U, b, z, pair, Prod.mk.injEq, step _ vi.1, step _ vi.2.1,
      step _ vj.1, step _ vj.2.1] at w
    have dd : x i.1 - v i.1 = x j.1 - v j.1 := by
      linarith only [ix, jx, w.1.2.1, w.1.2.2, w.2.1, w.2.2]
    have vv : x i.1 = x j.1 ∧ v i.1 = v j.1 :=
      F.diff _ (h.mem _ vi.1).2.1 _ (h.mem _ vj.1).2.1 dd
    simp only [W, T, U, V, pair, Prod.mk.injEq]
    exact ⟨⟨⟨by linarith only [w.1.2.2, vv.2], by linarith only [ic, jc, w.1.1.2]⟩, vv⟩,
      w.1.1, by linarith only [ix, jx, vv.1], by linarith only [ix, jx, vv.1, w.2.2]⟩
  let I : Edge B Z := ⟨_, P, e, c, chain (h.right.map L.b) L.snd, chain (h.left.map D.b) D.snd⟩
  have path : ent P T + I.S ≤ I.J + (D.S + l) := by
    have hu : ent P u = D.S := h.entL (fun i => D.a i - D.b i)
    rw [← hu, ← hv]
    refine le_trans ?_ (add_le_add le_rfl (sub P u V))
    apply shiftBound e c T (u ⋈ₑ V)
    · intro i hi j hj d
      simp only [u, V, pair, Prod.mk.injEq] at d
      change e i - c i = e j - c j
      rw [step i hi, step j hj]
      linarith only [d.1, d.2.2]
    · intro i hi j hj d
      simp only [T, U, pair, Prod.mk.injEq, u] at d ⊢
      exact ⟨⟨by linarith only [d.1.2, d.2.1], d.1.2⟩, d.2.2⟩
  have shortC : ent R C + Z.H ≤ D.J + I.J := by
    have t : ent R C + ent R (fun i => c i.1) ≤
        ent R (fun i => U i.2) + ent R (fun i => (e i.1, c i.1)) := by
      apply shared
      · intro i hi j hj d
        exact (Prod.mk.inj (r.mem _ hi).2.2).1.symm.trans
          ((Prod.mk.inj d).2.trans (Prod.mk.inj (r.mem _ hj).2.2).1)
      · exact fun _ _ _ _ d => (Prod.mk.inj d).2
      · intro i _ j _ d
        exact Prod.ext (Prod.mk.inj d).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj d).1).1
          (Prod.mk.inj (Prod.mk.inj d).2).1)
    rw [r.entL c, hc, r.entR U, show ent P U = D.J from h.entL (D.a ⋈ₑ D.b),
      r.entL (e ⋈ₑ c)] at t
    exact t
  let key := C ⋈ₑ J
  let small := fun k : ((ℝ × ℝ) × ℝ × ℝ) × ℝ =>
    k.1.2.1 - k.1.2.2 + k.2 ≤ 4 * cut.cut
  have total (i) (hi : i ∈ R.supp) :
      small (key i) ↔ v i.1 + v i.2 ≤ 2 * cut.cut := by
    simp only [small, key, C, J, b, z, pair, step _ (r.mem i hi).1, step _ (r.mem i hi).2.1]
    constructor <;> intro d <;> linarith only [d]
  have miss := delete_rectangle (P := R) key S small cut.removed (by
    intro i hi k del
    have left := cut.lower _ (h.mem _ (r.mem i hi).1).2.1
    have right := cut.delete _ (h.mem _ (r.mem i hi).2.1).2.1 del
    change cut.lo ≤ v i.1 at left
    change 2 * cut.cut < cut.lo + v i.2 at right
    linarith only [left, right, (total i hi).mp k])
  have loss : cut.loss ≤
      prob R (fun i => small (key i)) * prob R (fun i => cut.removed (S i)) := by
    have sameS : prob R (fun i => cut.removed (S i)) =
        prob L.P (fun i => cut.removed (F.x i + F.y i)) :=
      (r.right (fun i => if cut.removed (x i + v i) then 1 else 0)).trans
        (h.right (fun i => if cut.removed (F.x i + F.y i) then 1 else 0))
    rw [sameS]
    apply mul_le_mul_of_nonneg_right _ (prob_nonneg _ _)
    have sameV : prob P (fun i => v i ≤ cut.cut) = prob L.P (fun i => F.y i ≤ cut.cut) :=
      h.right (fun i => if F.y i ≤ cut.cut then 1 else 0)
    rw [← sameV]
    refine (copy_square r _).trans (prob_mono ?_)
    intro i hi a
    exact (total i hi).mpr (by linarith only [a.1, a.2])
  have code : ent R W + cut.loss ≤ ent R C + (ent R J + ent R S) := by
    have read : Factors R W (key ⋈ₑ S) := by
      intro i hi j hj d
      have d₁ := Prod.mk.inj (Prod.mk.inj d).1
      exact decode i hi j hj (Prod.ext d₁.1 (Prod.ext d₁.2 (Prod.mk.inj d).2))
    have pay : ent R key ≤ ent R C + ent R J := sub R _ _
    linarith only [ent_le_of_factor read, pay, loss, miss]
  let d := fun i : (D.Ω × L.Ω) × (D.Ω × L.Ω) => u i.2
  let v' := fun i : (D.Ω × L.Ω) × (D.Ω × L.Ω) => e i.1 - c i.1
  have triangle : ent R C + G.S ≤ G.J + (D.S + I.S) := by
    have hu : ent R d = D.S := (r.entR u).trans (h.entL (fun i => D.a i - D.b i))
    have he : ent R v' = I.S := r.entL (fun i => e i - c i)
    rw [← hu, ← he]
    refine le_trans ?_ (add_le_add le_rfl (sub R d v'))
    apply shiftBound b z C (d ⋈ₑ v')
    · intro i hi j hj w
      have ic := (Prod.mk.inj (r.mem i hi).2.2).1
      have jc := (Prod.mk.inj (r.mem j hj).2.2).1
      simp only [pair, d, u, v', Prod.mk.injEq] at w
      unfold b z
      linarith only [ic, jc, w.1, w.2]
    · intro i _ j _ w
      simp only [C, U, pair, b, z, d, u, Prod.mk.injEq] at w ⊢
      exact ⟨⟨w.1.1, by linarith only [w.1.1, w.2.1]⟩, w.1⟩
  refine ⟨I, G, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Edge.cost, Edge.deficit] <;>
    linarith only [low, cond, eqT, ke, code, costC, shortC, costJ, costS, triangle, path, F.F.left,
        hz, F.mass]

/-- Charge the same triple through either of its two shared endpoints.
The path through the old endpoint is cheaper than the crossed edge. -/
theorem fork (F : Marked A B l m n q w) (D : Edge A Z) (hz : Z.H ≤ n)
    (cut : Cut F.F.D.P F.x F.y) :
    ∃ (I : Edge B Z) (G : Edge A B),
      I.cost n ≤ D.cost n + q ∧ G.cost n ≤ 2 * D.cost n + 2 * q ∧
      I.deficit n + G.deficit n + cut.loss ≤ D.deficit n + (n - 2 * l + w) + 2 * q + G.cost n ∧
      2 * G.deficit n + cut.loss ≤ D.deficit n + (n - 2 * l + w) + 2 * q + G.cost n := by
  obtain ⟨I, G, i, g, s, t, _⟩ := triangleFork F D hz cut
  exact ⟨I, G, i, g, s, t⟩

/-- Both outputs have the same distribution. The decoder knows the start
of the first one, but pays for the full displacement of the other. -/
theorem cross (F : Marked A B l m n q w) (D : Edge A B) :
    ∃ G : Edge A B, G.cost n ≤ 2 * D.cost n + 2 * q ∧
      2 * G.deficit n ≤ D.deficit n + (n - 2 * l + w) + 2 * q + G.cost n := by
  obtain ⟨_, G, _, c, _, d⟩ := fork F D F.F.right F.emptyCut
  exact ⟨G, c, by linarith only [d, F.emptyCut.pos]⟩

end KatzTao.Flow
