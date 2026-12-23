module

public import KatzTao.Channel

@[expose] public section
/-! Cross two links, charging the first output conditionally on its start. -/
noncomputable section
open C3b
namespace KatzTao.Flow

variable {A B : Law} {l m n q w : ℝ}

set_option maxHeartbeats 500000

/-- Both outputs have the same distribution. The decoder knows the start
of the first one, but pays for the full displacement of the other. -/
theorem cross (F : Marked A B l m n q w) (D : Edge A B) :
    ∃ G : Edge A B, G.cost n ≤ 2*D.cost n + 2*q ∧
      2*G.deficit n ≤ D.deficit n + (n-2*l+w) + 2*q + G.cost n := by
  let L := F.F.D
  obtain ⟨P,h⟩ := glue (same D.fst L.fst)
  let a (p : D.Ω × L.Ω) := D.a p.1
  let c (p : D.Ω × L.Ω) := D.b p.1
  let x (p : D.Ω × L.Ω) := F.x p.2
  let v (p : D.Ω × L.Ω) := F.y p.2
  let e (p : D.Ω × L.Ω) := L.b p.2
  let U := a ⋈ₑ c
  let V := x ⋈ₑ v
  let T := U ⋈ₑ V
  have hc : ent P c = B.H := (h.entL D.b).trans D.right
  have hx : ent P x = ent L.P F.x := h.entR F.x
  have hv : ent P V = l := (h.entR (F.x ⋈ₑ F.y)).trans F.size
  have hs : ent P (fun p => x p + v p) = ent L.P (fun p => F.x p+F.y p) :=
    h.entR (fun p => F.x p + F.y p)
  have step (p) (hp : p ∈ P.supp) : e p = a p - 2*v p :=
    (F.step _ (h.mem p hp).2.1).trans (congrArg (fun t => t-2*v p) (h.mem p hp).2.2)
  have eqT : D.J + ent L.P (L.a ⋈ₑ F.x ⋈ₑ F.y) - A.H - ent P T = 0 := by
    rw [← D.left]
    have ht := h.ci (f := D.a ⋈ₑ D.b) (g := L.a ⋈ₑ F.x ⋈ₑ F.y)
      (fun _ _ _ _ w => (Prod.mk.inj w).1) (fun _ _ _ _ w => (Prod.mk.inj w).1)
    have he : ent P (fun p => ((D.a p.1,D.b p.1),L.a p.2,F.x p.2,F.y p.2)) = ent P T := by
      apply ent_eq_of_equiv
      intro i hi j hj
      simp only [T,U,V,pair,a,c,x,v,(h.mem i hi).2.2,(h.mem j hj).2.2,Prod.mk.injEq]
      exact ⟨fun z => ⟨z.1,z.2.2⟩, fun z => ⟨z.1,z.1.1,z.2⟩⟩
    rw [← he]
    exact ht
  obtain ⟨R,r⟩ := exists_cond_copy P (c ⋈ₑ x)
  let W := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => (T p.1,T p.2)
  have low : 2*ent P T - (B.H + ent P x) ≤ ent R W := by
    have hf : Factors P (c ⋈ₑ x) T := by
      intro i _ j _ w
      simp only [T,U,V,pair,Prod.mk.injEq] at w
      exact Prod.ext w.1.2 w.2.1
    have hr : ent P T + ent P T - ent P (c ⋈ₑ x) - ent R W = 0 := r.ci hf hf
    linarith only [hr,sub P c x,hc]
  let b := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => a p.2
  let z := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => e p.1
  let G : Edge A B := ⟨_, R, b, z,
    chain (r.right.map a) (chain (h.left.map D.a) D.fst),
    chain (r.left.map e) (chain (h.right.map L.b) L.snd)⟩
  let u := fun p : D.Ω × L.Ω => a p - c p
  let K := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => ((u p.1,u p.2),V p.1,V p.2)
  have ke : ent R K ≤ 2*D.S + 2*l - ent P x := by
    have hvv : ent R (fun p => (V p.1,V p.2)) + ent R (fun p => x p.1) ≤
        ent R (fun p => V p.1) + ent R (fun p => V p.2) := by
      refine shared (fun _ _ _ _ w => (Prod.mk.inj w).1) ?_ (fun _ _ _ _ w => w)
      intro i hi j hj w
      exact ((Prod.mk.inj (r.mem i hi).2.2).2.symm.trans
        ((Prod.mk.inj w).1.trans (Prod.mk.inj (r.mem j hj).2.2).2))
    rw [r.entL x,r.entL V,r.entR V,hv] at hvv
    have hu := sub R (fun p => u p.1) (fun p => u p.2)
    rw [r.entL u,r.entR u,show ent P u = D.S from h.entL (fun p => D.a p-D.b p)] at hu
    have hk : ent R K ≤ ent R (fun p => (u p.1,u p.2)) + ent R (fun p => (V p.1,V p.2)) :=
      sub R _ _
    change ent R K ≤ ent R ((fun p => u p.1) ⋈ₑ (fun p => u p.2)) +
      ent R (fun p => (V p.1,V p.2)) at hk
    linarith only [hu,hk,hvv]
  have cond : ent R W + G.S ≤ G.J + ent R K := by
    apply shiftBound b z W K
    · intro i hi j hj w
      have ic := (Prod.mk.inj (r.mem i hi).2.2).1
      have jc := (Prod.mk.inj (r.mem j hj).2.2).1
      simp only [K,u,V,pair,Prod.mk.injEq] at w
      simp only [b,z,step _ (r.mem i hi).1,step _ (r.mem j hj).1]
      linarith only [ic,jc,w.1.1,w.1.2,w.2.1.2]
    · intro i hi j hj w
      have ic := (Prod.mk.inj (r.mem i hi).2.2).1
      have jc := (Prod.mk.inj (r.mem j hj).2.2).1
      simp only [K,b,z,u,pair,Prod.mk.injEq] at w
      simp only [W,T,U,pair,Prod.mk.injEq]
      exact ⟨⟨⟨by linarith only [ic,jc,w.1.1,w.2.1.1,w.2.1.2],
        by linarith only [ic,jc,w.1.1,w.2.1.2]⟩,w.2.2.1⟩,
        ⟨w.1.1,by linarith only [w.1.1,w.2.1.2]⟩,w.2.2.2⟩
  let C := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => (U p.2,b p,z p)
  let J := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => a p.1 - e p.2
  let S := fun p : (D.Ω × L.Ω) × (D.Ω × L.Ω) => x p.2 + v p.2
  have costC : ent R C + A.H ≤ D.J + G.J := by
    have hC : ent R C + ent R b ≤ ent R (fun p => U p.2) + ent R (b ⋈ₑ z) :=
      shared (fun _ _ _ _ w => (Prod.mk.inj w).1)
        (fun _ _ _ _ w => (Prod.mk.inj w).1) (fun _ _ _ _ w => w)
    rw [show ent R b = A.H from G.left,r.entR U,show ent P U = D.J from h.entL (D.a ⋈ₑ D.b)] at hC
    exact hC
  have costJ : ent R J = G.S := ent_eq_of_same_law
    (r.swap.map (fun p => b p - z p))
  have costS : ent P x + ent R S ≤ w := by
    rw [hx, show ent R S = ent L.P (fun p => F.x p+F.y p) from
      (r.entR (fun p => x p+v p)).trans hs]
    exact F.tests
  have decode : Factors R W (C ⋈ₑ J ⋈ₑ S) := by
    intro i hi j hj w
    have vi := r.mem i hi
    have vj := r.mem j hj
    obtain ⟨ic,ix⟩ := Prod.mk.inj vi.2.2
    obtain ⟨jc,jx⟩ := Prod.mk.inj vj.2.2
    simp only [C,J,S,U,b,z,pair,Prod.mk.injEq,step _ vi.1,step _ vi.2.1,
      step _ vj.1,step _ vj.2.1] at w
    have dd : x i.1 - v i.1 = x j.1 - v j.1 := by
      linarith only [ix,jx,w.1.2.1,w.1.2.2,w.2.1,w.2.2]
    have vv : x i.1 = x j.1 ∧ v i.1 = v j.1 :=
      F.diff _ (h.mem _ vi.1).2.1 _ (h.mem _ vj.1).2.1 dd
    simp only [W,T,U,V,pair,Prod.mk.injEq]
    exact ⟨⟨⟨by linarith only [w.1.2.2,vv.2],by linarith only [ic,jc,w.1.1.2]⟩,vv⟩,
      w.1.1,by linarith only [ix,jx,vv.1],by linarith only [ix,jx,vv.1,w.2.2]⟩
  have code : ent R W ≤ ent R C + (ent R J + ent R S) :=
    (ent_le_of_factor decode).trans ((sub R C _).trans (add_le_add le_rfl (sub R J S)))
  refine ⟨G,?_,?_⟩ <;> simp only [Edge.cost, Edge.deficit] <;>
    linarith only [low,cond,eqT,ke,code,costC,costJ,costS,F.F.left,F.F.right,F.mass]

end KatzTao.Flow
