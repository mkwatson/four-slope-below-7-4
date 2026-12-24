module

public import KatzTao.Record.Entropy
public import Mathlib.Tactic.ClearExcept

/-! The seven-vertex conditional-copy coupling and its integer observations. -/

@[expose] public section

noncomputable section
namespace C3b
universe u

variable {Ω G α β γ : Type u} [AddCommGroup G]

/-- The difference determines the pair on the support of the law. -/
def DiffInj (P : FinProb Ω) (X Y : Ω → G) :=
  ∀ i ∈ P.supp, ∀ j ∈ P.supp, X i - Y i = X j - Y j → X i = X j ∧ Y i = Y j

/-- Four coordinates and the displacement of the first pair. -/
structure Point (G : Type u) where
  /-- First coordinate. -/
  a : G
  /-- Second coordinate. -/
  b : G
  /-- Third coordinate. -/
  c : G
  /-- Fourth coordinate. -/
  d : G
  /-- Displacement preserving the sum of the first two coordinates. -/
  t : G

/-- Entropy combination for conditional mutual information. -/
def CI (P : FinProb Ω) (f : Ω → α) (g : Ω → β) (z : Ω → γ) :=
  ent P f + ent P g - ent P z - ent P (fun i => (f i, g i)) = 0

lemma CI.lift {P : FinProb Ω} {f : Ω → α} {g : Ω → β} {z : Ω → γ} {δ : Type u}
    {w : Ω → δ} {R : FinProb (Ω × Ω)} (e : CI P f g z) (h : Copy P w R) :
    CI R (fun i => f i.1) (fun i => g i.1) (fun i => z i.1) := by
  unfold CI
  rw [h.entL f, h.entL g, h.entL z, h.entL (fun i => (f i, g i))]
  exact e

lemma Copy.toCI {P : FinProb Ω} {f : Ω → α} {g : Ω → β} {z : Ω → γ}
    {R : FinProb (Ω × Ω)} (h : Copy P z R) (hf : Factors P z f) (hg : Factors P z g) :
    CI R (fun i => f i.1) (fun i => g i.2) (fun i => z i.1) := by
  unfold CI
  rw [h.entL f, h.entR g, h.entL z]
  exact h.ci hf hg

namespace Point

/-- Sum of the first two coordinates. -/
def sum (p : Point G) := p.a + p.b

/-- First coordinate after adding the displacement. -/
def u' (p : Point G) := p.a + p.t

/-- Second coordinate after subtracting the displacement. -/
def v' (p : Point G) := p.b - p.t

/-- Exchange the two descriptions of the first pair. -/
def page (p : Point G) : Point G := ⟨p.u', p.v', p.c, p.d, -p.t⟩

/-- Forget the displacement and keep the four coordinates. -/
def four (p : Point G) := (p.a, p.b, p.c, p.d)

/-- Interchange the first and fourth coordinates. -/
def ad (p : Point G) := (p.d, p.b, p.c, p.a)

/-- Interchange the second and third coordinates. -/
def bc (p : Point G) := (p.a, p.c, p.b, p.d)

end Point

/-- The projection and recovery hypotheses of the seven-form argument. -/
structure Q7 (P : FinProb Ω) (q : Ω → Point G) : Prop where
  ci₁ : CI P (fun i => ((q i).a, (q i).b)) (fun i => ((q i).a, (q i).c)) (fun i => (q i).a)
  ci₂ : CI P (fun i => ((q i).a, (q i).b, (q i).c)) (fun i => ((q i).b, (q i).c, (q i).d))
    (fun i => ((q i).b, (q i).c))
  ci₃ : CI P (fun i => (q i).four) (fun i => ((q i).u', (q i).v', (q i).c, (q i).d))
    (fun i => ((q i).sum, (q i).c, (q i).d))
  lawT : SameLaw P (fun i => (q i).page) P q
  lawAD : SameLaw P (fun i => (q i).ad) P (fun i => (q i).four)
  lawBC : SameLaw P (fun i => (q i).bc) P (fun i => (q i).four)
  v₀ : DiffInj P (fun i => (q i).a) (fun i => (q i).b)
  v₁ : DiffInj P (fun i => (q i).a) (fun i => (q i).c)
  v₂ : DiffInj P (fun i => (q i).d) (fun i => (q i).b)
  v₃ : DiffInj P (fun i => (q i).d) (fun i => (q i).c)
  v₄ : DiffInj P (fun i => (q i).u') (fun i => (q i).v')
  v₅ : DiffInj P (fun i => (q i).u') (fun i => (q i).c)
  v₆ : DiffInj P (fun i => (q i).d) (fun i => (q i).v')

/-- Two pairs of outcomes of the original law. -/
abbrev Twice (Ω : Type u) := (Ω × Ω) × (Ω × Ω)

lemma exists_Q7ABC (P : FinProb Ω) (X Y : Ω → G) (hi : DiffInj P X Y) :
    ∃ (R : FinProb (Twice Ω × Twice Ω)) (q : Twice Ω × Twice Ω → Point G),
      Q7 R q ∧ SameLaw R (fun i => ((q i).a, (q i).b)) P (fun i => (X i, Y i)) ∧
        ∃ T, Copy P X T ∧ SameLaw R (fun i => ((q i).a, (q i).b, (q i).c)) T
          (fun p => (X p.1, Y p.1, Y p.2)) := by
  obtain ⟨P₁, h₁⟩ := exists_cond_copy P X
  let Z (i : Ω × Ω) := (Y i.1, Y i.2)
  obtain ⟨P₂, h₂⟩ := exists_cond_copy P₁ Z
  let F (i : Ω × Ω) := (X i.1, Y i.1, Y i.2)
  let J (i : Ω × Ω) := (Y i.1, Y i.2, X i.1)
  let W (i : Twice Ω) := (X i.1.1 + Y i.1.1, Y i.1.2, X i.2.1)
  let L (i : Twice Ω) := (X i.1.1, Y i.1.1, Y i.1.2, X i.2.1)
  obtain ⟨R, h₃⟩ := exists_cond_copy P₂ W
  let q (i : Twice Ω × Twice Ω) : Point G := ⟨X i.1.1.1, Y i.1.1.1, Y i.1.1.2, X i.1.2.1,
    X i.2.1.1 - X i.1.1.1⟩
  have uv (i) (h : i ∈ R.supp) : (q i).u' = X i.2.1.1 ∧ (q i).v' = Y i.2.1.1 ∧
      (q i).c = Y i.2.1.2 ∧ (q i).d = X i.2.2.1 := by
    have e := (h₃.mem i h).2.2
    simp only [W, Prod.mk.injEq] at e
    refine ⟨by simp [q, Point.u'], ?_, e.2.1.symm, e.2.2.symm⟩
    dsimp [q, Point.v']
    calc
      _ = X i.1.1.1 + Y i.1.1.1 - X i.2.1.1 := by abel
      _ = _ := by rw [← e.1]; abel
  have v0 : DiffInj P₂ (fun i => X i.1.1) (fun i => Y i.1.1) :=
    fun i a j b => hi _ (h₁.mem _ (h₂.mem i a).1).1 _ (h₁.mem _ (h₂.mem j b).1).1
  have v1 : DiffInj P₂ (fun i => X i.1.1) (fun i => Y i.1.2) := by
    intro i a j b
    obtain ⟨_, u, e⟩ := h₁.mem _ (h₂.mem i a).1
    obtain ⟨_, v, f⟩ := h₁.mem _ (h₂.mem j b).1
    dsimp only
    rw [← e, ← f]; exact hi _ u _ v
  have v2 : DiffInj P₂ (fun i => X i.2.1) (fun i => Y i.1.1) := by
    intro i a j b
    obtain ⟨_, u, e⟩ := h₂.mem i a
    obtain ⟨_, v, f⟩ := h₂.mem j b
    dsimp only
    rw [← show Y i.2.1 = Y i.1.1 from congrArg Prod.fst e,
      ← show Y j.2.1 = Y j.1.1 from congrArg Prod.fst f]
    exact hi _ (h₁.mem _ u).1 _ (h₁.mem _ v).1
  have v3 : DiffInj P₂ (fun i => X i.2.1) (fun i => Y i.1.2) := by
    intro i a j b
    obtain ⟨_, u, e⟩ := h₂.mem i a
    obtain ⟨_, v, f⟩ := h₂.mem j b
    dsimp only
    rw [← show Y i.2.2 = Y i.1.2 from congrArg Prod.snd e,
      ← show Y j.2.2 = Y j.1.2 from congrArg Prod.snd f,
      ← (h₁.mem _ u).2.2, ← (h₁.mem _ v).2.2]
    exact hi _ (h₁.mem _ u).2.1 _ (h₁.mem _ v).2.1
  refine ⟨R, q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, P₁, h₁, ?_⟩
  · have t := h₁.toCI (f := fun i => (X i, Y i)) (g := fun i => (X i, Y i))
      (fun _ _ _ _ e => (Prod.mk.inj e).1) (fun _ _ _ _ e => (Prod.mk.inj e).1)
    have t' : CI P₁ (fun i => (X i.1, Y i.1)) (fun i => (X i.1, Y i.2)) (fun i => X i.1) := by
      unfold CI at *
      have eg (i) (h : i ∈ P₁.supp) := (h₁.mem i h).2.2
      have a : ent P₁ (fun i => (X i.1, Y i.2)) = ent P₁ (fun i => (X i.2, Y i.2)) :=
        ent_eq_of_equiv fun i u j v => by rw [eg i u, eg j v]
      have b : ent P₁ (fun i => ((X i.1, Y i.1), X i.1, Y i.2)) =
          ent P₁ (fun i => ((X i.1, Y i.1), X i.2, Y i.2)) :=
        ent_eq_of_equiv fun i u j v => by rw [eg i u, eg j v]
      rw [a, b]; exact t
    exact (t'.lift h₂).lift h₃
  · have t := h₂.toCI (f := F) (g := J)
      (by intro x _ y _ e; exact (Prod.mk.inj e).2)
      (by intro x _ y _ e; simp only [J, Z, Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.1⟩)
    have eq (i) (a : i ∈ P₂.supp) : J i.2 = (Y i.1.1, Y i.1.2, X i.2.1) := by
      have e := (h₂.mem i a).2.2
      simp only [Z, Prod.mk.injEq] at e
      simp [J, e]
    have t' : CI P₂ (fun i => F i.1) (fun i => (Y i.1.1, Y i.1.2, X i.2.1)) (fun i => Z i.1) := by
      have a : ent P₂ (fun i => J i.2) = ent P₂ (fun i => (Y i.1.1, Y i.1.2, X i.2.1)) :=
        ent_eq_of_equiv fun i u j v => by rw [eq i u, eq j v]
      have b : ent P₂ (fun i => (F i.1, J i.2)) =
          ent P₂ (fun i => (F i.1, Y i.1.1, Y i.1.2, X i.2.1)) :=
        ent_eq_of_equiv fun i u j v => by rw [eq i u, eq j v]
      unfold CI at t; rw [a, b] at t; exact t
    exact t'.lift h₃
  · have f : Factors P₂ W L := by
      intro x _ y _ e; simp only [W, L, Prod.mk.injEq] at e ⊢; simp [e]
    have t := h₃.toCI f f
    let l i := ((q i).u', (q i).v', (q i).c, (q i).d)
    have eq (i) (a : i ∈ R.supp) : l i = L i.2 := by simp [l, L, uv i a]
    have a : ent R (fun i => L i.2) = ent R l :=
      ent_eq_of_equiv fun i u j v => by rw [eq i u, eq j v]
    have b : ent R (fun i => (L i.1, L i.2)) = ent R (fun i => (L i.1, l i)) :=
      ent_eq_of_equiv fun i u j v => by rw [eq i u, eq j v]
    unfold CI at t; rw [a, b] at t; exact t
  · intro t
    refine Eq.trans ?_ (h₃.swap (fun i => t (q i)))
    apply R.avg_congr; intro i a
    unfold Point.page
    dsimp only
    rw [(uv i a).1, (uv i a).2.1, (uv i a).2.2.1, (uv i a).2.2.2]
    simp [q]
  · intro t
    refine Eq.trans ?_ ((h₃.left (fun i => t (L i.swap))).trans
      ((h₂.swap (fun i => t (L i))).trans (h₃.left (fun i => t (L i))).symm))
    apply R.avg_congr; intro i a
    have e := (h₂.mem _ (h₃.mem i a).1).2.2
    simp only [Z, Prod.mk.injEq] at e
    simp [q, L, Point.ad, e]
  · intro t
    have d := h₂.diag Prod.swap h₁.swap (by intro x y; simp [Z, and_comm])
    let s (i : Twice Ω) := (i.1.swap, i.2.swap)
    refine Eq.trans ?_ ((h₃.left (fun i => t (L (s i)))).trans
      ((d (fun i => t (L i))).trans (h₃.left (fun i => t (L i))).symm))
    apply R.avg_congr; intro i a
    obtain ⟨u, v, _⟩ := h₂.mem _ (h₃.mem i a).1
    simp [q, L, s, Point.bc, (h₁.mem _ u).2.2, (h₁.mem _ v).2.2]
  · exact fun i a j b => v0 i.1 (h₃.mem i a).1 j.1 (h₃.mem j b).1
  · exact fun i a j b => v1 i.1 (h₃.mem i a).1 j.1 (h₃.mem j b).1
  · exact fun i a j b => v2 i.1 (h₃.mem i a).1 j.1 (h₃.mem j b).1
  · exact fun i a j b => v3 i.1 (h₃.mem i a).1 j.1 (h₃.mem j b).1
  · intro i a j b; simp only [uv i a, uv j b]
    exact v0 i.2 (h₃.mem i a).2.1 j.2 (h₃.mem j b).2.1
  · intro i a j b; simp only [uv i a, uv j b]
    exact v1 i.2 (h₃.mem i a).2.1 j.2 (h₃.mem j b).2.1
  · intro i a j b; simp only [uv i a, uv j b]
    exact v2 i.2 (h₃.mem i a).2.1 j.2 (h₃.mem j b).2.1
  · intro t
    exact (h₃.left (fun i => t (X i.1.1, Y i.1.1))).trans
      ((h₂.left (fun i => t (X i.1, Y i.1))).trans (h₁.left (fun i => t (X i, Y i))))
  · intro t
    exact (h₃.left (fun i => t (X i.1.1, Y i.1.1, Y i.1.2))).trans
      (h₂.left (fun i => t (X i.1, Y i.1, Y i.2)))

lemma exists_Q7A (P : FinProb Ω) (X Y : Ω → G) (hi : DiffInj P X Y) :
    ∃ (R : FinProb (Twice Ω × Twice Ω)) (q : Twice Ω × Twice Ω → Point G),
      Q7 R q ∧ SameLaw R (fun i => ((q i).a, (q i).b)) P (fun i => (X i, Y i)) ∧
        ∃ T, Copy P X T ∧ SameLaw R (fun i => ((q i).b, (q i).c)) T (fun p => (Y p.1, Y p.2)) := by
  obtain ⟨R, q, H, law, T, ht, abc⟩ := exists_Q7ABC P X Y hi
  exact ⟨R, q, H, law, T, ht, abc.map Prod.snd⟩

/-! A matrix row may use only integer coefficients: no saturation, including by 2. -/

/-- Coefficients of an integer linear form in five variables. -/
abbrev Form := ℤ × ℤ × ℤ × ℤ × ℤ

/-- A list of integer linear forms. -/
abbrev Flat := List Form

/-- Evaluate a linear form on a point. -/
def eval (p : Point G) (r : Form) := r.1 • p.a + r.2.1 • p.b + r.2.2.1 • p.c +
    r.2.2.2.1 • p.d + r.2.2.2.2 • p.t

/-- Joint observation given by a list of forms. -/
def obs (q : Ω → Point G) (x : Flat) (i : Ω) := x.map (eval (q i))

/-- Entropy of the joint observation attached to a list of forms. -/
def hFlat (P : FinProb Ω) (q : Ω → Point G) (x : Flat) := ent P (obs q x)

variable {P : FinProb Ω} {q : Ω → Point G}
lemma obs_append (x y : Flat) (i j : Ω) :
    obs q (x ++ y) i = obs q (x ++ y) j ↔ obs q x i = obs q x j ∧ obs q y i = obs q y j := by
  simp only [obs, List.map_append]
  constructor
  · intro e
    exact ⟨List.append_inj_left e (by simp), List.append_inj_right e (by simp)⟩
  rintro ⟨a, b⟩; rw [a, b]

/-- Linear combination of forms with the given integer coefficients. -/
def mix : List ℤ → Flat → Form
  | k :: s, r :: x => k • r + mix s x
  | _, _ => 0

/-- Apply the coefficient matrix row by row to a list of forms. -/
def mat (m : List (List ℤ)) (x : Flat) := m.map fun r => mix r x

private lemma mix_eq {p p' : Point G} (s : List ℤ) (x : Flat)
    (h : x.map (eval p) = x.map (eval p')) : eval p (mix s x) = eval p' (mix s x) := by
  induction s generalizing x with
  | nil => simp [eval, mix]
  | cons k s ih =>
    cases x with
    | nil => simp [eval, mix]
    | cons r x =>
      have e (a : Point G) : eval a (mix (k :: s) (r :: x)) =
          k • eval a r + eval a (mix s x) := by
        simp [mix, eval, add_smul, smul_add, mul_smul]
        abel
      simp only [List.map_cons, List.cons.injEq] at h
      rw [e, e, h.1, ih x h.2]

/-- Certificate of functional determination from an integer matrix. -/
def Deriv (P : FinProb Ω) (q : Ω → Point G) (x y : Flat) := Factors P (obs q y) (obs q x)

lemma span {x y : Flat} (m : List (List ℤ)) (h : mat m x = y) : Deriv P q x y := by
  subst y
  intro i _ j _ e
  simp only [obs, mat, List.map_map]
  apply List.map_congr_left
  exact fun r _ => mix_eq r x e

lemma Deriv.trans {x y z : Flat} (h : Deriv P q x y) (g : Deriv P q y z) : Deriv P q x z :=
  fun i a j b e => g i a j b (h i a j b e)

lemma H_span {x y : Flat} (h : Deriv P q x y) (g : Deriv P q y x) :
    hFlat P q x = hFlat P q y := le_antisymm (ent_le_of_factor g) (ent_le_of_factor h)

namespace Forms

/-- First coordinate form. -/
def a : Form := (1, 0, 0, 0, 0)

/-- Second coordinate form. -/
def b : Form := (0, 1, 0, 0, 0)

/-- Third coordinate form. -/
def c : Form := (0, 0, 1, 0, 0)

/-- Fourth coordinate form. -/
def d : Form := (0, 0, 0, 1, 0)

/-- First coordinate after adding the displacement. -/
def u' : Form := (1, 0, 0, 0, 1)

/-- Second coordinate after subtracting the displacement. -/
def v' : Form := (0, 1, 0, 0, -1)

/-- Sum of the first two coordinate forms. -/
def s : Form := (1, 1, 0, 0, 0)

/-- First form selected by a row of the certificate. -/
def vx : ℕ → Form | 2 | 3 | 6 => d | 4 | 5 => u' | _ => a

/-- Second form selected by a row of the certificate. -/
def vy : ℕ → Form | 1 | 3 | 5 => c | 4 | 6 => v' | _ => b

lemma vertex (H : Q7 P q) (n : ℕ) :
    DiffInj P (fun i => eval (q i) (vx n)) (fun i => eval (q i) (vy n)) := by
  match n with
  | 0 => simpa [eval, vx, vy, a, b] using H.v₀
  | 1 => simpa [eval, vx, vy, a, c] using H.v₁
  | 2 => simpa [eval, vx, vy, d, b] using H.v₂
  | 3 => simpa [eval, vx, vy, d, c] using H.v₃
  | 4 => simpa [eval, vx, vy, u', v', Point.u', Point.v', sub_eq_add_neg] using H.v₄
  | 5 => simpa [eval, vx, vy, u', c, Point.u'] using H.v₅
  | 6 => simpa [eval, vx, vy, d, v', Point.v', sub_eq_add_neg] using H.v₆
  | _ + 7 => simpa [eval, vx, vy, a, b] using H.v₀

lemma augment (H : Q7 P q) {x : Flat} (n : ℕ) (w : List ℤ)
    (e : mix w x = vx n - vy n) : Deriv P q x (vx n :: x) := by
  intro i hi j hj h
  have hh := mix_eq (p := q i) (p' := q j) w x h
  have hs (p : Point G) (r s : Form) : eval p (r - s) = eval p r - eval p s := by
    simp [eval, sub_smul]; abel
  rw [e, hs, hs] at hh
  exact congrArg₂ List.cons (vertex H n i hi j hj hh).1 h

/-- Exchange the two descriptions of the first pair. -/
def page (r : Form) : Form := (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.1 - r.2.1 - r.2.2.2.2)

/-- Interchange the first and fourth coordinates. -/
def ad (r : Form) : Form := (r.2.2.2.1, r.2.1, r.2.2.1, r.1, 0)

/-- Interchange the second and third coordinates. -/
def bc (r : Form) : Form := (r.1, r.2.2.1, r.2.1, r.2.2.2.1, 0)

theorem orbitT (H : Q7 P q) (x : Flat) : hFlat P q x = hFlat P q (x.map page) := by
  refine (ent_eq_of_same_law (H.lawT.map (fun p => x.map (eval p)))).symm.trans ?_
  congr 1
  funext i
  simp only [obs, List.map_map]
  apply List.map_congr_left
  intro r _
  simp [eval, Point.page, Point.u', Point.v', page, smul_add, smul_sub, sub_smul]; abel

private def embed (v : G × G × G × G) : Point G := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, 0⟩

private theorem orbitFour (x : Flat) (hx : x.all (fun r => r.2.2.2.2 == 0) = true)
    (f : Point G → G × G × G × G) (m : Form → Form)
    (hl : SameLaw P (fun i => f (q i)) P (fun i => (q i).four))
    (hm : ∀ p r, eval (embed (f p)) r = eval p (m r)) :
    hFlat P q x = hFlat P q (x.map m) := by
  have e : obs q x = fun i => x.map (eval (embed (q i).four)) := by
    funext i
    apply List.map_congr_left
    intro r hr
    have hz : r.2.2.2.2 = 0 := by simpa using List.all_eq_true.mp hx r hr
    simp [Point.four, eval, embed, hz]
  unfold hFlat
  rw [e]
  refine (ent_eq_of_same_law (hl.map (fun p => x.map (eval (embed p))))).symm.trans ?_
  congr 1
  funext i
  simp only [obs, List.map_map]
  exact List.map_congr_left fun r _ => hm _ _

theorem orbitAD (H : Q7 P q) (x : Flat) (hx : x.all (fun r => r.2.2.2.2 == 0) = true) :
    hFlat P q x = hFlat P q (x.map ad) := by
  apply orbitFour x hx Point.ad ad H.lawAD
  intro p r; simp [eval, ad, Point.ad, embed]; abel

theorem orbitBC (H : Q7 P q) (x : Flat) (hx : x.all (fun r => r.2.2.2.2 == 0) = true) :
    hFlat P q x = hFlat P q (x.map bc) := by
  apply orbitFour x hx Point.bc bc H.lawBC
  intro p r; simp [eval, bc, Point.bc, embed]; abel

end Forms
end C3b
