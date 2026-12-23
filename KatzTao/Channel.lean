module

public import KatzTao.Join

@[expose] public section
/-! The two entropies of a random edge. Both endpoints have entropy at
most n. The deficit measures missing joint entropy, and the cost measures
how much of the starting point the displacement reveals. -/
noncomputable section
open C3b
namespace KatzTao.Flow

structure Law where
  Ω : Type
  P : FinProb Ω
  x : Ω → ℝ

def Law.H (A : Law) := ent A.P A.x

structure Edge (A B : Law) where
  Ω : Type
  P : FinProb Ω
  a : Ω → ℝ
  b : Ω → ℝ
  fst : SameLaw P a A.P A.x
  snd : SameLaw P b B.P B.x

variable {A B C : Law} {n m l q : ℝ}

def Edge.J (D : Edge A B) := ent D.P (D.a ⋈ₑ D.b)
def Edge.S (D : Edge A B) := ent D.P (fun p => D.a p - D.b p)
def Edge.deficit (D : Edge A B) (n : ℝ) := 2*n-D.J
def Edge.cost (D : Edge A B) (n : ℝ) := n+D.S-D.J

lemma Edge.left (D : Edge A B) : ent D.P D.a = A.H := ent_eq_of_same_law D.fst
lemma Edge.right (D : Edge A B) : ent D.P D.b = B.H := ent_eq_of_same_law D.snd
lemma Edge.free (D : Edge A B) (ha : A.H ≤ n) (hb : B.H ≤ n) : 0 ≤ D.deficit n := by
  have h : D.J ≤ ent D.P D.a + ent D.P D.b := sub _ _ _
  rw [D.left,D.right] at h
  unfold deficit
  linarith

structure Bridge (A B : Law) (l m n q : ℝ) where
  D : Edge A B
  left : A.H ≤ n
  right : B.H ≤ n
  seed : n + m - q ≤ D.J
  short : D.S ≤ m
  mid : ent D.P (fun p => D.a p + D.b p) = l

def Bridge.flip (F : Bridge A B l m n q) : Bridge B A l m n q where
  D := ⟨F.D.Ω,F.D.P,F.D.b,F.D.a,F.D.snd,F.D.fst⟩
  left := F.right
  right := F.left
  seed := F.seed.trans (ent_le_of_factor (by
    intro x _ y _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
  short := (ent_le_of_factor (by
    intro x _ y _ h
    change F.D.b x - F.D.a x = F.D.b y - F.D.a y
    change F.D.a x - F.D.b x = F.D.a y - F.D.b y at h
    linarith only [h])).trans F.short
  mid := by simpa only [add_comm] using F.mid

structure Marked (A B : Law) (l m n q w : ℝ) where
  F : Bridge A B l m n q
  x : F.D.Ω → ℝ
  y : F.D.Ω → ℝ
  step : ∀ p ∈ F.D.P.supp, F.D.b p = F.D.a p - 2*y p
  diff : ∀ p ∈ F.D.P.supp, ∀ r ∈ F.D.P.supp,
    x p - y p = x r - y r → x p = x r ∧ y p = y r
  size : ent F.D.P (x ⋈ₑ y) = l
  tests : ent F.D.P x + ent F.D.P (fun p => x p + y p) ≤ w
  mass : n + l - q ≤ ent F.D.P (F.D.a ⋈ₑ x ⋈ₑ y)

lemma same {Ω Λ : Type} {P : FinProb Ω} {Q : FinProb Λ} {x : Ω → ℝ} {y : Λ → ℝ}
    (h : SameLaw P x A.P A.x) (g : SameLaw Q y A.P A.x) : SameLaw P x Q y :=
  fun t => (h t).trans (g t).symm

lemma shiftBound {Ω α β : Type} {P : FinProb Ω} (X Y : Ω → ℝ) (T : Ω → α) (K : Ω → β)
    (a : Factors P (fun p => X p - Y p) K)
    (b : Factors P T ((X ⋈ₑ Y) ⋈ₑ K)) :
    ent P T + ent P (fun p => X p - Y p) ≤ ent P (X ⋈ₑ Y) + ent P K := by
  apply shared _ a b
  intro x _ y _ h
  simp only [pair, Prod.mk.injEq] at h
  exact congrArg₂ (· - ·) h.1 h.2

end KatzTao.Flow
