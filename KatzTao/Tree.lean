module

public import KatzTao.Cross
public import KatzTao.Transport
public import KatzTao.Closure

/-! Iterating the two outputs. -/

@[expose] public section

noncomputable section
open C3b
namespace KatzTao.Flow

variable {A B C D : Law} {l m n q w : ℝ}

/-- Interchange the two marks and reverse the bridge. -/
def Marked.reverse (F : Marked A B l m n q w) : Marked B A l m n q w where
  F := F.F.flip
  x i := -F.x i
  y i := -F.y i
  step := by
    intro i hi
    change F.F.D.a i = F.F.D.b i - 2 * (-F.y i)
    linarith only [F.step i hi]
  diff := by
    intro i hi j hj h
    obtain ⟨hx, hy⟩ := F.diff i hi j hj (by linarith only [h])
    exact ⟨congrArg Neg.neg hx, congrArg Neg.neg hy⟩
  size := by
    refine Eq.trans ?_ F.size
    exact ent_eq_of_equiv fun i _ j _ => by simp [pair]
  tests := by
    refine le_trans (add_le_add (ent_le_of_factor ?_) (ent_le_of_factor ?_)) F.tests
    · intro i _ j _ h
      exact congrArg Neg.neg h
    · intro i _ j _ h
      change F.x i + F.y i = F.x j + F.y j at h
      dsimp only
      linarith only [h]
  mass := by
    refine F.mass.trans (ent_le_of_factor ?_)
    intro i hi j hj e
    change (F.F.D.b i, -F.x i, -F.y i) = (F.F.D.b j, -F.x j, -F.y j) at e
    simp only [Prod.mk.injEq, neg_inj] at e
    exact Prod.ext (by linarith only [e.1, e.2.2, F.step i hi, F.step j hj]) (Prod.ext e.2.1 e.2.2)

/-- The same joint law with the two observations interchanged. -/
def Edge.reverse (U : Edge A B) : Edge B A := ⟨_, U.P, U.b, U.a, U.snd, U.fst⟩

lemma Edge.reversed (U : Edge A B) (n : ℝ) :
    U.reverse.cost n = U.cost n ∧ U.reverse.deficit n = U.deficit n := by
  have j : U.reverse.J = U.J := ent_eq_of_equiv fun i _ k _ => by
    simp [reverse, pair, and_comm]
  have s : U.reverse.S = U.S := ent_eq_of_equiv fun i _ k _ => by
    simp only [reverse]
    constructor <;> intro h <;> linarith only [h]
  simp [Edge.cost, Edge.deficit, j, s]

/-- Retain the short output. The other output has nonnegative deficit. -/
private theorem first (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hb : B.H ≤ n) (hc : C.H ≤ n) :
    ∃ I : Edge B C, I.cost n ≤ U.cost n + V.cost n ∧
      I.deficit n + (l - n) ≤
        U.deficit n + V.deficit n + 3 * U.cost n + 2 * V.cost n + q := by
  obtain ⟨I, J, hi, hj, h⟩ := transport F U V hc
  exact ⟨I, hi, by linarith only [h, hj, J.free hb F.right]⟩

private theorem finish (F : Bridge A D l m n q) (U : Edge A B) (V : Edge A C)
    (hb : B.H ≤ n) (hc : C.H ≤ n) :
    l - n ≤ U.deficit n + V.deficit n + 3 * U.cost n + 2 * V.cost n + q := by
  obtain ⟨I, _, h⟩ := first F U V hb hc
  linarith only [h, I.free hb hc]

set_option maxHeartbeats 1500000

/-- The new numerical seed inequality, expressed using actual couplings. -/
theorem seed_split (F : Marked A B l m n q (m + m)) (hq : q = n + m + m - 2 * l) :
    ∃ (I : Edge B B) (G : Edge A B), I.cost n ≤ 2 * q ∧ G.cost n ≤ 4 * q ∧
      I.deficit n + G.deficit n ≤ n - m + 8 * q := by
  obtain ⟨I, G, a, b, d, _⟩ := fork F F.F.D F.F.right F.emptyCut
  have c : F.F.D.cost n ≤ q := by
    unfold Edge.cost
    linarith only [F.F.seed, F.F.short]
  have e : F.F.D.deficit n ≤ n - m + q := by
    unfold Edge.deficit
    linarith only [F.F.seed]
  exact ⟨I, G, by linarith only [a, c], by linarith only [b, c],
    by linarith only [d, b, c, hq, e, F.emptyCut.pos]⟩

/-- Subscripts in the proof give cost bounds in units of q. Both orders
of the original graph can supply a deletion at every use of their marks. -/
theorem tree {x y s t : ℝ} (F : Marked A B l y n q (x + s))
    (hn : n = 2 * x + y + s + t - 2 * l) (hq : q = n + y + s - 2 * l)
    (K : Cut F.F.D.P F.x F.y)
    (L : Cut F.reverse.F.D.P F.reverse.x F.reverse.y) :
    3001 * l + 8 * K.loss + 6 * L.loss ≤ 1522 * x + 1479 * y + 1495 * s + 754 * t := by
  have ha := F.F.left
  have hb := F.F.right
  have start : F.F.D.cost n ≤ q ∧ F.F.D.deficit n ≤ n - y + q := by
    simp only [Edge.cost, Edge.deficit]
    constructor <;> linarith only [F.F.seed, F.F.short]
  obtain ⟨i₂, g₄, a₂, b₄, h₁, _⟩ := fork F F.F.D hb K
  obtain ⟨i₃, g₆, a₃, b₆, h₂, _⟩ := fork F.reverse i₂ hb L
  obtain ⟨i₄, g₈, a₄, b₈, h₃, _⟩ := fork F i₃ hb K
  obtain ⟨i₅, g₁₀, a₅, b₁₀, h₄, _⟩ := fork F g₄ hb K
  obtain ⟨i₅', g₁₀', a₅', b₁₀', h₄', _⟩ := fork F.reverse i₄ hb L
  obtain ⟨i₆, g₁₂, a₆, b₁₂, h₅, _⟩ := fork F.reverse i₅ hb L
  obtain ⟨i₆', g₁₂', a₆', b₁₂', h₅', _⟩ := fork F i₅' hb K
  have leaves : g₆.deficit n + g₈.deficit n + g₁₀.deficit n + g₁₀'.deficit n +
      i₆.deficit n + i₆'.deficit n + g₁₂.deficit n + g₁₂'.deficit n +
      4 * K.loss + 3 * L.loss ≤ n - y + 84 * q + 7 * (x - y) := by
    linarith only [hq, start.1, start.2, a₂, b₄, h₁, a₃, b₆, h₂, a₄, b₈, h₃, a₅, b₁₀, h₄,
      a₅', b₁₀', h₄', b₁₂, h₅, b₁₂', h₅']
  obtain ⟨u, cu, du⟩ := first F.F.flip g₆ g₆ ha ha
  obtain ⟨v, cv, dv⟩ := first F.F.flip g₈.reverse g₈.reverse ha ha
  obtain ⟨z, cz, dz⟩ := first F.F i₆ g₁₀ hb hb
  obtain ⟨r, cr, dr⟩ := first F.F.flip i₆' g₁₀' hb ha
  have one := finish F.F u v ha ha
  have two := finish F.F.flip g₁₂ z ha hb
  have three := finish F.F.flip g₁₂'.reverse r ha ha
  have tail : 11 * (l - n) ≤ 2 * (g₆.deficit n + g₈.deficit n + g₁₀.deficit n +
      g₁₀'.deficit n + i₆.deficit n + i₆'.deficit n + g₁₂.deficit n +
      g₁₂'.deficit n) + 573 * q := by
    linarith only [one, two, three, du, dv, dz, dr, cu, cv, cz, cr, (g₈.reversed n).1,
      (g₈.reversed n).2, (g₁₂'.reversed n).1, (g₁₂'.reversed n).2, start.1,
      a₂, b₄, a₃, b₆, a₄, b₈, a₅, b₁₀, a₅', b₁₀', a₆, b₁₂, a₆', b₁₂']
  linarith only [hn, hq, leaves, tail]

/-- Subscripts in the proof give cost bounds in units of q. Both orders
of the original graph can supply a deletion at every use of their marks. -/
theorem triangleTree {x y s t : ℝ} (F : Marked A B l y n q (x + s))
    (hn : n = 2 * x + y + s + t - 2 * l) (hq : q = n + y + s - 2 * l)
    (K : Cut F.F.D.P F.x F.y)
    (L : Cut F.reverse.F.D.P F.reverse.x F.reverse.y) :
    2945 * l + 8 * K.loss + 6 * L.loss ≤ 1494 * x + 1451 * y + 1467 * s + 740 * t := by
  have ha := F.F.left
  have hb := F.F.right
  have start : F.F.D.cost n ≤ q ∧ F.F.D.deficit n ≤ n - y + q := by
    simp only [Edge.cost, Edge.deficit]
    constructor <;> linarith only [F.F.seed, F.F.short]
  obtain ⟨i₂, g₄, a₂, b₄, _, _, h₁⟩ := triangleFork F F.F.D hb K
  obtain ⟨i₃, g₆, a₃, b₆, _, _, h₂⟩ := triangleFork F.reverse i₂ hb L
  obtain ⟨i₄, g₈, a₄, b₈, _, _, h₃⟩ := triangleFork F i₃ hb K
  obtain ⟨i₅, g₁₀, a₅, b₁₀, _, _, h₄⟩ := triangleFork F g₄ hb K
  obtain ⟨i₅', g₁₀', a₅', b₁₀', _, _, h₄'⟩ := triangleFork F.reverse i₄ hb L
  obtain ⟨i₆, g₁₂, a₆, b₁₂, _, _, h₅⟩ := triangleFork F.reverse i₅ hb L
  obtain ⟨i₆', g₁₂', a₆', b₁₂', _, _, h₅'⟩ := triangleFork F i₅' hb K
  have leaves : g₆.deficit n + g₈.deficit n + g₁₀.deficit n + g₁₀'.deficit n +
      i₆.deficit n + i₆'.deficit n + g₁₂.deficit n + g₁₂'.deficit n +
      4 * K.loss + 3 * L.loss ≤ n - y + 77 * q + 7 * (x - y) := by
    linarith only [hq, start.1, start.2, a₂, b₄, h₁, a₃, b₆, h₂, a₄, b₈, h₃, a₅, b₁₀, h₄,
      a₅', b₁₀', h₄', a₆, h₅, a₆', h₅']
  obtain ⟨u, cu, du⟩ := first F.F.flip g₆ g₆ ha ha
  obtain ⟨v, cv, dv⟩ := first F.F.flip g₈.reverse g₈.reverse ha ha
  obtain ⟨z, cz, dz⟩ := first F.F i₆ g₁₀ hb hb
  obtain ⟨r, cr, dr⟩ := first F.F.flip i₆' g₁₀' hb ha
  have one := finish F.F u v ha ha
  have two := finish F.F.flip g₁₂ z ha hb
  have three := finish F.F.flip g₁₂'.reverse r ha ha
  have tail : 11 * (l - n) ≤ 2 * (g₆.deficit n + g₈.deficit n + g₁₀.deficit n +
      g₁₀'.deficit n + i₆.deficit n + i₆'.deficit n + g₁₂.deficit n +
      g₁₂'.deficit n) + 573 * q := by
    linarith only [one, two, three, du, dv, dz, dr, cu, cv, cz, cr, (g₈.reversed n).1,
      (g₈.reversed n).2, (g₁₂'.reversed n).1, (g₁₂'.reversed n).2, start.1,
      a₂, b₄, a₃, b₆, a₄, b₈, a₅, b₁₀, a₅', b₁₀', a₆, b₁₂, a₆', b₁₂']
  linarith only [hn, hq, leaves, tail]

end KatzTao.Flow

namespace KatzTao.Barrier

/-- Just the first application to the seed, with the deletion term dropped. -/
def Split (m n q : ℝ) (R : ℝ → ℝ → Prop) : Prop :=
  ∃ a d b e, R a d ∧ R b e ∧ a ≤ 2 * q ∧ b ≤ 4 * q ∧ d + e ≤ n - m + 8 * q

theorem no_split : ¬ Split 851 1277 1 allowed := by
  rintro ⟨a, d, b, e, ha, hb, ca, cb, h⟩
  have da := ha.2.2.1
  have db := hb.2.2.1
  simp only [floorD, max_le_iff] at da db
  linarith only [da.2.2.1, db.2.2.1, ca, cb, h]

theorem independent :
    ¬ (∀ m l n q R z, Closure m l n q R z → Split m n q R) :=
  fun h => no_split (h _ _ _ _ _ _ full)

theorem beyond :
    ¬ (∀ m l n q R z, Closure m l n q R z → 3001 * l ≤ 5250 * m) :=
  fun h => by linarith only [h _ _ _ _ _ _ full]

end KatzTao.Barrier
