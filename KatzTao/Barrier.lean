module

public import KatzTao.Core

/-! A semantic barrier. A state stores a cost and a deficit. No integrality
or graph realizability is imposed. A bound derived solely from the rules
must hold in every model of the rules, including the model constructed here. -/

@[expose] public section

noncomputable section
namespace KatzTao.Barrier

/-- A deliberately generous closure: reuse any output, either order, even
if an actual proof would have to check marginal compatibility. -/
structure Rules (m l : ℝ) (R : ℝ → ℝ → Prop) : Prop where
  pos : 0 ≤ m
  seed : ∃ a d, R a d ∧ a ≤ 7 * m - 4 * l ∧ d ≤ (5 * m - 2 * l) - m + (7 * m - 4 * l)
  stop : ∀ a d, R a d → 0 ≤ d
  cross : ∀ a d, R a d →
    ∃ t f, R t f ∧ t ≤ 2 * a + 2 * (7 * m - 4 * l) ∧ 2 * f ≤ d + 3 * (7 * m - 4 * l) + t
  pair : ∀ a d b e, R a d → R b e →
    ∃ i f j g, R i f ∧ R j g ∧ i ≤ a + b ∧ j ≤ 2 * a + 2 * b + (7 * m - 4 * l) ∧
      f + g + l - (5 * m - 2 * l) ≤ d + e + a + j

theorem bound {m l : ℝ} {R : ℝ → ℝ → Prop} (h : Rules m l R) :
    851 * l ≤ 1489 * m := by
  obtain ⟨a, d, s, h₁, h₂⟩ := h.seed
  obtain ⟨b, e, u, h₃, h₄⟩ := h.cross a d s
  obtain ⟨c, f, v, h₅, h₆⟩ := h.cross b e u
  obtain ⟨i, g, j, k, r, t, h₇, h₈, h₉⟩ := h.pair c f c f v v
  obtain ⟨x, y, z, w, p, q, _, h₁₀, h₁₁⟩ := h.pair i g j k r t
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h.stop x y p, h.stop z w q]

/-- Lower envelope of feasible deficits, written as a maximum of affine
minorants. Knots (0,1277), (1,427), (4,217), (10,115), (20,66),
(41,3), (61,0). -/
def floorD (a : ℝ) : ℝ :=
  max 0 (max (1277 - 850 * a) (max (497 - 70 * a) (max (285 - 17 * a)
    (max (164 - 49 * a / 10) (max (126 - 3 * a) ((183 - 3 * a) / 20))))))

/-- Admissible range for the cost and deficit in the scalar barrier. -/
def allowed (a d : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1277 ∧ floorD a ≤ d ∧ d ≤ 1277

lemma zero (a : ℝ) : 0 ≤ floorD a := le_max_left _ _

lemma decreasing {a b : ℝ} (h : a ≤ b) : floorD b ≤ floorD a := by
  unfold floorD
  gcongr

lemma upper {a : ℝ} (h : 0 ≤ a) : floorD a ≤ 1277 :=
  (decreasing h).trans (by norm_num [floorD])

lemma cap {a : ℝ} (h : 0 ≤ a) :
    allowed (min a 1277) (floorD a) := by
  refine ⟨le_min h (by norm_num), min_le_right _ _, ?_, upper h⟩
  rcases le_total a 1277 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact le_trans (show floorD 1277 ≤ 0 by norm_num [floorD]) (zero a)

set_option maxHeartbeats 4000000

lemma cLine {a d : ℝ} (ha : 0 ≤ a) (h : floorD a ≤ d) :
    2 * floorD (2 * a + 2) ≤ d + 3 + min (2 * a + 2) 1277 := by
  simp only [floorD, max_le_iff] at h
  rcases le_total (2 * a + 2) 1277 with ht | ht
  · rw [min_eq_left ht]
    suffices floorD (2 * a + 2) ≤ (d + 3 + (2 * a + 2)) / 2 by linarith
    simp only [floorD, max_le_iff]
    rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  · rw [min_eq_right ht]
    have z : floorD (2 * a + 2) ≤ 0 := (decreasing ht).trans (by norm_num [floorD])
    linarith only [z, h.1]

/-- The two-variable check holds on the entire quadrant. The proof checks
all 49 pairs of supporting lines, with no grid approximation. -/
lemma pLine {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : floorD a ≤ d) (k : floorD b ≤ e) :
    floorD (a + b) + floorD (2 * a + 2 * b + 1) + 212 ≤ d + e + a + min (2 * a + 2 * b + 1) 1277 :=
        by
  rcases le_total (2 * a + 2 * b + 1) 1277 with ht | ht
  · rw [min_eq_left ht]
    simp only [floorD, max_le_iff] at h k
    rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
    rcases k with ⟨k₀, k₁, k₂, k₃, k₄, k₅, k₆⟩
    simp only [floorD, max_add, max_le_iff, add_max]
    repeat' apply And.intro
    all_goals linarith
  · rw [min_eq_right ht]
    have z : floorD (2 * a + 2 * b + 1) ≤ 0 := (decreasing ht).trans (by norm_num [floorD])
    have y := (decreasing (show a ≤ a + b by linarith)).trans h
    linarith only [z, y, ha, (zero b).trans k]

theorem witness : Rules 851 1489 allowed where
  pos := by norm_num
  seed := ⟨1, 427, by norm_num [allowed, floorD]⟩
  stop := fun a _ h => (zero a).trans h.2.2.1
  cross := by
    intro a d h
    have ha := h.1
    refine ⟨_, _, cap (show 0 ≤ 2 * a + 2 by linarith), ?_, ?_⟩
    · linarith only [min_le_left (2 * a + 2) (1277 : ℝ)]
    · linarith only [cLine ha h.2.2.1]
  pair := by
    intro a d b e h k
    have ha := h.1
    have hb := k.1
    refine ⟨_, _, _, _, cap (show 0 ≤ a + b by linarith), cap (show 0 ≤
        2 * a + 2 * b + 1 by linarith),
      min_le_left _ _, ?_, ?_⟩
    · linarith only [min_le_left (2 * a + 2 * b + 1) (1277 : ℝ)]
    · linarith only [pLine ha hb h.2.2.1 k.2.2.1]

theorem optimal (r : ℝ) :
    (∀ (m l : ℝ) (R : ℝ → ℝ → Prop), Rules m l R → l ≤ r * m) ↔ 1489 / 851 ≤ r := by
  constructor
  · intro h
    linarith only [h _ _ _ witness]
  · intro hr m l R h
    linarith only [bound h, mul_le_mul_of_nonneg_right hr h.pos]

end KatzTao.Barrier
