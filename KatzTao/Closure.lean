module

public import KatzTao.Barrier

/-! Enlarge the barrier to allow the original popular-difference counts
and a common envelope shared by the entropy and counting rules. -/

@[expose] public section

noncomputable section
namespace KatzTao.Barrier

/-- z(a) is the formal log number of displacements at log cost at most a.
Here a is an absolute log loss, so one old cost unit is q = 7m - 4l. -/
structure Popular (m l n q : ℝ) (z : ℝ → ℝ) : Prop where
  mono : ∀ a b, 0 ≤ a → a ≤ b → z a ≤ z b
  size : ∀ a, 0 ≤ a → 0 ≤ z a ∧ z a ≤ n + a ∧ z a ≤ 2 * n
  seed : m ≤ z q
  first : 2 * l - m - 3 * q ≤ 2 * z (4 * q)
  cross : ∀ a, 0 ≤ a → z a + n - 3 * q - a ≤ 2 * z (2 * a + 2 * q)
  pair : ∀ a b, 0 ≤ a → 0 ≤ b →
    z a + z b + (2 * m - l) - (2 * a + b + q) ≤ z (a + b) + z (2 * a + 2 * b + q)

/-- Additional rules are granted even when actual edges could have
incompatible marginals. The best displacement entropy up to cost t
is required to equal the popular-count envelope at t. -/
structure Closure (m l n q : ℝ) (R : ℝ → ℝ → Prop) (z : ℝ → ℝ) : Prop where
  rules : Rules m l R
  scale : n = 5 * m - 2 * l ∧ q = 7 * m - 4 * l
  box : ∀ a d, R a d → 0 ≤ a ∧ a ≤ n ∧ d ≤ n
  weaken : ∀ a d b e, R a d → a ≤ b → b ≤ n → d ≤ e → e ≤ n → R b e
  mix : ∀ a d b e t, R a d → R b e → 0 ≤ t → t ≤ 1 →
    R (t * a + (1 - t) * b) (t * d + (1 - t) * e)
  path : ∀ a d b e, R a d → R b e → R (min (a + b) n) (min d e)
  counts : Popular m l n q z
  envelope : ∀ t, 0 ≤ t →
    (∀ a d, R a d → a ≤ t → n + a - d ≤ z t) ∧ (∃ a d, R a d ∧ a ≤ t ∧ n + a - d = z t)

/-- Upper envelope obtained by subtracting the deficit floor. -/
def profile (a : ℝ) := 1277 + min a 1277 - floorD a

lemma profile_mono {a b : ℝ} (h : a ≤ b) : profile a ≤ profile b := by
  unfold profile
  exact sub_le_sub (add_le_add le_rfl (min_le_min_right _ h)) (decreasing h)

theorem counts : Popular 851 1489 1277 1 profile where
  mono := fun _ _ _ h => profile_mono h
  size := by
    intro a ha
    unfold profile
    have ht := le_min ha (by norm_num : (0 : ℝ) ≤ 1277)
    exact ⟨by linarith only [upper ha, ht], by linarith only [zero a, min_le_left a (1277 : ℝ)],
      by linarith only [zero a, min_le_right a (1277 : ℝ)]⟩
  seed := by norm_num [profile, floorD]
  first := by norm_num [profile, floorD]
  cross := by
    intro a ha
    simp only [mul_one]
    unfold profile
    have pos : 0 ≤ min (2 * a + 2) 1277 := le_min (by linarith) (by norm_num)
    linarith only [cLine ha (le_refl _), min_le_left a (1277 : ℝ), pos]
  pair := by
    intro a b ha hb
    unfold profile
    have pos : 0 ≤ min (a + b) 1277 := le_min (by linarith) (by norm_num)
    linarith only [pLine ha hb (le_refl _) (le_refl _), min_le_left a (1277 : ℝ),
      min_le_left b (1277 : ℝ), pos]

lemma convex {a d b e t : ℝ} (h : allowed a d) (k : allowed b e) (ht : 0 ≤ t) (hl : t ≤ 1) :
    allowed (t * a + (1 - t) * b) (t * d + (1 - t) * e) := by
  have hu := sub_nonneg.mpr hl
  simp only [allowed, floorD, max_le_iff] at h k ⊢
  rcases h with ⟨h₀, h₁, ⟨h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, h₉⟩
  rcases k with ⟨k₀, k₁, ⟨k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩, k₉⟩
  repeat' apply And.intro
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₀ ht, mul_le_mul_of_nonneg_left k₀ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left k₁ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₂ ht, mul_le_mul_of_nonneg_left k₂ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₃ ht, mul_le_mul_of_nonneg_left k₃ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₄ ht, mul_le_mul_of_nonneg_left k₄ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₅ ht, mul_le_mul_of_nonneg_left k₅ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₆ ht, mul_le_mul_of_nonneg_left k₆ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₇ ht, mul_le_mul_of_nonneg_left k₇ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₈ ht, mul_le_mul_of_nonneg_left k₈ hu])
  exact
    (by linarith only [mul_le_mul_of_nonneg_left h₉ ht, mul_le_mul_of_nonneg_left k₉ hu])

theorem full : Closure 851 1489 1277 1 allowed profile where
  rules := witness
  scale := by norm_num
  box := fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  weaken := fun _ _ _ _ h ab bn de en =>
    ⟨h.1.trans ab, bn, (decreasing ab).trans (h.2.2.1.trans de), en⟩
  mix := fun _ _ _ _ _ h k t u => convex h k t u
  path := by
    intro a d b e h k
    have ca := cap (add_nonneg h.1 k.1)
    exact ⟨ca.1, ca.2.1, ca.2.2.1.trans (le_min
      ((decreasing (le_add_of_nonneg_right k.1)).trans h.2.2.1)
      ((decreasing (le_add_of_nonneg_left h.1)).trans k.2.2.1)),
      (min_le_left _ _).trans h.2.2.2⟩
  counts := counts
  envelope := by
    intro t ht
    refine ⟨?_, _, _, cap ht, min_le_left _ _, rfl⟩
    intro a d h ha
    refine le_trans ?_ (profile_mono ha)
    unfold profile
    rw [min_eq_left h.2.1]
    exact sub_le_sub_left h.2.2.1 _

theorem optimal_full (r : ℝ) :
    (∀ m l n q R z, Closure m l n q R z → l ≤ r * m) ↔ 1489 / 851 ≤ r := by
  constructor
  · intro h
    linarith only [h _ _ _ _ _ _ full]
  · exact fun h _ _ _ _ _ _ f => (optimal r).mpr h _ _ _ f.rules

end KatzTao.Barrier
