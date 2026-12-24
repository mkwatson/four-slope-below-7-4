module

public import KatzTao.Closure

/-! The triangle crossing at arbitrary depth. The loss can even be
one nat on every use, independently of the input state. -/

@[expose] public section

noncomputable section
namespace KatzTao.Barrier.Triangle

/-- Closure condition producing two successors of a feasible pair. -/
def Fork (n q ε : ℝ) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ a d, R a d → ∃ i u j v, R i u ∧ R j v ∧ i ≤ a + q ∧ j ≤ 2 * a + 2 * q ∧
    u + v + ε ≤ d + 3 * q + j ∧ 2 * v + ε ≤ d + 3 * q + j ∧ u + v + ε ≤ d + 3 * q + a + i ∧
    i ≤ n ∧ j ≤ n

/-- Scalar inequalities for the limiting profile. -/
structure System (m l n q ε : ℝ) (R : ℝ → ℝ → Prop) (z : ℝ → ℝ) : Prop where
  base : Closure m l n q R z
  pos : 0 ≤ ε
  fork : Fork n q ε R

theorem bound {m l n q ε : ℝ} {R z} (S : System m l n q ε R z) :
    2945 * l + 14 * ε ≤ 5152 * m := by
  have H := S.base.rules
  obtain ⟨hn, hq⟩ := S.base.scale
  have step (a d) (r : R a d) :
      ∃ i u j v, R i u ∧ R j v ∧ i ≤ a + q ∧ j ≤ 2 * a + 2 * q ∧ u + v + ε ≤ d + 4 * q + 2 * a := by
    obtain ⟨i, u, j, v, h, k, c, b, _, _, e, _⟩ := S.fork _ _ r
    exact ⟨i, u, j, v, h, k, c, b, by linarith only [c, e]⟩
  obtain ⟨a, d, r, ca, hd⟩ := H.seed
  obtain ⟨b, e, c, f, s, t, cb, cc, h1⟩ := step _ _ r
  obtain ⟨g, i, j, k, u, v, cg, cj, h2⟩ := step _ _ s
  obtain ⟨o, p, w, x, y, z, co, cw, h3⟩ := step _ _ u
  obtain ⟨a₅, d₅, b₁₀, e₁₀, r₅, s₁₀, c₅, c₁₀, h4⟩ := step _ _ t
  obtain ⟨a₅', d₅', b₁₀', e₁₀', r₅', s₁₀', c₅', c₁₀', h4'⟩ := step _ _ y
  obtain ⟨a₆, d₆, b₁₂, e₁₂, r₆, s₁₂, c₆, c₁₂, h5⟩ := step _ _ r₅
  obtain ⟨a₆', d₆', b₁₂', e₁₂', r₆', s₁₂', c₆', c₁₂', h5'⟩ := step _ _ r₅'
  have leaves : k + x + d₆ + d₆' + e₁₀ + e₁₀' + e₁₂ + e₁₂' + 7 * ε ≤ n - m + 77 * q := by
    linarith only [hn, hq, ca, hd, h1, h2, h3, h4, h4', h5, h5', cb, cc, cg, co, c₅, c₅']
  have pair (a d b e) (p : R a d) (r : R b e) :
      ∃ i f, R i f ∧ i ≤ a + b ∧ f + (l - n) ≤ d + e + 3 * a + 2 * b + q := by
    obtain ⟨i, f, j, g, t, u, h, k, w⟩ := H.pair _ _ _ _ p r
    exact ⟨i, f, t, h, by linarith only [hn, hq, k, w, H.stop _ _ u]⟩
  have close (a d b e) (p : R a d) (r : R b e) :
      l - n ≤ d + e + 3 * a + 2 * b + q := by
    obtain ⟨i, f, t, _, w⟩ := pair _ _ _ _ p r
    linarith only [w, H.stop _ _ t]
  obtain ⟨_, _, u₁, l₁, p₁⟩ := pair _ _ _ _ v z
  obtain ⟨_, _, u₂, l₂, p₂⟩ := pair _ _ _ _ r₆ s₁₀
  obtain ⟨_, _, u₃, l₃, p₃⟩ := pair _ _ _ _ r₆' s₁₀'
  have tail : 11 * (l - n) ≤ 2 * (k + x + d₆ + d₆' + e₁₀ + e₁₀' + e₁₂ + e₁₂') + 573 * q := by
    linarith only [hq, ca, cb, cc, cg, cj, co, cw, c₅, c₅', c₆, c₆', c₁₀, c₁₀', c₁₂, c₁₂',
      l₁, l₂, l₃, p₁, p₂, p₃, close _ _ _ _ u₁ u₁, close _ _ _ _ s₁₂ u₂, close _ _ _ _ s₁₂' u₃]
  linarith only [leaves, tail, hn, hq]

variable {c a b d e : ℝ}

/-- Piecewise linear lower bound for the deficit. -/
def floor (c a : ℝ) : ℝ :=
  max 0 (max (8842 * c - 2938 * a / 7) (max (3930 * c - 482 * a / 7) (max (3124 * c - 561 * a / 14)
    (max (2620 * c - 393 * a / 14) (max (2060 * c - 253 * a / 14) (max (1405 * c - 61 * a / 7)
    (max (1093 * c - 5 * a) (max (981 * c - 4 * a) (max (936 * c - 103 * a / 28)
    (max (822 * c - 3 * a) (626 * c - 2 * a)))))))))))

/-- The cost and deficit lie in the region above the lower envelope. -/
def feasible (c a d : ℝ) := 0 ≤ a ∧ a ≤ 8842 * c ∧ floor c a ≤ d ∧ d ≤ 8842 * c

/-- Upper envelope for the entropy profile. -/
def env (c a : ℝ) := 8842 * c + min a (8842 * c) - floor c a

lemma zero (c a) : 0 ≤ floor c a := le_max_left _ _

lemma down (c) (h : a ≤ b) : floor c b ≤ floor c a := by
  unfold floor
  gcongr

lemma mono (c) (h : a ≤ b) : env c a ≤ env c b :=
  sub_le_sub (add_le_add le_rfl (min_le_min_right _ h)) (down c h)

set_option maxHeartbeats 15000000
set_option maxRecDepth 5000

lemma top (hc : 1 ≤ c) (h : 0 ≤ a) : floor c a ≤ 8842 * c := by
  simp only [floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma bottom (hc : 1 ≤ c) (h : 8842 * c ≤ a) : floor c a ≤ 0 := by
  simp only [floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma cap (hc : 1 ≤ c) (ha : 0 ≤ a) : feasible c (min a (8842 * c)) (floor c a) := by
  refine ⟨le_min ha (by linarith), min_le_right _ _, ?_, top hc ha⟩
  rcases le_total a (8842 * c) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht]
    exact (bottom hc le_rfl).trans (zero _ _)

lemma crossing (hc : 1 ≤ c) (ha : 0 ≤ a) (h : floor c a ≤ d) :
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 56 * c + 2 * a := by
  simp only [floor, max_le_iff] at h
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
  simp only [floor, max_add, add_max, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma pairing (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : floor c a ≤ d) (k : floor c b ≤ e) :
    floor c (a + b) + floor c (2 * a + 2 * b + 14 * c) + 1462 * c ≤
        d + e + 3 * a + 2 * b + 14 * c := by
  simp only [floor, max_le_iff] at h k
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
  rcases k with ⟨k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁⟩
  simp only [floor, max_add, add_max, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

end KatzTao.Barrier.Triangle
