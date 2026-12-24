module

public import KatzTao.Local

/-! Both readings of the transport collision, added to the ordered closure.
The extremal example also satisfies every single-record test of Local. -/

@[expose] public section

noncomputable section
namespace KatzTao.Barrier.Joint

/-- Closure condition for the simultaneous use of two cost and deficit pairs. -/
def Pair (l n q : ℝ) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ a d b e, R a d → R b e → ∃ i f j g, R i f ∧ R j g ∧ i ≤ a + b ∧ j ≤ 2 * a + 2 * b + q ∧
    f + g + (l - n) ≤ d + e + a + j ∧ f + g + (l - n) ≤ d + e + a + b + i + q

theorem bound {m l n q ε : ℝ} {R z} (S : Triangle.System m l n q ε R z)
    (P : Pair l n q R) :
    2553 * l + 14 * ε ≤ 4466 * m := by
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
      ∃ i f, R i f ∧ i ≤ a + b ∧ f + (l - n) ≤ d + e + 2 * a + 2 * b + q := by
    obtain ⟨i, f, j, g, t, u, h, _, _, w⟩ := P _ _ _ _ p r
    exact ⟨i, f, t, h, by linarith only [h, w, H.stop _ _ u]⟩
  have close (a d b e) (p : R a d) (r : R b e) :
      l - n ≤ d + e + 2 * a + 2 * b + q := by
    obtain ⟨i, f, t, _, w⟩ := pair _ _ _ _ p r
    linarith only [w, H.stop _ _ t]
  obtain ⟨_, _, u₁, l₁, p₁⟩ := pair _ _ _ _ v z
  obtain ⟨_, _, u₂, l₂, p₂⟩ := pair _ _ _ _ r₆ s₁₀
  obtain ⟨_, _, u₃, l₃, p₃⟩ := pair _ _ _ _ r₆' s₁₀'
  have tail : 11 * (l - n) ≤ 2 * (k + x + d₆ + d₆' + e₁₀ + e₁₀' + e₁₂ + e₁₂') + 475 * q := by
    linarith only [hq, ca, cb, cc, cg, cj, co, cw, c₅, c₅', c₆, c₆', c₁₀, c₁₀', c₁₂, c₁₂',
      l₁, l₂, l₃, p₁, p₂, p₃, close _ _ _ _ u₁ u₁, close _ _ _ _ s₁₂ u₂, close _ _ _ _ s₁₂' u₃]
  linarith only [leaves, tail, hn, hq]

variable {c a b d e : ℝ}

/-- The graph of the minimum possible deficit at each cost in this model.
With cost measured in units of 14c the knots lie at 0,1,2,3,4,5,6,11,12,313/14. -/
def floor (c a : ℝ) : ℝ :=
  max 0 (max (7666 * c - 2546 * a / 7) (max (3398 * c - 412 * a / 7) (max (2732 * c - 491 * a / 14)
    (max (2312 * c - 351 * a / 14) (max (1752 * c - 211 * a / 14) (max (1167 * c - 47 * a / 7)
    (max (939 * c - 4 * a) (max (686 * c - 33 * a / 14) (626 * c - 2 * a)))))))))

/-- The cost and deficit lie in the region above the lower envelope. -/
def feasible (c a d : ℝ) := 0 ≤ a ∧ a ≤ 7666 * c ∧ floor c a ≤ d ∧ d ≤ 7666 * c

/-- Upper envelope for the entropy profile. -/
def env (c a : ℝ) := 7666 * c + min a (7666 * c) - floor c a

lemma zero (c a) : 0 ≤ floor c a := le_max_left _ _

lemma down (c) (h : a ≤ b) : floor c b ≤ floor c a := by
  unfold floor
  gcongr

lemma mono (c) (h : a ≤ b) : env c a ≤ env c b :=
  sub_le_sub (add_le_add le_rfl (min_le_min_right _ h)) (down c h)

set_option maxHeartbeats 15000000
set_option maxRecDepth 5000

lemma top (hc : 1 ≤ c) (h : 0 ≤ a) : floor c a ≤ 7666 * c := by
  simp only [floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma bottom (hc : 1 ≤ c) (h : 7666 * c ≤ a) : floor c a ≤ 0 := by
  simp only [floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma cap (hc : 1 ≤ c) (ha : 0 ≤ a) : feasible c (min a (7666 * c)) (floor c a) := by
  refine ⟨le_min ha (by linarith), min_le_right _ _, ?_, top hc ha⟩
  rcases le_total a (7666 * c) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht]
    exact (bottom hc le_rfl).trans (zero _ _)

lemma crossing (hc : 1 ≤ c) (ha : 0 ≤ a) (h : floor c a ≤ d) :
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 56 * c + 2 * a := by
  simp only [floor, max_le_iff] at h
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  simp only [floor, max_add, add_max, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma pairing (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : floor c a ≤ d) (k : floor c b ≤ e) :
    floor c (a + b) + floor c (2 * a + 2 * b + 14 * c) + 1266 * c ≤
        d + e + 2 * a + 2 * b + 14 * c := by
  simp only [floor, max_le_iff] at h k
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  rcases k with ⟨k₀, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩
  simp only [floor, max_add, add_max, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

lemma crossCap (hc : 1 ≤ c) (ha : 0 ≤ a) (h : floor c a ≤ d) :
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 42 * c + a + min (a + 14 * c) (7666 * c) ∧
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 42 * c + min (2 * a + 28 * c) (7666 * c) ∧
    2 * floor c (2 * a + 28 * c) ≤ d + 42 * c + min (2 * a + 28 * c) (7666 * c) := by
  have ord := down c (show a + 14 * c ≤ 2 * a + 28 * c by linarith)
  have h1 := crossing hc ha h
  rcases le_total (2 * a + 28 * c) (7666 * c) with hh | hh
  · rw [min_eq_left hh, min_eq_left (show a + 14 * c ≤ 7666 * c by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hz := bottom hc hh
    have hl := (down c (show a ≤ a + 14 * c by linarith)).trans h
    have hp : 0 ≤ min (a + 14 * c) (7666 * c) := le_min (by linarith) (by linarith)
    rw [min_eq_right hh]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma pairCap (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : floor c a ≤ d) (k : floor c b ≤ e) :
    floor c (a + b) + floor c (2 * a + 2 * b + 14 * c) + 1266 * c ≤
      d + e + a + min (2 * a + 2 * b + 14 * c) (7666 * c) := by
  rcases le_total (2 * a + 2 * b + 14 * c) (7666 * c) with hh | hh
  · rw [min_eq_left hh]
    linarith only [ha, pairing hc ha hb h k]
  · rw [min_eq_right hh]
    linarith only [bottom hc hh, hc, ha, (down c (le_add_of_nonneg_right hb)).trans h,
      (zero c b).trans k]

lemma seed (hc : 1 ≤ c) : feasible c (14 * c) (2574 * c) := by
  simp only [feasible, floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

theorem steps (hc : 1 ≤ c) {ε : ℝ} (he : ε ≤ 1) :
    Triangle.Fork (7666 * c) (14 * c + 6) ε (feasible c) := by
  intro a d h
  obtain ⟨x, y, z⟩ := crossCap hc h.1 h.2.2.1
  have t := h.1
  refine ⟨_, _, _, _, cap hc (show 0 ≤ a + 14 * c by linarith),
    cap hc (show 0 ≤ 2 * a + 28 * c by linarith), ?_, ?_, ?_, ?_, ?_, min_le_right _ _,
        min_le_right _ _⟩
  · linarith only [min_le_left (a + 14 * c) (7666 * c)]
  · linarith only [min_le_left (2 * a + 28 * c) (7666 * c)]
  · linarith only [y, he]
  · linarith only [z, he]
  · linarith only [x, he]

theorem both (hc : 1 ≤ c) : Pair (8932 * c - 5) (7666 * c) (14 * c + 6) (feasible c) := by
  intro a d b e h k
  have ha := h.1
  have hb := k.1
  refine ⟨_, _, _, _, cap hc (add_nonneg ha hb), cap hc (show 0 ≤
      2 * a + 2 * b + 14 * c by linarith),
    min_le_left _ _, ?_, ?_, ?_⟩
  · linarith only [min_le_left (2 * a + 2 * b + 14 * c) (7666 * c)]
  · linarith only [pairCap hc ha hb h.2.2.1 k.2.2.1]
  · rcases le_total (a + b) (7666 * c) with t | t
    · rw [min_eq_left t]
      linarith only [pairing hc ha hb h.2.2.1 k.2.2.1]
    · rw [min_eq_right t]
      linarith only [hc, t, bottom hc t, bottom hc (show 7666 * c ≤
          2 * a + 2 * b + 14 * c by linarith),
        (zero c a).trans h.2.2.1, (zero c b).trans k.2.2.1]

theorem rules (hc : 1 ≤ c) : Rules (5106 * c - 2) (8932 * c - 5) (feasible c) where
  pos := by linarith
  seed := ⟨_, _, seed hc, by linarith, by linarith⟩
  stop := fun a d h => (zero c a).trans h.2.2.1
  cross := by
    intro a d h
    obtain ⟨_, _, j, v, _, g, _, hc, _, h', _⟩ := steps hc (le_refl 1) a d h
    exact ⟨j, v, g, by linarith, by linarith⟩
  pair := by
    intro a d b e h k
    obtain ⟨i, f, j, g, u, v, p, r, y, _⟩ := both hc a d b e h k
    exact ⟨i, f, j, g, u, v, p, by linarith, by linarith⟩

lemma counts (hc : 1 ≤ c) : Popular (5106 * c - 2) (8932 * c - 5) (7666 * c) (14 * c + 6)
    (env c) where
  mono := fun _ _ _ h => mono c h
  size := by
    intro a ha
    unfold env
    have ht : 0 ≤ min a (7666 * c) := le_min ha (by linarith)
    exact ⟨by linarith only [top hc ha, ht], by linarith only [zero c a, min_le_left a (7666 * c)],
      by linarith only [zero c a, min_le_right a (7666 * c)]⟩
  seed := by
    refine le_trans ?_ (mono c (show 14 * c ≤ 14 * c + 6 by linarith))
    unfold env
    rw [min_eq_left (seed hc).2.1]
    linarith only [(seed hc).2.2.1]
  first := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mono c (show 56 * c ≤ 4 * (14 * c + 6) by linarith)) (by norm_num : (0 : ℝ) ≤ 2))
    have f : floor c (56 * c) ≤ 908 * c := by
      simp only [floor, max_le_iff]
      repeat' apply And.intro
      all_goals linarith
    unfold env
    rw [min_eq_left (show 56 * c ≤ 7666 * c by linarith)]
    linarith
  cross := by
    intro a ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mono c (show 2 * a + 28 * c ≤ 2 * a + 2 * (14 * c + 6) by linarith)) (by norm_num : (0 : ℝ) ≤
          2))
    unfold env
    have pos : 0 ≤ min (2 * a + 28 * c) (7666 * c) := le_min (by linarith) (by linarith)
    linarith only [(crossCap hc ha (le_refl _)).2.2, min_le_left a (7666 * c), pos]
  pair := by
    intro a b ha hb
    refine le_trans ?_ (add_le_add le_rfl
      (mono c (show 2 * a + 2 * b + 14 * c ≤ 2 * a + 2 * b + (14 * c + 6) by linarith)))
    unfold env
    have pos : 0 ≤ min (a + b) (7666 * c) := le_min (by linarith) (by linarith)
    linarith only [pairCap hc ha hb (le_refl _) (le_refl _), min_le_left a (7666 * c),
      min_le_left b (7666 * c), pos]

lemma mix (h : feasible c a d) (k : feasible c b e) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    feasible c (t * a + (1 - t) * b) (t * d + (1 - t) * e) := by
  have hu := sub_nonneg.mpr hl
  simp only [feasible, floor, max_le_iff] at h k ⊢
  rcases h with ⟨h0, h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12⟩
  rcases k with ⟨k0, k1, ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩, k12⟩
  repeat' apply And.intro
  · linarith only [mul_le_mul_of_nonneg_left h0 ht, mul_le_mul_of_nonneg_left k0 hu]
  · linarith only [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left k1 hu]
  · linarith only [mul_le_mul_of_nonneg_left h2 ht, mul_le_mul_of_nonneg_left k2 hu]
  · linarith only [mul_le_mul_of_nonneg_left h3 ht, mul_le_mul_of_nonneg_left k3 hu]
  · linarith only [mul_le_mul_of_nonneg_left h4 ht, mul_le_mul_of_nonneg_left k4 hu]
  · linarith only [mul_le_mul_of_nonneg_left h5 ht, mul_le_mul_of_nonneg_left k5 hu]
  · linarith only [mul_le_mul_of_nonneg_left h6 ht, mul_le_mul_of_nonneg_left k6 hu]
  · linarith only [mul_le_mul_of_nonneg_left h7 ht, mul_le_mul_of_nonneg_left k7 hu]
  · linarith only [mul_le_mul_of_nonneg_left h8 ht, mul_le_mul_of_nonneg_left k8 hu]
  · linarith only [mul_le_mul_of_nonneg_left h9 ht, mul_le_mul_of_nonneg_left k9 hu]
  · linarith only [mul_le_mul_of_nonneg_left h10 ht, mul_le_mul_of_nonneg_left k10 hu]
  · linarith only [mul_le_mul_of_nonneg_left h11 ht, mul_le_mul_of_nonneg_left k11 hu]
  · linarith only [mul_le_mul_of_nonneg_left h12 ht, mul_le_mul_of_nonneg_left k12 hu]

theorem model (hc : 1 ≤ c) {ε : ℝ} (h0 : 0 ≤ ε) (he : ε ≤ 1) :
    Triangle.System (5106 * c - 2) (8932 * c - 5) (7666 * c) (14 * c + 6) ε (feasible c)
        (env c) where
  pos := h0
  fork := steps hc he
  base := {
    rules := rules hc
    scale := ⟨by ring, by ring⟩
    box := fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩
    weaken := fun _ _ _ _ h ab bn de en =>
      ⟨h.1.trans ab, bn, (down c ab).trans (h.2.2.1.trans de), en⟩
    mix := fun _ _ _ _ _ h k u v => mix h k u v
    path := by
      intro a d b e h k
      have ca := cap hc (add_nonneg h.1 k.1)
      exact ⟨ca.1, ca.2.1, ca.2.2.1.trans (le_min
        ((down c (le_add_of_nonneg_right k.1)).trans h.2.2.1)
        ((down c (le_add_of_nonneg_left h.1)).trans k.2.2.1)),
        (min_le_left _ _).trans h.2.2.2⟩
    counts := counts hc
    envelope := by
      intro t ht
      refine ⟨?_, _, _, cap hc ht, min_le_left _ _, rfl⟩
      intro a d h ha
      refine le_trans ?_ (mono c ha)
      unfold env
      rw [min_eq_left h.2.1]
      exact sub_le_sub_left h.2.2.1 _
  }

/-- Arbitrary reuse, convex mixing and weakening, popular counts, both
transport bounds, independent local information cuts, and bounded losses. -/
theorem optimal (r : ℝ) :
    (∃ K : ℝ, ∀ m l n q R z, (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Triangle.System m l n q ε R z) →
      Pair l n q R → Local.Tests m l n q R → l ≤ r * m + K) ↔ 4466 / 2553 ≤ r := by
  constructor
  · rintro ⟨K, h⟩
    by_contra! bad
    have hp : 0 < 8932 - 5106 * r := by linarith
    let t := max 1 ((K + 5 - 2 * r) / (8932 - 5106 * r) + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have x : (K + 5 - 2 * r) / (8932 - 5106 * r) < t :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have a := (model ht (le_refl 0) zero_le_one).base
    have b := h _ _ _ _ _ _ (fun _ e f => model ht e f) (both ht) (Local.lift a (by linarith))
    linarith only [(div_lt_iff₀ hp).mp x, b]
  · intro hr
    refine ⟨0, fun m l n q R z f p _ => ?_⟩
    have g := f 0 le_rfl zero_le_one
    linarith only [bound g p, mul_le_mul_of_nonneg_right hr g.base.rules.pos]

end KatzTao.Barrier.Joint
