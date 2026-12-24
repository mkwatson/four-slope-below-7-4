module

public import KatzTao.Limit

@[expose] public section
noncomputable section
namespace KatzTao.Barrier.Triangle

variable {c a b d e : ℝ}
set_option maxHeartbeats 2500000

lemma crossCap (hc : 1 ≤ c) (ha : 0 ≤ a) (h : floor c a ≤ d) :
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 42 * c + a + min (a + 14 * c) (8842 * c) ∧
    floor c (a + 14 * c) + floor c (2 * a + 28 * c) ≤ d + 42 * c + min (2 * a + 28 * c) (8842 * c) ∧
    2 * floor c (2 * a + 28 * c) ≤ d + 42 * c + min (2 * a + 28 * c) (8842 * c) := by
  have ord := down c (show a + 14 * c ≤ 2 * a + 28 * c by linarith)
  have h1 := crossing hc ha h
  rcases le_total (2 * a + 28 * c) (8842 * c) with hh | hh
  · rw [min_eq_left hh, min_eq_left (show a + 14 * c ≤ 8842 * c by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hz := bottom hc hh
    have hl := (down c (show a ≤ a + 14 * c by linarith)).trans h
    have hp : 0 ≤ min (a + 14 * c) (8842 * c) := le_min (by linarith) (by linarith)
    rw [min_eq_right hh]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma pairCap (hc : 1 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : floor c a ≤ d) (k : floor c b ≤ e) :
    floor c (a + b) + floor c (2 * a + 2 * b + 14 * c) + 1462 * c ≤
      d + e + a + min (2 * a + 2 * b + 14 * c) (8842 * c) := by
  rcases le_total (2 * a + 2 * b + 14 * c) (8842 * c) with hh | hh
  · rw [min_eq_left hh]
    linarith only [pairing hc ha hb h k]
  · rw [min_eq_right hh]
    linarith only [bottom hc hh, hc, ha, (down c (le_add_of_nonneg_right hb)).trans h,
      (zero c b).trans k]

lemma seed (hc : 1 ≤ c) : feasible c (14 * c) (2966 * c) := by
  simp only [feasible, floor, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

theorem steps (hc : 1 ≤ c) {ε : ℝ} (he : ε ≤ 1) :
    Fork (8842 * c) (14 * c + 6) ε (feasible c) := by
  intro a d h
  obtain ⟨x, y, z⟩ := crossCap hc h.1 h.2.2.1
  have t := h.1
  refine ⟨_, _, _, _, cap hc (show 0 ≤ a + 14 * c by linarith),
    cap hc (show 0 ≤ 2 * a + 28 * c by linarith), ?_, ?_, ?_, ?_, ?_, min_le_right _ _,
        min_le_right _ _⟩
  · linarith only [min_le_left (a + 14 * c) (8842 * c)]
  · linarith only [min_le_left (2 * a + 28 * c) (8842 * c)]
  · linarith only [y, he]
  · linarith only [z, he]
  · linarith only [x, he]

theorem rules (hc : 1 ≤ c) : Rules (5890 * c - 2) (10304 * c - 5) (feasible c) where
  pos := by linarith
  seed := ⟨_, _, seed hc, by linarith, by linarith⟩
  stop := fun a d h => (zero c a).trans h.2.2.1
  cross := by
    intro a d h
    obtain ⟨_, _, j, v, _, g, _, hc, _, h', _⟩ := steps hc (le_refl 1) a d h
    exact ⟨j, v, g, by linarith, by linarith⟩
  pair := by
    intro a d b e h k
    have ha := h.1
    have hb := k.1
    refine ⟨_, _, _, _, cap hc (add_nonneg ha hb), cap hc (show 0 ≤
        2 * a + 2 * b + 14 * c by linarith),
      min_le_left _ _, ?_, ?_⟩
    · linarith only [min_le_left (2 * a + 2 * b + 14 * c) (8842 * c)]
    · linarith only [pairCap hc ha hb h.2.2.1 k.2.2.1]

lemma counts (hc : 1 ≤ c) : Popular (5890 * c - 2) (10304 * c - 5) (8842 * c) (14 * c + 6)
    (env c) where
  mono := fun _ _ _ h => mono c h
  size := by
    intro a ha
    unfold env
    have ht : 0 ≤ min a (8842 * c) := le_min ha (by linarith)
    exact ⟨by linarith only [top hc ha, ht], by linarith only [zero c a, min_le_left a (8842 * c)],
      by linarith only [zero c a, min_le_right a (8842 * c)]⟩
  seed := by
    refine le_trans ?_ (mono c (show 14 * c ≤ 14 * c + 6 by linarith))
    unfold env
    rw [min_eq_left (seed hc).2.1]
    linarith only [(seed hc).2.2.1]
  first := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mono c (show 56 * c ≤ 4 * (14 * c + 6) by linarith)) (by norm_num : (0 : ℝ) ≤ 2))
    have f : floor c (56 * c) ≤ 1048 * c := by
      simp only [floor, max_le_iff]
      repeat' apply And.intro
      all_goals linarith
    unfold env
    rw [min_eq_left (show 56 * c ≤ 8842 * c by linarith)]
    linarith
  cross := by
    intro a ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mono c (show 2 * a + 28 * c ≤ 2 * a + 2 * (14 * c + 6) by linarith)) (by norm_num : (0 : ℝ) ≤
          2))
    unfold env
    have pos : 0 ≤ min (2 * a + 28 * c) (8842 * c) := le_min (by linarith) (by linarith)
    linarith only [(crossCap hc ha (le_refl _)).2.2, min_le_left a (8842 * c), pos]
  pair := by
    intro a b ha hb
    refine le_trans ?_ (add_le_add le_rfl
      (mono c (show 2 * a + 2 * b + 14 * c ≤ 2 * a + 2 * b + (14 * c + 6) by linarith)))
    unfold env
    have pos : 0 ≤ min (a + b) (8842 * c) := le_min (by linarith) (by linarith)
    linarith only [pairCap hc ha hb (le_refl _) (le_refl _), min_le_left a (8842 * c),
      min_le_left b (8842 * c), pos]

lemma mix (h : feasible c a d) (k : feasible c b e) {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    feasible c (t * a + (1 - t) * b) (t * d + (1 - t) * e) := by
  have hu := sub_nonneg.mpr hl
  simp only [feasible, floor, max_le_iff] at h k ⊢
  rcases h with ⟨h0, h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, h14⟩
  rcases k with ⟨k0, k1, ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩, k14⟩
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
  · linarith only [mul_le_mul_of_nonneg_left h13 ht, mul_le_mul_of_nonneg_left k13 hu]
  · linarith only [mul_le_mul_of_nonneg_left h14 ht, mul_le_mul_of_nonneg_left k14 hu]

theorem model (hc : 1 ≤ c) {ε : ℝ} (h0 : 0 ≤ ε) (he : ε ≤ 1) :
    System (5890 * c - 2) (10304 * c - 5) (8842 * c) (14 * c + 6) ε (feasible c) (env c) where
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

/-- Sharp even with a fixed positive loss at every crossing and an
arbitrary uniform additive constant in the proposed bound. -/
theorem optimal (r ε : ℝ) (h0 : 0 ≤ ε) (he : ε ≤ 1) :
    (∃ K : ℝ, ∀ m l n q R z, System m l n q ε R z → l ≤ r * m + K) ↔ 5152 / 2945 ≤ r := by
  constructor
  · rintro ⟨K, h⟩
    by_contra! bad
    have hp : 0 < 10304 - 5890 * r := by linarith
    let c := max 1 ((K + 5 - 2 * r) / (10304 - 5890 * r) + 1)
    have hc : 1 ≤ c := le_max_left _ _
    have x : (K + 5 - 2 * r) / (10304 - 5890 * r) < c :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    linarith only [(div_lt_iff₀ hp).mp x, h _ _ _ _ _ _ (model hc h0 he)]
  · intro hr
    refine ⟨0, fun _ _ _ _ _ _ h => ?_⟩
    linarith only [bound h, h0, mul_le_mul_of_nonneg_right hr h.base.rules.pos]

/-- In the same model one may choose the loss afresh on each application. -/
theorem simultaneous (r : ℝ) :
    (∃ K : ℝ, ∀ m l n q R z, (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → System m l n q ε R z) →
      l ≤ r * m + K) ↔ 5152 / 2945 ≤ r := by
  rw [← optimal r 1 (by norm_num) le_rfl]
  constructor
  · rintro ⟨K, h⟩
    refine ⟨K, fun m l n q R z S => h m l n q R z ?_⟩
    intro ε h0 he
    refine ⟨S.base, h0, ?_⟩
    intro a d v
    obtain ⟨i, u, j, w, r, t, ci, cj, x, y, b, cap⟩ := S.fork a d v
    exact ⟨i, u, j, w, r, t, ci, cj, by linarith only [x, he], by linarith only [y, he],
      by linarith only [b, he], cap⟩
  · rintro ⟨K, h⟩
    exact ⟨K, fun m l n q R z S => h m l n q R z (S 1 zero_le_one le_rfl)⟩

end KatzTao.Barrier.Triangle
