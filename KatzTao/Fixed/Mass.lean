module

public import KatzTao.Fixed.Decoder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! A coefficient-one bound on how much of the actual two-join walk can be
identified from a small set of records, with no regularization. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset

section Cubic
variable {I K : Type} [DecidableEq K]

/-- Size of the fibre through the given point. -/
def deg (s : Finset I) (f : I → K) (i : I) :=
  (s.filter fun j => f j = f i).card

lemma deg_pos {s : Finset I} (f : I → K) {i : I} (hi : i ∈ s) :
    0 < (deg s f i : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩)

lemma reciprocal (s : Finset I) (f : I → K) :
    (∑ i ∈ s, 1 / (deg s f i : ℝ)) = (s.image f).card := by
  let d (u : K) := (s.filter fun i => f i = u).card
  change (∑ i ∈ s, 1 / (d (f i) : ℝ)) = _
  have hm : ∀ i ∈ s, f i ∈ s.image f := fun _ => mem_image_of_mem _
  rw [← sum_fiberwise_of_maps_to' hm (fun u => 1 / (d u : ℝ))]
  refine (sum_congr (s₂ := s.image f) (g := fun _ => (1 : ℝ)) rfl ?_).trans (by simp)
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  rw [sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (deg_pos f hi).ne'

/-- Two applications of Cauchy–Schwarz. No rounding of key sizes. -/
theorem cubic (s : Finset I) (f g : I → K) (n : I → ℕ) (U : ℕ)
    (hf : (s.image f).card ≤ U) (hg : (s.image g).card ≤ U)
    (hn : ∀ i ∈ s, n i ≤ deg s f i * deg s g i) :
    (∑ i ∈ s, (n i : ℝ) / (deg s f i * (deg s g i : ℝ))) ^ 3 ≤
      (U : ℝ) ^ 2 * ∑ i ∈ s, (n i : ℝ) := by
  let a (i : I) : ℝ := deg s f i
  let b (i : I) : ℝ := deg s g i
  let u (i : I) : ℝ := n i / (a i * b i)
  let v (i : I) : ℝ := 2 * n i / (a i + b i)
  let w (i : I) : ℝ := (1 / a i + 1 / b i) / 2
  have hu (i) (hi : i ∈ s) : 0 ≤ u i := by
    have ha : 0 < a i := deg_pos f hi
    have hb : 0 < b i := deg_pos g hi
    unfold u
    positivity
  have hw : ∑ i ∈ s, w i ≤ (U : ℝ) := by
    unfold w a b
    simp only [div_eq_mul_inv _ (2 : ℝ)]
    rw [← sum_mul, sum_add_distrib, reciprocal, reciprocal]
    have hf' : ((s.image f).card : ℝ) ≤ U := by exact_mod_cast hf
    have hg' : ((s.image g).card : ℝ) ≤ U := by exact_mod_cast hg
    linarith
  have hv (i) (hi : i ∈ s) : 0 ≤ v i := by
    have ha : 0 < a i := deg_pos f hi
    have hb : 0 < b i := deg_pos g hi
    unfold v
    positivity
  have hs : (∑ i ∈ s, u i) ^ 2 ≤ U * ∑ i ∈ s, v i := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := w) ?_ hv ?_).trans
      (mul_le_mul_of_nonneg_right hw (sum_nonneg hv))
    · intro i hi
      have ha : 0 < a i := deg_pos f hi
      have hb : 0 < b i := deg_pos g hi
      unfold w
      positivity
    · intro i hi
      have ha : 0 < a i := deg_pos f hi
      have hb : 0 < b i := deg_pos g hi
      have he : w i * v i = u i := by
        unfold w v u
        field_simp
        ring
      rw [he]
      have hn' : (n i : ℝ) ≤ a i * b i := by unfold a b; exact_mod_cast hn i hi
      have hle : u i ≤ 1 := (div_le_one (mul_pos ha hb)).mpr hn'
      exact pow_le_of_le_one (hu i hi) hle (by decide)
  have ht : (∑ i ∈ s, v i) ^ 2 ≤ (∑ i ∈ s, (n i : ℝ)) * ∑ i ∈ s, u i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => Nat.cast_nonneg _) hu ?_
    intro i hi
    have ha : 0 < a i := deg_pos f hi
    have hb : 0 < b i := deg_pos g hi
    have hab : 0 < a i + b i := by positivity
    unfold v u
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (n i : ℝ)) (sq_nonneg (a i - b i))]
  change (∑ i ∈ s, u i) ^ 3 ≤ _
  rcases (sum_nonneg hu).eq_or_lt with hz | hpos
  · rw [← hz, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ((∑ i ∈ s, u i) ^ 2) ^ 2 := by ring
    _ ≤ ((U : ℝ) * ∑ i ∈ s, v i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs _
    _ = (U : ℝ) ^ 2 * (∑ i ∈ s, v i) ^ 2 := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

end Cubic
variable {G : Type} [CommRing G] [DecidableEq G] {M : ℕ} {E : Edges G}

/-- A two-join sample is stored as (middle, flipped predecessor, flipped
successor). Conditional on the middle the two choices are independent. -/
abbrev Sample (G : Type) := State G × State G × State G

/-- A triple of states satisfying the prescribed matching conditions. -/
def Joined (E : Edges G) (s : Sample G) : Prop :=
  s.1 ∈ states E ∧ s.2.1 ∈ states E ∧ s.2.2 ∈ states E ∧
    left s.2.1 = left s.1 ∧ right s.2.2 = right s.1

/-- Number of successful triples with the given initial state. -/
def wins (W : Finset (Sample G)) (x : State G) :=
  (W.filter fun s => s.1 = x).card

/-- Success probability obtained by averaging over the initial states. -/
noncomputable def probability (E : Edges G) (W : Finset (Sample G)) : ℝ :=
  (∑ x ∈ states E, (wins W x : ℝ) /
     (deg (states E) left x * (deg (states E) right x : ℝ))) / (states E).card

private theorem wins_le {W : Finset (Sample G)} (hw : ∀ s ∈ W, Joined E s) (x : State G) :
    wins W x ≤ deg (states E) left x * deg (states E) right x := by
  unfold wins deg
  rw [← card_product]
  apply card_le_card_of_injOn Prod.snd
  · intro s hs
    obtain ⟨hm, rfl⟩ := mem_filter.mp hs
    obtain ⟨_, hl, hr, h₁, h₂⟩ := hw s hm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hl, h₁⟩, mem_filter.mpr ⟨hr, h₂⟩⟩
  · intro s hs t ht he
    exact Prod.ext ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) he

private theorem keys (g : Graph E M) (f : State G → G × G)
    (hf : f = left ∨ f = right) : ((states E).image f).card ≤ M ^ 2 := by
  let T := E.image fun e => e.1 + 2 * e.2
  let Y := E.image Prod.snd
  refine (card_le_card (t := T ×ˢ Y) ?_).trans (by
    rw [card_product, sq]
    exact Nat.mul_le_mul g.t g.y)
  apply image_subset_iff.mpr
  intro x hx
  obtain ⟨ha, hb⟩ := mem_states.mp hx
  rcases hf with rfl | rfl
  · exact mem_product.mpr ⟨mem_image.mpr ⟨_, hb, rfl⟩, mem_image.mpr ⟨_, ha, rfl⟩⟩
  · exact mem_product.mpr ⟨mem_image.mpr ⟨_, ha, rfl⟩, mem_image.mpr ⟨_, hb, rfl⟩⟩

/-- No pruning, uniform degrees, or predetermined success set is assumed. -/
theorem success (g : Graph E M) {W : Finset (Sample G)} (hw : ∀ s ∈ W, Joined E s) :
    probability E W ^ 3 * (E.card : ℝ) ^ 6 ≤ (M : ℝ) ^ 7 * W.card := by
  let S := states E
  let p := probability E W
  have hc := cubic S left right (wins W) (M ^ 2) (keys g _ (.inl rfl))
    (keys g _ (.inr rfl)) (fun x _ => wins_le hw x)
  have ht : (∑ x ∈ S, (wins W x : ℝ)) = W.card := by
    have hh : W.card = ∑ x ∈ S, wins W x :=
      card_eq_sum_card_fiberwise (f := Prod.fst) fun s hs => (hw s hs).1
    exact_mod_cast hh.symm
  rw [ht, Nat.cast_pow] at hc
  rcases eq_or_ne S.card 0 with hz | hz
  · have he : E.card = 0 := by
      have hl : E.card ^ 2 ≤ M * S.card := state_count g
      rw [hz, mul_zero] at hl
      simpa using hl
    simp [he]
    positivity
  have hV : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
  have hsize : (E.card : ℝ) ^ 2 ≤ M * (S.card : ℝ) := by exact_mod_cast state_count g
  have hpos : 0 ≤ p := by
    unfold p probability
    exact div_nonneg (sum_nonneg fun i _ => by positivity) (Nat.cast_nonneg _)
  calc
    _ = p ^ 3 * ((E.card : ℝ) ^ 2) ^ 3 := by ring
    _ ≤ p ^ 3 * (M * (S.card : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsize _) (by positivity)
    _ = (M : ℝ) ^ 3 * (p * S.card) ^ 3 := by ring
    _ ≤ (M : ℝ) ^ 3 * (((M : ℝ) ^ 2) ^ 2 * W.card) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold p probability
      rw [div_mul_cancel₀ _ hV]
      exact hc
    _ = _ := by ring

/-- Any injective code on the successful samples, even a nonlinear,
graph-dependent one, needs a large side alphabet at constant success. -/
theorem record_bound (g : Graph E M) {W : Finset (Sample G)}
    (hw : ∀ s ∈ W, Joined E s) {α : Type} [DecidableEq α] (f : Sample G → α)
    (hi : Set.InjOn f W) {A : ℕ} (hcard : (W.image f).card ≤ M ^ 3 * A) :
    probability E W ^ 3 * (E.card : ℝ) ^ 6 ≤ (M : ℝ) ^ 10 * A := by
  rw [card_image_of_injOn hi] at hcard
  have hh : (W.card : ℝ) ≤ (M : ℝ) ^ 3 * A := by exact_mod_cast hcard
  exact (success g hw).trans ((mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (M : ℝ) ^ 7)).trans (by ring_nf; exact le_rfl))

end KatzTao.Fixed.Walk
