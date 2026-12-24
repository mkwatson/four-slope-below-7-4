module

public import KatzTao.Three
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A concrete three-projection exponent on the range up to 2^16. -/

@[expose] public section

noncomputable section
namespace KatzTao.Three
open Real Finset

private lemma power {m a b : ℝ} (hm : 1 ≤ m) (ha : m ≤ a) (hb : 0 < b)
    (h : a ^ 23 ≤ b ^ 28) : m ^ (exponent - 1) ≤ b := by
  have hp : 0 < m := by linarith
  have h₁ := log_le_log (pow_pos (hp.trans_le ha) 23) h
  rw [log_pow, log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  apply (log_le_log_iff (rpow_pos_of_pos hp _) hb).mp
  rw [log_rpow hp]
  unfold exponent
  linarith only [h₁, log_nonneg hm, log_le_log hp ha]

private lemma tangent {t s u : ℝ} (hu : exp s ≤ u) : 1 + s - t ≤ u * exp (-t) := by
  calc
    _ = s + -t + 1 := by ring
    _ ≤ exp (s + -t) := add_one_le_exp _
    _ ≤ _ := by rw [exp_add]; exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

private lemma reduction {m t : ℝ} (hm : 2 ≤ m) (cap : m ≤ 65536)
    (he : t = (2 - exponent) * log m) :
    (exponent - 1.820887) * m ^ (exponent - 1) * log m ≤
      623574 / 2985125 * (t - 1 + exp (-t)) := by
  have hp : 1 ≤ m := by linarith
  have hl := log_nonneg hp
  have l2 := Real.log_two_gt_d9
  have cut (a b : ℝ) (ha : m ≤ a) (hb : 0 < b) (h : a ^ 23 ≤ b ^ 28) :=
    power hp ha hb h
  have aux (b : ℝ) (h : m ^ (exponent - 1) ≤ b) :
      (exponent - 1.820887) * m ^ (exponent - 1) * log m ≤ (exponent - 1.820887) * b * log m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num [exponent])) hl
  unfold exponent at he
  by_cases small : t ≤ 1
  · have ht : 0.12 ≤ t := by linarith only [he, l2, log_le_log (by norm_num) hm]
    have h : m ≤ 512 := by
      by_contra! h
      have u := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 9) (show (2 : ℝ) ^ 9 ≤ m by linarith)
      rw [log_pow] at u
      norm_num only [Nat.cast_ofNat] at u
      linarith only [u, small, l2, he]
    have v : (1 - t / 2) ^ 2 ≤ exp (-t) := by
      rw [show -t = -t / 2 + -t / 2 by ring, exp_add, ← sq]
      exact pow_le_pow_left₀ (by linarith) (by linarith only [add_one_le_exp (-t / 2)]) _
    apply (aux 256 (cut 512 256 h (by norm_num) (by norm_num))).trans
    unfold exponent
    linarith only [v, he, hl, mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ t)]
  by_cases mid : m ≤ 32768
  · apply (aux 5300 (cut 32768 5300 mid (by norm_num) (by norm_num))).trans
    unfold exponent
    linarith only [he, hl, small, tangent (t := t) exp_one_lt_three.le]
  have tan : 1 + 2 - t ≤ 7.4 * exp (-t) := by
    apply tangent
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add, ← sq]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2).trans (by norm_num)
  by_cases big : m ≤ 60000
  · apply (aux 8500 (cut 60000 8500 big (by norm_num) (by norm_num))).trans
    have u := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 15) (show (2 : ℝ) ^ 15 ≤ m by linarith)
    rw [log_pow] at u
    norm_num only [Nat.cast_ofNat] at u
    unfold exponent
    linarith only [he, tan, u, l2]
  apply (aux 9050 (cut 65536 9050 cap (by norm_num) (by norm_num))).trans
  have w := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16 / 60000)
  rw [log_div (by norm_num) (by norm_num), log_pow] at w
  norm_num only [Nat.cast_ofNat] at w
  unfold exponent
  linarith only [he, tan, w, l2, log_le_log (by norm_num : (0 : ℝ) < 60000) (le_of_not_ge big)]

private lemma improve {m : ℝ} (hm : 2 ≤ m) (cap : m ≤ 65536) :
    m ^ exponent - m ^ (1.820887 : ℝ) ≤ saving m := by
  have hp : 0 < m := by linarith
  have hq := rpow_pos_of_pos hp exponent
  have hr : 0 < ratio m := div_pos (by positivity) hq
  have he : log (ratio m) = (2 - exponent) * log m := by
    unfold ratio
    rw [log_div (by positivity) hq.ne', log_rpow hp, log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  have r := mul_le_mul_of_nonneg_left (reduction hm cap he) hp.le
  have u : m * m ^ (exponent - 1) = m ^ exponent := by
    calc
      _ = m ^ (1 : ℝ) * m ^ (exponent - 1) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hp]; ring_nf
  rw [exp_neg, exp_log hr, ← mul_assoc m _ (log m), mul_left_comm m (exponent - 1.820887), u] at r
  have q := log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos hp (1.820887 : ℝ)) hq)
  rw [log_div (rpow_pos_of_pos hp _).ne' hq.ne', log_rpow hp, log_rpow hp] at q
  have v := mul_le_mul_of_nonneg_right q hq.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne'] at v
  unfold saving
  rw [one_div]
  linarith only [r, v]

variable {G : Type} [AddCommGroup G]

open scoped Classical in
/-- No condition on a fourth projection. The size cutoff applies only
to the largest of the three given projections. -/
theorem bounded (E : Finset (G × G)) (M : ℕ)
    (hx : (E.image Prod.fst).card ≤ M) (hy : (E.image Prod.snd).card ≤ M)
    (hs : (E.image (fun p => p.1 + p.2)).card ≤ M) (cap : M ≤ 65536) :
    ((E.image (fun p => p.1 - p.2)).card : ℝ) ≤ (M : ℝ) ^ (1.820887 : ℝ) := by
  rcases E.eq_empty_or_nonempty with h | h
  · rw [h, image_empty, card_empty, Nat.cast_zero]
    positivity
  let m := max (max (E.image Prod.fst).card (E.image Prod.snd).card)
    (E.image (fun p => p.1 + p.2)).card
  have hm : m ≤ M := max_le (max_le hx hy) hs
  have hp : 0 < m := (card_pos.mpr (h.image Prod.fst)).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  refine le_trans ?_ (rpow_le_rpow (by positivity : (0 : ℝ) ≤ (m : ℝ)) (Nat.cast_le.mpr hm)
    (by norm_num : (0 : ℝ) ≤ 1.820887))
  have hb := three_slope E h
  change ((E.image (fun p => p.1 - p.2)).card : ℝ) + saving m ≤ (m : ℝ) ^ exponent at hb
  by_cases h₂ : 2 ≤ m
  · linarith only [hb, improve (m := m) (by exact_mod_cast h₂) (by exact_mod_cast hm.trans cap)]
  have h₁ : m = 1 := by omega
  rw [h₁] at hb ⊢
  simpa [saving, ratio] using hb

theorem bounded_comparison : 1820887 * 27996800957 < 50979016515 * 1000000 := by decide

end KatzTao.Three
