module

public import KatzTao.Diagonal

/-! A strict finite-size improvement to the three-input power inequality.
The coefficient of the saving is the weight of row 7 in the certificate. -/

@[expose] public section

noncomputable section
namespace KatzTao.Three
open C3b Finset Real

/-- Exponent in the three-projection inequality. -/
def exponent : ℝ := 5435582 / 2985125

/-- Ratio of the quadratic bound to the power bound. -/
def ratio (m : ℝ) : ℝ := m ^ 2 / (m ^ exponent)

/-- Logarithmic saving in the diagonal estimate. -/
def saving (m : ℝ) : ℝ :=
  (623574 / 2985125) * m * (log (ratio m) - 1 + 1 / ratio m)

private lemma basic {m : ℝ} (hm : 1 ≤ m) :
    1 ≤ ratio m ∧ log (ratio m) ≤ m ^ exponent / m ∧
      m ^ exponent * (ratio m - 1) / m = m * (1 - 1 / ratio m) := by
  have hp : 0 < m := by linarith
  have hu := rpow_pos_of_pos hp exponent
  have h₁ : m ^ exponent ≤ m ^ 2 := by
    calc
      _ ≤ m ^ ((2 : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le hm (by norm_num [exponent])
      _ = m ^ 2 := rpow_natCast ..
  have h₂ : m ^ 3 ≤ m ^ exponent * m ^ exponent := by
    rw [← rpow_add hp]
    calc
      _ = m ^ ((3 : ℕ) : ℝ) := (rpow_natCast ..).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hm (by norm_num [exponent])
  have r := (one_le_div hu).mpr h₁
  refine ⟨r, ?_, ?_⟩
  · have h₃ : ratio m ≤ m ^ exponent / m := by
      apply (div_le_div_iff₀ hu hp).mpr
      linarith only [h₂]
    exact (log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one r)).trans (by
      change ratio m - 1 ≤ _; linarith)
  · unfold ratio
    field_simp

theorem saving_pos {m : ℝ} (hm : 1 < m) : 0 < saving m := by
  have hp : 0 < m := by linarith
  have hr : 1 < ratio m := by
    apply (one_lt_div (rpow_pos_of_pos hp exponent)).mpr
    calc
      _ < m ^ ((2 : ℕ) : ℝ) := rpow_lt_rpow_of_exponent_lt hm (by norm_num [exponent])
      _ = m ^ 2 := rpow_natCast ..
  have h : 0 < 1 / ratio m := one_div_pos.mpr (by linarith)
  have k := Real.log_lt_sub_one_of_pos h (ne_of_lt ((div_lt_one (by linarith : 0 < ratio m)).mpr
      hr))
  rw [one_div, log_inv] at k
  unfold saving
  have he : 0 < log (ratio m) - 1 + 1 / ratio m := by rw [one_div]; linarith
  positivity

lemma ratio_ge_one {M : ℝ} (hM : 1 ≤ M) : 1 ≤ ratio M := (basic hM).1

lemma from_log_gain {A L M g : ℝ} (hg : g ≤ 1) (hM : 1 ≤ M) (hA : 0 < A) (ha : A ≤ M)
    (hL : 0 < L) (hU : L ≤ M ^ exponent)
    (h : 2985125 * log L + 267387 * g + 623574 * (log (ratio M) * (A / L)) ≤
      2049390 * log A + 3386192 * log M + 623574 * ((ratio M - 1) / M)) :
    L + saving M + 267387 / 2985125 * L * g ≤ M ^ exponent := by
  let U := M ^ exponent
  let r := ratio M
  have hm : 0 < M := by linarith
  have hu : 0 < U := rpow_pos_of_pos hm _
  obtain ⟨hr, hlog, h₀⟩ := basic hM
  change 1 ≤ r at hr
  change log r ≤ U / M at hlog
  change U * (r - 1) / M = M * (1 - 1 / r) at h₀
  have bound := (le_div_iff₀ hm).mp hlog
  have nonneg : 0 ≤ M * (1 - 1 / r) :=
    h₀ ▸ div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hr)) hm.le
  change L + 623574 / 2985125 * M * (log r - 1 + 1 / r) + 267387 / 2985125 * L * g ≤ U
  by_cases small : 2 * L ≤ U
  · linarith only [bound, small, nonneg, hu, mul_le_mul_of_nonneg_left hg hL.le]
  have slack : (M - A) * log r ≤ 2 * L * (log M - log A) := by
    have k := log_le_sub_one_of_pos (div_pos hA hm)
    rw [log_div hA.ne' hm.ne'] at k
    have w : (M - A) / M ≤ log M - log A := by
      rw [sub_div, div_self hm.ne']
      linarith only [k]
    calc
      _ ≤ (M - A) * (U / M) := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ha)
      _ = U * ((M - A) / M) := by ring
      _ ≤ U * (log M - log A) := mul_le_mul_of_nonneg_left w hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge small)
        (sub_nonneg.mpr (log_le_log hA ha))
  have lu : 2985125 * log U = 5435582 * log M := by
    unfold U
    rw [log_rpow hm]
    unfold exponent
    ring
  have dv := log_le_sub_one_of_pos (div_pos hu hL)
  rw [log_div hu.ne' hL.ne'] at dv
  have li := mul_le_mul_of_nonneg_right dv hL.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hL.ne'] at li
  change 2985125 * log L + 267387 * g + 623574 * (log r * (A / L)) ≤
    2049390 * log A + 3386192 * log M + 623574 * ((r - 1) / M) at h
  have adj : L * (log r * (A / L)) = log r * A := by field_simp
  have ff : L * ((r - 1) / M) ≤ M * (1 - 1 / r) := by
    rw [← h₀, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hU (div_nonneg (sub_nonneg.mpr hr) hm.le)
  have da := mul_nonneg hL.le (sub_nonneg.mpr (log_le_log hA ha))
  linarith only [mul_le_mul_of_nonneg_left h hL.le, adj, ff, slack, da, li, congrArg (L*·) lu]

private lemma from_log {A L M : ℝ} (hM : 1 ≤ M) (hA : 0 < A) (ha : A ≤ M)
    (hL : 0 < L) (hU : L ≤ M ^ exponent)
    (h : 2985125 * log L + 623574 * (log (ratio M) * (A / L)) ≤
      2049390 * log A + 3386192 * log M + 623574 * ((ratio M - 1) / M)) :
    L + saving M ≤ M ^ exponent := by
  simpa using from_log_gain (g := 0) (by norm_num) hM hA ha hL hU (by simpa using h)

variable {G : Type} [AddCommGroup G]

open scoped Classical in
/-- Uniform transversals may have fewer than M distinct rows. Retain their
actual number A in both the logarithmic bound and the diagonal correction. -/
theorem graph {F : Finset (G × G)} {M : ℕ} (hn : F.Nonempty)
    (hi : Set.InjOn (fun p : G × G => p.1 - p.2) F)
    (hx : (F.image Prod.fst).card ≤ M) (hy : (F.image Prod.snd).card ≤ M)
    (hs : (F.image (fun p => p.1 + p.2)).card ≤ M) :
    (F.card : ℝ) + saving M ≤ (M : ℝ) ^ exponent := by
  let P := uniform F hn
  have hi' : DiffInj P Prod.fst Prod.snd :=
    fun _ hh _ hk e => Prod.ext_iff.mp (hi hh hk e)
  obtain ⟨T, h, c⟩ := certificate_pair P _ _ hi'
  have xy : ent P (fun p => (p.1, p.2)) = log F.card := uniform_id F hn
  let A := (F.image Prod.fst).card
  have x : ent P Prod.fst ≤ log A :=
    ent_bound P _ (F.image Prod.fst) _ (fun p hp => mem_image_of_mem _ hp) le_rfl
  have y : ent P Prod.snd ≤ log M :=
    ent_bound P _ _ _ (fun p hp => mem_image_of_mem _ hp) hy
  have z : ent P (fun p => p.1 + p.2) ≤ log M :=
    ent_bound P _ _ _ (fun p hp => mem_image_of_mem _ hp) hs
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (card_pos.mpr (hn.image Prod.fst)).trans_le hx
  have k := discount hn h hy (basic hM).1
  have hU : (F.card : ℝ) ≤ (M : ℝ) ^ exponent := by
    have hb := (c_all_abelian_upper_bound F).2
    rw [card_image_of_injOn hi] at hb
    refine hb.trans ?_
    exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr (max_le (max_le hx hy) hs)) (by norm_num)
  apply from_log (A := A) hM (by exact_mod_cast card_pos.mpr (hn.image Prod.fst))
    (by exact_mod_cast hx) (by exact_mod_cast card_pos.mpr hn) hU
  rw [xy] at c
  unfold A at *
  linarith only [x, y, z, c, k]

open scoped Classical in
/-- An additive saving at the published exponent on every nonempty graph. -/
theorem three_slope (E : Finset (G × G)) (he : E.Nonempty) :
    let M := max (max (E.image Prod.fst).card (E.image Prod.snd).card)
      (E.image (fun p => p.1 + p.2)).card
    ((E.image (fun p => p.1 - p.2)).card : ℝ) + saving M ≤ (M : ℝ) ^ exponent := by
  let d := fun p : G × G => p.1 - p.2
  have hs : Set.SurjOn d (E : Set (G × G)) (E.image d) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨i, hi, rfl⟩
  obtain ⟨F, hf, hi, eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hn : F.Nonempty := by
    by_contra! h
    rw [h, image_empty] at eq
    exact (he.image d).ne_empty eq.symm
  have e : F.card = (E.image d).card := (card_image_of_injOn hi).symm.trans (congrArg card eq)
  have h (f : G × G → G) := card_le_card (image_mono f (show F ⊆ E from hf))
  dsimp only
  rw [← e]
  exact graph hn hi ((h _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((h _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    ((h _).trans (le_max_right _ _))

end KatzTao.Three
