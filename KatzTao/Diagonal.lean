module

public import KatzTao.Record.Public

/-! The diagonal in a conditional pair of ordinates. Entropy on this pair
can be charged at a discount even for a completely irregular graph. -/

@[expose] public section

noncomputable section
namespace KatzTao.Three
open Finset Real C3b

/-- Use the same classical equality on pairs as in the conditional copy construction. -/
local instance (priority := 2000) eqChoice (α : Type) : DecidableEq (α × α) :=
  fun _ _ => Classical.propDecidable _

variable {G : Type}
  {F : Finset (G × G)} {T : FinProb ((G × G) × (G × G))}

open scoped Classical in
private lemma atom {Ω : Type} (P : FinProb Ω) (x : Ω) (hx : x ∈ P.supp) :
    P.push id x = P.w x := by
  have e : P.supp.filter (fun y => id y = x) = {x} := by ext y; simp; grind
  unfold FinProb.push
  rw [e, sum_singleton]

open scoped Classical in
/-- Probability of equality for two uniform row samples. A nonempty row of
any length contributes exactly one divided by the total number of edges. -/
lemma diagonal (hn : F.Nonempty) (h : Copy (uniform F hn) Prod.fst T) :
    T.avg (fun p => if p.1.2 = p.2.2 then 1 else 0) =
      ((F.image Prod.fst).card : ℝ) / F.card := by
  let P := uniform F hn
  let L : ℝ := F.card
  have hL : 0 < L := by unfold L; exact_mod_cast card_pos.mpr hn
  have pw (i) (hi : i ∈ F) : P.w i = L⁻¹ := by simp [P, uniform, L, hi]
  have term (i) (hi : i ∈ F) :
      T.w (i, i) = (P.w i * (1 / P.push Prod.fst i.1)) / L := by
    have eq : T.push id (i, i) =
        P.push id i * P.push id i / P.push Prod.fst i.1 :=
      h.joint id id (fun _ _ _ _ e => congrArg Prod.fst e)
        (fun _ _ _ _ e => congrArg Prod.fst e) i hi i hi rfl
    rw [atom P i hi, pw i hi] at eq
    have hm : (i, i) ∈ T.supp := by
      by_contra he
      have zero : T.push id (i, i) = 0 := by
        unfold FinProb.push
        rw [show T.supp.filter (fun y => id y = (i, i)) = ∅ by
          ext y; simp; grind, sum_empty]
      have pos := P.push_pos Prod.fst i hi (by rw [pw i hi]; positivity)
      exact (ne_of_gt (show 0 < L⁻¹ * L⁻¹ / P.push Prod.fst i.1 by
        exact div_pos (mul_pos (inv_pos.mpr hL) (inv_pos.mpr hL)) pos)) (eq.symm.trans zero)
    rw [atom T _ hm] at eq
    rw [eq, pw i hi]
    ring
  have off (p) (hp : p ∈ T.supp) : p.1.2 = p.2.2 ↔ p.1 = p.2 :=
    ⟨fun e => Prod.ext (h.mem _ hp).2.2.symm e, fun e => congrArg Prod.snd e⟩
  have reduce : T.avg (fun p => if p.1.2 = p.2.2 then 1 else 0) =
      ∑ i ∈ F, T.w (i, i) := by
    rw [FinProb.avg]
    calc
      _ = ∑ p ∈ T.supp, ∑ i ∈ F, if p = (i, i) then T.w p else 0 := by
        apply sum_congr rfl
        intro p hp
        by_cases e : p.1 = p.2
        · rw [ite_eq_left ((off p hp).mpr e), mul_one, sum_eq_single_of_mem p.1 (show p.1 ∈ F from
            (h.mem _ hp).1)]
          · rw [ite_eq_left (show p = (p.1, p.1) from Prod.ext rfl e.symm)]
          · intro i _ hne
            exact ite_eq_right fun hi => hne (congrArg Prod.fst hi).symm
        · rw [ite_eq_right (mt (off p hp).mp e), mul_zero]
          symm
          exact sum_eq_zero fun i _ => ite_eq_right fun hi => e (by rw [hi])
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        by_cases e : (i, i) ∈ T.supp
        · rw [sum_eq_single_of_mem (i, i) e (by intro p _ hp; simp [hp]), ite_eq_left rfl]
        · rw [T.outside _ e]
          exact sum_eq_zero fun p hp => ite_eq_right fun hh : p = (i, i) => e (hh ▸ hp)
  have av : P.avg (fun i => 1 / P.push Prod.fst i.1) = ((F.image Prod.fst).card : ℝ) := by
    rw [← P.group Prod.fst (fun x => 1 / P.push Prod.fst x)]
    have p : P.supp = F := rfl
    rw [p]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) ?_]
    · simp
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have pos := P.push_pos Prod.fst i hi (by rw [pw i hi]; positivity)
    exact mul_one_div_cancel (ne_of_gt pos)
  rw [reduce, sum_congr rfl term]
  simp only [div_eq_mul_inv, ← sum_mul]
  simpa only [div_eq_mul_inv, FinProb.avg, P, uniform, L] using congrArg (fun t => t / L) av

open scoped Classical in
/-- Test against a law that gives diagonal cells r times the weight of
off-diagonal cells. Compare the normalizer with the uniform one. -/
lemma discount {M : ℕ} (hn : F.Nonempty) (h : Copy (uniform F hn) Prod.fst T)
    (hb : (F.image Prod.snd).card ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    ent T (fun p => (p.1.2, p.2.2)) +
      log r * ((F.image Prod.fst).card / (F.card : ℝ)) ≤
    2 * log M + (r - 1) / M := by
  let B := F.image Prod.snd
  let Z : ℝ := M ^ 2 + (r - 1) * M
  let w (p : G × G) := (if p.1 = p.2 then r else 1) / Z
  let f := fun p : (G × G) × (G × G) => (p.1.2, p.2.2)
  have hm : (0 : ℝ) < M := by exact_mod_cast (card_pos.mpr (hn.image Prod.snd)).trans_le hb
  have hx : 0 ≤ r - 1 := by linarith
  have hr' : 0 < r := by linarith
  have hz : 0 < Z := by unfold Z; positivity
  have hw (p) : 0 < w p := div_pos (by split <;> positivity) hz
  have total : ∑ p ∈ T.supp.image f, w p ≤ 1 := by
    have sub : T.supp.image f ⊆ B ×ˢ B := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_image.mpr ⟨i.1, (h.mem _ hi).1, rfl⟩,
        mem_image.mpr ⟨i.2, (h.mem _ hi).2.1, rfl⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => (hw p).le)).trans ?_
    have e (p : G × G) : w p = (1 + if p.1 = p.2 then r - 1 else 0) / Z := by
      unfold w
      split <;> ring
    simp_rw [e]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hz, one_mul, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_product, Nat.cast_mul, mul_one, sum_product]
    have hs (i) (hi : i ∈ B) :
        ∑ j ∈ B, (if (i, j).1 = (i, j).2 then r - 1 else 0) = r - 1 := by simp [hi]
    rw [sum_congr rfl hs, sum_const, nsmul_eq_mul]
    have hB : (B.card : ℝ) ≤ M := by exact_mod_cast hb
    unfold Z
    rw [sq, mul_comm (r - 1)]
    gcongr
  have key := gibbs T f w (fun i => (hw i).le) (fun i _ _ => hw _) total
  have calcAvg : T.avg (fun p => -log (w (f p))) =
      log Z - log r * ((F.image Prod.fst).card / (F.card : ℝ)) := by
    rw [← diagonal hn h, ← T.avg_mul, ← T.avg_const (log Z), ← T.avg_sub]
    apply T.avg_congr
    intro p _
    dsimp only [w, f]
    split
    · rw [log_div hr'.ne' hz.ne']; ring
    · rw [log_div one_ne_zero hz.ne', log_one]; ring
  have norm : log Z ≤ 2 * log M + (r - 1) / M := by
    have e := log_le_sub_one_of_pos (div_pos hz (pow_pos hm 2))
    rw [log_div hz.ne' (pow_pos hm 2).ne', log_pow] at e
    have u : Z / (M : ℝ) ^ 2 - 1 = (r - 1) / M := by unfold Z; field_simp; ring
    rw [u] at e
    norm_num only [Nat.cast_ofNat] at e
    linarith
  rw [calcAvg] at key
  change ent T f + _ ≤ _
  linarith only [key, norm]

end KatzTao.Three
