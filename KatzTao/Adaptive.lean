module

public import KatzTao.Menu

/-! Lower bound for arbitrary side records and arbitrary plan selection. -/
@[expose] public section

namespace KatzTao
variable {I J P A B : Type} [Fintype P] [DecidableEq P] [Fintype A] {N : ℕ}

/-- Overwrite the hidden digit with an arbitrary extra letter. The plan,
modified word and side information still recover the original record. -/
theorem side_cost (f : P → (P → Fin N) → B)
    (hf : ∀ p x y, Off p x y → f p x = f p y)
    (plan : (P → Fin N) → P) (side : (P → Fin N) → A)
    (hi : Function.Injective (fun x => (plan x, f (plan x) x, side x))) :
    N ≤ Fintype.card P * Fintype.card A := by
  by_cases hn : N = 0
  · simp [hn]
  have hp : 0 < N := Nat.pos_of_ne_zero hn
  let pack (v : (P → Fin N) × Fin N) :=
    ((plan v.1, side v.1), Function.update v.1 (plan v.1) v.2)
  have hinj : Function.Injective pack := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    simp only [pack, Prod.mk.injEq] at he
    obtain ⟨⟨he,ha⟩,hu⟩ := he
    rw [he] at hu
    have hij : i = j := by simpa using congrFun hu (plan y)
    have ho : Off (plan y) x y := by
      intro r hr
      simpa [Function.update_of_ne hr] using congrFun hu r
    have hxy := hi (a₁ := x) (a₂ := y) (by
      simp only [he, ha, hf _ _ _ ho])
    exact Prod.ext hxy hij
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at hc
  rw [mul_comm (N ^ Fintype.card P)] at hc
  exact Nat.le_of_mul_le_mul_right hc (pow_pos hp _)

/-- Even a walk-dependent choice of plan, with an arbitrary additional
message, needs a combined alphabet of size at least N. -/
theorem adaptive [DecidableEq I] [Fintype I] [Fintype J]
    (q : P → J → Read I) (h : Fintype.card J < Fintype.card I) (N : ℕ) :
    ∃ (E : Finset (ℤ × ℤ)) (z : (P → Fin N) → I → ℤ),
      Clean E ∧ E.card ≤ N ^ Fintype.card P * (Fintype.card I)^2 ∧
      Function.Injective z ∧ (∀ x, Rainbow E (z x)) ∧
      ∀ (A : Type) [Fintype A] (plan : (P → Fin N) → P) (side : (P → Fin N) → A),
        Function.Injective (fun x => (plan x, readings (q (plan x)) (z x), side x)) →
          N ≤ Fintype.card P * Fintype.card A := by
  obtain ⟨E, z, hc, he, hz, hr, hf⟩ := menu q h N
  exact ⟨E,z,hc,he,hz,hr,fun _ _ => side_cost (fun p x => readings (q p) (z x)) hf⟩

end KatzTao
