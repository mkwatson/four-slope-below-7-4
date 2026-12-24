module

public import KatzTao.Fixed.Alternative

/-! Uniform transport and a matching upper bound for the number of raw
readings. The first collision decodes both states. Every later join uses
the already decoded key and one new ordinate. -/
@[expose] public section

namespace KatzTao.Fixed.Walk
open Finset
variable {G : Type} [CommRing G] [DecidableEq G] {M D k B : ℕ}
variable {E : Edges G} {R : Finset (State G)} {l r : Trail G}

/-- Sum over sources of the uniform resampling average equals the sum
over targets. This statement precedes any ban on repeated colours. -/
theorem stationary (c : Core E R D) {F : Type} [Field F] [CharZero F]
    (f : State G → F) :
    (∑ x ∈ R, (∑ y ∈ R with left y = right x, f y) /
      ((R.filter fun y => left y = right x).card : F)) = ∑ y ∈ R, f y := by
  let C (u : G × G) := R.filter fun y => left y = u
  let avg (u : G × G) := (∑ y ∈ C u, f y) / ((C u).card : F)
  have hm : ∀ x ∈ R, left x ∈ R.image left := fun _ => mem_image_of_mem _
  calc
    _ = ∑ x ∈ R, avg (left x) := by
      apply sum_bij' (fun x _ => flip x) (fun x _ => flip x) c.symm c.symm
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
    _ = ∑ u ∈ R.image left, ∑ x ∈ C u, f x := by
      rw [← sum_fiberwise_of_maps_to' hm avg]
      apply sum_congr rfl
      intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      have hp : 0 < (C (left x)).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      have hn : ((C (left x)).card : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      change (∑ _ ∈ C (left x), avg (left x)) = _
      rw [sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn
    _ = _ := sum_fiberwise_of_maps_to hm f

/-- Second ordinates of the states after the initial state. -/
def tailLetters (l : Trail G) := l.tail.map (fun x => x.2.2)

/-- Initial sums followed by the letters of the tail. -/
def code (l : Trail G) := (sums (start l), tailLetters l)

private theorem head_letters (hl : l ∈ blocks R k) (hr : r ∈ blocks R k)
    (he : l.map (fun x => x.2.2) = r.map (fun x => x.2.2)) :
    (start l).2.2 = (start r).2.2 ∧ tailLetters l = tailLetters r := by
  have e₁ := (shape hl).2
  have e₂ := (shape hr).2
  cases l <;> cases r <;> simp_all [start, tailLetters]

private theorem from_head (hl : l ∈ blocks R k) (hr : r ∈ blocks R k)
    (he : start l = start r) (ht : tailLetters l = tailLetters r) : l = r := by
  induction k generalizing l r with
  | zero =>
    obtain ⟨x, _, rfl⟩ := mem_zero.mp hl
    obtain ⟨y, _, rfl⟩ := mem_zero.mp hr
    exact congrArg (fun z => [z]) he
  | succ k ih =>
    obtain ⟨x, _, t, hm, hx, _, rfl⟩ := mem_next.mp hl
    obtain ⟨y, _, u, hn, hy, _, rfl⟩ := mem_next.mp hr
    change x = y at he
    subst y
    obtain ⟨hb, hc⟩ := head_letters hm hn ht
    have hkey := hx.symm.trans hy
    have hs : start t = start u := by
      have h₁ := congrArg Prod.fst hkey
      have h₂ := congrArg Prod.snd hkey
      simp only [left] at h₁ h₂
      exact Prod.ext (by linear_combination h₁ - 2 * hb) (Prod.ext h₂ hb)
    exact congrArg (List.cons x) (ih hm hn hs hc)

/-- For k positive joins the two sums on the first state and one new
ordinate per join suffice. No extra level reading is needed. -/
theorem decode_block (g : Graph E M) (c : Core E R D) (k : ℕ) :
    Set.InjOn (code (G := G)) (blocks R (k + 1) : Set (Trail G)) := by
  intro l hl r hr he
  obtain ⟨x, _, t, hm, hx, _, rfl⟩ := mem_next.mp hl
  obtain ⟨y, _, u, hn, hy, _, rfl⟩ := mem_next.mp hr
  obtain ⟨hσ, ht⟩ := Prod.mk.inj he
  change sums x = sums y at hσ
  obtain ⟨hb, hc⟩ := head_letters hm hn ht
  have hu : leave (sums (flip (start t))) = leave (sums (flip (start u))) := by
    change enter (sums (start t)) = enter (sums (start u))
    rw [← (link hx).1, ← (link hy).1, hσ]
  have eq := decode g (mem_states.mp (c.sub (c.symm _ (shape hm).1)))
    (mem_states.mp (c.sub (c.symm _ (shape hn).1))) hu hb
  have hs : start t = start u := congrArg flip eq
  have hv := (link hx).2.2.trans ((congrArg (fun z : State G => z.2.1) hs).trans
    (link hy).2.2.symm)
  have h₁ := congrArg Prod.fst hσ
  have h₂ := congrArg Prod.snd hσ
  simp only [sums] at h₁ h₂
  have hxy : x = y := Prod.ext (by linear_combination h₂ - hv)
    (Prod.ext (by linear_combination h₁ - h₂ + hv) hv)
  exact congrArg₂ List.cons hxy (from_head hm hn hs hc)

end KatzTao.Fixed.Walk
