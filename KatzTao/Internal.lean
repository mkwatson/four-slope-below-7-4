module

public import KatzTao.Local

/-! A single core supporting the translates and all the witnesses to
the partner counts. The lists are recomputed after each deletion. -/
@[expose] public section
namespace KatzTao.Local
open Finset
open KatzTao.Walk
open KatzTao.Splice
noncomputable section

variable {Q U : Family} {r : Rank} {E : Edges ℝ} {M P B : ℕ}

def charge (U : Family) :=
  (U.image sums).card + (U.image left).card + (U.image right).card

lemma charge_mono (hs : Q ⊆ U) : charge Q ≤ charge U :=
  Nat.add_le_add (Nat.add_le_add (card_le_card (image_mono _ hs))
    (card_le_card (image_mono _ hs))) (card_le_card (image_mono _ hs))

lemma charge_bound (g : Graph E M) : charge (states E) ≤ 3*M^2 := by
  let Y := E.image Prod.snd
  let T := E.image fun e => e.1+2*e.2
  have hm : (T ×ˢ Y).card ≤ M^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul g.t g.y
  have hl : ((states E).image left).card ≤ M^2 := by
    refine (card_le_card ?_).trans hm
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_states.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,h₂,rfl⟩,mem_image.mpr ⟨_,h₁,rfl⟩⟩
  have hr : ((states E).image right).card ≤ M^2 := by
    refine (card_le_card ?_).trans hm
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_states.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,h₁,rfl⟩,mem_image.mpr ⟨_,h₂,rfl⟩⟩
  have hs := sum_image g (Finset.Subset.refl _)
  unfold charge
  omega

def removeBoth (U W : Family) := U \ (W ∪ W.image Walk.flip)

lemma remove_size (U W : Family) : U.card ≤ (removeBoth U W).card + 2*W.card := by
  have h := card_le_card_sdiff_add_card (s := U) (t := W ∪ W.image Walk.flip)
  have hi : (W.image Walk.flip).card ≤ W.card := card_image_le
  have hu := card_union_le W (W.image Walk.flip)
  unfold removeBoth
  omega

lemma remove_flip {W : Family} (hf : ∀ v ∈ U, Walk.flip v ∈ U) :
    ∀ v ∈ removeBoth U W, Walk.flip v ∈ removeBoth U W := by
  intro v hv
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨hf _ hm,?_⟩
  intro h
  apply hn
  rcases mem_union.mp h with h | h
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)
  · obtain ⟨w,hw,he⟩ := mem_image.mp h
    have eq : w = v := congrArg Walk.flip he
    exact mem_union_left _ (eq ▸ hw)

lemma trim (hs : U ⊆ states E) (hf : ∀ v ∈ U, Walk.flip v ∈ U)
    (hc : ¬ Core E U (2*B)) :
    ∃ W ⊆ U, W.Nonempty ∧ W.card < 2*B ∧ charge (removeBoth U W) < charge U := by
  have h : ∃ f, (f = sums ∨ f = left ∨ f = right) ∧ ¬ Thick U f (2*B) := by
    by_contra! hn
    exact hc ⟨⟨hs,hn _ (.inl rfl),hn _ (.inr (.inl rfl)),hn _ (.inr (.inr rfl))⟩,hf⟩
  obtain ⟨f,he,hf'⟩ := h
  unfold Thick at hf'
  push Not at hf'
  obtain ⟨a,ha,ht⟩ := hf'
  let W := U.filter fun v => f v = a
  have hn : W.Nonempty := by
    obtain ⟨v,hv,e⟩ := mem_image.mp ha
    exact ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
  refine ⟨W,filter_subset _ _,hn,ht,?_⟩
  have hsub : removeBoth U W ⊆ U := sdiff_subset
  have hlt : ((removeBoth U W).image f).card < (U.image f).card := by
    refine card_lt_card ⟨image_mono _ hsub,?_⟩
    intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp (h ha)
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_filter.mpr ⟨hsub hv,e⟩))
  have h₁ := card_le_card (image_mono sums hsub)
  have h₂ := card_le_card (image_mono left hsub)
  have h₃ := card_le_card (image_mono right hsub)
  unfold charge
  rcases he with rfl|rfl|rfl <;> omega

lemma peel (hs : U ⊆ states E) (hf : ∀ v ∈ U, Walk.flip v ∈ U) (P B : ℕ) :
    ∃ R ⊆ U, Core E R (2*B) ∧ (∀ v ∈ R, ¬ small R P v) ∧
      ∃ Q ⊆ U, (∃ r, ordered Q P r) ∧
        U.card ≤ R.card + 2*Q.card + 4*B*charge U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hc : Core E U (2*B)
    · by_cases h : ∀ v ∈ U, ¬ small U P v
      · exact ⟨U,Finset.Subset.refl _,hc,h,∅,empty_subset _,
          ⟨fun _ => 0,by simp [ordered]⟩,by simp⟩
      push Not at h
      obtain ⟨v,hv,hsm⟩ := h
      let S := removeBoth U {v}
      have hu : S ⊆ U := sdiff_subset
      have hn : v ∉ S := fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_singleton_self v))
      have hlt : S ⊂ U := ⟨hu,fun h => hn (h hv)⟩
      obtain ⟨R,hr,c,ha,Q,hq,⟨r,ho⟩,hsize⟩ :=
        ih S hlt (hu.trans hs) (remove_flip hf)
      refine ⟨R,hr.trans hu,c,ha,insert v Q,insert_subset hv (hq.trans hu),?_,?_⟩
      · let m := Q.sup r
        -- Give the new deletion a strictly higher rank than every later one.
        let r₁ : Rank := fun w => if w = v then m+1 else r w
        refine ⟨r₁,?_⟩
        intro w hwfull
        rcases mem_insert.mp hwfull with he|hw
        · subst w
          exact small_mono ((filter_subset _ _).trans (insert_subset hv (hq.trans hu))) hsm
        · have hwv : w ≠ v := by rintro rfl; exact hn (hq hw)
          apply small_mono _ (ho w hw)
          intro z hz
          obtain ⟨hz,hrz⟩ := mem_filter.mp hz
          have hwm : r w ≤ m := le_sup (f := r) hw
          simp only [r₁,ite_eq_right hwv] at hrz
          have hzv : z ≠ v := by
            rintro rfl
            rw [ite_eq_left rfl] at hrz
            omega
          rw [ite_eq_right hzv] at hrz
          exact mem_filter.mpr ⟨(mem_insert.mp hz).resolve_left hzv,hrz⟩
      · have hnv : v ∉ Q := fun h => hn (hq h)
        have hf' : U.card ≤ S.card + 2 := by simpa using remove_size U {v}
        have hm := Nat.mul_le_mul_left (4*B) (charge_mono hu)
        rw [card_insert_of_notMem hnv]
        omega
    · obtain ⟨W,hw,⟨v,hv⟩,ht,hc'⟩ := trim hs hf hc
      let S := removeBoth U W
      have hu : S ⊆ U := sdiff_subset
      have hlt : S ⊂ U := ⟨hu,fun h => (mem_sdiff.mp (h (hw hv))).2 (mem_union_left _ hv)⟩
      obtain ⟨R,hr,c,ha,Q,hq,ho,hsize⟩ :=
        ih S hlt (hu.trans hs) (remove_flip hf)
      refine ⟨R,hr.trans hu,c,ha,Q,hq.trans hu,ho,?_⟩
      have hcost : 4*B*(charge S + 1) ≤ 4*B*charge U :=
        Nat.mul_le_mul_left _ hc'
      rw [mul_add,mul_one] at hcost
      have hsize' : U.card ≤ S.card + 2*W.card := remove_size U W
      omega

theorem internal (g : Graph E M) {k H : ℕ} (hm : 0 < M)
    (hB : 19*M^3*B ≤ E.card^2) (hp : P^20 ≤ B^21)
    (hk : 2*k+1 ≤ B) (hh : 2*H*M^k ≤ (2*B)^k*B^(k+1)) :
    ∃ R, Core E R (2*B) ∧ M^2*B ≤ R.card ∧ (∀ v ∈ R, ¬ small R P v) ∧
      M^2 * B^(k+1) ≤ (blocks R k).card ∧
      (blocks R k).card ≤ 2*(rich R k H).card ∧
      (2*B)*(rich R k H).card ≤ M*((rich R k H).image track).card := by
  have hf : ∀ v ∈ states E, Walk.flip v ∈ states E := by
    intro v hv
    obtain ⟨a,b⟩ := mem_states.mp hv
    exact mem_states.mpr ⟨b,a⟩
  obtain ⟨R,_,c,hl,Q,hq,⟨r,ho⟩,hs⟩ := peel (Finset.Subset.refl _) hf P B
  have h₁ := ordered_bound g hq ho (show 0 < B by omega) hp
  have h₂ := Nat.mul_le_mul_left (4*B) (charge_bound g)
  have h₃ : 19*M^2*B ≤ (states E).card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (show M*(19*M^2*B) = 19*M^3*B by ring).le.trans (hB.trans (state_count g))
  have hr : M^2*B ≤ R.card := by nlinarith only [hs,h₁,h₂,h₃]
  exact ⟨R,c,hr,hl,rich_in_core g c hr hk hh⟩

/-- An explicit dichotomy at the requested exponent. The second case
requires many repeated tracks, with every partner list tested internally. -/
theorem alternative_174 (E : Edges ℝ) {H : ℕ} (hp : P^125 ≤ (scale E)^63)
    (hh : H^5 ≤ (scale E)^2) :
    (diffs E).card^50 ≤ 95^25 * (scale E)^87 ∨
    ∃ F ⊆ E, Graph F (scale E) ∧ F.card = (diffs E).card ∧
      ∃ B : ℕ, 5 ≤ B ∧ (scale E)^12 ≤ B^25 ∧
      ∃ R, Core F R (2*B) ∧ (scale E)^2*B ≤ R.card ∧
        (∀ v ∈ R, ¬ small R P v) ∧
        (scale E)^2*B^3 ≤ (blocks R 2).card ∧
        (blocks R 2).card ≤ 2*(rich R 2 H).card ∧
        (2*B)*(rich R 2 H).card ≤ scale E*((rich R 2 H).image track).card := by
  obtain ⟨F,hf,g,he⟩ := transversal E
  let M := scale E
  by_cases h : F.card^50 ≤ 95^25 * M^87
  · exact Or.inl (he ▸ h)
  right
  refine ⟨F,hf,g,he,?_⟩
  have hm : 0 < M := by
    by_contra! hn
    have hz : M = 0 := by omega
    have hs : F.card^2 ≤ M * (states F).card := state_count g
    have hz' : F.card = 0 := by simpa [hz] using hs
    simp [hz'] at h
  let B := F.card^2 / (19*M^3)
  have hd : 0 < 19*M^3 := by positivity
  have hb : 19*M^3*B ≤ F.card^2 := Nat.mul_div_le _ _
  have hu : F.card^2 < 19*M^3*(B+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self B)
  have cut (u : ℕ) (hu' : B+1 ≤ 5*u) : M^12 < u^25 := by
    by_contra! hx
    apply h
    calc
      _ = (F.card^2)^25 := by rw [← pow_mul]
      _ ≤ (19*M^3*(5*u))^25 :=
        Nat.pow_le_pow_left (hu.le.trans (Nat.mul_le_mul_left _ hu')) _
      _ = 95^25 * M^75 * u^25 := by
        rw [show 19*M^3*(5*u) = 95*M^3*u by ring,mul_pow,mul_pow,← pow_mul]
      _ ≤ 95^25 * M^75 * M^12 := Nat.mul_le_mul_left _ hx
      _ = _ := by rw [mul_assoc,← pow_add]
  have h5 : 5 ≤ B := by
    by_contra! hlt
    have hu' := cut 1 (by omega)
    rw [one_pow] at hu'
    exact (not_lt_of_ge (Nat.one_le_iff_ne_zero.mpr (by positivity))) hu'
  have hb' := (cut B (by omega)).le
  refine ⟨B,h5,hb',?_⟩
  have h₁ : P^20 ≤ B^21 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp
    calc
      _ = (P^125)^4 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (M^63)^4 := Nat.pow_le_pow_left hp _
      _ = (M^12)^21 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (B^25)^21 := Nat.pow_le_pow_left hb' _
      _ = _ := by rw [← pow_mul, ← pow_mul]
  have h₂ : H*M^2 ≤ B^5 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = H^5 * M^10 := by rw [mul_pow, ← pow_mul]
      _ ≤ M^2 * M^10 := Nat.mul_le_mul_right _ hh
      _ = M^12 := by rw [← pow_add]
      _ ≤ B^25 := hb'
      _ = _ := by rw [← pow_mul]
  apply internal g hm hb h₁ (k := 2) h5
  change 2*H*M^2 ≤ (2*B)^2*B^3
  nlinarith only [h₂,Nat.zero_le (B^5)]

end
end KatzTao.Local
