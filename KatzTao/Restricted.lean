module

public import KatzTao.Exponent

/-! Restrict the multiplicity test to trails that remain in the part with
long lists throughout. The complementary part has a power saving on its own. -/
@[expose] public section

namespace KatzTao.Splice
open Finset
open KatzTao.Walk
noncomputable section
variable {E : Edges ℝ} {M P H : ℕ}

def quiet (E : Edges ℝ) (P : ℕ) :=
  (states E).filter fun v =>
    (ts (grid E) (colour v) v.2.1).card ≤ P ∧
    (ys (grid E) (colour v) (v.1+2*v.2.1)).card ≤ P

def pairBox (p : State ℝ × State ℝ) : Box :=
  (((sums p.1).1,p.1.1),((sums p.2).2,p.2.1))

lemma same_box {p : State ℝ × State ℝ}
    (hp : p ∈ twins (quiet E P) sums) : pairBox p ∈ short (grid E) P := by
  obtain ⟨h₁,h₂,he⟩ := mem_twins.mp hp
  obtain ⟨hv,hy,_⟩ := mem_filter.mp h₁
  obtain ⟨hw,_,ht⟩ := mem_filter.mp h₂
  have source (v : State ℝ) (h : v ∈ states E) :
      ((sums v).1,v.1) ∈ grid E ∧ ((sums v).2,v.1) ∈ grid E :=
    ⟨mem_image.mpr ⟨_,(mem_states.mp h).1,rfl⟩,
     mem_image.mpr ⟨_,(mem_states.mp h).2,rfl⟩⟩
  obtain ⟨ha,hb⟩ := source _ hv
  obtain ⟨hc,hd⟩ := source _ hw
  have ec : colour p.1 = colour p.2 := by
    simp only [sums,Prod.mk.injEq] at he
    unfold colour
    linarith
  have ek : key (pairBox p) =
      (colour p.1,p.1.2.1,p.2.1+2*p.2.2.1) := by
    simp only [key,pairBox,ord,dbl,colour,sums,Prod.mk.injEq] at he ⊢
    exact ⟨by linarith,by ring,by linarith⟩
  apply mem_filter.mpr
  constructor
  · apply mem_boxes.mpr
    rw [he] at hb
    rw [← he] at hc
    exact ⟨ha,hd,hc,hb⟩
  · rw [ek]
    exact ⟨hy,ec.symm ▸ ht⟩

lemma pairBox_inj : Set.InjOn pairBox (twins (quiet E P) sums) := by
  intro p hp q hq he
  have hx := (mem_twins.mp hp).2.2
  have hy := (mem_twins.mp hq).2.2
  simp only [pairBox,sums,Prod.mk.injEq] at he hx hy
  exact Prod.ext
    (Prod.ext he.1.2 (Prod.ext (by linarith) (by linarith)))
    (Prod.ext he.2.2 (Prod.ext (by linarith) (by linarith)))

theorem quiet_bound (g : Graph E M) (P : ℕ) :
    (quiet E P).card^42 ≤ 2^21 * M^84 * P^40 := by
  let S := E.image fun e => e.1 + e.2
  have hs : (S ×ˢ S).card ≤ M^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul g.s g.s
  have h := twins_bound (quiet E P) sums (S ×ˢ S) (by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_states.mp (mem_filter.mp hv).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,h₁,rfl⟩,mem_image.mpr ⟨_,h₂,rfl⟩⟩)
  have hb : (twins (quiet E P) sums).card ≤ (short (grid E) P).card :=
    card_le_card_of_injOn pairBox (fun _ hp => same_box hp) pairBox_inj
  calc
    _ = ((quiet E P).card^2)^21 := by ring
    _ ≤ (M^2 * (short (grid E) P).card)^21 :=
      Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul hs hb)) _
    _ = (M^2)^21 * (short (grid E) P).card^21 := mul_pow ..
    _ ≤ (M^2)^21 * (2^21 * M^42 * P^40) :=
      Nat.mul_le_mul_left _ (short_bound (grid_ok g) P)
    _ = _ := by ring

def active (E : Edges ℝ) (P : ℕ) :=
  states E \ (quiet E P ∪ (quiet E P).image Walk.flip)

lemma active_flip (v : State ℝ) (hv : v ∈ active E P) : Walk.flip v ∈ active E P := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  obtain ⟨ha,hb⟩ := mem_states.mp hm
  refine mem_sdiff.mpr ⟨mem_states.mpr ⟨hb,ha⟩,?_⟩
  intro h
  apply hn
  rcases mem_union.mp h with h | h
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)
  · obtain ⟨w,hw,he⟩ := mem_image.mp h
    have eq : w = v := congrArg Walk.flip he
    exact mem_union_left _ (eq ▸ hw)

lemma state_split (E : Edges ℝ) (P : ℕ) :
    (states E).card ≤ (active E P).card + 2 * (quiet E P).card := by
  have hu := card_union_le (quiet E P) ((quiet E P).image Walk.flip)
  have hi : ((quiet E P).image Walk.flip).card ≤ (quiet E P).card := card_image_le
  have hl := card_le_card_sdiff_add_card (s := states E)
    (t := quiet E P ∪ (quiet E P).image Walk.flip)
  unfold active
  omega

/-- Simultaneously force large lists on every retained state and many
translations of the same track inside the retained set itself. -/
theorem active_alternative (g : Graph E M) {B k : ℕ}
    (hm : 0 < M) (hB : 9*M^3*B ≤ E.card^2) (hp : 2^21 * P^40 ≤ B^42)
    (hk : 2*k+1 ≤ B) (hh : 2*H*M^k ≤ (2*B)^k * B^(k+1)) :
    ∃ R ⊆ active E P, Core E R (2*B) ∧ M^2*B ≤ R.card ∧
      M^2 * B^(k+1) ≤ (blocks R k).card ∧
      (blocks R k).card ≤ 2*(rich R k H).card ∧
      (2*B)*(rich R k H).card ≤ M*((rich R k H).image track).card := by
  have hq : (quiet E P).card ≤ M^2*B := by
    apply (Nat.pow_le_pow_iff_left (by decide : 42 ≠ 0)).mp
    calc
      _ ≤ 2^21 * M^84 * P^40 := quiet_bound g P
      _ = M^84 * (2^21 * P^40) := by ring
      _ ≤ M^84 * B^42 := Nat.mul_le_mul_left _ hp
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hv : 9*M^2*B ≤ (states E).card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (show M*(9*M^2*B) = 9*M^3*B by ring).le.trans (hB.trans (state_count g))
  obtain ⟨r,hr,c,hs⟩ := core_inside g (show active E P ⊆ states E from sdiff_subset)
    active_flip (2*B)
  have hl : M^2*B ≤ r.card := by
    nlinarith only [hq,hv,hs,state_split E P]
  exact ⟨r,hr,c,hl,rich_in_core g c hl hk hh⟩

theorem restricted (g : Graph E M) (hH : 1 ≤ H)
    (hh : ∀ s, (lifts (active E P) 2 s).card ≤ H) :
    E.card^84 ≤ 2^105 * M^126 * P^40 ∨ E.card^10 ≤ 84^5 * M^17 * H := by
  have hcount := state_split E P
  by_cases h : (states E).card ≤ 4 * (quiet E P).card
  · left
    calc
      _ = (E.card^2)^42 := by ring
      _ ≤ (M * (4 * (quiet E P).card))^42 :=
        Nat.pow_le_pow_left ((state_count g).trans (Nat.mul_le_mul_left _ h)) _
      _ = (4*M)^42 * (quiet E P).card^42 := by ring
      _ ≤ (4*M)^42 * (2^21 * M^84 * P^40) :=
        Nat.mul_le_mul_left _ (quiet_bound g P)
      _ = _ := by ring
  · right
    have hn : (states E).card ≤ 2 * (active E P).card := by omega
    have ht : (M * (active E P).card)^5 ≤ 42^5 * M^17 * H :=
      conditional_inside g sdiff_subset active_flip le_rfl hH hh
    calc
      _ = (E.card^2)^5 := by ring
      _ ≤ (M * (2*(active E P).card))^5 :=
        Nat.pow_le_pow_left ((state_count g).trans (Nat.mul_le_mul_left _ hn)) _
      _ = 2^5 * (M * (active E P).card)^5 := by ring
      _ ≤ 2^5 * (42^5 * M^17 * H) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

theorem restricted_174 (g : Graph E M) (hp : P^125 ≤ M^63) (hH : 1 ≤ H) (hz : H^5 ≤ M^2)
    (hh : ∀ s, (lifts (active E P) 2 s).card ≤ H) :
    E.card^50 ≤ 84^25 * M^87 := by
  rcases restricted g hH hh with h | h
  · have hb : 2^105 ≤ (84:ℕ)^42 := by
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 105 ≤ 3*42)).trans
        (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
    apply (Nat.pow_le_pow_iff_left (by decide : 42 ≠ 0)).mp
    calc
      _ = (E.card^84)^25 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (2^105 * M^126 * P^40)^25 := Nat.pow_le_pow_left h _
      _ = (2^105)^25 * (M^126)^25 * (P^125)^8 := by
        rw [mul_pow, mul_pow, ← pow_mul P, ← pow_mul P]
      _ ≤ (84^42)^25 * (M^126)^25 * (M^63)^8 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
          (Nat.pow_le_pow_left hp _)
      _ = _ := by
        rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
          mul_pow, ← pow_mul, ← pow_mul]
  · calc
      _ = (E.card^10)^5 := by rw [← pow_mul]
      _ ≤ (84^5 * M^17 * H)^5 := Nat.pow_le_pow_left h _
      _ = 84^25 * M^85 * H^5 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 84^25 * M^85 * M^2 := Nat.mul_le_mul_left _ hz
      _ = _ := by rw [mul_assoc, ← pow_add]

theorem active_mono {F : Edges ℝ} (h : F ⊆ E) : active F P ⊆ active E P := by
  have hm : grid F ⊆ grid E := image_mono _ h
  have hk : keys (grid F) ⊆ keys (grid E) := by
    apply image_mono
    intro p hp
    obtain ⟨a,b,c,d⟩ := mem_boxes.mp hp
    exact mem_boxes.mpr ⟨hm a,hm b,hm c,hm d⟩
  have qs (v : State ℝ) (hv : v ∈ states F) (he : v ∈ quiet E P) : v ∈ quiet F P := by
    obtain ⟨_,a,b⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hv,(card_le_card ?_).trans a,(card_le_card ?_).trans b⟩
    · exact fun _ ht => mem_ts.mpr (hk (mem_ts.mp ht))
    · exact fun _ hy => mem_ys.mpr (hk (mem_ys.mp hy))
  intro v hv
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
  obtain ⟨ha,hb⟩ := mem_states.mp hu
  refine mem_sdiff.mpr ⟨mem_states.mpr ⟨h ha,h hb⟩,?_⟩
  intro he
  apply hn
  rcases mem_union.mp he with he | he
  · exact mem_union_left _ (qs _ hu he)
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact mem_union_right _ (mem_image_of_mem _ (qs _ (mem_states.mpr ⟨hb,ha⟩) hw))

/-- At the 1.74 example threshold the cap is needed only on trails
all of whose states have a long list in each orientation. -/
theorem projection_174 (E : Edges ℝ) (hp : P^125 ≤ (scale E)^63)
    (hH : 1 ≤ H) (hz : H^5 ≤ (scale E)^2)
    (hh : ∀ s, (lifts (active E P) 2 s).card ≤ H) :
    (diffs E).card^50 ≤ 84^25 * (scale E)^87 := by
  obtain ⟨F,hs,g,hf⟩ := transversal E
  rw [← hf]
  apply restricted_174 g hp hH hz
  intro s
  exact (card_le_card (filter_subset_filter _ (blocks_mono (active_mono hs) 2))).trans (hh s)

end
end KatzTao.Splice
