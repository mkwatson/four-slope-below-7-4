module

public import KatzTao.Restricted

/-! Keep the witnesses for the long lists inside the retained core.
Charge deletions at different times by ordering the two translated states
and using a third state still present at the later deletion. -/
@[expose] public section

namespace KatzTao.Local
open Finset
open KatzTao.Walk
open KatzTao.Splice
noncomputable section
abbrev V := State ℝ
abbrev Family := Finset V
abbrev Pair := V × V
abbrev Rank := V → ℕ

def y (v : V) : Point := (colour v,v.2.1)
def t (v : V) : Point := (colour v,v.1+2*v.2.1)
def linkSet (U : Family) := twins U sums
def firstList (U : Family) (a : Point) :=
  ((linkSet U).filter fun p => y p.1 = a).image fun p => (t p.2).2
def secondList (U : Family) (b : Point) :=
  ((linkSet U).filter fun p => t p.1 = b).image fun p => (y p.2).2

def small (U : Family) (P : ℕ) (v : V) : Prop :=
  (firstList U (y v)).card ≤ P ∧ (secondList U (t v)).card ≤ P

def suffix (Q : Family) (r : Rank) (v : V) := Q.filter fun w => r w ≤ r v
def ordered (Q : Family) (P : ℕ) (r : Rank) :=
  ∀ v ∈ Q, small (suffix Q r v) P v

variable {Q U : Family} {r : Rank} {E : Edges ℝ} {M P B : ℕ}

lemma small_mono (h : Q ⊆ U) {v : V} (hs : small U P v) : small Q P v := by
  have hl : linkSet Q ⊆ linkSet U := by
    intro p hp
    obtain ⟨ha,hb,he⟩ := mem_twins.mp hp
    exact mem_twins.mpr ⟨h ha,h hb,he⟩
  exact ⟨(card_le_card (image_mono _ (filter_subset_filter _ hl))).trans hs.1,
    (card_le_card (image_mono _ (filter_subset_filter _ hl))).trans hs.2⟩

/-- For each reading choose the list present the first time that reading
was deleted. All later choices lie in that list. -/
lemma lists (ho : ordered Q P r) :
    ∃ Y T : Point → Finset ℝ, (∀ a, (Y a).card ≤ P) ∧ (∀ b, (T b).card ≤ P) ∧
      ∀ v ∈ Q, ∀ w ∈ Q, sums v = sums w → r w ≤ r v →
        (t w).2 ∈ Y (y v) ∧ (y w).2 ∈ T (t v) := by
  classical
  have pool (f g : V → Point) (h : ∀ v ∈ Q,
      (((linkSet (suffix Q r v)).filter fun p => f p.1 = f v).image
        fun p => (g p.2).2).card ≤ P) (a : Point) :
      ∃ L : Finset ℝ, L.card ≤ P ∧ ∀ v ∈ Q, f v = a → ∀ w ∈ Q,
        sums v = sums w → r w ≤ r v → (g w).2 ∈ L := by
    let S := Q.filter fun v => f v = a
    by_cases hs : S.Nonempty
    · obtain ⟨z,hz,hm⟩ := exists_max_image S r hs
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      refine ⟨_,h z hz',?_⟩
      intro v hv ha w hw e hr
      have hle := hm v (mem_filter.mpr ⟨hv,ha⟩)
      exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_twins.mpr
        ⟨mem_filter.mpr ⟨hv,hle⟩,mem_filter.mpr ⟨hw,hr.trans hle⟩,e⟩,ha.trans he.symm⟩,rfl⟩
    · exact ⟨∅,by simp,fun v hv ha => False.elim (hs ⟨v,mem_filter.mpr ⟨hv,ha⟩⟩)⟩
  choose Y hy using pool y t (fun v hv => (ho v hv).1)
  choose T ht using pool t y (fun v hv => (ho v hv).2)
  exact ⟨Y,T,fun a => (hy a).1,fun b => (ht b).1,fun v hv w hw he hr =>
    ⟨(hy _).2 v hv rfl w hw he hr,(ht _).2 v hv rfl w hw he hr⟩⟩

def later (Q : Family) (r : Rank) (v : V) :=
  (suffix Q r v).filter fun w => sums w = sums v

def early (Q : Family) (r : Rank) (B : ℕ) :=
  Q.filter fun v => B ≤ (later Q r v).card

def pairs (Q : Family) (r : Rank) (B : ℕ) :=
  (linkSet (early Q r B)).filter fun p => r p.2 ≤ r p.1

def code (p : Pair) := (y p.1,(t p.2).2)

lemma sum_image (g : Graph E M) (hu : U ⊆ states E) : (U.image sums).card ≤ M^2 := by
  let S := E.image fun e => e.1+e.2
  refine (card_le_card (t := S ×ˢ S) ?_).trans (by rw [card_product,sq]; exact Nat.mul_le_mul g.s g.s)
  apply image_subset_iff.mpr
  intro v hv
  obtain ⟨ha,hb⟩ := mem_states.mp (hu hv)
  exact mem_product.mpr ⟨mem_image.mpr ⟨_,ha,rfl⟩,mem_image.mpr ⟨_,hb,rfl⟩⟩

lemma early_count (g : Graph E M) (hq : Q ⊆ states E) :
    Q.card ≤ (early Q r B).card + B*M^2 := by
  let W := Q \ early Q r B
  have h : W.card ≤ B * M^2 := by
    refine (card_le_mul_card_image_of_maps_to (f := sums) (t := Q.image sums)
      (fun _ hv => mem_image_of_mem _ (mem_sdiff.mp hv).1) B ?_).trans
      (Nat.mul_le_mul_left _ (sum_image g hq))
    intro s _
    let A := W.filter fun v => sums v = s
    by_cases h : A.Nonempty
    · obtain ⟨v,hv,hm⟩ := exists_max_image A r h
      obtain ⟨hw,he⟩ := mem_filter.mp hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hw
      have hlt : (later Q r v).card < B := lt_of_not_ge fun e => h₂ (mem_filter.mpr ⟨h₁,e⟩)
      refine le_trans (card_le_card ?_) hlt.le
      intro w hw
      obtain ⟨hu,hs⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hm w hw⟩,hs.trans he.symm⟩
    · change A.card ≤ B
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      exact Nat.zero_le _
  have hh := card_le_card_sdiff_add_card (s := Q) (t := early Q r B)
  unfold W at h
  omega

lemma pairs_count (g : Graph E M) (hq : Q ⊆ states E) :
    (early Q r B).card^2 ≤ M^2 * (2*(pairs Q r B).card) := by
  let W := early Q r B
  have h := twins_bound W sums (W.image sums) (fun _ hv => mem_image_of_mem _ hv)
  refine h.trans (Nat.mul_le_mul (sum_image g ((filter_subset _ _).trans hq)) ?_)
  have hs : linkSet W ⊆ pairs Q r B ∪ (pairs Q r B).image Prod.swap := by
    intro p hp
    rcases le_total (r p.2) (r p.1) with ht | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,ht⟩)
    obtain ⟨ha,hb,he⟩ := mem_twins.mp hp
    exact mem_union_right _ (mem_image.mpr ⟨p.swap,
      mem_filter.mpr ⟨mem_twins.mpr ⟨hb,ha,he.symm⟩,ht⟩,rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans (by rw [two_mul])))

lemma pair_facts {p : Pair} (hp : p ∈ pairs Q r B) :
    p.1 ∈ Q ∧ p.2 ∈ Q ∧ sums p.1 = sums p.2 ∧ r p.2 ≤ r p.1 ∧
      B ≤ (later Q r p.2).card := by
  obtain ⟨hm,h⟩ := mem_filter.mp hp
  obtain ⟨ha,hb,e⟩ := mem_twins.mp hm
  exact ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,e,h,(mem_filter.mp hb).2⟩

lemma col_eq {v w : V} (e : sums v = sums w) : colour v = colour w := by
  simp only [sums,Prod.mk.injEq] at e
  unfold colour
  linarith

lemma code_inj {p q : Pair} (hp : sums p.1 = sums p.2) (hq : sums q.1 = sums q.2)
    (he : code p = code q) (hs : (sums p.1).1 = (sums q.1).1) : p = q := by
  simp only [code,y,t,colour,sums,Prod.mk.injEq] at hp hq he hs
  exact Prod.ext (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
    (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))

def point (v : V) := ((sums v).1,(t v).2)
def pool (Q : Family) (r : Rank) (W : Finset Pair) :=
  W.biUnion fun p => (later Q r p.2).image point

lemma local_inj (g : Graph E M) (hq : Q ⊆ states E) (r : Rank) (W : Finset Pair) :
    Set.InjOn target (pool Q r W) := by
  have h {a : Point} (ha : a ∈ pool Q r W) : (2*a.1-a.2,a.2-a.1) ∈ E := by
    obtain ⟨_,_,hu⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have hm := (mem_states.mp (hq (mem_filter.mp (mem_filter.mp hv).1).1)).1
    convert hm using 1
    simp only [point,sums,t,Prod.mk.injEq]
    exact ⟨by ring,by ring⟩
  intro a ha b hb he
  unfold target at he
  have e := g.diff (h ha) (h hb) (by dsimp; linarith)
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (by linarith) (by linarith)

lemma pool_bound (g : Graph E M) (hq : Q ⊆ states E) (ho : ordered Q P r)
    {W : Finset Pair} (hw : W ⊆ pairs Q r B) {k : Point × ℝ} (hk : ∀ p ∈ W, code p = k) :
    B^13 * W.card^4 ≤ P^16 := by
  by_cases hz : W.card = 0
  · simp [hz]
  let f (p : Pair) := (sums p.1).1
  have hi : Set.InjOn f W := by
    intro p hp q ht he
    exact code_inj (pair_facts (hw hp)).2.2.1 (pair_facts (hw ht)).2.2.1
      ((hk p hp).trans (hk q ht).symm) he
  have hs : (pool Q r W).image Prod.fst ⊆ W.image f := by
    apply image_subset_iff.mpr
    intro a ha
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have he := congrArg Prod.fst ((pair_facts (hw hp)).2.2.1.trans (mem_filter.mp hv).2.symm)
    exact mem_image.mpr ⟨p,hp,he⟩
  have hl : B * W.card ≤ (pool Q r W).card := by
    rw [← card_image_of_injOn hi]
    refine mul_card_image_le_card_of_maps_to (f := Prod.fst)
      (fun a ha => hs (mem_image_of_mem _ ha)) B ?_
    intro s hs'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs'
    obtain ⟨_,_,he,_,hc⟩ := pair_facts (hw hp)
    refine hc.trans (card_le_card_of_injOn point ?_ ?_)
    · intro v hv
      have hfst := congrArg Prod.fst ((mem_filter.mp hv).2.trans he.symm)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hv⟩,hfst⟩
    · intro v hv w h' e
      have eq := (mem_filter.mp hv).2.trans (mem_filter.mp h').2.symm
      simp only [point,sums,t,Prod.mk.injEq] at eq e
      exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  obtain ⟨Y,T,hy,ht,hlist⟩ := lists ho
  have hc (a : Point) (ha : a ∈ pool Q r W) :
      a.2 ∈ Y k.1 ∧ shade a ∈ T (k.1.1,k.2) := by
    obtain ⟨p,hp,hu⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb,he,hr,_⟩ := pair_facts (hw hp)
    obtain ⟨hm,eq⟩ := mem_filter.mp hv
    obtain ⟨hv',hv''⟩ := mem_filter.mp hm
    rw [← hk p hp]
    have hc : ((code p).1.1,(code p).2) = t p.2 := Prod.ext (col_eq he) rfl
    have es : shade (point v) = (y v).2 := by simp only [shade,point,sums,y,t]; ring
    rw [hc,es]
    exact ⟨(hlist _ ha _ hv' (he.trans eq.symm) (hv''.trans hr)).1,
      (hlist _ hb _ hv' eq.symm hv'').2⟩
  have ht' : ((pool Q r W).image Prod.snd).card ≤ P :=
    (card_le_card (image_subset_iff.mpr (fun a ha => (hc a ha).1))).trans (hy _)
  have hy' : ((pool Q r W).image shade).card ≤ P :=
    (card_le_card (image_subset_iff.mpr (fun a ha => (hc a ha).2))).trans (ht _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hz) 9)
  calc
    W.card^9 * (B^13 * W.card^4) = (B * W.card)^13 := by ring
    _ ≤ (pool Q r W).card^13 := Nat.pow_le_pow_left hl _
    _ ≤ _ := spliced_bound _ (local_inj g hq r W)
    _ ≤ W.card^9 * P^8 * P^8 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left ((card_le_card hs).trans card_image_le) _)
        (Nat.pow_le_pow_left ht' _)) (Nat.pow_le_pow_left hy' _)
    _ = W.card^9 * P^16 := by ring

lemma codes_bound (g : Graph E M) (hq : Q ⊆ states E) (ho : ordered Q P r) :
    ((pairs Q r B).image code).card ≤ P*M^2 := by
  obtain ⟨Y,T,hy,_,hlist⟩ := lists ho
  let Z := E.image Prod.snd
  let read (a : Point) := (a.2,a.1+a.2)
  have hY : (Q.image y).card ≤ M^2 := by
    refine (card_le_card_of_injOn read (t := Z ×ˢ Z) ?_ ?_).trans
      (by rw [card_product,sq]; exact Nat.mul_le_mul g.y g.y)
    · intro b hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      obtain ⟨ha,hb⟩ := mem_states.mp (hq hv)
      exact mem_product.mpr ⟨mem_image.mpr ⟨_,ha,rfl⟩,mem_image.mpr ⟨_,hb,
        by simp only [read,y,colour,sub_add_cancel]⟩⟩
    · intro a _ b _ he
      simp only [read,Prod.mk.injEq] at he
      exact Prod.ext (by linarith) he.1
  refine le_trans (card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := Q.image y)
    ?_ P ?_) (Nat.mul_le_mul_left _ hY)
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨_,(pair_facts hp).1,rfl⟩
  · intro a _
    refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hy a)
    · intro u hu
      obtain ⟨hm,rfl⟩ := mem_filter.mp hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      obtain ⟨ha,hb,he,hr,_⟩ := pair_facts hp
      exact (hlist _ ha _ hb he hr).1
    · intro u hu v hv he
      exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he

lemma ordered_bound (g : Graph E M) (hq : Q ⊆ states E) (ho : ordered Q P r)
    (hB : 0 < B) (hp : P^20 ≤ B^21) : Q.card ≤ 3*M^2*B := by
  let R := pairs Q r B
  have hr : R.card ≤ B^2 * M^2 := by
    by_cases h : (R.image code).Nonempty
    · let F (k : Point × ℝ) := R.filter fun p => code p = k
      obtain ⟨k,_,hm⟩ := exists_max_image (R.image code) (fun k => (F k).card) h
      have hu : B^13 * (F k).card^4 ≤ P^16 :=
        pool_bound g hq ho (filter_subset _ _) (k := k) (fun _ hi => (mem_filter.mp hi).2)
      have hk : (F k).card * P ≤ B^2 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
        apply Nat.le_of_mul_le_mul_left _ (pow_pos hB 13)
        calc
          _ = (B^13 * (F k).card^4)*P^4 := by ring
          _ ≤ P^16*P^4 := Nat.mul_le_mul_right _ hu
          _ = P^20 := by ring
          _ ≤ B^21 := hp
          _ = _ := by ring
      exact (card_le_mul_card_image R (F k).card hm).trans
        ((Nat.mul_le_mul_left _ (codes_bound (B := B) g hq ho)).trans
          (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hk))
    · have he : R = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun p hp => h ⟨_,mem_image_of_mem _ hp⟩)
      simp [he]
  have he : (early Q r B).card ≤ 2*M^2*B := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (pairs_count g hq).trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)).trans
      (by nlinarith only [Nat.zero_le (B^2*M^4)]))
  exact (early_count g hq).trans ((Nat.add_le_add_right he _).trans (by ring_nf; exact le_rfl))

end
end KatzTao.Local
