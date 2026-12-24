module

public import KatzTao.Midpoint

/-! A second collision count. Group the links by their far endpoint
and by an abscissa of the original graph. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

/-- Split the fibres of f into blocks of size at most D. Charge each
full block to its members, and at most one remainder to each value. -/
lemma blocks {I J : Type} [DecidableEq I] [DecidableEq J]
    (A : Finset I) (f : I → J) {D : ℕ} (hd : 0 < D) :
    ∃ b : I → ℕ, (A.image b).card * D ≤ A.card + (A.image f).card * D ∧
      (∀ i ∈ A, ∀ j ∈ A, b i = b j → f i = f j) ∧
      ∀ n, (A.filter fun i => b i = n).card ≤ D := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ y, D ≤ (A.filter fun i => f i = y).card
    · obtain ⟨y, hy⟩ := h
      obtain ⟨B, hb, he⟩ := exists_subset_card_eq hy
      have hs := hb.trans (filter_subset _ _)
      have ht : A \ B ⊂ A := sdiff_ssubset hs (card_pos.mp (he.symm ▸ hd))
      obtain ⟨b, hc, hf, hk⟩ := ih _ ht
      let c (i : I) := if i ∈ B then 0 else b i + 1
      refine ⟨c, ?_, ?_, ?_⟩
      · have hsub : A.image c ⊆ insert 0 (((A \ B).image b).image Nat.succ) := by
          refine image_subset_iff.mpr ?_
          intro i hi
          by_cases hu : i ∈ B
          · simp [c, hu]
          simp only [c, ite_eq_right hu]
          exact mem_insert_of_mem (mem_image_of_mem Nat.succ (mem_image_of_mem b
            (mem_sdiff.mpr ⟨hi, hu⟩)))
        have h₁ := (card_le_card hsub).trans ((card_insert_le ..).trans
          (Nat.add_le_add_right card_image_le 1))
        have h₂ := Nat.mul_le_mul_right D (card_le_card (image_mono f
          (show A \ B ⊆ A from sdiff_subset)))
        have h₃ := Nat.mul_le_mul_right D h₁
        rw [add_mul, one_mul] at h₃
        have h₄ := card_sdiff_add_card_eq_card hs
        omega
      · intro i hi j hj eq
        unfold c at eq
        split at eq <;> split at eq
        · exact (mem_filter.mp (hb ‹i ∈ B›)).2.trans (mem_filter.mp (hb ‹j ∈ B›)).2.symm
        · omega
        · omega
        · exact hf i (mem_sdiff.mpr ⟨hi, by assumption⟩) j
            (mem_sdiff.mpr ⟨hj, by assumption⟩) (by omega)
      · rintro (_ | n)
        · rw [← he]
          apply card_le_card
          intro i hi
          simpa [c] using (mem_filter.mp hi).2
        · refine (card_le_card ?_).trans (hk n)
          intro i hi
          obtain ⟨ha, hc⟩ := mem_filter.mp hi
          unfold c at hc
          split at hc
          · omega
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha, by assumption⟩, by omega⟩
    · let e := (A.image f).equivFin
      let b (i : I) := if h : i ∈ A then (e ⟨f i, mem_image_of_mem _ h⟩).val else 0
      have hf : ∀ i ∈ A, ∀ j ∈ A, b i = b j → f i = f j := by
        intro i hi j hj eq
        simp only [b, dite_eq_left hi, dite_eq_left hj] at eq
        exact congrArg Subtype.val (e.injective (Fin.ext eq))
      refine ⟨b, ?_, hf, ?_⟩
      · have sub : A.image b ⊆ range (A.image f).card := by
          refine image_subset_iff.mpr ?_
          intro i hi
          rw [mem_range, show b i = _ from dite_eq_left hi]
          exact Fin.isLt _
        exact (Nat.mul_le_mul_right D ((card_le_card sub).trans (card_range _).le)).trans
          (Nat.le_add_left _ _)
      · intro n
        by_cases h₁ : (A.filter fun i => b i = n).Nonempty
        · obtain ⟨i, hi⟩ := h₁
          refine (card_le_card ?_).trans (le_of_not_ge fun ht => h ⟨f i, ht⟩)
          intro j hj
          obtain ⟨ha, hb⟩ := mem_filter.mp hj
          obtain ⟨hc, hd⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨ha, hf _ ha _ hc (hb.trans hd.symm)⟩
        simp [not_nonempty_iff_eq_empty.mp h₁]

/-- The two possible signs. -/
def signs : Line := {1, -1}

lemma sign_card : signs.card = 2 := by norm_num [signs]

lemma sign_sq {s : ℝ} (h : s ∈ signs) : s * s = 1 := by
  simp only [signs, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl <;> norm_num

variable {P Y Z : Line} {E F : Plane} {M H q k r : ℕ}

/-- Lower bound on every nonempty fibre over an ordinate. -/
def Rich (E : Plane) (M : ℕ) :=
  ∀ y ∈ E.image Prod.snd, E.card ≤ 2 * M * (E.filter fun e => e.2 = y).card

/-- A link with a sign and an attached graph point. -/
abbrev Arm := Point × ℝ × Point

/-- A pair of arms to be matched. -/
abbrev MatchPair := Arm × Arm

/-- All arms satisfying the attachment condition. -/
def attached (P Z : Line) (F E : Plane) :=
  (links P Z ×ˢ (signs ×ˢ E)).filter fun p => (p.1.1, p.2.1 * p.2.2.2) ∈ F

lemma mem_attached {p : Arm} : p ∈ attached P Z F E ↔ p.1 ∈ links P Z ∧
    p.2.1 ∈ signs ∧ p.2.2 ∈ E ∧ (p.1.1, p.2.1 * p.2.2.2) ∈ F := by
  simp [attached, and_assoc]

/-- Endpoint, sign and reading used to match the arms. -/
def key (b : Point → ℕ) (p : Arm) := (p.1.1 - 2 * p.1.2, p.2.1, b p.2.2)

/-- Arms agreeing on the matching key. -/
def matchesAt (P Z : Line) (F E : Plane) (b : Point → ℕ) :=
  twins (attached P Z F E) (key b)

lemma attach_lower (g : System P Y F (2 * M) q H) (hm : 0 < M)
    (hy : Y ⊆ E.image Prod.snd ∪ (E.image Prod.snd).image Neg.neg)
    (hr : Rich E M) (Z : Line) :
    (links P Z).card * E.card ≤ q * (attached P Z F E).card := by
  refine sum_lower Prod.fst (fun _ h => (mem_attached.mp h).1) ?_
  intro p hp
  let B := (attached P Z F E).filter fun w => w.1 = p
  let f (w : Arm) := (w.1.1, w.2.1 * w.2.2.2)
  have h : (row F p.1).card * E.card ≤ 2 * M * B.card := by
    refine sum_lower f ?_ ?_
    · intro w hw
      obtain ⟨h, e⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_attached.mp h).2.2.2, by change w.1.1 = p.1; rw [e]⟩
    rintro ⟨a, y⟩ ha
    obtain ⟨he, rfl⟩ := mem_filter.mp ha
    have hx := hy (mem_links.mp (g.sub he)).2.1
    obtain ⟨s, hs, z, hz, h⟩ : ∃ s ∈ signs, ∃ z ∈ E.image Prod.snd, s * z = y := by
      rcases mem_union.mp hx with h | h
      · exact ⟨1, by simp [signs], y, h, one_mul _⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact ⟨-1, by simp [signs], z, hz, neg_one_mul _⟩
    refine (hr z hz).trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun e => (p, s, e))
    · intro e he'
      obtain ⟨h₁, h₂⟩ := mem_filter.mp he'
      have ht : s * e.2 = y := h₂.symm ▸ h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attached.mpr
        ⟨hp, hs, h₁, by dsimp; rwa [ht]⟩, rfl⟩, Prod.ext rfl ht⟩
    · intro i _ j _ heq
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * M by positivity)
  calc
    _ ≤ q * (row F p.1).card * E.card :=
      Nat.mul_le_mul_right _ (g.deg _ (mem_links.mp hp).1)
    _ = q * ((row F p.1).card * E.card) := mul_assoc ..
    _ ≤ q * (2 * M * B.card) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_left_comm]

/-- Signed ordinate corrected by the shift of the link. -/
def crossShift (p : MatchPair) :=
  p.1.2.1 * p.1.2.2.2 - p.1.1.2 + p.2.1.2

variable {b : Point → ℕ}
lemma match_data {p : MatchPair} (hp : p ∈ matchesAt P Z F E b) :
    p.1 ∈ attached P Z F E ∧ p.2 ∈ attached P Z F E ∧
    p.1.1.1 - 2 * p.1.1.2 = p.2.1.1 - 2 * p.2.1.2 ∧ p.1.2.1 = p.2.2.1 ∧
    b p.1.2.2 = b p.2.2.2 := by
  simpa only [matchesAt, mem_twins, key, Prod.mk.injEq] using hp

/-- Matched arms failing the crossing condition. -/
def badCross (P Z : Line) (F E : Plane) (b : Point → ℕ) (r : ℕ) :=
  (matchesAt P Z F E b).filter fun p => crossShift p ∉ localPop P P r

lemma cross_rare (hp : 0 < P.card) (sub : F ⊆ links P Y)
    (Z : Line) (b : Point → ℕ) (r : ℕ) :
    r * (badCross P Z F E b r).card ≤
      P.card * Z.card ^ 2 * 2 * (twins E b).card := by
  let f (p : MatchPair) := (p.1.1.2, p.2.1.2, p.1.2.1, p.1.2.2, p.2.2.2)
  let B := Z ×ˢ (Z ×ˢ (signs ×ˢ twins E b))
  suffices r * (badCross P Z F E b r).card ≤ B.card * P.card by
    simp only [B, card_product, sign_card] at this
    exact this.trans (by ring_nf; exact le_rfl)
  refine rare_count hp f (fun p => p.2.1.1) crossShift ?_ ?_ ?_
  · intro p h
    obtain ⟨h₁, h₂, _, _, he⟩ := match_data h
    obtain ⟨hu, hs, hx, _⟩ := mem_attached.mp h₁
    obtain ⟨ht, _, hy, _⟩ := mem_attached.mp h₂
    exact mem_product.mpr ⟨(mem_links.mp hu).2.1, mem_product.mpr
      ⟨(mem_links.mp ht).2.1, mem_product.mpr ⟨hs, mem_twins.mpr ⟨hx, hy, he⟩⟩⟩⟩
  · intro p h
    obtain ⟨ha, hb, he, _⟩ := match_data h
    have h₁ := (mem_links.mp (mem_attached.mp hb).1).1
    have h₂ := (mem_links.mp (sub (mem_attached.mp ha).2.2.2)).2.2
    refine ⟨h₁, h₁, ?_⟩
    convert h₂ using 1
    unfold crossShift
    linarith
  · intro p h q h' he
    simp only [f, Prod.mk.injEq] at he
    refine ⟨by unfold crossShift; rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1], ?_⟩
    intro eq
    obtain ⟨_, _, e₁, s₁, _⟩ := match_data h
    obtain ⟨_, _, e₂, s₂, _⟩ := match_data h'
    exact Prod.ext (Prod.ext (Prod.ext (by linarith) he.1)
      (Prod.ext he.2.2.1 he.2.2.2.1)) (Prod.ext (Prod.ext eq he.2.1)
        (Prod.ext (s₁.symm.trans (he.2.2.1.trans s₂)) he.2.2.2.2))

/-- Data retained from a crossing of the two arms. -/
def crossing (p : MatchPair) :=
  (p.2.1, p.1.2.1, sumOf p.2.2.2, crossShift p, crossShift p.swap)

/-- The two displacements together give the sum of the two signed ordinates.
One sum reading now gives a difference of the original graph. -/
lemma cross_inj (g : Graph E M)
    (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j → i.1 = j.1) :
    Set.InjOn crossing (matchesAt P Z F E b) := by
  have info (p : MatchPair) (hp : p ∈ matchesAt P Z F E b) :
      p.1.2.2 ∈ E ∧ p.1.2.1 * p.1.2.1 = 1 ∧ p.1.2.2.1 = p.2.2.2.1 ∧
      delta p.1.2.2 = sumOf p.2.2.2 -
        p.1.2.1 * (crossShift p + crossShift p.swap) := by
    obtain ⟨h₁, h₂, _, hs, he⟩ := match_data hp
    obtain ⟨_, hσ, hx, _⟩ := mem_attached.mp h₁
    have h := hb _ hx _ (mem_attached.mp h₂).2.2.1 he
    refine ⟨hx, sign_sq hσ, h, ?_⟩
    simp only [crossShift, Prod.fst_swap, Prod.snd_swap, delta, sumOf, ← hs, h]
    linear_combination (p.1.2.2.2 + p.2.2.2.2) * sign_sq hσ
  intro p hp q hq eq
  obtain ⟨xp, _, hx, ep⟩ := info p hp
  obtain ⟨xq, _, hy, eq'⟩ := info q hq
  simp only [crossing, Prod.mk.injEq] at eq
  have e : p.1.2.2 = q.1.2.2 := g.diff xp xq (show delta _ = delta _ by
    rw [ep, eq', eq.2.2.1, eq.2.1, eq.2.2.2.1, eq.2.2.2.2])
  have h := eq.2.2.2.1
  unfold crossShift at h
  rw [eq.2.1, e, eq.1] at h
  have hu : p.1.1.2 = q.1.1.2 := by linarith
  obtain ⟨_, _, h₁, s₁, _⟩ := match_data hp
  obtain ⟨_, _, h₂, s₂, _⟩ := match_data hq
  rw [eq.1, hu] at h₁
  have hw : p.2.2.2.1 = q.2.2.2.1 := by rw [← hx, e, hy]
  have he := eq.2.2.1
  unfold sumOf at he
  exact Prod.ext (Prod.ext (Prod.ext (by linarith) hu) (Prod.ext eq.2.1 e))
    (Prod.ext eq.1 (Prod.ext (by rw [← s₁, eq.2.1, s₂]) (Prod.ext hw (by linarith))))

lemma cross_upper (g : Graph E M)
    (hb : ∀ i ∈ E, ∀ j ∈ E, b i = b j → i.1 = j.1) (P Z : Line) (F : Plane) (r : ℕ) :
    (matchesAt P Z F E b).card ≤ (links P Z).card * 2 * M * (popular P r).card ^ 2 +
      2 * (badCross P Z F E b r).card := by
  let T := matchesAt P Z F E b
  let B := badCross P Z F E b r
  let A := T.filter fun p => crossShift p ∈ localPop P P r ∧ crossShift p.swap ∈ localPop P P r
  have sub : T ⊆ A ∪ (B ∪ B.image Prod.swap) := by
    intro p hp
    by_cases h : crossShift p ∈ localPop P P r
    · by_cases he : crossShift p.swap ∈ localPop P P r
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h, he⟩)
      obtain ⟨ha, hb, hc⟩ := mem_twins.mp hp
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨p.swap,
        mem_filter.mpr ⟨mem_twins.mpr ⟨hb, ha, hc.symm⟩, he⟩, rfl⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, h⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · let U := links P Z ×ˢ (signs ×ˢ (E.image sumOf ×ˢ (popular P r ×ˢ popular P r)))
    have hA : A.card ≤ U.card := by
      refine card_le_card_of_injOn crossing ?_ (cross_inj g hb |>.mono
        (show (A : Set MatchPair) ⊆ T from fun _ h => (mem_filter.mp h).1))
      intro p hp
      obtain ⟨hm, hi, hj⟩ := mem_filter.mp hp
      obtain ⟨ha, hb, _⟩ := match_data hm
      obtain ⟨hl, _, he, _⟩ := mem_attached.mp hb
      exact mem_product.mpr ⟨hl, mem_product.mpr ⟨(mem_attached.mp ha).2.1, mem_product.mpr
        ⟨mem_image_of_mem _ he, mem_product.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hj).1⟩⟩⟩⟩
    simp only [U, card_product, sign_card] at hA
    refine hA.trans ?_
    rw [sq, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g.s))
  · rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le)

/-- Cross two links. The cost of either new denominator is quadratic
in the old denominator and in the inverse density q. -/
theorem cross_growth (g : System P Y F (2 * M) q H)
    (h : Graph E M) (hm : 0 < M) (hl : M ≤ E.card)
    (hy : Y ⊆ E.image Prod.snd ∪ (E.image Prod.snd).image Neg.neg)
    (hr : Rich E M) (hz : P.card * Z.card ≤ k * (links P Z).card)
    (hk : 0 < k) (hr' : 64 * q ^ 2 * k ^ 2 ≤ r) :
    (links P Z).card * E.card ^ 2 ≤
      16 * P.card * M ^ 2 * q ^ 2 * (popular P r).card ^ 2 := by
  let D := E.card / M + 1
  have hd : 0 < D := Nat.succ_pos _
  have hd₁ : E.card < D * M := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hd₂ : D * M ≤ 2 * E.card := by
    unfold D
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) hl
  obtain ⟨b, hb, hx, hc⟩ := blocks E Prod.fst hd
  have nb : (E.image b).card ≤ 2 * M := by
    apply Nat.le_of_mul_le_mul_right _ hd
    exact hb.trans ((Nat.add_le_add hd₁.le (Nat.mul_le_mul_right _ h.x)).trans (by ring_nf; exact
        le_rfl))
  have tc : M * (twins E b).card ≤ 2 * E.card ^ 2 := by
    have h₁ : (twins E b).card ≤ D * E.card := by
      refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
        (fun _ ht => (mem_twins.mp ht).1) D ?_
      intro e _
      refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hc (b e))
      · intro p hp
        obtain ⟨ht, rfl⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_twins.mp ht).2.1, (mem_twins.mp ht).2.2.symm⟩
      · intro p hp u hu he
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hu).2.symm) he
    exact (Nat.mul_le_mul_left M h₁).trans (by
      rw [← mul_assoc, mul_comm M D]
      exact (Nat.mul_le_mul_right _ hd₂).trans (by ring_nf; exact le_rfl))
  let J := (links P Z).card
  let R := (popular P r).card
  let B := (badCross P Z F E b r).card
  let N := P.card
  have lo : (J * E.card) ^ 2 ≤ q ^ 2 * (4 * N * M * (J * 2 * M * R ^ 2 + 2 * B)) := by
    have hc' := twins_bound (attached P Z F E) (key b) (P ×ˢ (signs ×ˢ E.image b)) (by
      intro p hp
      obtain ⟨hu, hs, he, _⟩ := mem_attached.mp hp
      exact mem_product.mpr ⟨(mem_links.mp hu).2.2, mem_product.mpr
        ⟨hs, mem_image_of_mem _ he⟩⟩)
    rw [card_product, card_product, sign_card] at hc'
    refine (Nat.pow_le_pow_left (attach_lower g hm hy hr Z) 2).trans ?_
    rw [mul_pow]
    refine Nat.mul_le_mul_left _ (hc'.trans (Nat.mul_le_mul ?_ (cross_upper h hx P Z F r)))
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ nb)).trans (by unfold N; ring_nf; exact
        le_rfl)
  have hi : 16 * q ^ 2 * N * M * B ≤ (J * E.card) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * k ^ 2 by positivity)
    calc
      _ = (64 * q ^ 2 * k ^ 2) * B * (N * M) := by ring
      _ ≤ (N * Z.card ^ 2 * 2 * (twins E b).card) * (N * M) :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right B hr').trans (cross_rare g.pos g.sub Z b r))
      _ = 2 * (N * Z.card) ^ 2 * (M * (twins E b).card) := by ring
      _ ≤ 2 * (k * J) ^ 2 * (2 * E.card ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2)) tc
      _ = _ := by ring
  by_cases hj : J = 0
  · change J * _ ≤ _
    rw [hj, zero_mul]
    exact Nat.zero_le _
  change J * E.card ^ 2 ≤ 16 * N * M ^ 2 * q ^ 2 * R ^ 2
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hj)
  nlinarith only [lo, hi]

end

end KatzTao.Mid
