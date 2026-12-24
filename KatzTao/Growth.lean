module

public import KatzTao.Pairing

/-! Two cross counts followed by two midpoint counts. We keep a common set
of origins for the two families used in the last count. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {P Y : Line} {F : Plane} {k q W H K : ℕ}

variable {M : ℕ} {E D : Plane} {U V : Line} {r s : ℕ}

lemma local_lower (P A : Line) (k : ℕ) :
    P.card * (localPop P A k).card ≤ k * (fromSet P A (localPop P A k)).card := by
  rw [mul_comm]
  refine sum_lower Prod.snd (fun e he => (mem_links.mp (mem_filter.mp he).1).2.1) ?_
  intro z hz
  refine (mem_filter.mp hz).2.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun a => (a, z))
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    obtain ⟨hc, hd⟩ := mem_starts.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_links.mpr ⟨hc, hz, hd⟩, hb⟩, rfl⟩
  · intro a _ b _ he
    exact (Prod.mk.inj he).1

/-- Choices consistent with the current label. -/
def options (P U : Line) (a : ℝ) := U.filter fun u => a - 2 * u ∈ P

/-- Use the two alphabets at different densities. Only the origins
of the links in D must have many available U-shifts. -/
theorem finish (g : System P Y F W q H) (hd : D ⊆ links P V)
    (hu : 0 < U.card) (hj : 0 < D.card) (ht : 0 < s)
    (hdg : ∀ e ∈ D, U.card ≤ r * (options P U e.1).card)
    (hv : P.card * V.card ≤ s * D.card) :
    U.card * V.card * W ≤ 128 * q ^ 2 * r ^ 5 * s ^ 4 * P.card ^ 2 * H := by
  have lo : D.card * U.card ≤ r * (fans P U D).card := by
    refine sum_lower Prod.fst (fun _ h => (mem_fans.mp h).1) ?_
    intro e he
    refine (hdg e he).trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun u => (e, u))
    · intro u h
      exact mem_filter.mpr ⟨mem_fans.mpr ⟨he, (mem_filter.mp h).1, (mem_filter.mp h).2⟩, rfl⟩
    · intro a _ b _ he
      exact (Prod.mk.inj he).2
  refine (grow_pair g hd hu hj ht lo hv).trans ?_
  refine (Nat.mul_le_mul_right H (Nat.mul_le_mul (Nat.mul_le_mul_left _ (pop_bound g.pos _))
    (pop_bound g.pos _))).trans ?_
  ring_nf
  exact le_rfl

lemma first_two (g : System P Y F (2 * M) q H) (hq : 0 < q) (hK : K = 64 * q)
    (h : Graph E M) (hm : 0 < M) (hl : M ≤ E.card)
    (hy : Y ⊆ E.image Prod.snd ∪ (E.image Prod.snd).image Neg.neg)
    (hr : Rich E M) :
    ∃ k, 1 ≤ k ∧ 2 * k ≤ K ^ 10 ∧ E.card ^ 6 ≤ K ^ 15 * M ^ 5 * (popular P k).card ^ 4 := by
  let a := 64 * q ^ 2 * q ^ 2
  let k := 64 * q ^ 2 * a ^ 2
  have hp := g.pos
  have hy' : P.card * (2 * M) ≤ q * (links P Y).card :=
    (sum_lower Prod.fst (fun _ h => (mem_links.mp (g.sub h)).1) g.deg).trans
      (Nat.mul_le_mul_left _ (card_le_card g.sub))
  have h₁ := cross_growth g h hm hl hy hr
    ((Nat.mul_le_mul_left _ g.size).trans hy') hq (show 64 * q ^ 2 * q ^ 2 ≤ a from le_rfl)
  have ha : 0 < a := by unfold a; positivity
  have h₂ := cross_growth g h hm hl hy hr (links_lower P a) ha
    (show 64 * q ^ 2 * a ^ 2 ≤ k from le_rfl)
  have pre (i j u : ℕ) (hj : P.card * i ≤ u * j)
      (hv : j * E.card ^ 2 ≤ 16 * P.card * M ^ 2 * q ^ 2 * (popular P k).card ^ 2) :
      i * E.card ^ 2 ≤ u * 16 * M ^ 2 * q ^ 2 * (popular P k).card ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [Nat.mul_le_mul_right (E.card ^ 2) hj, Nat.mul_le_mul_left u hv]
  have left : E.card ^ 2 ≤ K ^ 3 * M * (popular P a).card ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hm)
    rw [hK]
    nlinarith only [Nat.mul_le_mul_right (E.card ^ 2) hy', Nat.mul_le_mul_left q h₁,
      Nat.zero_le (P.card * M ^ 2 * q ^ 3 * (popular P a).card ^ 2)]
  have right : (popular P a).card * E.card ^ 2 ≤ K ^ 6 * M ^ 2 * (popular P k).card ^ 2 := by
    refine (pre _ _ _ (links_lower P a) h₂).trans ?_
    rw [hK]
    unfold a
    exact (by ring_nf; gcongr; all_goals norm_num)
  refine ⟨k, by change 0 < k; unfold k; positivity, ?_, ?_⟩
  · rw [hK]
    unfold k a
    ring_nf
    gcongr
    all_goals norm_num
  calc
    _ = E.card ^ 2 * (E.card ^ 2) ^ 2 := by ring
    _ ≤ K ^ 3 * M * (popular P a).card ^ 2 * (E.card ^ 2) ^ 2 := Nat.mul_le_mul_right _ left
    _ = K ^ 3 * M * ((popular P a).card * E.card ^ 2) ^ 2 := by ring
    _ ≤ K ^ 3 * M * (K ^ 6 * M ^ 2 * (popular P k).card ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left right _)
    _ = _ := by ring

/-- An integer version of dyadic pigeonholing, with the number of
classes as an explicit parameter. -/
lemma dyadic {I : Type} (T : Finset I) (w : I → ℕ) {m : ℕ} (hm : 0 < m)
    (hw : ∀ i ∈ T, 0 < w i ∧ w i < 2 ^ m) :
    ∃ d : ℕ, 0 < d ∧ T.card ≤ m * (T.filter fun i => d ≤ w i ∧ w i < 2 * d).card := by
  classical
  have ex (i : I) : ∃ j, w i < 2 ^ (j + 1) := ⟨w i, by
    have := Nat.lt_two_pow_self (n := w i)
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  let b (i : I) := Nat.find (ex i)
  have hr : ∀ i ∈ T, b i ∈ range m := by
    intro i hi
    rw [mem_range]
    have h : b i ≤ m - 1 := Nat.find_min' (ex i) (m := m - 1)
      (by rw [Nat.sub_add_cancel hm]; exact (hw i hi).2)
    omega
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range m)
    (fun j => (T.filter fun i => b i = j).card) ⟨0, mem_range.mpr hm⟩
  refine ⟨2 ^ j, by positivity, ?_⟩
  refine (card_le_mul_card_image_of_maps_to hr _ hmax).trans ?_
  rw [card_range, mul_comm]
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨ht, rfl⟩ := mem_filter.mp hi
  have hu : w i < 2 ^ (b i + 1) := Nat.find_spec (ex i)
  refine mem_filter.mpr ⟨ht, ?_, by rwa [mul_comm, ← pow_succ]⟩
  by_cases h : b i = 0
  · rw [h, pow_zero]
    exact (hw i ht).1
  exact le_of_not_gt fun h' => Nat.find_min (ex i)
    (show b i - 1 < b i by omega) (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]; exact h')

/-- Ordered pairs realizing a prescribed difference. -/
def reps (Z : Line) (i : ℝ) := (Z ×ˢ Z).filter fun p => p.2 - p.1 = i

/-- Bucket by the number of decompositions of the first output shift.
Every surviving far endpoint offers many shifts from that very bucket. -/
lemma choose_fans {Z : Line} {m : ℕ} (hp : 0 < P.card) (hz : 0 < Z.card)
    (hm : 0 < m) (hk : 0 < k) (hsize : Z.card ^ 2 < 2 ^ m)
    (hj : P.card * Z.card ≤ k * (links P Z).card) :
    ∃ (U A : Line) (S : Finset Fan), 0 < U.card ∧ S ⊆ fans P Z (links P Z) ∧
      (∀ f ∈ S, gap f ∈ U ∧ edge f ∈ A) ∧
      Z.card * (links P Z).card ≤ 2 * (m * k) * S.card ∧
      ∀ a ∈ A, U.card ≤ 4 * m * k ^ 2 * (options P U a).card := by
  let D := links P Z
  let T := fans P Z D
  have lo : D.card ^ 2 ≤ P.card * T.card := fan_square P Z
  have rep (f : Fan) (hf : f ∈ T) : (f.2, f.1.2) ∈ reps Z (gap f) := by
    obtain ⟨ha, hb, _⟩ := mem_fans.mp hf
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb, (mem_links.mp ha).2.1⟩, rfl⟩
  have hw : ∀ f ∈ T, 0 < (reps Z (gap f)).card ∧ (reps Z (gap f)).card < 2 ^ m := by
    intro f hf
    refine ⟨card_pos.mpr ⟨_, rep f hf⟩, lt_of_le_of_lt (card_le_card (filter_subset ..)) ?_⟩
    rwa [card_product, ← sq]
  obtain ⟨d, hd, hbig⟩ := dyadic T (fun f => (reps Z (gap f)).card) hm hw
  let R := T.filter fun f => d ≤ (reps Z (gap f)).card ∧ (reps Z (gap f)).card < 2 * d
  let U := R.image gap
  let A := P.filter fun a => U.card ≤ 4 * m * k ^ 2 * (options P U a).card
  let S := R.filter fun f => edge f ∈ A
  let B := R.filter fun f => edge f ∉ A
  have sub : R ⊆ T := filter_subset ..
  have hu : d * U.card ≤ Z.card ^ 2 := by
    let X := (Z ×ˢ Z).filter fun p => p.2 - p.1 ∈ U
    have h : d * U.card ≤ X.card := by
      refine mul_card_image_le_card_of_maps_to (f := fun p : Point => p.2 - p.1)
        (fun (p : Point) (h : p ∈ X) => (mem_filter.mp h).2) _ ?_
      intro i hi
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hi
      refine (mem_filter.mp hf).2.1.trans (card_le_card ?_)
      intro p hp
      obtain ⟨ha, hb⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, hb.symm ▸ mem_image_of_mem gap hf⟩, hb⟩
    exact h.trans ((card_le_card (filter_subset ..)).trans (by rw [card_product, sq]))
  have bad : 2 * m * k ^ 2 * B.card ≤ P.card * Z.card ^ 2 := by
    refine sum_upper edge (fun f h => (mem_fans.mp (sub (mem_filter.mp h).1)).2.2) ?_
    intro x hx
    by_cases ha : x ∈ A
    · have he : (B.filter fun f => edge f = x) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr (fun f hf => ?_)
        obtain ⟨hb, rfl⟩ := mem_filter.mp hf
        exact (mem_filter.mp hb).2 ha
      simp [he]
    have hc : 4 * m * k ^ 2 * (options P U x).card ≤ U.card :=
      le_of_not_ge (fun h => ha (mem_filter.mpr ⟨hx, h⟩))
    have hb : (B.filter fun f => edge f = x).card ≤ 2 * d * (options P U x).card := by
      refine card_le_mul_card_image_of_maps_to (f := gap) ?_ _ ?_
      · intro f h
        obtain ⟨h₁, rfl⟩ := mem_filter.mp h
        have h₂ := (mem_filter.mp h₁).1
        refine mem_filter.mpr ⟨mem_image_of_mem _ h₂, ?_⟩
        rw [show edge f - 2 * gap f = f.1.1 - 2 * f.1.2 by unfold edge gap; ring]
        exact (mem_links.mp (mem_fans.mp (sub h₂)).1).2.2
      · intro i hi
        obtain ⟨f, hf, rfl⟩ := mem_image.mp (mem_filter.mp hi).1
        refine (card_le_card_of_injOn (fun t => (t.2, t.1.2)) ?_ ?_).trans
          (mem_filter.mp hf).2.2.le
        · intro t ht
          obtain ⟨h₁, h₂⟩ := mem_filter.mp ht
          rw [← h₂]
          exact rep t (sub (mem_filter.mp (mem_filter.mp h₁).1).1)
        · intro t ht u hu he
          obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
          have eq := (mem_filter.mp (mem_filter.mp ht).1).2.trans
            (mem_filter.mp (mem_filter.mp hu).1).2.symm
          unfold edge at eq
          exact Prod.ext (Prod.ext (by linarith) he₂) he₁
    nlinarith only [hu, Nat.mul_le_mul_left d hc, Nat.mul_le_mul_left (2 * m * k ^ 2) hb]
  change T.card ≤ m * R.card at hbig
  have hD : 0 < D.card := Nat.pos_of_ne_zero fun he => by
    change _ ≤ k * D.card at hj
    rw [he, mul_zero] at hj
    exact (Nat.mul_pos hp hz).not_ge hj
  have lower : Z.card * D.card ≤ k * m * R.card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [Nat.mul_le_mul_right D.card hj, Nat.mul_le_mul_left k lo,
      Nat.mul_le_mul_left (P.card * k) hbig]
  have hB : 2 * m * k * B.card ≤ Z.card * D.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith only [bad, Nat.mul_le_mul_right Z.card hj]
  have he : S.card + B.card = R.card := card_filter_add_card_filter_not _
  have hne : 0 < R.card := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at lower
    exact (Nat.mul_pos hz hD).not_ge lower
  refine ⟨U, A, S, card_pos.mpr ((card_pos.mp hne).image gap), (filter_subset ..).trans sub,
    fun f hf => ⟨mem_image_of_mem _ (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩, ?_,
    fun _ h => (mem_filter.mp h).2⟩
  change Z.card * D.card ≤ _
  nlinarith only [lower, hB, congrArg (fun x => m * k * x) he]

/-- Run the first midpoint count and feed its two outputs to one
mixed count. Both are usable at the same set A of origins. -/
lemma double_mid {m : ℕ} (g : System P Y F W q H) (hq : 0 < q)
    (hw : 0 < W) (hk : 1 ≤ k) (hm : 0 < m) (hsize : P.card ^ 4 < 2 ^ m) :
    (popular P k).card ^ 2 * W ^ 2 ≤ 2 ^ 32 * q ^ 7 * m ^ 15 * k ^ 29 * P.card ^ 2 * H ^ 2 := by
  let Z := popular P k
  have hz : 0 < Z.card := pop_pos g.pos hk
  have hZ : Z.card ^ 2 < 2 ^ m := by
    have h : Z.card ≤ P.card ^ 2 :=
      (card_le_card (filter_subset ..)).trans (card_image_le.trans (by rw [card_product, sq]))
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h 2) (by rwa [← pow_mul])
  have hp := g.pos
  have hj : 0 < (links P Z).card := by
    have h := links_lower P k
    by_contra! hh
    rw [show (links P (popular P k)).card = 0 from Nat.eq_zero_of_le_zero hh, mul_zero] at h
    exact (Nat.mul_pos hp hz).not_ge h
  obtain ⟨U, A, S, hu, hs, hi, hl, hd⟩ := choose_fans hp hz hm hk hZ (links_lower P k)
  let l := 8 * q * (m * k) ^ 2 * k ^ 2
  let V := localPop P A l
  let D := fromSet P A V
  have h₁ : Z.card * Z.card * W ≤ 8 * q * (m * k) ^ 2 * k * U.card * V.card * H :=
    growth g (Finset.Subset.refl _) hs hi hz hj hl (links_lower P k)
  have hv : 0 < V.card := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero, zero_mul] at h₁
    exact (Nat.mul_pos (Nat.mul_pos hz hz) hw).not_ge h₁)
  have hD : 0 < D.card := Nat.pos_of_ne_zero (by
    intro h
    have hh : P.card * V.card ≤ l * D.card := local_lower P A l
    rw [h, mul_zero] at hh
    exact (Nat.mul_pos hp hv).not_ge hh)
  have h₂ := finish (r := 4 * m * k ^ 2) g (show D ⊆ links P V from filter_subset ..) hu hD
    (by unfold l; positivity : 0 < l)
    (fun _ h => hd _ (mem_filter.mp h).2) (local_lower P A l)
  calc
    _ = Z.card * Z.card * W * W := by unfold Z; ring
    _ ≤ 8 * q * (m * k) ^ 2 * k * U.card * V.card * H * W := Nat.mul_le_mul_right _ h₁
    _ = 8 * q * (m * k) ^ 2 * k * H * (U.card * V.card * W) := by ring
    _ ≤ 8 * q * (m * k) ^ 2 * k * H * (128 * q ^ 2 * (4 * m * k ^ 2) ^ 5 * l ^ 4 * P.card ^ 2 *
        H) := Nat.mul_le_mul_left _ h₂
    _ = _ := by unfold l; ring

theorem combined {m : ℕ} (g : System P Y F (2 * M) q H) (hq : 0 < q) (hK : K = 64 * q)
    (h : Graph E M) (hm : 0 < M) (hl : M ≤ E.card)
    (hy : Y ⊆ E.image Prod.snd ∪ (E.image Prod.snd).image Neg.neg)
    (hr : Rich E M) (hm' : 0 < m) (hsize : P.card ^ 4 < 2 ^ m) :
    E.card ^ 6 ≤ K ^ 609 * m ^ 30 * M * P.card ^ 4 * H ^ 4 := by
  obtain ⟨k, hk, hsize', hA⟩ := first_two g hq hK h hm hl hy hr
  have hB : (popular P k).card ^ 2 * M ^ 2 ≤ K ^ 297 * m ^ 15 * P.card ^ 2 * H ^ 2 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : M ≤ 2 * M) 2)).trans
      ((double_mid g hq (by positivity) hk hm' hsize).trans ?_)
    have h₁ : 2 ^ 32 * q ^ 7 ≤ K ^ 7 := by rw [hK, mul_pow]; exact Nat.mul_le_mul_right _ (by
        decide)
    refine le_trans (b := K ^ 7 * m ^ 15 * (K ^ 10) ^ 29 * P.card ^ 2 * H ^ 2) ?_ (by ring_nf; exact
        le_rfl)
    have h₂ : k ≤ K ^ 10 := by omega
    gcongr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < M ^ 4 by positivity)
  calc
    _ ≤ M ^ 4 * (K ^ 15 * M ^ 5 * (popular P k).card ^ 4) := Nat.mul_le_mul_left _ hA
    _ = K ^ 15 * M ^ 5 * ((popular P k).card ^ 2 * M ^ 2) ^ 2 := by ring
    _ ≤ K ^ 15 * M ^ 5 * (K ^ 297 * m ^ 15 * P.card ^ 2 * H ^ 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
    _ = _ := by ring

end

end KatzTao.Mid
