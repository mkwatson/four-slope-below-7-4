module

public import KatzTao.Popular

/-! The midpoint of an oriented pair can be read from two further
half-differences and the shared data of a square. -/
@[expose] public section
namespace KatzTao.Mid
open Finset
noncomputable section

variable {P Z Y : Line} {F : Plane} {k l q W H : ℕ}

/-- Edges with a fixed first coordinate. -/
def row (F : Plane) (a : ℝ) := F.filter fun e => e.1 = a

/-- Midpoint of the segment from `x` to `x - 2y`. -/
def mid (e : Point) := e.1 - e.2

/-- Uniform bound on the sizes of the midpoint fibres. -/
def Cap (F : Plane) (H : ℕ) := ∀ d, (F.filter fun e => mid e = d).card ≤ H

/-- Hypotheses for the midpoint count. -/
structure System (P Y : Line) (F : Plane) (W q H : ℕ) : Prop where
  pos : 0 < P.card
  size : Y.card ≤ W
  sub : F ⊆ links P Y
  deg : ∀ a ∈ P, W ≤ q * (row F a).card
  cap : Cap F H

/-- A point with an additional shift. -/
abbrev Fan := Point × ℝ

/-- A matched configuration with an extra ordinate. -/
abbrev Trial := (Fan × Fan) × ℝ

/-- Endpoint obtained using the additional shift. -/
def edge (f : Fan) := f.1.1 - 2 * f.2

/-- Difference between the original and additional shifts. -/
def gap (f : Fan) := f.1.2 - f.2

/-- Coordinates used to identify matching configurations. -/
def tag (f : Fan) := (f.2, f.1.1 - 2 * f.1.2)

/-- Fans whose additional endpoint lies in the allowed set. -/
def fans (P U : Line) (D : Plane) := (D ×ˢ U).filter fun f => edge f ∈ P

/-- All matched configurations with an ordinate from the graph. -/
def trials (S : Finset Fan) (F : Plane) :=
  ((twins S tag) ×ˢ (F.image Prod.snd)).filter fun p => (p.1.1.1.1, p.2) ∈ F

/-- Final shift determined by the trial. -/
def last (p : Trial) := p.1.2.1.2 + p.2 - p.1.1.2 - p.1.1.1.2

/-- Point read from the initial abscissa and the added ordinate. -/
def point (p : Trial) := (p.1.1.1.1, p.2)

/-- The second point, the first gap and the last shift of a trial. -/
def code (p : Trial) := (p.1.2.1, gap p.1.1, last p)

/-- The four shift parameters of a trial. -/
def shifts (p : Trial) := (p.1.1.2, p.1.1.1.2, p.1.2.1.2, p.2)

variable {U V I A : Line} {S : Finset Fan} {D : Plane} {r s : ℕ}

lemma mem_fans {f : Fan} : f ∈ fans P U D ↔ f.1 ∈ D ∧ f.2 ∈ U ∧ edge f ∈ P := by
  simp [fans, and_assoc]

lemma mem_trials {p : Trial} : p ∈ trials S F ↔ p.1 ∈ twins S tag ∧ point p ∈ F := by
  refine ⟨fun h => ⟨(mem_product.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1, ?_⟩, h.2⟩⟩
  exact mem_image.mpr ⟨_, h.2, rfl⟩

lemma trial_data {p : Trial} (h : p ∈ trials S F) :
    p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ p.1.1.2 = p.1.2.2 ∧
    p.1.1.1.1 - 2 * p.1.1.1.2 = p.1.2.1.1 - 2 * p.1.2.1.2 := by
  simpa only [mem_twins, tag, Prod.mk.injEq] using (mem_trials.mp h).1

lemma count_trials (g : System P Y F W q H)
    (hd : D ⊆ links P V) (hs : S ⊆ fans P U D)
    (hu : 0 < U.card) (hj : 0 < D.card)
    (hl : U.card * D.card ≤ 2 * r * S.card) (hv : P.card * V.card ≤ s * D.card) :
    D.card * U.card * V.card * W ≤ 4 * q * r ^ 2 * s * (trials S F).card := by
  have h₁ : S.card ^ 2 ≤ (U.card * P.card) * (twins S tag).card := by
    rw [← card_product]
    refine twins_bound _ _ _ ?_
    intro f hf
    obtain ⟨h, h', _⟩ := mem_fans.mp (hs hf)
    exact mem_product.mpr ⟨h', (mem_links.mp (hd h)).2.2⟩
  have h₂ : (twins S tag).card * W ≤ q * (trials S F).card := by
    refine sum_lower Prod.fst (fun _ h => (mem_trials.mp h).1) ?_
    intro p hp
    have he := (mem_links.mp (hd (mem_fans.mp (hs (mem_twins.mp hp).1)).1)).1
    refine (g.deg _ he).trans (Nat.mul_le_mul_left q ?_)
    apply card_le_card_of_injOn (fun e => (p, e.2))
    · intro e he
      obtain ⟨ha, hb⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_trials.mpr ⟨hp, by unfold point; dsimp; rwa [← hb]⟩, rfl⟩
    · intro e he f hf eq
      exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) (Prod.mk.inj eq).2
  have hp := g.pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card * P.card * D.card ^ 2 by positivity)
  calc
    _ = (U.card * D.card) ^ 2 * (P.card * V.card) * D.card * W := by ring
    _ ≤ (2 * r * S.card) ^ 2 * (s * D.card) * D.card * W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hv))
    _ = 4 * r ^ 2 * s * D.card ^ 2 * (S.card ^ 2 * W) := by ring
    _ ≤ 4 * r ^ 2 * s * D.card ^ 2 * ((U.card * P.card) * (twins S tag).card * W) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁)
    _ = 4 * r ^ 2 * s * D.card ^ 2 * (U.card * P.card) * ((twins S tag).card * W) := by ring
    _ ≤ 4 * r ^ 2 * s * D.card ^ 2 * (U.card * P.card) * (q * (trials S F).card) :=
        Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

lemma read_trials (g : System P Y F W q H)
    (hd : D ⊆ links P V) (hs : S ⊆ fans P U D)
    (hi : ∀ f ∈ S, gap f ∈ I ∧ edge f ∈ A) (l : ℕ) :
    (trials S F).card ≤ D.card * I.card * (localPop P A l).card * H +
      ((trials S F).filter fun p => last p ∉ localPop P A l).card ∧
    l * ((trials S F).filter fun p => last p ∉ localPop P A l).card ≤
      P.card * U.card * V.card ^ 2 * W := by
  constructor
  · let G := (trials S F).filter fun p => last p ∈ localPop P A l
    rw [← card_filter_add_card_filter_not (fun p => last p ∈ localPop P A l)]
    refine Nat.add_le_add_right ?_ _
    suffices G.card ≤ H * (D ×ˢ (I ×ˢ localPop P A l)).card by
      simp only [card_product] at this
      exact this.trans (by ring_nf; exact le_rfl)
    refine card_le_mul_card_image_of_maps_to (f := code) ?_ H ?_
    · intro p hp
      obtain ⟨hp, hq⟩ := mem_filter.mp hp
      obtain ⟨a, b, _⟩ := trial_data hp
      exact mem_product.mpr ⟨(mem_fans.mp (hs b)).1, mem_product.mpr ⟨(hi _ a).1, hq⟩⟩
    · intro k _
      refine (card_le_card_of_injOn point ?_ ?_).trans (g.cap (k.1.1 - k.1.2 + k.2.1 - k.2.2))
      · intro p hp
        obtain ⟨hm, rfl⟩ := mem_filter.mp hp
        have h := (mem_filter.mp hm).1
        obtain ⟨_, _, _, he⟩ := trial_data h
        refine mem_filter.mpr ⟨(mem_trials.mp h).2, ?_⟩
        simp only [mid, point, code, gap, last]
        linarith
      · intro p hp q hq he
        have hc := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        obtain ⟨_, _, a, b⟩ := trial_data (mem_filter.mp (mem_filter.mp hp).1).1
        obtain ⟨_, _, c, d⟩ := trial_data (mem_filter.mp (mem_filter.mp hq).1).1
        simp only [code, gap, point, Prod.mk.injEq] at he hc
        rw [hc.1] at b
        exact Prod.ext (Prod.ext
          (Prod.ext (Prod.ext he.1 (by linarith)) (by linarith))
          (Prod.ext hc.1 (by linarith))) he.2
  · have h : l * ((trials S F).filter fun p => last p ∉ localPop P A l).card ≤
        (U ×ˢ (V ×ˢ (V ×ˢ Y))).card * P.card := by
      refine rare_count g.pos shifts (fun p => edge p.1.2) last ?_ ?_ ?_
      · intro p hp
        obtain ⟨a, b, _⟩ := trial_data hp
        obtain ⟨ht, hu, _⟩ := mem_fans.mp (hs a)
        exact mem_product.mpr ⟨hu, mem_product.mpr ⟨(mem_links.mp (hd ht)).2.1,
          mem_product.mpr ⟨(mem_links.mp (hd (mem_fans.mp (hs b)).1)).2.1,
            (mem_links.mp (g.sub (mem_trials.mp hp).2)).2.1⟩⟩⟩
      · intro p hp
        obtain ⟨_, b, hu, he⟩ := trial_data hp
        have ha := (mem_links.mp (g.sub (mem_trials.mp hp).2)).2.2
        refine ⟨(hi _ b).2, (mem_fans.mp (hs b)).2.2, ?_⟩
        convert ha using 1
        simp only [point, edge, last]
        linarith
      · intro p hp q hq he
        obtain ⟨_, _, a, b⟩ := trial_data hp
        obtain ⟨_, _, c, d⟩ := trial_data hq
        simp only [shifts, Prod.mk.injEq] at he
        refine ⟨by unfold last; rw [he.1, he.2.1, he.2.2.1, he.2.2.2], ?_⟩
        intro eq
        unfold edge at eq
        exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (by linarith) he.2.1) he.1)
          (Prod.ext (Prod.ext (by linarith) he.2.2.1) (by linarith))) he.2.2.2
    simp only [card_product] at h
    exact h.trans (by rw [← mul_assoc, ← mul_assoc]; nlinarith only
      [Nat.mul_le_mul_left (P.card * U.card * V.card ^ 2) g.size])

lemma growth (g : System P Y F W q H) (hd : D ⊆ links P V) (hs : S ⊆ fans P U D)
    (hi : ∀ f ∈ S, gap f ∈ I ∧ edge f ∈ A) (hu : 0 < U.card) (hj : 0 < D.card)
    (hl : U.card * D.card ≤ 2 * r * S.card) (hv : P.card * V.card ≤ s * D.card) :
    U.card * V.card * W ≤ 8 * q * r ^ 2 * s * I.card * (localPop P A (8 * q * r ^ 2 * s ^ 2)).card *
        H := by
  let l := 8 * q * r ^ 2 * s ^ 2
  let B := ((trials S F).filter fun p => last p ∉ localPop P A l).card
  have lo := count_trials g hd hs hu hj hl hv
  obtain ⟨h₁, h₂⟩ := read_trials g hd hs hi l
  have hv' : 0 < V.card := by
    obtain ⟨e, he⟩ := card_pos.mp hj
    exact card_pos.mpr ⟨_, (mem_links.mp (hd he)).2.1⟩
  have hp := g.pos
  have hc : 0 < s := Nat.pos_of_ne_zero (by
    intro he
    rw [he, zero_mul] at hv
    exact (Nat.mul_pos hp hv').not_ge hv)
  have h : 8 * q * r ^ 2 * s * B ≤ D.card * U.card * V.card * W := by
    apply Nat.le_of_mul_le_mul_left _ hc
    calc
      _ = l * B := by unfold l; ring
      _ ≤ P.card * U.card * V.card ^ 2 * W := h₂
      _ = P.card * V.card * (U.card * V.card * W) := by ring
      _ ≤ s * D.card * (U.card * V.card * W) := Nat.mul_le_mul_right _ hv
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hj
  have h₃ := lo.trans (Nat.mul_le_mul_left _ h₁)
  change D.card * _ ≤ D.card * (8 * q * r ^ 2 * s * I.card * (localPop P A l).card * H)
  unfold B at h
  nlinarith only [h, h₃]

lemma fan_square (P Z : Line) :
    (links P Z).card ^ 2 ≤ P.card * (fans P Z (links P Z)).card := by
  let D := links P Z
  have h : D.card ^ 2 ≤ P.card * (twins D Prod.fst).card :=
    twins_bound _ _ _ (fun _ h => (mem_links.mp h).1)
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun p => (p.1, p.2.2))
  · intro p h
    obtain ⟨h₁, h₂, e⟩ := mem_twins.mp h
    refine mem_fans.mpr ⟨h₁, (mem_links.mp h₂).2.1, ?_⟩
    unfold edge
    dsimp
    rw [e]
    exact (mem_links.mp h₂).2.2
  · intro p h q h' e
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact Prod.ext a (Prod.ext ((mem_twins.mp h).2.2.symm.trans
      ((congrArg Prod.fst a).trans (mem_twins.mp h').2.2)) b)

/-- Cut the first output before squaring. -/
lemma grow_pair (g : System P Y F W q H) (hd : D ⊆ links P V)
    (hu : 0 < U.card) (hj : 0 < D.card) (ht : 0 < s)
    (lo : D.card * U.card ≤ r * (fans P U D).card) (hv : P.card * V.card ≤ s * D.card) :
    U.card * V.card * W ≤ 8 * q * r ^ 2 * s * (popular P (2 * r * s)).card*
      (popular P (8 * q * r ^ 2 * s ^ 2)).card * H := by
  let m := 2 * r * s
  let I := localPop P P m
  let S := (fans P U D).filter fun f => gap f ∈ I
  let B := (fans P U D).filter fun f => gap f ∉ I
  have rare : m * B.card ≤ (U ×ˢ V).card * P.card := by
    refine rare_count g.pos (fun f => (f.2, f.1.2)) edge gap ?_ ?_ ?_
    · intro f h
      obtain ⟨ha, hb, _⟩ := mem_fans.mp h
      exact mem_product.mpr ⟨hb, (mem_links.mp (hd ha)).2.1⟩
    · intro f h
      obtain ⟨ha, _, hc⟩ := mem_fans.mp h
      refine ⟨hc, hc, ?_⟩
      rw [show edge f - 2 * gap f = f.1.1 - 2 * f.1.2 by unfold edge gap; ring]
      exact (mem_links.mp (hd ha)).2.2
    · intro f _ t _ eq
      obtain ⟨ha, hb⟩ := Prod.mk.inj eq
      refine ⟨by unfold gap; rw [ha, hb], fun he => ?_⟩
      unfold edge at he
      exact Prod.ext (Prod.ext (by linarith) hb) ha
  rw [card_product] at rare
  have hb : 2 * r * B.card ≤ U.card * D.card := by
    apply Nat.le_of_mul_le_mul_left _ ht
    unfold m at rare
    nlinarith only [rare, Nat.mul_le_mul_left U.card hv]
  have he : S.card + B.card = (fans P U D).card := card_filter_add_card_filter_not _
  rw [← he] at lo
  have hl : U.card * D.card ≤ 2 * r * S.card := by nlinarith only [lo, hb]
  refine (growth g hd (show S ⊆ fans P U D from filter_subset ..)
    (fun f h => ⟨(mem_filter.mp h).2, (mem_fans.mp (mem_filter.mp h).1).2.2⟩) hu hj hl hv).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (card_le_card (filter_subset ..))) (card_le_card (filter_subset ..)))

end

end KatzTao.Mid
