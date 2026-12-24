module

public import KatzTao.Model
public import KatzTao.Record.Sampling

/-! A local obstruction for all homogeneous information inequalities.
When each pair determines the record, every joint entropy of at least
two labels is the same. Five coefficients therefore cover every linear cut. -/

@[expose] public section

noncomputable section
namespace KatzTao.Barrier.Local
open C3b Real Finset

/-- The first reading determines the second. -/
def Recover {Ω α β : Type} (A : Ω → α) (B : Ω → β) : Prop :=
  ∀ x y, A x = A y → B x = B y → x = y

/-- An arbitrary valid linear inequality, allowing the six decoding hypotheses. -/
def Valid (a b c d e : ℝ) : Prop :=
  ∀ {Ω α β γ δ : Type} (P : FinProb Ω)
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ),
    Recover A B → Recover A C → Recover A D → Recover B C → Recover B D → Recover C D →
    0 ≤ a * ent P A + b * ent P B + c * ent P C + d * ent P D + e * ent P id

/-- The proposed implication holds on all valid inputs. -/
def Pass (x y z w j : ℝ) : Prop :=
  ∀ a b c d e, Valid a b c d e → 0 ≤ a * x + b * y + c * z + d * w + e * j

private abbrev Plane := Fin 3 × Fin 3
private def μ : FinProb Plane := uniform univ univ_nonempty
private def abscissa : Plane → Fin 3 := Prod.fst
private def ordinate : Plane → Fin 3 := Prod.snd
private def sumCoord (p : Plane) : Fin 3 := p.1 + p.2
private def weightedSum (p : Plane) : Fin 3 := p.1 + 2 * p.2

private theorem line (f : Plane → Fin 3)
    (hf : ∀ i, (univ.filter fun j => f j = f i).card = 3) :
    ent μ f = log 3 := by
  rw [ent_avg, ← μ.avg_const (log 3)]
  apply FinProb.avg_congr
  intro i _
  have h : μ.push f (f i) = (3 : ℝ)⁻¹ := by
    simp [μ, uniform, FinProb.push, Plane]
    suffices ((univ.filter fun j => f j = f i).card : ℝ) * 9⁻¹ = 3⁻¹ by
      convert this using 1
      congr! 4
    rw [hf i]
    norm_num
  rw [h, log_inv, neg_neg]

private theorem plane : ent μ id = 2 * log 3 := by
  rw [μ, uniform_id]
  have h : (univ : Finset Plane).card = 9 := by decide
  rw [h, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, log_pow]
  norm_num

/-- The four lines of the affine plane of order three and two degenerations.
The first two tests use a single trit. -/
theorem tests {a b c d e : ℝ} (h : Valid a b c d e) :
    0 ≤ a + b + c + d + e ∧ 0 ≤ a + b + c + e ∧ 0 ≤ a + b + c + d + 2 * e ∧
    0 ≤ a + b + 2 * c + d + 2 * e ∧ 0 ≤ a + b + 2 * c + 2 * d + 2 * e := by
  have hx : ent μ abscissa = log 3 := line abscissa (by decide)
  have hy : ent μ ordinate = log 3 := line ordinate (by decide)
  have hs : ent μ sumCoord = log 3 := line sumCoord (by decide)
  have ht : ent μ weightedSum = log 3 := line weightedSum (by decide)
  have g : 0 < log 3 := log_pos (by norm_num)
  have lx : Recover abscissa ordinate := by unfold Recover; decide
  have ls : Recover abscissa sumCoord := by unfold Recover; decide
  have lt : Recover abscissa weightedSum := by unfold Recover; decide
  have ms : Recover ordinate sumCoord := by unfold Recover; decide
  have mt : Recover ordinate weightedSum := by unfold Recover; decide
  have st : Recover sumCoord weightedSum := by unfold Recover; decide
  have left {α : Type} (f : Plane → α) : Recover id f := fun _ _ z _ => z
  have right {α : Type} (f : Plane → α) : Recover f id := fun _ _ _ z => z
  have h₁ := h μ id id id id (left _) (left _) (left _) (left _) (left _) (left _)
  have h₂ := h μ id id id (fun _ => ()) (left _) (left _) (left _) (left _) (left _) (left _)
  have h₃ := h μ abscissa ordinate sumCoord weightedSum lx ls lt ms mt st
  have h₄ := h μ abscissa ordinate id weightedSum lx (right _) lt (right _) mt (left _)
  have h₅ := h μ abscissa ordinate id id lx (right _) (right _) (right _) (right _) (left _)
  rw [plane] at h₁
  rw [plane, ent_const] at h₂
  rw [hx, hy, hs, ht, plane] at h₃
  rw [hx, hy, ht, plane] at h₄
  rw [hx, hy, plane] at h₅
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply nonneg_of_mul_nonneg_left _ g
  · linarith only [h₁]
  · linarith only [h₂]
  · linarith only [h₃]
  · linarith only [h₄]
  · linarith only [h₅]

/-- The smaller label is W. The three other labels have sizes x,x,z. -/
theorem small {w x z j : ℝ} (hw : w ≤ x) (hx : x ≤ z) (hz : z ≤ j)
    (hj : j ≤ w + x) : Pass x x z w j := by
  intro a b c d e h
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := tests h
  linear_combination (w + x - j) * h₁ + (x - w) * h₂ + (j - z) * h₃ + (z - x) * h₄

/-- The larger labels are Z and W. -/
theorem large {x z w j : ℝ} (hw : x ≤ w) (hz : w ≤ z) (hj : z ≤ j) (h : j ≤ 2 * x) :
    Pass x x z w j := by
  intro a b c d e v
  obtain ⟨h₁, _, h₃, h₄, h₅⟩ := tests v
  linear_combination (2 * x - j) * h₁ + (j - z) * h₃ + (z - w) * h₄ + (w - x) * h₅

/-- Every pair of the endpoints, the entire edge, and its displacement
recovers the edge. Only one scalar state is exposed to the cut. -/
theorem edge {n a d : ℝ} (ha : 0 ≤ a) (han : a ≤ n) (hd : 0 ≤ d) (hdn : d ≤ n) :
    Pass n n (2 * n - d) (n + a - d) (2 * n - d) := by
  rcases le_total a d with h | h
  · apply small <;> linarith
  · apply large <;> linarith

/-- Strengthen the scalar system by all input, bridge and individual edge
cuts. The last coordinate is the entropy of the entire record. -/
structure Tests (m l n q : ℝ) (R : ℝ → ℝ → Prop) : Prop where
  input : Pass m m m m l
  bridge : Pass n n l m (n + m - q)
  edges : ∀ a d, R a d → Pass n n (2 * n - d) (n + a - d) (2 * n - d)

theorem lift {m l n q : ℝ} {R z} (f : Closure m l n q R z)
    (h : 5 * m ≤ 3 * l) : Tests m l n q R where
  input := by
    have a := f.rules.pos
    have b := bound f.rules
    apply large <;> linarith
  bridge := by
    have a := f.rules.pos
    have b := bound f.rules
    obtain ⟨u, v⟩ := f.scale
    apply small <;> linarith
  edges := by
    intro a d g
    obtain ⟨x, y, w⟩ := f.box a d g
    exact edge x y (f.rules.stop _ _ g) w

theorem old (r : ℝ) :
    (∀ m l n q R z, Closure m l n q R z → Tests m l n q R → l ≤ r * m) ↔ 1489 / 851 ≤ r := by
  constructor
  · intro h
    linarith only [h _ _ _ _ _ _ full (lift full (by norm_num))]
  · intro hr m l n q R z f _
    exact (optimal_full r).mpr hr _ _ _ _ _ _ f

theorem ordered (r : ℝ) :
    (∃ K : ℝ, ∀ m l n q R z, (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → Triangle.System m l n q ε R z) →
       Tests m l n q R → l ≤ r * m + K) ↔ 5152 / 2945 ≤ r := by
  constructor
  · rintro ⟨K, h⟩
    by_contra! bad
    have hp : 0 < 10304 - 5890 * r := by linarith
    let t := max 1 ((K + 5 - 2 * r) / (10304 - 5890 * r) + 1)
    have ht : 1 ≤ t := le_max_left _ _
    have x : (K + 5 - 2 * r) / (10304 - 5890 * r) < t :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have a := (Triangle.model ht (le_refl 0) zero_le_one).base
    have b := h _ _ _ _ _ _ (fun _ e f => Triangle.model ht e f) (lift a (by linarith))
    linarith only [(div_lt_iff₀ hp).mp x, b]
  · intro hr
    obtain ⟨K, h⟩ := (Triangle.simultaneous r).mpr hr
    exact ⟨K, fun m l n q R z f _ => h m l n q R z f⟩

/-- Independent inputs of entropy one, with sum and product scores s,p.
Include the normalized packing constraint p + 2s ≥ 4. -/
theorem sumProduct (r : ℝ) :
    (∀ s p : ℝ, Pass 1 1 s p 2 → 4 ≤ p + 2 * s → r ≤ max s p) ↔ r ≤ 4 / 3 := by
  constructor
  · intro h
    have t : Pass 1 1 (4 / 3) (4 / 3) 2 := large (by norm_num) le_rfl (by norm_num) (by norm_num)
    simpa using h _ _ t (by norm_num)
  · intro h s p _ hp
    linarith only [h, hp, le_max_left s p, le_max_right s p]

end KatzTao.Barrier.Local
