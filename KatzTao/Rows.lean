module

public import KatzTao.Direction

/-!
An obstruction to joining the three separate shift estimates by sizes
alone. There is no claim that the alphabets arise from a common graph.
-/
@[expose] public section

namespace KatzTao.Rows
open Finset

inductive Row | one | two | three deriving DecidableEq

def residue : Row → ℤ
  | .one => 0
  | .two => 2
  | .three => 3

def differences (n : ℕ) : Finset ℤ :=
  (range (n^6) ×ˢ range n).image fun p => 10*((n : ℤ)*p.1 - p.2)

def ordinates (n : ℕ) : Finset ℤ := (range (10*n^4)).image (fun i : ℕ => (i : ℤ))

def shifts (n : ℕ) : Finset ℤ :=
  (range (5*n^4)).image fun i : ℕ => 20*(n : ℤ)^4 + i

def alphabet (n : ℕ) (a : ℤ) : Finset ℤ :=
  ((range (2*n^6)).image fun i : ℕ => 10*(n : ℤ)*i + a) ∪
  ((range (5*n^4)).image fun i : ℕ => 5*(i : ℤ) + a)

def U (n : ℕ) := alphabet n 0
def V (n : ℕ) := alphabet n 2

/-- The three tests are exactly the three representation functions. -/
def reps (n : ℕ) (d t : ℤ) : Row → Finset (ℤ × ℤ)
  | .one => (U n ×ˢ U n).filter fun p => 2*p.1 + p.2 = 2*d + t
  | .two => (U n ×ˢ V n).filter fun p => p.1 + p.2 = d + t
  | .three => (V n ×ˢ V n).filter fun p => p.1 + 2*p.2 = d + 2*t

def popular (n : ℕ) (d : ℤ) (r : Row) :=
  (shifts n).filter fun t => n^3 ≤ (reps n d t r).card

def via (d t y : ℤ) : Row → ℤ × ℤ
  | .one => (d+y,t-2*y)
  | .two => (d+y,t-y)
  | .three => (d+2*y,t-y)

theorem sizes (n : ℕ) (hn : 0 < n) :
    (differences n).card = n^7 ∧ (ordinates n).card = 10*n^4 ∧
    (shifts n).card = 5*n^4 ∧
    ∀ a, 2*n^6 ≤ (alphabet n a).card ∧ (alphabet n a).card ≤ 7*n^6 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold differences
    rw [card_image_of_injOn,card_product,card_range,card_range,pow_succ n 6]
    rintro ⟨i,j⟩ h₁ ⟨k,l⟩ h₂ he
    simp only [mem_coe, mem_product, mem_range, Prod.mk.injEq] at h₁ h₂ ⊢
    dsimp at he
    rcases lt_trichotomy i k with h | h | h
    · have ht := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at ht
      have hh : (n:ℤ)*i+n ≤ (n:ℤ)*k := by exact_mod_cast ht
      omega
    · subst k
      omega
    · have ht := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at ht
      have hh : (n:ℤ)*k+n ≤ (n:ℤ)*i := by exact_mod_cast ht
      omega
  · unfold ordinates
    rw [card_image_of_injective _ (by intro i j; simp),card_range]
  · unfold shifts
    rw [card_image_of_injective _ (by intro x y; simp),card_range]
  · intro a
    unfold alphabet
    constructor
    · refine le_trans ?_ (card_le_card subset_union_left)
      have hp : 10*(n:ℤ) ≠ 0 := by positivity
      rw [card_image_of_injective _ (by
        intro i j he
        exact Nat.cast_injective (mul_left_cancel₀ hp (add_right_cancel he))),card_range]
    · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
      rw [card_range,card_range]
      have h := Nat.pow_le_pow_right hn (by decide : 4 ≤ 6)
      omega

private lemma mod_alphabet {n : ℕ} {x a : ℤ} (h : x ∈ alphabet n a) :
    ∃ z : ℤ, x = 5*z+a := by
  rcases mem_union.mp h with h | h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨2*(n:ℤ)*i, by ring⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,rfl⟩

theorem only_residue {n : ℕ} {d t : ℤ} (hd : d ∈ differences n) (r : Row)
    (h : (reps n d t r).Nonempty) : t % 5 = residue r := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hd
  obtain ⟨⟨x,y⟩,h⟩ := h
  cases r <;> simp only [reps,mem_filter,mem_product,U,V,residue] at h ⊢ <;>
    obtain ⟨⟨hx,hy⟩,e⟩ := h <;>
    obtain ⟨u,hu⟩ := mod_alphabet hx <;>
    obtain ⟨v,hv⟩ := mod_alphabet hy <;> omega

private lemma small {n : ℕ} (a q : ℤ) (hq : 0 ≤ q) (hq' : q < 5*(n : ℤ)^4) :
    5*q+a ∈ alphabet n a := by
  apply mem_union_right
  exact mem_image.mpr ⟨q.toNat,mem_range.mpr (by exact_mod_cast
    (show (q.toNat : ℤ) < 5*(n:ℤ)^4 by omega)), by rw [Int.toNat_of_nonneg hq]⟩

private lemma large {n i j : ℕ} (hn : 0 < n) (hi : i < n^6) (hj : j < n^3) (a : ℤ) :
    10*(n:ℤ)*((i:ℤ)+j)+a ∈ alphabet n a := by
  have h := Nat.pow_le_pow_right hn (by decide : 3 ≤ 6)
  exact mem_union_left _ (mem_image.mpr ⟨i+j,mem_range.mpr (by omega),by simp⟩)

def shift (n l : ℕ) (r : Row) : ℤ := 5*(4*(n:ℤ)^4+l) + residue r
def partner (n j b : ℕ) (r : Row) : ℤ :=
  let z := (n:ℤ)*j+b
  match r with
  | .one | .two => 10*z
  | .three => 5*z+1

private lemma range_partner {n j b : ℕ} (hb : b < n) (hj : j < n^3) :
    0 ≤ (n:ℤ)*j + b ∧ (n:ℤ)*j + b < (n:ℤ)^4 := by
  have h := Nat.mul_le_mul_left n (show j+1 ≤ n^3 from hj)
  rw [Nat.mul_succ, ← pow_succ'] at h
  change n*j+n ≤ n^4 at h
  exact ⟨by positivity, by exact_mod_cast (show n*j+b < n^4 by omega)⟩

private lemma witness {n i b j l : ℕ} (hn : 0 < n) (hi : i < n^6) (hb : b < n)
    (hj : j < n^3) (hl : l < n^4) (r : Row) :
    let d := 10*((n:ℤ)*i-b)
    let t := shift n l r
    via d t (partner n j b r) r ∈ reps n d t r := by
  obtain ⟨hz,hz'⟩ := range_partner hb hj
  have hl' : (l : ℤ) < (n:ℤ)^4 := by exact_mod_cast hl
  dsimp only
  cases r <;> simp only [via,partner,shift,residue,reps,U,V]
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,by ring⟩
    · convert large hn hi hj 0 using 1
      ring
    · convert small (n := n) 0 (4*(n:ℤ)^4+l-4*((n:ℤ)*j+b)) (by omega) (by omega) using 1
      ring
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,by ring⟩
    · convert large hn hi hj 0 using 1
      ring
    · convert small (n := n) 2 (4*(n:ℤ)^4+l-2*((n:ℤ)*j+b)) (by omega) (by omega) using 1
      ring
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,by ring⟩
    · convert large hn hi hj 2 using 1
      ring
    · convert small (n := n) 2 (4*(n:ℤ)^4+l-((n:ℤ)*j+b)) (by omega) (by omega) using 1
      ring

/-- Even a complete rectangle of witnesses in each row does not force
the shifts to intersect in a relaxation keeping just these incidence tests. -/
theorem row_box {n : ℕ} (hn : 0 < n) {d : ℤ} (hd : d ∈ differences n) (r : Row) :
    ∃ Y T : Finset ℤ, Y ⊆ ordinates n ∧ T ⊆ shifts n ∧
      Y.card = n^3 ∧ T.card = n^4 ∧ ∀ y ∈ Y, ∀ t ∈ T, via d t y r ∈ reps n d t r := by
  obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp hd
  simp only [mem_product,mem_range] at h
  refine ⟨(range (n^3)).image (fun j : ℕ => partner n j b r),
    (range (n^4)).image (fun l : ℕ => shift n l r), ?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨hz,hz'⟩ := range_partner h.2 (mem_range.mp hj)
    have hh : 0 ≤ partner n j b r ∧ partner n j b r < 10*(n:ℤ)^4 := by
      cases r <;> simp only [partner] <;> omega
    exact mem_image.mpr ⟨(partner n j b r).toNat, mem_range.mpr (by
      exact_mod_cast (show ((partner n j b r).toNat : ℤ) < 10*(n:ℤ)^4 by omega)),
      Int.toNat_of_nonneg hh.1⟩
  · intro t ht
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    have hl' : (l:ℤ) < (n:ℤ)^4 := by exact_mod_cast mem_range.mp hl
    have hr : 0 ≤ residue r ∧ residue r < 5 := by cases r <;> decide
    refine mem_image.mpr ⟨(5*(l:ℤ)+residue r).toNat,mem_range.mpr ?_,?_⟩
    · exact_mod_cast (show ((5*(l:ℤ)+residue r).toNat : ℤ) < 5*(n:ℤ)^4 by omega)
    · unfold shift
      omega
  · rw [card_image_of_injective,card_range]
    intro j k he
    have hh : (n:ℤ)*j = (n:ℤ)*k := by
      cases r <;> simp only [partner] at he <;> omega
    exact Nat.cast_injective (mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0) hh)
  · rw [card_image_of_injective,card_range]
    intro j k he
    simpa [shift] using he
  · intro y hy t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
    exact witness hn h.1 h.2 (mem_range.mp hj) (mem_range.mp hl) r

theorem separated {n : ℕ} (hn : 0 < n) {d : ℤ} (hd : d ∈ differences n) :
    (∀ r, n^4 ≤ (popular n d r).card) ∧
    ∀ r r', r ≠ r' → Disjoint (popular n d r) (popular n d r') := by
  constructor
  · intro r
    obtain ⟨Y,T,_,ht,hy,he,hbox⟩ := row_box hn hd r
    rw [← he]
    apply card_le_card
    intro t h
    refine mem_filter.mpr ⟨ht h,?_⟩
    rw [← hy]
    apply card_le_card_of_injOn (fun y => via d t y r)
    · exact fun y h' => hbox y h' t h
    · intro i _ j _ hij
      have h₁ := congrArg Prod.fst hij
      cases r <;> simp only [via] at h₁ <;> omega
  · intro r r' hne
    apply disjoint_left.mpr
    intro t h₁ h₂
    have h (r : Row) (ht : t ∈ popular n d r) : t % 5 = residue r :=
      only_residue hd r (card_pos.mp ((pow_pos hn 3).trans_le (mem_filter.mp ht).2))
    have he := (h r h₁).symm.trans (h r' h₂)
    exact hne (by cases r <;> cases r' <;> simp_all [residue])

end KatzTao.Rows
