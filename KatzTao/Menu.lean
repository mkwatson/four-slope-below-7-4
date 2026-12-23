module

public import KatzTao.Direction

/-!
One graph handles a whole finite menu, including choices made by the encoder
after observing the walk. A separate digit of the word is hidden by each plan.
-/
@[expose] public section

namespace KatzTao
open Finset

variable {I J P : Type} {N : ℕ}

/-- Isolated fibre of the alternating walk, at invariant zero. -/
def corner (x y : ℤ) : ℤ × ℤ := (-2*x - 2*y, x)

def Clean (E : Finset (ℤ × ℤ)) : Prop :=
  Set.InjOn (fun e : ℤ × ℤ => e.1 - e.2) E

/-- All ordered pairs occur, and the displacement colours distinguish the
ordered pairs of different vertex indices. -/
def Rainbow (E : Finset (ℤ × ℤ)) (z : I → ℤ) : Prop :=
  Function.Injective z ∧ (∀ i j, corner (z i) (z j) ∈ E) ∧
    ∀ i j k l, i ≠ j → z i - z j = z k - z l → i = k ∧ j = l

def Off (p : P) (x y : P → Fin N) : Prop := ∀ r, r ≠ p → x r = y r

variable [DecidableEq I]

private def digit (d : P → I → ℤ) (x : P → Fin N) (i : I) : I ⊕ P → ℤ
  | .inl k => if i = k then 1 else 0
  | .inr p => d p i * (x p).val

private def target (v w : I ⊕ P → ℤ) := (3 : ℤ) • v + (2 : ℤ) • w

private theorem tag_eq {d : P → I → ℤ} {x y : P → Fin N} {i j k l : I}
    (h : target (digit d x i) (digit d x j) = target (digit d y k) (digit d y l)) :
    i = k ∧ j = l := by
  have hi := congrFun h (.inl i)
  have hj := congrFun h (.inl j)
  simp [target, digit] at hi hj
  grind

private theorem recover {d : P → I → ℤ}
    (hd : ∀ p i j, 3*d p i + 2*d p j = 0 → d p i = 0 ∧ d p j = 0)
    {x y : P → Fin N} {i j k l : I}
    (h : target (digit d x i) (digit d x j) = target (digit d y k) (digit d y l)) :
    digit d x i = digit d y k ∧ digit d x j = digit d y l := by
  obtain ⟨rfl,rfl⟩ := tag_eq h
  have same (p : P) : d p i * (x p).val = d p i * (y p).val ∧
      d p j * (x p).val = d p j * (y p).val := by
    have e := congrFun h (.inr p)
    simp [target, digit] at e
    have hh : (3*d p i + 2*d p j) * ((x p).val - ((y p).val : ℤ)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp hh with hz | hz
    · obtain ⟨h1,h2⟩ := hd p i j hz
      simp [h1,h2]
    · rw [sub_eq_zero.mp hz]
      exact ⟨rfl,rfl⟩
  constructor <;> funext u <;> cases u with
  | inl => rfl
  | inr p => first | exact (same p).1 | exact (same p).2

private theorem invisible (d : P → I → ℤ)
    (f : (I ⊕ P → ℤ) →ₗ[ℤ] ℤ) (p : P) (q : Read I)
    (hq : q.eval (d p) = 0) {x y : P → Fin N} (ho : Off p x y) :
    q.eval (f ∘ digit d x) = q.eval (f ∘ digit d y) := by
  have eq : q.a • digit d x q.i + q.b • digit d x q.j =
      q.a • digit d y q.i + q.b • digit d y q.j := by
    funext u
    cases u with
    | inl => rfl
    | inr r =>
      by_cases hr : r = p
      · subst r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, digit]
        unfold Read.eval at hq
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc q.a, ← mul_assoc q.b,
          ← add_mul, ← add_mul, hq, zero_mul, zero_mul]
      · simp [digit, ho r hr]
  have ee := congrArg f eq
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul] at ee
  simpa [Read.eval] using ee

variable [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- A *single* difference-injective integer graph with a full box of
indistinguishable directions, for every fixed finite menu of short plans. -/
theorem menu (q : P → J → Read I) (h : Fintype.card J < Fintype.card I) (N : ℕ) :
    ∃ (E : Finset (ℤ × ℤ)) (z : (P → Fin N) → I → ℤ),
      Clean E ∧ E.card ≤ N ^ Fintype.card P * (Fintype.card I)^2 ∧
      Function.Injective z ∧ (∀ x, Rainbow E (z x)) ∧
      ∀ p x y, Off p x y → readings (q p) (z x) = readings (q p) (z y) := by
  classical
  choose d hd using fun p => direction (q p) h
  let V := (univ : Finset ((P → Fin N) × I)).image (fun a => digit d a.1 a.2)
  let S := V ∪ (V ×ˢ V).image (fun a => target a.1 a.2) ∪
    (V ×ˢ V).image (fun a => a.1 - a.2)
  obtain ⟨f, hf⟩ := separate S
  have hv (x : P → Fin N) (i : I) : digit d x i ∈ V :=
    mem_image.mpr ⟨(x,i), mem_univ _, rfl⟩
  have hs (x : P → Fin N) (i : I) : digit d x i ∈ S :=
    mem_union_left _ (mem_union_left _ (hv x i))
  have ht (x : P → Fin N) (i j : I) : target (digit d x i) (digit d x j) ∈ S :=
    mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(_, _),mem_product.mpr ⟨hv x i,hv x j⟩,rfl⟩))
  have hc (x : P → Fin N) (i j : I) : digit d x i - digit d x j ∈ S :=
    mem_union_right _ (mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hv x i,hv x j⟩,rfl⟩)
  let z (x : P → Fin N) := f ∘ digit d x
  let E := (univ : Finset ((P → Fin N) × I × I)).image
    (fun a => corner (z a.1 a.2.1) (z a.1 a.2.2))
  refine ⟨E, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he e' he' heq
    obtain ⟨⟨x,i,j⟩, _, rfl⟩ := mem_image.mp he
    obtain ⟨⟨y,k,l⟩, _, rfl⟩ := mem_image.mp he'
    change -2*z x i - 2*z x j - z x i = -2*z y k - 2*z y l - z y k at heq
    have e := hf (ht x i j) (ht y k l) (by
      unfold target
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      simp [z] at heq
      linarith)
    obtain ⟨e₁,e₂⟩ := recover (fun p => (hd p).2.2) e
    change corner (z x i) (z x j) = corner (z y k) (z y l)
    simp [z, e₁, e₂]
  · exact card_image_le.trans (by simp [sq])
  · intro x y hxy
    funext p
    obtain ⟨i,hi⟩ := (hd p).1
    have eq := congrFun (hf (hs x i) (hs y i) (congrFun hxy i)) (.inr p)
    simp [digit] at eq
    exact Fin.ext (eq.resolve_right hi)
  · intro x
    have inj : Function.Injective (z x) := by
      intro i j heq
      have e := congrFun (hf (hs x i) (hs x j) heq) (.inl i)
      by_contra hn
      simp [digit, Ne.symm hn] at e
    refine ⟨inj, fun i j => mem_image.mpr ⟨(x,i,j), mem_univ _, rfl⟩, ?_⟩
    intro i j k l hij heq
    have e := hf (hc x i j) (hc x k l) (by simpa [z] using heq)
    have ei := congrFun e (.inl i)
    have hik : i = k := by
      by_contra hne
      simp [digit, Ne.symm hij, Ne.symm hne] at ei
      split_ifs at ei; omega
    subst k
    exact ⟨rfl, inj (sub_right_inj.mp heq)⟩
  · intro p x y ho
    funext j
    exact invisible d f p (q p j) ((hd p).2.1 j) ho

end KatzTao
