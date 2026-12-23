module

public import KatzTao.Projection

/-! The maximum over all tracks can be made large by adjoining sparse
translations. This works even after taking one representative per difference. -/
@[expose] public section
namespace KatzTao.Padding
open Finset
open KatzTao.Walk

noncomputable section

def row (r : ℝ) (i : ℕ) : Edges ℝ :=
  let z : ℝ := 100*i
  {(r-2-z,z),(r-2-z,1+z),(r-8-z,1+z),(r-8-z,3+z),(r-20-z,3+z),(r-20-z,7+z)}

def pad (r : ℝ) (n : ℕ) := (range n).biUnion (row r)

def path (r : ℝ) (i : ℕ) : Trail ℝ :=
  let z : ℝ := 100*i
  [(r-2-z,z,1+z),(r-8-z,1+z,3+z),(r-20-z,3+z,7+z)]

lemma pad_card (r : ℝ) (n : ℕ) : (pad r n).card ≤ 6*n := by
  have hu (i : ℕ) : (row r i).card ≤ 6 := by
    unfold row
    simp only
    repeat' first | exact (card_singleton _).le | refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, 6 := sum_le_sum (fun i _ => hu i)
    _ = _ := by simp [mul_comm]

lemma interval {r : ℝ} {i : ℕ} {p : ℝ × ℝ} (hp : p ∈ row r i) :
    r-27-200*i ≤ p.1-p.2 ∧ p.1-p.2 ≤ r-2-200*i := by
  simp only [row,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> constructor <;> linarith

lemma row_inj (r : ℝ) (i : ℕ) :
    Set.InjOn (fun p : ℝ × ℝ => p.1-p.2) (row r i) := by
  intro p hp q hq e
  simp only [mem_coe,row,mem_insert,mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (dsimp at e; linarith)

lemma pad_inj (r : ℝ) (n : ℕ) :
    Set.InjOn (fun p : ℝ × ℝ => p.1-p.2) (pad r n) := by
  intro p hp q hq e
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
  rcases lt_trichotomy i j with h | h | h
  · have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [(interval hi).1,(interval hj).2]
  · subst j
    exact row_inj _ _ hi hj e
  · have hn : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [(interval hi).2,(interval hj).1]

lemma path_track (r : ℝ) (i : ℕ) :
    track (path r i) = [(r-2,r-1),(r-7,r-5),(r-17,r-13)] := by
  simp only [path,track,List.map_cons,List.map_nil,List.cons.injEq,sums,Prod.mk.injEq]
  repeat' first | apply And.intro | exact True.intro | ring

lemma path_mem {r : ℝ} {n i : ℕ} {F : Edges ℝ} (hf : pad r n ⊆ F)
    (hi : i ∈ range n) : path r i ∈ blocks (states F) 2 := by
  let z : ℝ := 100*i
  let a : State ℝ := (r-2-z,z,1+z)
  let b : State ℝ := (r-8-z,1+z,3+z)
  let c : State ℝ := (r-20-z,3+z,7+z)
  have h : row r i ⊆ F := fun _ e => hf (mem_biUnion.mpr ⟨i,hi,e⟩)
  have ha : a ∈ states F := mem_states.mpr ⟨h (by simp [a,z,row]),h (by simp [a,z,row])⟩
  have hb : b ∈ states F := mem_states.mpr ⟨h (by simp [b,z,row]),h (by simp [b,z,row])⟩
  have hc : c ∈ states F := mem_states.mpr ⟨h (by simp [c,z,row]),h (by simp [c,z,row])⟩
  have e₁ : right a = left b := Prod.ext (by dsimp [a,b,right,left]; ring) rfl
  have e₂ : right b = left c := Prod.ext (by dsimp [b,c,right,left]; ring) rfl
  have col1 : colour a = 1 := by dsimp [a,colour]; ring
  have col2 : colour b = 2 := by dsimp [b,colour]; ring
  have col3 : colour c = 4 := by dsimp [c,colour]; ring
  exact mem_next.mpr ⟨a,ha,[b,c],mem_next.mpr ⟨b,hb,[c],mem_zero.mpr ⟨c,hc,rfl⟩,e₂,
    by norm_num [banned,col2,col3],rfl⟩,e₁,by norm_num [banned,col1,col2,col3],rfl⟩

/-- The graph can be arbitrary. Adding at most 6n edges forces at least n
realizations of one legal two-join track while retaining difference injectivity. -/
theorem enlarge {E : Edges ℝ} {M : ℕ} (g : Graph E M) (n : ℕ) :
    ∃ F : Edges ℝ, E ⊆ F ∧ Graph F (M+6*n) ∧ F.card ≤ E.card + 6*n ∧
      ∃ s, n ≤ (lifts (states F) 2 s).card := by
  obtain ⟨r,_,hr⟩ := exists_min_image (insert 0 (diffs E)) id (insert_nonempty _ _)
  let F := E ∪ pad r n
  have hs : pad r n ⊆ F := subset_union_right
  have he {p : ℝ × ℝ} (hp : p ∈ E) : r ≤ p.1-p.2 :=
    hr _ (mem_insert_of_mem (mem_image_of_mem _ hp))
  have hl {p : ℝ × ℝ} (hp : p ∈ pad r n) : p.1-p.2 < r := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    linarith [(interval h).2,Nat.cast_nonneg (α := ℝ) i]
  have cap (f : ℝ × ℝ → ℝ) (hc : (E.image f).card ≤ M) : (F.image f).card ≤ M+6*n := by
    unfold F
    rw [image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add hc (card_image_le.trans (pad_card r n)))
  refine ⟨F,subset_union_left,⟨?_,cap _ g.x,cap _ g.y,cap _ g.s,cap _ g.t⟩,
    (card_union_le _ _).trans (Nat.add_le_add_left (pad_card r n) _),
    [(r-2,r-1),(r-7,r-5),(r-17,r-13)],?_⟩
  · intro p hp q hq e
    rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
    · exact g.diff hp hq e
    · linarith [he hp,hl hq]
    · linarith [hl hp,he hq]
    · exact pad_inj _ _ hp hq e
  · rw [← card_range n]
    refine card_le_card_of_injOn (path r) (fun i hi =>
      mem_filter.mpr ⟨path_mem hs hi,path_track r i⟩) ?_
    intro i _ j _ e
    have h := congrArg (fun l : Trail ℝ => (start l).2.1) e
    change 100*(i:ℝ) = 100*j at h
    have hi : (i:ℝ) = j := by linarith
    exact_mod_cast hi

end
end KatzTao.Padding
