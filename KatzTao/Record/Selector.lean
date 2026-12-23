module

public import KatzTao.Record.Certificate
public import KatzTao.Record.Sampling

@[expose] public section
noncomputable section
namespace C3b
open Finset Real
open scoped Classical
universe u
variable {Ω G : Type u} [AddCommGroup G]

lemma select_difference (P : FinProb Ω) (X Y : Ω → G) :
    ∃ U V : Ω → G, DiffInj P U V ∧
      ent P (fun i => (U i,V i)) = ent P (fun i => X i - Y i) ∧
      2049363 * ent P U + 2049363 * ent P V + 1336856 * ent P (fun i => U i + V i) ≤
      2049363 * ent P X + 2049363 * ent P Y + 1336856 * ent P (fun i => X i + Y i) := by
  let S i := X i + Y i
  let C i := 2049363 * cost P X (X i) + 2049363 * cost P Y (Y i) + 1336856 * cost P S (S i)
  obtain ⟨r,hr,hi,he,ec⟩ := pick_diff P X Y C
  refine ⟨fun i => X (r i),fun i => Y (r i),hi,he,?_⟩
  unfold C at ec
  simp only [FinProb.avg_add,FinProb.avg_mul] at ec
  change 2049363 * ent P (fun i => X (r i)) + 2049363 * ent P (fun i => Y (r i)) +
      1336856 * ent P (fun i => S (r i)) ≤
      2049363 * ent P X + 2049363 * ent P Y + 1336856 * ent P S
  have ex' (f : Ω → G) : P.avg (fun i => cost P f (f i)) = ent P f := (ent_avg P f).symm
  rw [ex' X,ex' Y,ex' S] at ec
  exact le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (selected_cost P X r hr) (by norm_num))
    (mul_le_mul_of_nonneg_left (selected_cost P Y r hr) (by norm_num)))
    (mul_le_mul_of_nonneg_left (selected_cost P S r hr) (by norm_num))) ec

end C3b
