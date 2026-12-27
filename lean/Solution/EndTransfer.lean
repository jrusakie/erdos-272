import Solution.CoreBlock
import Solution.PanelTie
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


def Tail (T : Row) (e : Cord) : Prop :=
  ∃ z ∈ T, z < e.1 ∧ z + e.2 = 2*e.1

def Fixed (T : Row) (f : Cord → ℚ) : Prop := ∀ e, ¬ Tail T e → f e = 1

def Traces (H : Family) (T : Row) : Family :=
  ((H.image (fun S ↦ S ∩ T)).filter fun U ↦ 3 ≤ #U)

lemma three_points (ha : h ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hl : h < x) (hu : x < y) :
    3 ≤ #S := by
  have he : ({h,x,y} : Row) ⊆ S := by simp [insert_subset_iff,ha,hx,hy]
  have ht := card_le_card he
  rw [card_insert_of_notMem (by simp [hl.ne,(hl.trans hu).ne]),
    card_insert_of_notMem (by simp [hu.ne]),card_singleton] at ht
  exact ht

lemma ending (hg : Good U) (hu : 3 ≤ #U) :
    ∃ x d, 0 < d ∧ Line U d ∧ x ∈ U ∧ x+d = last U ∧ Tail U (x,x+d) := by
  obtain ⟨d,hd,hl⟩ := line_exists hu hg
  let z := first U + d*(#U-3)
  have he : z+d = first U + d*(#U-2) := by
    unfold z
    rw [show #U-2=#U-3+1 by omega,Nat.mul_succ,← add_assoc]
  have hz : z ∈ U := (at_first hl _).mpr ⟨#U-3,by omega,rfl⟩
  have hx : z+d ∈ U := (at_first hl _).mpr ⟨#U-2,by omega,he.symm⟩
  refine ⟨z+d,d,hd,hl,hx,?_,z,hz,by dsimp;omega,by dsimp;omega⟩
  rw [he,at_last hl,show #U-1=#U-2+1 by omega,Nat.mul_succ,← add_assoc]

lemma hull (hg : Good P) (hh : h ∈ P) (hu : ∀ i ∈ U, h < i)
    (hd : 0 < d) (hl : Line U d) (hx : x ∈ P) (hy : x+d ∈ P) (he : x+d=last U)
    (hu' : x ∈ U) : U ⊆ P := by
  have h3 := three_points hh hx hy (hu x hu') (by omega)
  obtain ⟨k,hk,hp⟩ := line_exists h3 hg
  have hk' : k ∣ d := by
    have := (Nat.modEq_iff_dvd' (show x ≤ x+d by omega)).mp (same_residue hp hx hy)
    simpa using this
  intro i hi
  have h1 := site_bounds hi
  have h2 := site_bounds hy
  have h3 := site_bounds hh
  have h4 := hu i hi
  refine interval hp hk (by omega) (by omega) ?_
  have hu'' := last_mem (show U.Nonempty from ⟨_,hi⟩)
  have ht : Nat.ModEq d i (last U) := same_residue hl hi hu''
  rw [← he] at ht
  exact (show i%k = (x+d)%k from ht.of_dvd hk').trans
    (same_residue hp hy (first_mem ⟨_,hy⟩))

end Erdos272.EndTransfer
