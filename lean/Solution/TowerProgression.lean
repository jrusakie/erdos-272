import Solution.TowerRise

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma run_mem (a d : ℕ) (h : i < m) : a+d*i ∈ runs a d m :=
  mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

lemma tail_lower (h : x ∈ runs a d m) : a ≤ x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact Nat.le_add_right _ _

lemma attained (a : ℕ) (hd : 0 < d) (m : ℕ) :
    triCap m ≤ #(tri (runs a d m)) ∧ quadCap m ≤ #(quad (runs a d m)) := by
  induction m generalizing a with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ m ih =>
    have hu := tail_mono a d m
    have hz : a ∈ runs a d (m+1) := by simpa using run_mem a d (show 0 < m+1 by omega)
    rw [tri_rise,quad_rise]
    constructor
    · refine (Nat.add_le_add_right (ih (a+d)).1 _).trans (tail_add (a:=a) hd ?_ ?_ ?_)
      · rintro ⟨x,y⟩ hx
        obtain ⟨h1,h2,h3,h4⟩ := tri_mem.mp hx
        exact tri_mem.mpr ⟨hu h1,hu h2,h3,hu h4⟩
      · rintro ⟨x,y⟩ hx
        exact tail_lower (tri_mem.mp hx).1
      intro i hi
      obtain ⟨hi,hj⟩ := mem_Icc.mp hi
      exact triplet hz (run_mem a d (show i<m+1 by omega))
        (run_mem a d (show 2*i<m+1 by omega))
        (Nat.lt_add_of_pos_right (Nat.mul_pos hd hi)) (by ring)
    · refine (Nat.add_le_add_right (ih (a+d)).2 _).trans (tail_add (a:=a) hd ?_ ?_ ?_)
      · rintro ⟨x,y⟩ hx
        obtain ⟨h1,h2,h3,h4,h5⟩ := quad_mem.mp hx
        exact quad_mem.mpr ⟨hu h1,hu h2,h3,hu h4,hu h5⟩
      · rintro ⟨x,y⟩ hx
        exact tail_lower (quad_mem.mp hx).1
      intro i hi
      obtain ⟨hi,hj⟩ := mem_Icc.mp hi
      exact quartet hz (run_mem a d (show i<m+1 by omega))
        (run_mem a d (show 2*i<m+1 by omega)) (run_mem a d (show 3*i<m+1 by omega))
        (Nat.lt_add_of_pos_right (Nat.mul_pos hd hi)) (by ring) (by ring)

lemma repr_good (hg : Good S) (hs : 2 ≤ #S) :
    ∃ a d, 0 < d ∧ S = runs a d #S := by
  obtain ⟨a,d,hd,hu⟩ := extract_run hg hs
  refine ⟨a,d,hd,Eq.symm (eq_of_subset_of_card_le ?_ (run_card a hd #S).ge)⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hu j (mem_range.mp hj)

lemma mark_zero (h : m ≤ 5) : markTotal m = 0 := by
  apply sum_eq_zero
  intro i hi
  have := (mem_Icc.mp hi).2
  exact Nat.eq_zero_of_not_pos fun h' ↦ by have := rate_pos.mp h';omega

lemma exact_value (hg : Good S) : defect S = markTotal #S := by
  by_cases hs : #S ≤ 5
  · rw [mark_zero hs,Nat.cast_zero,defect_zero]
    exact short_tight hg hs
  obtain ⟨a,d,hd,he⟩ := repr_good hg (by omega)
  have ht := attained a hd #S
  rw [← he] at ht
  have hn := card_pos.mp (show 0 < #S by omega)
  have ht' := le_antisymm (tri_bound hn) ht.1
  have hq' := le_antisymm (quad_bound hn) ht.2
  rw [defect,edge_exact,ht',hq',sub_eq_iff_eq_add]
  norm_cast
  rw [Nat.add_comm (markTotal #S)]
  exact balance (by omega)

end Tower
end Erdos272.Diagram
