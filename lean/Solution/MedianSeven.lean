import Solution.SevenScore
import Solution.IntervalBasis
namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {S T P Q : Row} {p a b d e i j x y : ℕ}

lemma run_ends (a d k : ℕ) :
    first (runs a d (k+1)) = a ∧ last (runs a d (k+1)) = a+d*k := by
  have ha : a ∈ runs a d (k+1) := by simpa using at_run a d (Nat.succ_pos k)
  have hb : a+d*k ∈ runs a d (k+1) := at_run _ _ (by omega)
  have hv : (runs a d (k+1)).Nonempty := ⟨_,ha⟩
  apply And.intro
  · apply le_antisymm (site_bounds ha).1
    obtain ⟨j,_,hj⟩ := mem_image.mp (first_mem hv)
    exact (Nat.le_add_right a (d*j)).trans_eq hj
  apply le_antisymm _ (site_bounds hb).2
  obtain ⟨j,hj,he⟩ := mem_image.mp (last_mem hv)
  have := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hj))
  exact he.symm.le.trans (Nat.add_le_add_left this a)

def takeSix (p : ℕ) (Q : Row) : Row :=
  let d := (last Q - first Q)/6
  runs (if first Q + last Q ≤ 2*p then first Q else first Q + d) d 6

lemma takeSix_run (a d p : ℕ) :
    takeSix p (runs a d 7) = runs (if a+3*d ≤ p then a else a+d) d 6 := by
  obtain ⟨hx,hy⟩ := run_ends a d 6
  simp only [takeSix,hx,hy,Nat.add_sub_cancel_left,show d*6/6=d by omega]
  split_ifs <;> first | rfl | omega

def doubles (S : Row) (p : ℕ) :=
  (unfilled S p).filter fun z ↦ ∃ v ∈ S, z.1+z.2=2*v

def recoverSix (p : ℕ) (z : ℕ × ℕ) :=
  let d := (z.2-z.1)/2
  runs (if z.1<p then z.1 else z.1-3*d) d 6

lemma extend_end (hu : runs a d 6 ⊆ S) (hz : a+6*d ∈ S) : runs a d 7 ⊆ S := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  rcases (show i<6 ∨ i=6 by omega) with hv|rfl
  · exact hu (at_run _ _ hv)
  rwa [mul_comm d]

lemma extend_start (hu : runs a d 6 ⊆ S) (hz : b ∈ S) (he : b+d=a) : runs b d 7 ⊆ S := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  cases i with
  | zero => simpa using hz
  | succ i =>
    rw [Nat.mul_succ,← add_assoc,add_right_comm,he]
    exact hu (at_run _ _ (by omega))

end Erdos272.Diagram
