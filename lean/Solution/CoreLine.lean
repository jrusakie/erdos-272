import Solution.GapUniform
import Solution.WuMass

/- Near-progressions. P denotes one selected longest progression in S.
   We adapt the multiple-deletion method in O'Keefe §§10,22 to a
   variable number of sites off P. -/
namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {n a b x y d e z k p i j : ℕ} {S T P Q U : Row}

structure Top (S P : Row) : Prop where
  sub : P ⊆ S
  good : Good P
  longest : ∀ Q ⊆ S, Good Q → #Q ≤ #P

def Almost (S : Row) (j : ℕ) := ∃ P ⊆ S, Good P ∧ #(S \ P) ≤ j

lemma Almost.best (h : Almost S j) :
    ∃ P, Top S P ∧ #(S \ P) ≤ j := by
  obtain ⟨Q,hq,hg,hc⟩ := h
  let G := S.powerset.filter Good
  have he : Q ∈ G := mem_filter.mpr ⟨mem_powerset.mpr hq,hg⟩
  obtain ⟨P,hp,hu⟩ := exists_max_image G card ⟨Q,he⟩
  have hs := mem_powerset.mp (mem_filter.mp hp).1
  refine ⟨P,⟨hs,(mem_filter.mp hp).2,fun T ht hg ↦
    hu T (mem_filter.mpr ⟨mem_powerset.mpr ht,hg⟩)⟩,?_⟩
  rw [card_sdiff_of_subset hs]
  rw [card_sdiff_of_subset hq] at hc
  exact (Nat.sub_le_sub_left (hu Q he) _).trans hc

lemma at_first (h : Line P d) (x : ℕ) :
    x ∈ P ↔ ∃ i < #P, first P+d*i=x := by
  obtain ⟨h,a,ha⟩ := h
  have he : a ∈ P := (ha a).mpr ⟨0,by omega,by simp⟩
  have hl := (site_bounds he).1
  obtain ⟨j,_,hj⟩ := (ha _).mp (first_mem ⟨_,he⟩)
  rw [show first P=a by omega]
  exact ha x

lemma at_last (h : Line P d) : last P = first P+d*(#P-1) :=
  line_last h.1 (at_first h)

lemma same_residue (h : Line P d) (hx : x ∈ P) (hy : y ∈ P) : x%d = y%d := by
  obtain ⟨i,_,rfl⟩ := (at_first h _).mp hx
  obtain ⟨j,_,rfl⟩ := (at_first h _).mp hy
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

lemma interval (h : Line P d) (hd : 0 < d)
    (hl : first P ≤ x) (hu : x ≤ last P) (hr : x%d = first P%d) : x ∈ P := by
  obtain ⟨i,hi⟩ := Duel.displace hr hl
  have hi' : i ≤ #P-1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [at_last h] at hu
    omega
  have := h.1
  exact (at_first h x).mpr ⟨i,by omega,hi.symm⟩

lemma line_path (h : Line P d) (hx : x ∈ P) (hy : y ∈ P) : path x d P y := by
  obtain ⟨i,hi,rfl⟩ := (at_first h _).mp hx
  obtain ⟨j,hj,rfl⟩ := (at_first h _).mp hy
  rcases le_total j i with he|he
  · left
    refine ⟨i-j,?_,?_⟩
    · have := Nat.mul_le_mul_left d he
      rw [Nat.mul_sub]
      omega
    intro k hk
    have := Nat.mul_le_mul_left d (show k ≤ i by omega)
    exact (at_first h _).mpr ⟨i-k,by omega,by rw [Nat.mul_sub];omega⟩
  · right
    refine ⟨j-i,?_,?_⟩
    · have := Nat.mul_le_mul_left d he
      rw [Nat.mul_sub]
      omega
    intro k hk
    exact (at_first h _).mpr ⟨i+k,by omega,by rw [Nat.mul_add,add_assoc]⟩

lemma Top.axis_eq (ht : Top S P) (hs : S ⊆ Icc 1 n) (h : Line P d) (hd : 0 < d)
    (hx : x ∈ P) (hy : x+d ∈ P) : P = axis S x d := by
  have he : P ⊆ axis S x d := by
    intro z hz
    exact mem_filter.mpr ⟨ht.sub hz,Wu.path_mono (line_path h hx hz) ht.sub⟩
  exact eq_of_subset_of_card_le he (ht.longest _ (axis_sub _ _ _)
    (axis_good hd hs (ht.sub hx) (ht.sub hy)))

end Erdos272.Core
