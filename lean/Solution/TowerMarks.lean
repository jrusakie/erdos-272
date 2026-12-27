import Solution.TowerUnlinked

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

noncomputable def marked (F : Family) : Family := F.filter (Mark F)

def index (p n : ℕ) (S : Row) : Cord :=
  (stride S, if first S = p ∧ 12*stride S < n then 1 else 0)

def codes (n : ℕ) : Finset Cord :=
  (Icc 1 ((n-1)/6) ×ˢ {0}) ∪ (Icc 1 ((n-1)/12) ×ˢ {1})

lemma code_count (n : ℕ) : #(codes n) ≤ (n-1)/6 + (n-1)/12 := by
  apply (card_union_le _ _).trans
  simp

lemma active_bounds (hf : F ⊆ (Icc 1 n).powerset) (hs : runs a d 7 ∈ F) :
    1 ≤ a ∧ a+6*d ≤ n := by
  have ha := mem_powerset.mp (hf hs)
  have h0 := mem_Icc.mp (ha (at_seven a d 0 (by decide)))
  have h6 := mem_Icc.mp (ha (at_seven a d 6 (by decide)))
  omega

lemma located (hf : F ⊆ (Icc 1 n).powerset) (p : ℕ) :
    (marked F).image (index p n) ⊆ codes n := by
  intro e he
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  obtain ⟨hs,a,d,hd,rfl,_⟩ := mem_filter.mp hs
  have hh := active_bounds hf hs
  simp only [codes,index,stride_runs,mem_union,mem_product,mem_Icc,mem_singleton]
  split_ifs <;> omega

lemma congr_site (hx : x ∈ runs a d k) : x % d = a % d := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  simp

lemma connect (hm : Meets F)
    (hu : ∃ c l, runs c (6*d) l ∈ F ∧ a ∈ runs c (6*d) l)
    (hv : ∃ c l, runs c (6*d) l ∈ F ∧ b ∈ runs c (6*d) l) :
    a % (6*d) = b % (6*d) := by
  obtain ⟨u,i,hi,ha⟩ := hu
  obtain ⟨v,j,hj,hb⟩ := hv
  obtain ⟨x,hx⟩ := hm _ hi _ hj
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  exact (congr_site ha).trans ((congr_site h1).symm.trans ((congr_site h2).trans (congr_site hb).symm))

lemma apart (h : a % d = b % d) (hab : a < b) : a+d ≤ b := by
  have ha := Nat.mod_add_div a d
  have hb := Nat.mod_add_div b d
  have hv : a/d < b/d := by
    by_contra! h'
    have := Nat.mul_le_mul_left d h'
    omega
  have hu := Nat.mul_le_mul_left d (show a/d+1 ≤ b/d from hv)
  rw [Nat.mul_add,Nat.mul_one] at hu
  omega

end Tower
end Erdos272.Diagram
