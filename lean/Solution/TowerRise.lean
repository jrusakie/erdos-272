import Solution.TowerThirds

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma choose_rise (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.add_comm]
  simp

lemma tri_rise (m : ℕ) : triCap (m+1) = triCap m + m/2 := by
  unfold triCap
  rw [show (m+1+1)/2=m/2+1 by omega,choose_rise]
  omega

lemma quad_rise (m : ℕ) : quadCap (m+1) = quadCap m + m/3 := by
  unfold quadCap
  rw [show m+1+1=m+2 by omega,show (m+1+2)/3=m/3+1 by omega,choose_rise]
  omega

def rate (k : ℕ) : ℕ := k-2-(k-1)/2-(k-1)/3

lemma rate_pos : 0 < rate k ↔ k = 6 ∨ 8 ≤ k := by unfold rate; omega

def markTotal (m : ℕ) := ∑ k ∈ Icc 1 m, rate k

lemma balance (h : 0 < m) :
    1 + m.choose 2 = m + triCap m + quadCap m + markTotal m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [markTotal,sum_Icc_succ_top (show 1 ≤ m+1 by omega),← markTotal,choose_rise,tri_rise,quad_rise]
    unfold rate
    omega

def margin (S : Row) : ℚ := defect S - (markTotal #S : ℚ)

lemma margin_nonneg (hn : S.Nonempty) : 0 ≤ margin S := by
  rw [margin,sub_nonneg,defect,le_sub_iff_add_le,edge_exact]
  norm_cast
  have ht := tri_bound hn
  have hq := quad_bound hn
  have hb := balance (card_pos.mpr hn)
  omega

lemma tail_mono (a d m : ℕ) : runs (a+d) d m ⊆ runs a d (m+1) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨j+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)),by ring⟩

lemma tail_add {A B : Finset Cord} (hd : 0 < d) (hu : A ⊆ B)
    (ht : ∀ p ∈ A, a+d ≤ p.1) (ha : ∀ i ∈ Icc 1 m, (a,a+d*i) ∈ B) :
    #A + m ≤ #B := by
  let f := fun i ↦ (a,a+d*i)
  have hi : Function.Injective f := fun _ _ he ↦
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (congrArg Prod.snd he))
  have hs : A ∪ (Icc 1 m).image f ⊆ B := union_subset hu (image_subset_iff.mpr ha)
  have hh : Disjoint A ((Icc 1 m).image f) := by
    refine disjoint_left.mpr ?_
    intro p hp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have := ht _ hp
    change a+d ≤ a at this
    omega
  have h := card_le_card hs
  rwa [card_union_of_disjoint hh,card_image_of_injective _ hi,Nat.card_Icc,
    show m+1-1=m by omega] at h

end Tower
end Erdos272.Diagram
