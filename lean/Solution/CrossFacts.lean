import Solution.PeakPair
import Solution.LeafCost

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e : ℕ} {S T : Row}

structure Dual (n h x y : ℕ) (F : Family) : Prop where
  board : h ∈ Icc 1 n
  legal : IsArithInterSet n F
  strict : erdos_272.answer n < #F
  left : x ∈ leaves n h F
  right : y ∈ leaves n h F
  order : x < y

noncomputable def goodRows (F : Family) (h : ℕ) := (Omits F h).filter Good

lemma Dual.npos (c : Dual n h x y F) : 1 ≤ n :=
  (mem_Icc.mp c.board).1.trans (mem_Icc.mp c.board).2

lemma Dual.meet (c : Dual n h x y F) : Meets F := strict_meets c.npos c.legal c.strict

lemma Dual.ends (c : Dual n h x y F) : 1 ≤ x ∧ y ≤ n :=
  ⟨(mem_Icc.mp (outside_sub _ _ (mem_filter.mp c.left).1)).1,
    (mem_Icc.mp (outside_sub _ _ (mem_filter.mp c.right).1)).2⟩

lemma Dual.pair (c : Dual n h x y F) : 2 ≤ #(leaves n h F) := by
  have ha : ({x,y} : Row) ⊆ leaves n h F := insert_subset c.left (singleton_subset_iff.mpr c.right)
  simpa [c.order.ne] using card_le_card ha

lemma Dual.gap (c : Dual n h x y F) :
    n + (n-1)/4 < #(Omits F h) + #(leaves n h F) :=
  lt_of_le_of_lt (Nat.le_add_right _ _) (strict_many_omitters c.board c.legal c.strict)

lemma Dual.multi (c : Dual n h x y F) : 2 ≤ #(Omits F h) := by
  have := leaves_card c.board F
  have := c.gap
  have := c.npos
  omega

lemma Dual.avoid (c : Dual n h x y F) :
    #(crooked (Omits F h)) + #(leaves n h F) ≤ n-1 := by
  have ha : leaves n h F ⊆ outside n h := filter_subset _ _
  have hs := crooked_sub (Omits F h)
  have hc : ∀ S ∈ Omits F h, leaves n h F ⊆ S := fun _ hS ↦ all_leaves c.meet hS
  have he : ∀ S ∈ crooked (Omits F h), S ≠ leaves n h F := by
    intro S hS eq
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < #((Omits F h).erase S) by
      rw [card_erase_of_mem (hs hS)]
      have := c.multi
      omega)
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have hg : Good (S ∩ T) := c.legal.2 (omit_sub _ _ (hs hS)) (omit_sub _ _ ht) hne.symm
    rw [inter_eq_left.mpr (show S ⊆ T by rw [eq]; exact hc T ht)] at hg
    exact (mem_filter.mp hS).2 hg
  have h1 := wu_board (legal_sub c.legal (hs.trans (omit_sub F h))) (crooked_rows _)
    (fun _ hS ↦ omit_outside c.legal (hs hS)) ha c.pair (fun _ hS ↦ hc _ (hs hS)) he
  rw [outside_card c.board] at h1
  have := leaves_card c.board F
  omega

lemma Dual.split (c : Dual n h x y F) :
    #(Omits F h) + #(leaves n h F) ≤ n-1 + #(goodRows F h) := by
  have he : #(goodRows F h) + #(crooked (Omits F h)) = #(Omits F h) :=
    card_filter_add_card_filter_not (s:=Omits F h) Good
  have := c.avoid
  omega

lemma Dual.count (c : Dual n h x y F) : 1 + (n-1)/4 < #(goodRows F h) := by
  have := c.split
  have := c.gap
  have := c.npos
  omega

lemma Dual.family (c : Dual n h x y F) :
    #F ≤ n-1 + #(goodRows F h) + #(longRows F h) := by
  have ho : (Omits F h).Nonempty := card_pos.mp ((by decide : 0 < 2).trans_le c.multi)
  exact (root_partition c.legal c.meet ho).trans (Nat.add_le_add_right c.split _)

lemma Dual.room (c : Dual n h x y F) {k b : ℕ}
    (hu : #(longRows F h) + k ≤ (n-1).choose 2 + b) :
    1 + (n-1)/4 + k < #(goodRows F h) + b := by
  have hn := c.npos
  have hs := c.strict.trans_le c.family
  rw [positive_rounding n hn] at hs
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  omega

end Erdos272.Cross
