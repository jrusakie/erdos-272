/-
Szabó's construction, with each replacement made simultaneously.
The argument uses only an upper bound on the number of deletions.
-/
import Solution.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Erdos272
namespace Construction

def center (n : ℕ) := (n+1)/2
def steps (n : ℕ) := Icc 1 ((n-1)/4)
def kept (n : ℕ) := base n (center n) \ (steps n).biUnion (deleted (center n))
def added (n : ℕ) := (steps n).biUnion (block (center n))
def exampleFamily (n : ℕ) := kept n ∪ added n

variable {n d : ℕ} {S T : Row}

theorem center_mem (hn : 1 ≤ n) : center n ∈ Icc 1 n := by
  rw [mem_Icc]
  unfold center
  omega

theorem limits (hd : d ∈ steps n) :
    0 < d ∧ 2*d < center n ∧ center n+2*d ≤ n := by
  rw [steps,mem_Icc] at hd
  unfold center
  omega

theorem added_card (n : ℕ) : #(added n) = (n-1)/4 * 3 := by
  have dis : (steps n : Set ℕ).PairwiseDisjoint (block (center n)) := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro d _ e _ ⟨X,hX⟩
    exact pitch_unique (mem_inter.mp hX).1 (mem_inter.mp hX).2
  unfold added
  rw [card_biUnion dis]
  calc
    _ = ∑ _ ∈ steps n, 3 := by
      refine sum_congr rfl ?_
      intro d hd
      exact block_card (limits hd).1 (limits hd).2.1.le
    _ = _ := by simp [steps,Nat.card_Icc]

theorem kept_card (n : ℕ) : n.choose 2 + 1 - (n-1)/4 * 2 ≤ #(kept n) := by
  have bound : #((steps n).biUnion (deleted (center n))) ≤ (n-1)/4 * 2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ steps n, 2 := by
        exact sum_le_sum fun _ _ ↦ card_le_two
      _ = _ := by simp [steps,Nat.card_Icc]
  unfold kept
  refine le_trans ?_ (le_card_sdiff _ _)
  rw [base_card]
  exact Nat.sub_le_sub_left bound _

theorem kept_spec (hn : 1 ≤ n) (hS : S ∈ kept n) :
    center n ∈ S ∧ S ⊆ Icc 1 n ∧ #S ≤ 3 :=
  mem_base (center_mem hn) (mem_sdiff.mp hS).1

theorem kept_added (hn : 1 ≤ n) (hS : S ∈ kept n) (hT : T ∈ added n) :
    Good (S ∩ T) := by
  obtain ⟨d,hd,ht⟩ := mem_biUnion.mp hT
  obtain ⟨m,_,c⟩ := kept_spec hn hS
  have ok : S ∉ deleted (center n) d :=
    fun h ↦ (mem_sdiff.mp hS).2 (mem_biUnion.mpr ⟨d,hd,h⟩)
  exact meet_short (limits hd).1 (limits hd).2.1.le m c ok ht

theorem added_added (hS : S ∈ added n) (hT : T ∈ added n) (ne : S ≠ T) :
    Good (S ∩ T) := by
  obtain ⟨d,hd,hs⟩ := mem_biUnion.mp hS
  obtain ⟨e,he,ht⟩ := mem_biUnion.mp hT
  rcases lt_trichotomy d e with l|rfl|r
  · exact meet_across l (limits he).2.1.le hs ht
  · exact meet_same (limits hd).1 (limits hd).2.1.le hs ht ne
  · rw [inter_comm]
    exact meet_across r (limits hd).2.1.le ht hs

theorem legal (hn : 1 ≤ n) : IsArithInterSet n (exampleFamily n) := by
  constructor
  · intro S hS
    apply mem_powerset.mpr
    rcases mem_union.mp hS with hS|hS
    · exact (kept_spec hn hS).2.1
    · obtain ⟨d,hd,hs⟩ := mem_biUnion.mp hS
      exact block_bound (limits hd).2.1 (limits hd).2.2 hs
  · intro S hS T hT ne
    rcases mem_union.mp hS with hS|hS <;> rcases mem_union.mp hT with hT|hT
    · obtain ⟨m,_,c⟩ := kept_spec hn hS
      obtain ⟨u,_,v⟩ := kept_spec hn hT
      exact small_meet m u c v ne
    · exact kept_added hn hS hT
    · rw [inter_comm]
      exact kept_added hn hT hS
    · exact added_added hS hT ne

theorem size (hn : 1 ≤ n) : erdos_272.answer n ≤ #(exampleFamily n) := by
  have dis : Disjoint (kept n) (added n) := by
    refine disjoint_left.mpr ?_
    intro S hS hT
    obtain ⟨d,hd,ht⟩ := mem_biUnion.mp hT
    have := large (limits hd).1 (limits hd).2.1.le ht
    have := (kept_spec hn hS).2.2
    omega
  rw [exampleFamily, card_union_of_disjoint dis, added_card, positive_rounding n hn]
  have := kept_card n
  omega

end Construction

theorem lower_bound (n : ℕ) (hn : 1 ≤ n) :
    erdos_272.answer n ≤ maxArithInterCard n :=
  (Construction.size hn).trans (le_max (Construction.legal hn))

theorem exact_iff_upper :
    (∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N) ↔
      (∀ N ≥ 1, ∀ A, IsArithInterSet N A → #A ≤ erdos_272.answer N) := by
  constructor
  · intro eq n hn
    exact (max_le_iff _ _).mp (eq n hn).le
  · intro bound n hn
    exact le_antisymm ((max_le_iff _ _).mpr (bound n hn)) (lower_bound n hn)

end Erdos272
