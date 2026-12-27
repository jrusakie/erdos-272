import Solution.FlowRate
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

structure Root (N h : ℕ) (F : Family) : Prop where
  large : 5000 ≤ N
  board : h ∈ Icc 1 (N+1)
  legal : IsArithInterSet (N+1) F
  strict : erdos_272.answer (N+1) < #F
  few : 500*#(Omits (crooked F) h) ≤ N^2

namespace Root
variable (p : Root N h F)
include p

lemma meet : Meets F := strict_meets (by omega : 1 ≤ N+1) p.legal p.strict

lemma small : ∃ S ∈ Omits F h, #S < (N+2)/2+12 := by
  by_contra! h
  exact p.strict.not_ge (half_plus_twelve p.legal p.board h)

lemma profit :
    N.choose 2 + N/4 < #(longRows F h) + #(reserved (Omits F h)) +
      #(secondary F h) + #(Omits (crooked F) h) := by
  let I := ordinaryRows (Omits F h)
  have hs : I ⊆ Omits F h := filter_subset _ _
  have hm := meets_sub p.meet (hs.trans (omit_sub _ _))
  have hi : IntervalMeets I := fun S hS T hT _ ↦
    ordinary_inter (mem_filter.mp hS).2 (mem_filter.mp hT).2 (hm S hS T hT)
  have ht := omitter_rank hm hi (fun _ hS ↦ omit_outside p.legal (hs hS))
    (fun _ hS ↦ all_leaves (n:=N+1) p.meet (hs hS)) (filter_subset _ _)
  have hu : Intervals.drop I ⊆ Intervals.drop (Omits F h) := by
    intro S hS
    obtain ⟨h1,T,h2,he⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hs h1,T,hs h2,he⟩
  have hc : Omits F h ⊆ I ∪ secondary F h ∪ Omits (crooked F) h := by
    intro S hS
    by_cases hw : Ordinary S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,hw⟩))
    by_cases hg : Good S
    · exact mem_union_left _ (mem_union_right _ (secondary_mem.mpr ⟨hS,hg,hw⟩))
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hg⟩,h2⟩)
  have := (card_le_card hc).trans (card_union_le _ _)
  have := card_union_le I (secondary F h)
  have := card_le_card hu
  obtain ⟨S,hS,_⟩ := p.small
  have he := p.strict.trans_le (root_partition p.legal p.meet ⟨S,hS⟩)
  rw [positive_rounding _ (by omega),Nat.add_sub_cancel] at he
  rw [outside_card p.board,Nat.add_sub_cancel] at ht
  rw [reserved_size]
  have hx := Nat.choose_succ_succ N 1
  rw [Nat.succ_eq_add_one N,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at hx
  omega

lemma limited (hs : S ∈ Omits F h) :
    (N-#S).choose 2 + N/4 < Stock.stock N + #(Omits (crooked F) h) := by
  have hh := strict_stock (by omega) p.legal p.strict
  rw [positive_rounding _ (by omega),Nat.add_sub_cancel] at hh
  have he := Nat.choose_succ_succ N 1
  rw [Nat.succ_eq_add_one N,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  have h2 := crooked_degree p.legal p.meet p.board hs
  rw [contact,Nat.add_sub_cancel] at h2
  have := Nat.choose_le_choose 2 (Nat.sub_le N #S)
  have := split_card (crooked F) h
  omega

lemma long (hs : S ∈ Omits F h) : 81*N ≤ 1000*(#S-2) := by
  by_contra! hfail
  have hn := p.large
  have h1 : 917*N ≤ 1000*(N-#S) := by omega
  have h2 : 916*N ≤ 1000*(N-#S-1) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Stock.fit (N:=N) (by omega)
  have hu := p.limited hs
  rw [Nat.choose_two_right] at hu
  have h5 : (N-#S)*(N-#S-1) < 2*(Stock.stock N + #(Omits (crooked F) h)) := by omega
  linarith only [h3,h4,h5,Nat.mul_le_mul_left N hn,Nat.zero_le N,p.few]

lemma triple (hs : S ∈ Omits F h) : 3 ≤ #S := by
  have := p.long hs
  have := p.large
  omega

lemma flat_limit (ho : Oriented F h) (ht : Test (longRows F h) h P) :
    1000*(#(unused (N+1) h F) + 4*#(held (N+1) h F P P)) <
      6000*#(secondary F h)+42*N^2 := by
  have hr := flat_rate p.legal p.meet p.board ho ht
  have he := from_rate p.legal p.meet p.board ho ht ht hr
  rw [Nat.add_sub_cancel] at he
  linarith only [he,p.few,p.profit,flat_bound p.board p.large,Nat.zero_le (N/4)]

end Root
end Erdos272.Flow
