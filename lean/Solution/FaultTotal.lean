import Solution.FaultSmall
import Solution.Flow
namespace Erdos272.Faults
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver Flow
open scoped Classical
variable {F H : Family} {h n N x y k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}

lemma profit (hf : IsArithInterSet (N+1) F) (hst : erdos_272.answer (N+1) < #F)
    (hh : h ∈ Icc 1 (N+1)) (hO : (Omits F h).Nonempty) :
    N.choose 2 + N/4 < #(longRows F h) + #(reserved (Omits F h)) +
      #(secondary F h) + #(Omits (crooked F) h) := by
  have hmeet := strict_meets (by omega) hf hst
  let I := ordinaryRows (Omits F h)
  have hs : I ⊆ Omits F h := filter_subset _ _
  have hm := meets_sub hmeet (hs.trans (omit_sub _ _))
  have hi : IntervalMeets I := fun S hS T hT _ ↦
    ordinary_inter (mem_filter.mp hS).2 (mem_filter.mp hT).2 (hm S hS T hT)
  have ht := omitter_rank hm hi (fun _ hS ↦ omit_outside hf (hs hS))
    (fun _ hS ↦ all_leaves (n:=N+1) hmeet (hs hS)) (filter_subset _ _)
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
  obtain ⟨S,hS⟩ := hO
  have he := hst.trans_le (root_partition hf hmeet ⟨S,hS⟩)
  rw [positive_rounding _ (by omega),Nat.add_sub_cancel] at he
  rw [outside_card hh,Nat.add_sub_cancel] at ht
  rw [reserved_size]
  have hx := Nat.choose_succ_succ N 1
  rw [Nat.succ_eq_add_one N,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at hx
  omega

lemma reserve_price (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h) :
    4*#(reserved (Omits F h)) ≤ (n-1)^2 := by
  rcases ho with hr|h0
  · obtain ⟨c,v,hw⟩ := wing_exists hf hm hr
    have hu := card_le_card hw.contains
    rw [card_product,Nat.card_Icc,Nat.card_Icc] at hu
    apply (Nat.mul_le_mul_left 4 hu).trans
    apply (product_sq _ _).trans
    have := hw.left
    have := hw.mid
    have := hw.right
    exact Nat.pow_le_pow_left (by omega) _
  simp [no_reserve h0]

lemma part (F : Family) (h : ℕ) :
    #(longRows F h) = #(centerAP F h)+#(Through (crooked F) h) ∧
    #(Through (crooked F) h) = #(big F h)+#(small F h) := by
  have he : Through (crooked F) h = crooked (longRows F h) := by
    ext S
    simp only [Through,crooked,longRows,mem_filter]
    refine ⟨fun ⟨⟨hs,hg⟩,hh⟩ ↦ ⟨⟨hs,hh,?_⟩,hg⟩,fun ⟨⟨hs,hh,_⟩,hg⟩ ↦ ⟨⟨hs,hg⟩,hh⟩⟩
    by_contra! h
    exact hg (good_small ⟨_,hh⟩ (by omega))
  rw [he]
  refine ⟨(card_filter_add_card_filter_not (s:=longRows F h) Good).symm,?_⟩
  have hs : small F h = (crooked (longRows F h)).filter fun S ↦ ¬5 ≤ #S := by
    ext S
    simp only [small,mem_filter]
    exact and_congr_right fun _ ↦ by omega
  rw [hs]
  exact (card_filter_add_card_filter_not (s:=crooked (longRows F h)) (fun S ↦ 5 ≤ #S)).symm

lemma straight_charge (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) :
    6*#(centerAP F h)+5*#(bill F h)+5*#(reserved (Omits F h)) ≤
      5*(n-1).choose 2 + flat n h := by
  let P : ℕ → Prop := fun _ ↦ True
  have ht : Test (longRows F h) h P := by
    refine ⟨fun _ _ _ _ ↦ trivial,?_⟩
    intro S hs
    have hx := long_size _ _ _ hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(S.erase h) by
      rw [card_erase_of_mem (long_center _ _ _ hs)];omega)
    exact ⟨x,(mem_erase.mp hx).2,(mem_erase.mp hx).1,trivial⟩
  have he := sum_le_sum (s:=segment n) (fun d hd ↦ one_fee hf hm hh ho ht hd)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    harmonic_eq,harmonic_eq,sum_const,smul_eq_mul,segment_card] at he
  unfold flat
  linarith only [he,sum_pot F n h P P,used_both hf h P P,store_size hf hm hh,
    Nat.zero_le #(crookedTri n h F),cap_cover hf (h:=h) (Subset.refl (centerAP F h))]

end Erdos272.Faults

