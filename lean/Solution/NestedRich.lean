import Solution.NestedDepth
namespace Erdos272.Nested
open Finset Stock Intervals Erdos272.Star Gaps Core
open scoped Classical
variable {F A B I : Family} {f : Row → Row} {n a b x y d g z k i j l r m t u h c p q D E V : ℕ}
    {S T P Q U J K : Row}
open Vacant
variable {v w : ℕ}

lemma to_buffer (hf : IsArithInterSet n F) (hm : Meets F)
    (hj : J ∈ F) (hk : K ∈ F) (ho : Ordinary J) (ho' : Ordinary K) (hJ : c ∈ J)
    (hl : #J-1+(n-#K) < E) (hd : #J-1+(n-#K)+V ≤ min (c-1) (n-c)) :
    Buffer F n E V J K := by
  have hb := board_sub hf _ hk
  have hn := first_mem (ordinary_pos ho')
  have hx := (mem_Icc.mp (hb hn)).1
  have hy := (mem_Icc.mp (hb (last_mem (ordinary_pos ho')))).2
  have hs := card_pos.mpr (ordinary_pos ho)
  refine ⟨fun _ h ↦ hm _ h _ hj,?_,?_,?_⟩
  · intro S h
    by_cases he : S=K
    · rw [he,inter_self]
      obtain ⟨a,b,h,rfl⟩ := ho'
      exact Lanes.good_interval h
    exact hf.2 h hk he
  · intro x h1 y h2 he
    have := site_bounds hJ
    have := site_bounds h1
    have := regular_size ho
    have := regular_size ho'
    have := mem_Icc.mp (board_sub hf _ hj hJ)
    apply (regular ho').ge
    unfold Nat.dist at he
    exact mem_Icc.mpr (by omega)
  apply (card_union_le _ _).trans
  rw [card_sdiff_of_subset hb,Nat.card_Icc,Nat.add_sub_cancel]
  omega

theorem rich (hf : IsArithInterSet n F) (hm : Meets F) (hi : I ⊆ F)
    (ho : ∀ S ∈ I, Ordinary S) (hp : (2*n+3)^2 < 24*#I)
    (he : (n+1)^2 < 4*#I+E^2)
    (hn : 2*V+1 ≤ n) (hd : 5*(n+1)^2 ≤ 20*#I+(n-1-2*V)^2) :
    ∃ J K, Buffer F n E V J K := by
  have hpos : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨J,hJ,hmin⟩ := exists_min_image I card hpos
  obtain ⟨K,hK,hmax⟩ := exists_max_image I card hpos
  obtain ⟨c,hc⟩ := common (meets_sub hm hi) ho hpos
  have h0 := board_sub hf J (hi hJ) (hc J hJ)
  have hk := card_le_card (board_sub hf K (hi hK))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hk
  have hh (S : Row) (hs : S ∈ I) : #J-1 < #S := by
    have := hmin S hs
    have := card_pos.mpr (ordinary_pos (ho S hs))
    omega
  have hu (S : Row) (hs : S ∈ I) : #S + (n-#K) ≤ n := by
    have := hmax S hs
    omega
  have hx := box_bound (legal_sub hf hi) hc ho hh hu h0 hp
  have hl : #J-1+(n-#K) < E := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  exact ⟨J,K,to_buffer hf hm (hi hJ) (hi hK) (ho J hJ) (ho K hK)
    (hc J hJ) hl (cushion hn hx hd)⟩

end Erdos272.Nested

