import Solution.LeafFrame
namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star
open scoped Classical
variable {F : Family} {h n x y g m k s d w t z L R D Z u a b : ℕ} {S T : Row}

lemma area_top (h : 0 < area m g s) : s ≤ m := by
  by_contra! hle
  rw [← layers_eq,layers,Icc_eq_empty_of_lt hle,sum_empty] at h
  omega

namespace Dual
variable (c : Dual n h x y F)
include c

lemma param (hx : h < x) (hd : d ∈ steps F h (y-x)) (h2 : 2 ≤ d)
    (hs : ∀ S ∈ secondary F h, s ≤ #S) :
    Relevant (n-1) (y-x) s d := by
  have he := (card_pos.mpr (mem_filter.mp hd).2).trans_le (c.full_layer hx hd h2 hs)
  have := area_top he
  refine ⟨h2,c.factor hd,?_⟩
  have hu : (n-h)/d ≤ (n-1)/d := Nat.div_le_div_right (Nat.sub_le_sub_left (mem_Icc.mp c.board).1 _)
  unfold widthAt at *
  split at this <;> omega

lemma zsteps (hS : S ∈ secondary F h) :
    ∃ d ∈ steps F h (y-x), 2 ≤ d ∧ S ∈ rows F h d := by
  obtain ⟨d,hd,hs⟩ := mem_biUnion.mp (c.cover (mem_sdiff.mp hS).1)
  have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
  refine ⟨d,hd,?_,hs⟩
  by_contra! ht
  have hh := (c.touch hs).2.2.1
  obtain ⟨_,i,he⟩ := mem_filter.mp hs
  rw [show d=1 by omega] at he
  exact (secondary_mem.mp hS).2.2 (unit_band.mp ((congrArg (Band 1) he).mpr
    (run_band _ _ (by decide) (by omega))))

lemma aggregate (hx : h < x) (hm : FirstOff F h x (y-x) m)
    (hs : ∀ S ∈ secondary F h, s ≤ #S) : Issues (h-1) (n-h) (y-x) m s #(secondary F h) := by
  let I := (steps F h (y-x)).filter (fun d ↦ 2 ≤ d)
  have hc : secondary F h ⊆ I.biUnion (rows F h) := by
    intro S hS
    obtain ⟨d,hd,h2,hu⟩ := c.zsteps hS
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,h2⟩,hu⟩
  intro J hJ
  rw [c.splitN.1] at hJ
  have he : I ⊆ J := by
    intro d hd
    exact hJ d (c.param hx (mem_filter.mp hd).1 (mem_filter.mp hd).2 hs)
  apply le_trans ((card_le_card hc).trans card_biUnion_le)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ ↦ Nat.zero_le _))
  apply sum_le_sum
  intro d hd
  obtain ⟨hd,h2⟩ := mem_filter.mp hd
  apply (c.full_layer hx hd h2 hs).trans
  unfold allowanceAt
  refine area_mono ?_ le_rfl le_rfl
  rw [c.splitN.1,widthAt]
  by_cases hh : d < m
  · rw [ite_eq_left hh,ite_eq_left (hm.below _ hd hh)]
  rw [ite_eq_right hh]
  have hu : (n-h)/d ≤ (n-1)/d := Nat.div_le_div_right (Nat.sub_le_sub_left (mem_Icc.mp c.board).1 _)
  split <;> omega

theorem scalar (hx : h < x) : ∃ m s Z u, Challenge (h-1) (n-h) (y-x) m s Z u := by
  obtain ⟨m,hm⟩ := c.leading
  obtain ⟨T,ht,h3,hmin⟩ := c.quickest hx
  obtain ⟨z,hz⟩ := c.plus_cut hx
  obtain ⟨d,hd,h2,_⟩ := c.zsteps ht
  have h4 := (c.param hx hd h2 hmin).2.2
  have h5 := Nat.div_le_div_left h2 (by decide : 0 < 2) (a:=n-1)
  have he := c.ends
  have := c.order
  refine ⟨m,#T,#(secondary F h),min (z-h-1) (n-h),c.far,by omega,hm.low,?_,
    min_le_right _ _,h3,?_,?_,?_,c.aggregate hx hm hmin,?_⟩
  · rw [c.splitN.1]
    exact hm.branch.imp_right (fun h ↦ c.param hx h.1 hm.low hmin)
  · rw [c.splitN.1];omega
  · rw [c.splitN.1];exact c.stock_low (secondary_mem.mp ht).1
  · rw [c.splitN.1];exact c.quota_excess
  intro a b hp f hf
  rw [c.splitN.2,c.splitN.1]
  exact c.fee hx hm ht hz hp hf

end Dual
end Erdos272.Cross
