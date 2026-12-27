import Solution.LeafParity
namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Wu
open scoped Classical
variable {F H : Family} {h n x y g m k s d w t z : ℕ} {S T : Row}

def dividend (D m : ℕ) := if m=2 ∧ D ≤ 4 then 1 else 0

namespace Dual
variable (c : Dual n h x y F)
include c

lemma next_leaf (hd : 2 ∈ steps F h (y-x)) (hy : y-x ≤ 4) (ht : (rail F h 1).Nonempty) :
    ∃ g, (g=2 ∨ g=4) ∧ RailSet n h x g 1 g F (rail F h 1) := by
  let L := (leaves n h F).filter (x < ·)
  have he : y ∈ L := mem_filter.mpr ⟨c.right,c.order⟩
  have hn : L.Nonempty := ⟨y,he⟩
  let z := L.min' hn
  have hz : z ∈ L := min'_mem L hn
  have hu : z ≤ y := min'_le L _ he
  obtain ⟨hl,hh⟩ := mem_filter.mp hz
  obtain ⟨_,S,hs⟩ := mem_filter.mp hd
  have hm := all_leaves (n:=n) c.meet (mem_filter.mp (mem_filter.mp hs).1).1
  obtain ⟨_,a,ha⟩ := mem_filter.mp hs
  have hv := (Check.segment_iff (by decide : 0 < 2)
    (ha.le (hm c.left)) (ha.le (hm hl)) hh.le le_rfl).mp (ha.le (hm hl))
  refine ⟨z-x,by omega,⟨c.board,c.legal,c.strict,c.left,by rwa [Nat.add_sub_of_le hh.le],by omega⟩,
    ?_,by decide,by omega,by omega,filter_subset _ _,fun _ hu ↦ (mem_filter.mp hu).2,ht⟩
  intro w h1 h2 h3
  have h4 : w ∈ L := mem_filter.mpr ⟨h3,h1⟩
  have : z ≤ w := min'_le L _ h4
  omega

lemma parity_gain (hd : 2 ∈ steps F h (y-x)) (hy : y-x ≤ 4) :
    #(Omits F h)+#(leaves n h F) + 1 ≤ n + #(reserved (Omits F h)) + #(secondary F h) := by
  have hu : rail F h 1 ⊆ goodRows F h := filter_subset _ _
  have h1 : #(goodRows F h) + #(crooked (Omits F h)) = #(Omits F h) :=
    card_filter_add_card_filter_not (s:=Omits F h) Good
  rw [secondary,card_sdiff_of_subset hu]
  rcases (rail F h 1).eq_empty_or_nonempty with h0|hne
  · rw [h0,card_empty]
    have := c.avoid
    have := c.npos
    omega
  obtain ⟨g,hg,hR⟩ := c.next_leaf hd hy hne
  have := hR.parity hg
  have := c.npos
  omega

lemma profit (hd : m=2 → 2 ∈ steps F h (y-x)) :
    (n-1).choose 2 + ((n-1)/4+dividend (y-x) m) <
    #(longRows F h) + #(reserved (Omits F h)) + #(secondary F h) := by
  unfold dividend
  split
  · next hm =>
    have hf := root_partition c.legal c.meet (card_pos.mp ((by decide : 0 < 2).trans_le c.multi))
    have hs := c.strict.trans_le hf
    have hn := c.npos
    rw [positive_rounding n hn] at hs
    have he := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
    have := c.parity_gain (hd hm.1) hm.2
    omega
  exact c.pressure

end Dual
end Erdos272.Cross
