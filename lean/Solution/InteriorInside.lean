import Solution.InteriorLines

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.finer {x y : ℕ} (h : System n F w) (hs : S ∈ F) (ht : T ∈ F)
    (ls : Line S d) (lt : Line T e) (hd : 0 < d) (he : d < e)
    (hx : x ∈ S) (hx' : x ∈ T) (hy : y ∈ S) (hy' : y ∈ T)
    (hz : z ∈ T) (hl : x < z) (hu : z < y) : z ∈ S := by
  have hb : x+e ≤ z := le_of_not_gt fun h ↦ in_gap lt hx' hl h hz
  obtain ⟨_,_,u,hm,hl',hu'⟩ := h.unite hs ht
    (line_fill ls hd hx hy (by omega)) (line_fill lt (by omega) hx' hy' (by omega))
  change x < u at hl'
  change u < y at hu'
  obtain ⟨h1,h2⟩ := mem_inter.mp hm
  rcases lt_trichotomy u z with h3|h3|h3
  · exact h.finer hs ht ls lt hd he h1 h2 hy hy' hz h3 hu
  · exact h3 ▸ h1
  exact h.finer hs ht ls lt hd he hx hx' h1 h2 hz hl h3
termination_by y-x
decreasing_by all_goals omega

lemma unequal (ls : Line S d) (lt : Line T e) (hd : 0 < d) (he : d < e) : S ≠ T := by
  rintro rfl
  have hu := at_last ls
  have hn := ls.1
  have hv := Nat.mul_pos hd (show 0 < #S-1 by omega)
  have he' := advance ls hd (first_mem (card_pos.mp (by omega))) (by omega)
  exact (not_lt_of_ge (pitch lt (by omega) hd he').le) he

lemma System.unique_finer (h : System n F w) (hs : S ∈ F) (ht : T ∈ F) (hu : U ∈ F)
    (ls : Line S d) (lt : Line T e) (lv : Line U c)
    (hd : 0 < d) (hde : d < e) (hc : 0 < c) (hce : c < e)
    (hx : x ∈ T) (hy : y ∈ T) (hl : x+e < y)
    (hx1 : x ∈ S) (hy1 : y ∈ S) (hx2 : x ∈ U) (hy2 : y ∈ U) : S=U := by
  by_contra hn
  have hx' := (advance lt (by omega) hx (lt_of_lt_of_le (by omega) (site_bounds hy).2)).2.1
  have hz1 := h.finer hs ht ls lt hd hde hx1 hx hy1 hy hx' (by omega) hl
  have hz2 := h.finer hu ht lv lt hc hce hx2 hx hy2 hy hx' (by omega) hl
  obtain ⟨_,_,z,hz,h1,h2⟩ := h.unite hs hu
    (line_fill ls hd hx1 hz1 (by omega)) (line_fill lv hc hx2 hz2 (by omega))
  change x < z at h1
  change z < x+e at h2
  have ha : Shared F (x,y) (S ∩ U) := ⟨S,hs,U,hu,hn,rfl,
    mem_inter.mpr ⟨hx1,hx2⟩,mem_inter.mpr ⟨hy1,hy2⟩,z,hz,h1,by change z < y; omega⟩
  have hb : Shared F (x,y) (S ∩ T) := ⟨S,hs,T,ht,unequal ls lt hd hde,rfl,
    mem_inter.mpr ⟨hx1,hx⟩,mem_inter.mpr ⟨hy1,hy⟩,x+e,mem_inter.mpr ⟨hz1,hx'⟩,
    Nat.lt_add_of_pos_right (by omega),hl⟩
  exact in_gap lt hx h1 h2 (mem_inter.mp
    (h.uniq _ _ _ ha hb z hz h1 (show z < y by omega))).2

end Interior
end Erdos272.Diagram
