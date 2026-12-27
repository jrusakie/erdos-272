import Solution.LeafSlot
namespace Erdos272.Cross
open Finset Intervals Lanes
open scoped Classical
variable {F : Family} {h n x y g m k s d w : ℕ} {S T : Row}

def widthAt (n h x d : ℕ) := if x%d=h%d then (n-h)/d else (n-1)/d+1

namespace Dual
variable (c : Dual n h x y F)
include c

lemma secondary_row (hs : S ∈ rows F h d) (hd : 2 ≤ d) : S ∈ secondary F h := by
  have hh := (c.touch hs).2.2.1
  obtain ⟨hs,a,ha⟩ := mem_filter.mp hs
  obtain ⟨ht,hg⟩ := mem_filter.mp hs
  refine secondary_mem.mpr ⟨ht,hg,?_⟩
  intro hreg
  exact False.elim (by
    obtain ⟨i,j,h1,h2,h3⟩ : ∃ i j : ℕ, i ∈ S ∧ j ∈ S ∧ j=i+1 := by
      obtain ⟨r,t,_,he⟩ := hreg
      rw [he,Nat.card_Icc] at hh
      exact ⟨r,r+1,he.ge (mem_Icc.mpr ⟨le_rfl,by omega⟩),he.ge (mem_Icc.mpr ⟨by omega,by omega⟩),rfl⟩
    have := (Check.segment_iff (show 0<d by omega) (ha.le h1) (ha.le h2) (by omega) le_rfl).mp (ha.le h2)
    have := Nat.le_of_dvd (show 0 < j-i by omega) this
    omega)

lemma span (hx : h < x) (hd : d ∈ steps F h (y-x)) :
    ∃ w, (n-w)/d+1 ≤ widthAt n h x d ∧ ∀ S ∈ rows F h d, w ≤ first S := by
  have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
  unfold widthAt
  split
  · next he =>
    have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) ((Nat.modEq_iff_dvd' hx.le).mp he.symm)
    have hn := c.ends
    have := c.order
    refine ⟨h+d,?_,?_⟩
    · apply (Nat.le_div_iff_mul_le hp).mpr
      rw [mul_comm,mul_add,mul_one]
      have := Nat.mul_div_le (n-(h+d)) d
      omega
    intro S hs
    have hg := c.touch hs
    have hF := (mem_filter.mp (mem_filter.mp hs).1).1
    have hb : Band d S := by
      obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
      have hh := hg.2.2.1
      exact (congrArg (Band d) ha).mpr (run_band _ _ hp (by omega))
    have ht := first_mem (show S.Nonempty from ⟨x,hg.1⟩)
    have hl := c.aligned_right hx hb he hF _ ht
    have hv := he.symm.trans (hb.2.1 _ hg.1 _ ht)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hv)
    omega
  · refine ⟨1,le_rfl,?_⟩
    intro S hs
    have ht := c.touch hs
    exact (mem_Icc.mp (ht.2.2.2 (first_mem ⟨x,ht.1⟩))).1

lemma full_layer (hx : h < x) (hd : d ∈ steps F h (y-x)) (h2 : 2 ≤ d)
    (hs : ∀ S ∈ secondary F h, s ≤ #S) :
    #(rows F h d) ≤ area (widthAt n h x d) ((y-x)/d) s := by
  obtain ⟨w,hw,hc⟩ := c.span hx hd
  have hh := c.layer_card (show 0 < d by omega) hw hc
  let G := fun k ↦ (rows F h d).filter fun S ↦ #S=k
  have he : rows F h d ⊆ (Icc s (widthAt n h x d)).biUnion G := by
    intro S ht
    have hu : 0 < #(G #S) := card_pos.mpr ⟨S,mem_filter.mpr ⟨ht,rfl⟩⟩
    have hv : 0 < min (#S-(y-x)/d) (widthAt n h x d+1-#S) := hu.trans_le (hh #S)
    refine mem_biUnion.mpr ⟨#S,mem_Icc.mpr ⟨hs _ (c.secondary_row ht h2),by omega⟩,mem_filter.mpr ⟨ht,rfl⟩⟩
  rw [← layers_eq]
  exact ((card_le_card he).trans card_biUnion_le).trans (sum_le_sum (fun k _ ↦ hh k))

end Dual
end Erdos272.Cross
