import Solution.InteriorPartners

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.straight {x : ℕ} (h : System n F w) (hs : S ∈ F) (hd : 0 < d) (he : Next S x d)
    (hy : y ∈ S) (hl : x ≤ y) :
    ∃ k, x+d*k=y ∧ ∀ j ≤ k, x+d*j ∈ S := by
  by_cases hz : x=y
  · subst y
    exact ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj];simpa⟩
  have hh := he.2.2 _ hy (by omega)
  by_cases h1 : x+d=y
  · subst y
    exact ⟨1,by simp,by
      intro j hj
      interval_cases j
      · simpa using he.1
      · simpa using he.2.1⟩
  have hu := (site_bounds hy).2
  obtain ⟨k,hk,hk'⟩ := h.straight hs hd (h.forward hs hd he (by omega)) hy hh
  refine ⟨k+1,by rw [Nat.mul_succ];omega,?_⟩
  intro j hj
  cases j with
  | zero => simpa using he.1
  | succ j =>
    rw [Nat.mul_succ,show x+(d*j+d)=x+d+d*j by omega]
    exact hk' j (by omega)
termination_by y-x
decreasing_by omega

lemma System.line (h : System n F w) (hs : S ∈ F) : ∃ d, 0 < d ∧ Line S d := by
  have hm := h.large _ hs
  have hn := card_pos.mp (show 0 < #S by omega)
  have hl : first S < last S := by
    by_contra! hh
    have hu : S ⊆ {first S} := fun x hx ↦ mem_singleton.mpr (by
      have := site_bounds hx
      omega)
    have ht := card_le_card hu
    simp at ht
    omega
  obtain ⟨d,hd,he⟩ := after (first_mem hn) hl
  have hv : S ⊆ axis S (first S) d := fun y hy ↦
    mem_filter.mpr ⟨hy,Or.inr (h.straight hs hd he hy (site_bounds hy).1)⟩
  have hg := axis_good hd (board_sub h.legal S hs) he.1 he.2.1
  rw [Subset.antisymm (axis_sub _ _ _) hv] at hg
  exact line_exists hm hg

lemma advance (l : Line S d) (_hd : 0 < d) (hx : x ∈ S) (hl : x < last S) :
    Next S x d := by
  obtain ⟨i,hi,he⟩ := (at_first l _).mp hx
  have hu : i+1 < #S := by
    rw [at_last l] at hl
    by_contra! hv
    have h := Nat.mul_le_mul_left d (show #S-1 ≤ i by omega)
    omega
  refine ⟨hx,(at_first l _).mpr ⟨i+1,hu,by rw [Nat.mul_succ];omega⟩,?_⟩
  intro z hz h
  by_contra! hu'
  exact in_gap l hx h hu' hz

lemma pitch (l : Line S d) (hd : 0 < d) (he : 0 < e) (h : Next S x e) : d=e := by
  have hl := (site_bounds h.2.1).2
  have h' := advance l hd h.1 (by omega)
  have := h.2.2 _ h'.2.1 (by omega)
  have := h'.2.2 _ h.2.1 (by omega)
  omega

lemma with_pitch (h : System n F w) (hs : S ∈ F) (hd : 0 < d) (he : Next S x d) :
    Line S d := by
  obtain ⟨e,he',hl⟩ := h.line hs
  rwa [← pitch hl he' hd he]

lemma line_fill (l : Line S d) (hd : 0 < d) (hx : x ∈ S) (hy : y ∈ S)
    (hl : x+d < y) : Filled (x,y) S := by
  have hu := (site_bounds hy).2
  exact ⟨hx,hy,x+d,(advance l hd hx (by omega)).2.1,Nat.lt_add_of_pos_right hd,hl⟩

lemma all_between (l : Line S d) (hd : 0 < d) (h : Line T d) (hx : x ∈ S) (hx' : x ∈ T)
    (hz : z ∈ S) (hl : first T ≤ z) (hu : z ≤ last T) : z ∈ T :=
  interval h hd hl hu ((same_residue l hz hx).trans (same_residue h hx' (first_mem ⟨_,hx'⟩)))

end Interior
end Erdos272.Diagram
