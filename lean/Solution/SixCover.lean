import Solution.SixEdges
namespace Erdos272.Density
open Finset Erdos272.Star
open scoped Classical
variable {a b d i j : ℕ}

def small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def blocks (a : ℕ) := (a+1)/6 - 10
def fine (a b : ℕ) (ps : List ℕ) := ps.toFinset.biUnion (slicePairs a b)
def coarse (a b : ℕ) := (range (blocks a)).biUnion fun i ↦ slab a b (10+i)
def coarseCost (a b k : ℕ) := ∑ i ∈ range k, both a b (10+i)

lemma small_cover : ∀ k < 10, (∃ d ∈ small, d ∣ 6*k+5) ∧ (∃ d ∈ small, d ∣ 6*k+7) := by
  decide +kernel

theorem cover2 (a b : ℕ) :
    bad a b ⊆ rejected a b ∪ fine a b small ∪ coarse a b := by
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,hn⟩ := mem_bad.mp h
  change ¬i.gcd j = 1 at hn
  have hx : i ∈ segment a := mem_Icc.mpr hi
  have hy : j ∈ segment b := mem_Icc.mpr hj
  by_cases hr : (i,j) ∈ rejected a b
  · exact mem_union_left _ (mem_union_left _ hr)
  have hl := Nat.gcd_dvd_left i j
  have hu := Nat.gcd_dvd_right i j
  have hd := Nat.gcd_pos_of_pos_left j hi.1
  have he : ∀ k, k ∣ i.gcd j → (i,j) ∈ multiples a b k := fun k hk ↦
    multiple_mem.mpr ⟨hx,hy,hk.trans hl,hk.trans hu⟩
  obtain ⟨k,_,hcase⟩ := residues (show 1 < i.gcd j by omega)
    (fun h2 ↦ hr (mem_union_left _ (he 2 h2))) (fun h3 ↦ hr (mem_union_right _ (he 3 h3)))
  by_cases hk : k < 10
  · have hs : ∃ d ∈ small, d ∣ i.gcd j := by
      rcases hcase with e|e
      · rw [e];exact (small_cover k hk).1
      · rw [e];exact (small_cover k hk).2
    obtain ⟨d,hp,hg⟩ := hs
    have hd' : 0 < d := Nat.pos_of_dvd_of_pos hg hd
    exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr hp,slicePairs_of hx hy hd' (hg.trans hl) (hg.trans hu) hr⟩))
  have hk' := (Nat.le_of_dvd hi.1 hl).trans hi.2
  have hs := slicePairs_of hx hy hd hl hu hr
  refine mem_union_right _ (mem_biUnion.mpr ⟨k-10,mem_range.mpr (by unfold blocks;omega),?_⟩)
  rw [show 10+(k-10)=k by omega]
  rcases hcase with e|e
  · exact mem_union_left _ (e ▸ hs)
  · exact mem_union_right _ (e ▸ hs)

lemma coarse_sum (a b k : ℕ) : 180*(10+k)*coarseCost a b k ≤ k*(a*b) := by
  induction k with
  | zero => simp [coarseCost]
  | succ k ih =>
    rw [show coarseCost a b (k+1)=coarseCost a b k + both a b (10+k) from sum_range_succ _ _]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10+k by omega)
    have h := Nat.mul_le_mul_left (k+11) ih
    linarith only [h,pair_term a b (10+k)]

lemma coarse_bound (a b : ℕ) :
    180*(10+blocks a)*#(coarse a b) ≤ blocks a*(a*b) := by
  apply le_trans _ (coarse_sum a b (blocks a))
  apply Nat.mul_le_mul_left
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro i _
  have h (d : ℕ) : #(slicePairs a b d) ≤ productCount a b d := by
    refine card_image_le.trans ((card_le_card (show allowed23 (a/d) (b/d) ⊆ segment (a/d) ×ˢ segment (b/d) from sdiff_subset)).trans_eq ?_)
    rw [card_product,segment_card,segment_card,productCount]
  exact (card_union_le _ _).trans (Nat.add_le_add (h _) (h _))

end Erdos272.Density
