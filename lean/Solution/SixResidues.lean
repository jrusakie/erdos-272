import Solution.TwoThree
namespace Erdos272.Density
open Finset Erdos272.Star
open scoped Classical
variable {a b d i j : ℕ}

def slicePairs (a b d : ℕ) :=
  (allowed23 (a/d) (b/d)).image fun p ↦ (d*p.1,d*p.2)

lemma slicePairs_le (a b d : ℕ) :
    3*#(slicePairs a b d) ≤ 2*productCount a b d + 3*(a/d+b/d) :=
  (Nat.mul_le_mul_left 3 card_image_le).trans (allowed_le _ _)

lemma slicePairs_of (hx : i ∈ segment a) (hy : j ∈ segment b)
    (hd : 0 < d) (hi : d ∣ i) (hj : d ∣ j)
    (hr : (i,j) ∉ rejected a b) : (i,j) ∈ slicePairs a b d := by
  obtain ⟨x,rfl⟩ := hi
  obtain ⟨y,rfl⟩ := hj
  refine mem_image.mpr ⟨(x,y),mem_sdiff.mpr ⟨mem_product.mpr ⟨factor_in hx hd,factor_in hy hd⟩,?_⟩,rfl⟩
  have he : ∀ k, (x,y) ∈ multiples (a/d) (b/d) k → (d*x,d*y) ∈ multiples a b k := by
    intro k h
    obtain ⟨_,_,hx',hy'⟩ := multiple_mem.mp h
    exact multiple_mem.mpr ⟨hx,hy,dvd_mul_of_dvd_right hx' _,dvd_mul_of_dvd_right hy' _⟩
  intro hn
  exact hr (mem_union.mpr ((mem_union.mp hn).imp (he 2) (he 3)))

lemma residues (hd : 1 < d) (h2 : ¬2 ∣ d) (h3 : ¬3 ∣ d) :
    ∃ k < d, d=6*k+5 ∨ d=6*k+7 := by
  have h := Nat.mod_add_div d 6
  have h2' : ¬2 ∣ d%6 := fun h' ↦ h2
    (h ▸ dvd_add h' (dvd_mul_of_dvd_left (by decide : 2 ∣ (6:ℕ)) _))
  have h3' : ¬3 ∣ d%6 := fun h' ↦ h3
    (h ▸ dvd_add h' (dvd_mul_of_dvd_left (by decide : 3 ∣ (6:ℕ)) _))
  have hu : d%6=1 ∨ d%6=5 := by
    have := Nat.mod_lt d (by decide : 0 < (6:ℕ))
    generalize d%6=r at *
    interval_cases r <;> solve | decide | norm_num at h2' | norm_num at h3'
  rcases hu with hu|hu
  · exact ⟨d/6-1,by omega,Or.inr (by omega)⟩
  · exact ⟨d/6,by omega,Or.inl (by omega)⟩

def slab (a b k : ℕ) := slicePairs a b (6*k+5) ∪ slicePairs a b (6*k+7)
def both (a b k : ℕ) := productCount a b (6*k+5) + productCount a b (6*k+7)

theorem cover (a b : ℕ) :
    bad a b ⊆ rejected a b ∪ (range (min a b)).biUnion (slab a b) := by
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj,hn⟩ := mem_bad.mp h
  change ¬i.gcd j = 1 at hn
  have hx : i ∈ segment a := mem_Icc.mpr hi
  have hy : j ∈ segment b := mem_Icc.mpr hj
  by_cases hr : (i,j) ∈ rejected a b
  · exact mem_union_left _ hr
  have hl := Nat.gcd_dvd_left i j
  have hu := Nat.gcd_dvd_right i j
  have hd := Nat.gcd_pos_of_pos_left j hi.1
  have he : ∀ k, k ∣ i.gcd j → (i,j) ∈ multiples a b k := fun k hk ↦
    multiple_mem.mpr ⟨hx,hy,hk.trans hl,hk.trans hu⟩
  obtain ⟨k,hk,hcase⟩ := residues (show 1 < i.gcd j by omega)
    (fun h2 ↦ hr (mem_union_left _ (he 2 h2))) (fun h3 ↦ hr (mem_union_right _ (he 3 h3)))
  have hk' : k < min a b := lt_min (hk.trans_le ((Nat.le_of_dvd hi.1 hl).trans hi.2))
    (hk.trans_le ((Nat.le_of_dvd hj.1 hu).trans hj.2))
  have hs := slicePairs_of hx hy hd hl hu hr
  refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr hk',mem_union.mpr ?_⟩)
  rcases hcase with hcase|hcase
  · exact Or.inl (hcase ▸ hs)
  · exact Or.inr (hcase ▸ hs)

lemma slab_bound (a b k : ℕ) :
    3*#(slab a b k) ≤ 2*both a b k + 6*(a/(k+1)+b/(k+1)) := by
  have h (c d : ℕ) (hd : k+1 ≤ d) : c/d ≤ c/(k+1) := Nat.div_le_div_left hd (by omega)
  unfold slab both
  have := card_union_le (slicePairs a b (6*k+5)) (slicePairs a b (6*k+7))
  have := slicePairs_le a b (6*k+5)
  have := slicePairs_le a b (6*k+7)
  have := h a (6*k+5) (by omega)
  have := h a (6*k+7) (by omega)
  have := h b (6*k+5) (by omega)
  have := h b (6*k+7) (by omega)
  omega

end Erdos272.Density
