import Solution.Saved

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h c v i j w p q r : ℕ} {S T K : Row}

lemma avoided_both (hm : Meets F) (hw : Wings F n h c v)
    (ht : T ∈ Omits F h) :
    edges (outside n h \ Icc c v) ∪ edges (outside n h \ T) ⊆
      unused n h F ∪ (Icc (h+1) (c-1) ×ˢ Icc (v+1) n) := by
  refine union_subset hw.contact ?_
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp
  obtain ⟨hx,hxt⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hyt⟩ := mem_sdiff.mp hy
  by_cases hq : (x,y) ∈ reserved (Omits F h)
  · exact mem_union_right _ (hw.contains hq)
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_edges.mpr ⟨hx,hy,hxy⟩,?_⟩)
  intro hu
  exact hyt ((real_contact hm ((mem_union.mp hu).resolve_right hq) ht).resolve_left hxt)

lemma combined_size (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (hw : Wings F n h c v) (ht : T ∈ Omits F h) :
    (n-1-#(Icc c v)).choose 2 + (n-1-#T).choose 2 ≤ #(unused n h F) +
      (c-h-1)*(n-v) + (n-1-#(Icc c v)-#(T \ Icc c v)).choose 2 := by
  have hc := hw.left
  have hv := hw.right
  have hm' := hw.mid
  have hn := mem_Icc.mp hh
  have hk : Icc c v ⊆ outside n h := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have hu := (card_le_card (avoided_both hm hw ht)).trans (card_union_le _ _)
  have he : edges (outside n h \ Icc c v) ∩ edges (outside n h \ T) =
      edges ((outside n h \ Icc c v) \ (T \ Icc c v)) := by
    ext ⟨x,y⟩
    simp only [mem_inter,mem_edges,mem_sdiff]
    tauto
  have h1 := card_union_add_card_inter (edges (outside n h \ Icc c v)) (edges (outside n h \ T))
  have hs : T \ Icc c v ⊆ outside n h \ Icc c v := sdiff_subset_sdiff (omit_outside hf ht) (Subset.refl _)
  rw [he,edges_exact,edges_exact,edges_exact,card_sdiff_of_subset hs,card_sdiff_of_subset hk,
    card_sdiff_of_subset (omit_outside hf ht),outside_card hh] at h1
  rw [card_product,Nat.card_Icc,Nat.card_Icc,show c-1+1-(h+1)=c-h-1 by omega,
    show n+1-(v+1)=n-v by omega] at hu
  exact h1.symm.le.trans (Nat.add_le_add_right hu _)

lemma edge_drop (h : i ≤ j) (h' : j ≤ p) :
    i * (p-i) + (p-j).choose 2 ≤ p.choose 2 := by
  apply (Nat.add_le_add_left (Nat.choose_le_choose 2 (Nat.sub_le_sub_left h p)) _).trans
  have e := twice_pairs (p-i)
  have d := twice_pairs i
  have a := twice_pairs p
  have b := Nat.sub_add_cancel (h.trans h')
  have c := congrArg (·^2) b
  linarith only [a,b,c,d,e,Nat.zero_le (i.choose 2)]

lemma shrink_product (hi : i+j ≤ p) (hw : w ≤ p) (hl : i+j ≤ r+2*w) :
    i*j+(p-w).choose 2 ≤ p.choose 2 + r^2/4 := by
  let t := min w (min i j)
  have ht : t ≤ w := min_le_left _ _
  have ht1 : t ≤ i := (min_le_right _ _).trans (min_le_left _ _)
  have ht2 : t ≤ j := (min_le_right _ _).trans (min_le_right _ _)
  have he : (i-t)*(j-t) ≤ r^2/4 := by
    rcases le_total w (min i j) with h|h
    · have hq : t = w := min_eq_left h
      have := (product_sq (i-t) (j-t)).trans (Nat.pow_le_pow_left (show i-t+(j-t) ≤ r by omega) 2)
      omega
    · have hq : t = min i j := min_eq_right h
      rcases le_total i j with hu|hu
      · simp [hq,min_eq_left hu]
      · simp [hq,min_eq_right hu]
  have h1 : i*j = (i-t)*(j-t) + t*(i+j-t) := by
    have e : i+j-t=(i-t)+(j-t)+t := by omega
    rw [e]
    calc
      _ = ((i-t)+t)*((j-t)+t) := by rw [Nat.sub_add_cancel ht1,Nat.sub_add_cancel ht2]
      _ = _ := by ring
  have h2 := Nat.mul_le_mul_left t (Nat.sub_le_sub_right hi t)
  have h3 := edge_drop ht hw
  omega

end Erdos272.Scale
