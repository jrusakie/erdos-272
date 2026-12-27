import Solution.Cells

namespace Erdos272.Star
open Finset

abbrev Pair := ℕ × ℕ
def pitch (h : ℕ) (p : Pair) : ℕ := Nat.gcd (Nat.dist h p.1) (Nat.dist h p.2)
def paid (G : Family) (h d : ℕ) := (shadow G).filter fun p ↦ pitch h p = d

variable {n h d : ℕ} {G : Family}

def chargeL (h d : ℕ) (p : Pair) := (h-d*p.2,h-d*p.1)
def chargeR (h d : ℕ) (p : Pair) := (h+d*p.1,h+d*p.2)
def chargeM (h d : ℕ) (p : Pair) := (h-d*p.1,h+d*p.2)

lemma pay {S : Row} {p : Pair} {i j : ℕ} (hs : S ∈ G)
    (he : p ∈ edges S) (hi : Nat.dist h p.1 = d*i) (hj : Nat.dist h p.2 = d*j)
    (hc : i.Coprime j) : p ∈ paid G h d := by
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,he⟩,?_⟩
  rw [pitch,hi,hj,Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one]

lemma left_charge {i j : ℕ} (hd : 0 < d)
    (hp : (i,j) ∈ wing (leftSize (cells n h G d))) :
    d*j < h ∧ chargeL h d (i,j) ∈ paid G h d := by
  obtain ⟨hij,hj,hc⟩ := mem_wing.mp hp
  have he : j-1 < leftSize (cells n h G d) := by omega
  obtain ⟨⟨l,r⟩,ht,hjl⟩ := Finset.lt_sup_iff.mp he
  change j-1 < l at hjl
  have hle : j ≤ l := by omega
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp ht
  have h1 := (Nat.mul_le_mul_left d hle).trans_lt hl
  have h2 := Nat.mul_lt_mul_of_pos_left hij hd
  refine ⟨h1,pay (i:=j) (j:=i) hs (mem_edges.mpr
    ⟨in_left hle,in_left (hij.le.trans hle),by change h-d*j < h-d*i; omega⟩) ?_ ?_ hc.symm⟩
  · change Nat.dist h (h-d*j) = _
    unfold Nat.dist
    omega
  · change Nat.dist h (h-d*i) = _
    unfold Nat.dist
    omega

lemma right_charge {i j : ℕ} (hd : 0 < d)
    (hp : (i,j) ∈ wing (rightSize (cells n h G d))) :
    chargeR h d (i,j) ∈ paid G h d := by
  obtain ⟨hij,hj,hc⟩ := mem_wing.mp hp
  have he : j-1 < rightSize (cells n h G d) := by omega
  obtain ⟨⟨l,r⟩,ht,hjr⟩ := Finset.lt_sup_iff.mp he
  change j-1 < r at hjr
  have hle : j ≤ r := by omega
  obtain ⟨_,_,_,hs⟩ := (mem_cells hd).mp ht
  have h2 := Nat.mul_lt_mul_of_pos_left hij hd
  refine pay (i:=i) (j:=j) hs (mem_edges.mpr
    ⟨in_right (hij.le.trans hle),in_right hle,by change h+d*i < h+d*j; omega⟩) ?_ ?_ hc
  · change Nat.dist h (h+d*i) = _
    unfold Nat.dist
    omega
  · change Nat.dist h (h+d*j) = _
    unfold Nat.dist
    omega

private lemma mid_charge {i j : ℕ} (hd : 0 < d)
    (hp : (i,j) ∈ mixed (cells n h G d)) :
    d*i < h ∧ chargeM h d (i,j) ∈ paid G h d := by
  obtain ⟨ht,hi,hj,hc⟩ := mem_mixed.mp hp
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp ht
  have h1 := Nat.mul_pos hd hi
  have h2 := Nat.mul_pos hd hj
  refine ⟨hl,pay (i:=i) (j:=j) hs (mem_edges.mpr
    ⟨in_left le_rfl,in_right le_rfl,by change h-d*i < h+d*j; omega⟩) ?_ ?_ hc⟩
  · change Nat.dist h (h-d*i) = _
    unfold Nat.dist
    omega
  · change Nat.dist h (h+d*j) = _
    unfold Nat.dist
    omega

private lemma left_count (hd : 0 < d) :
    #(wing (leftSize (cells n h G d))) ≤ #((paid G h d).filter fun p ↦ p.2 ≤ h) := by
  refine card_le_card_of_injOn (chargeL h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    exact mem_filter.mpr ⟨(left_charge hd hp).2,Nat.sub_le _ _⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have h1 := (left_charge hd hp).1
    have h2 := (left_charge hd hq).1
    have hi := Nat.mul_lt_mul_of_pos_left (mem_wing.mp hp).1 hd
    have hk := Nat.mul_lt_mul_of_pos_left (mem_wing.mp hq).1 hd
    simp only [chargeL,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

private lemma right_count (hd : 0 < d) :
    #(wing (rightSize (cells n h G d))) ≤
      #(((paid G h d).filter fun p ↦ ¬ p.2 ≤ h).filter fun p ↦ h ≤ p.1) := by
  refine card_le_card_of_injOn (chargeR h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    have hj := Nat.mul_pos hd (show 0 < j from (Nat.zero_le i).trans_lt (mem_wing.mp hp).1)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨right_charge hd hp,by change ¬ h+d*j ≤ h; omega⟩,
      Nat.le_add_right _ _⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
    simp only [chargeR,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

private lemma mid_count (hd : 0 < d) :
    #(mixed (cells n h G d)) ≤
      #(((paid G h d).filter fun p ↦ ¬ p.2 ≤ h).filter fun p ↦ ¬ h ≤ p.1) := by
  refine card_le_card_of_injOn (chargeM h d) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hl,he⟩ := mid_charge hd hp
    have hi := Nat.mul_pos hd (mem_mixed.mp hp).2.1
    have hj := Nat.mul_pos hd (mem_mixed.mp hp).2.2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,by change ¬ h+d*j ≤ h; omega⟩,
      by change ¬ h ≤ h-d*i; omega⟩
  · rintro ⟨i,j⟩ hp ⟨k,l⟩ hq he
    have hi := (mid_charge hd hp).1
    have hk := (mid_charge hd hq).1
    simp only [chargeM,Prod.mk.injEq] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (show d*i=d*k by omega))
      (Nat.eq_of_mul_eq_mul_left hd (show d*j=d*l by omega))

lemma charge (n h : ℕ) (G : Family) (hd : 0 < d) :
    #(wing (leftSize (cells n h G d))) + #(wing (rightSize (cells n h G d))) +
      #(mixed (cells n h G d)) ≤ #(paid G h d) := by
  rw [add_assoc]
  have he := Nat.add_le_add (left_count (n:=n) (h:=h) (G:=G) hd)
    (Nat.add_le_add (right_count (n:=n) (h:=h) (G:=G) hd)
      (mid_count (n:=n) (h:=h) (G:=G) hd))
  rw [card_filter_add_card_filter_not,card_filter_add_card_filter_not] at he
  exact he

end Erdos272.Star
