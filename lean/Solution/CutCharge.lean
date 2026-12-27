import Solution.Frame

namespace Erdos272.Star
open Finset

def earnings (G : Family) (D : Finset Pair) (h d : ℕ) :=
  (paid G h d).filter (allowed h D)

variable {n h c u d i j : ℕ} {D : Finset Pair} {G H : Family}

lemma cut_at (hh : h < c) (hd : 0 < d) :
    ∃ u, h + d*u < c ∧ c ≤ h + d*(u+1) := by
  refine ⟨(c-h-1)/d,?_⟩
  have he := Nat.div_add_mod (c-h-1) d
  have hm := Nat.mod_lt (c-h-1) hd
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma no_gap {l r z : ℕ} (hmem : z ∈ grid h d l r)
    (hlt : h+d*i < z) (hgt : z < h+d*(i+1)) : False := by
  simp only [grid,mem_union,mem_image] at hmem
  rcases hmem with ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩
  · omega
  · rcases le_or_gt k i with he|he
    · have := Nat.mul_le_mul_left d he
      omega
    · have := Nat.mul_le_mul_left d (show i+1 ≤ k by omega)
      omega

lemma reach_cell (hc : Cut H D h c) (hg : G ⊆ H) (hd : 0 < d) (hu : h+d*u < c)
    (hs : ∀ S ∈ H, 3 ≤ #S) :
    ∀ p ∈ cells n h G d, u < p.2 ∧ 2 ≤ p.1 + p.2 := by
  rintro ⟨l,r⟩ hp
  obtain ⟨_,_,hpos,ht⟩ := (mem_cells hd).mp hp
  have ht' := hg ht
  obtain ⟨y,hy,hyc⟩ := hc.reach _ ht'
  change u < r ∧ 2 ≤ l+r
  constructor
  · by_contra! hle
    simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hy
    rcases hy with ⟨k,_,rfl⟩|⟨k,hk,rfl⟩
    · omega
    · have := Nat.mul_le_mul_left d (hk.trans hle)
      omega
  · have hh := hs _ ht'
    by_contra! hn
    rcases (show l=0 ∧ r=1 ∨ l=1 ∧ r=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hx : grid h d 0 1 ⊆ {h,h+d} := by
        intro z hz
        simp only [grid,mem_union,mem_image,mem_range] at hz
        rcases hz with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;> interval_cases k <;> simp
      have := (card_le_card hx).trans (card_insert_le _ _)
      simp only [card_singleton] at this
      omega
    · have hx : grid h d 1 0 ⊆ {h,h-d} := by
        intro z hz
        simp only [grid,mem_union,mem_image,mem_range] at hz
        rcases hz with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;> interval_cases k <;> simp
      have := (card_le_card hx).trans (card_insert_le _ _)
      simp only [card_singleton] at this
      omega

lemma safe_charge (hc : Cut H D h c) (hg : G ⊆ H) (hd : 0 < d)
    (hu : h+d*u < c) (hu' : c ≤ h+d*(u+1))
    (hp : (i,j) ∈ safe u (rightSize (cells n h G d))) :
    chargeR h d (i,j) ∈ earnings G D h d := by
  obtain ⟨ho,hs⟩ := mem_filter.mp hp
  obtain ⟨hw,hi⟩ := mem_outer.mp ho
  obtain ⟨hij,hj,_⟩ := mem_wing.mp hw
  have hi' := Nat.mul_pos hd hi
  have hj' := Nat.mul_pos hd (hi.trans hij)
  refine mem_filter.mpr ⟨right_charge hd hw,?_,?_,?_⟩
  · change h+d*i ≠ h
    omega
  · change h+d*j ≠ h
    omega
  · intro hm
    have hu0 : h < h+d*i ∧ h+d*i < c ∧ c < h+d*j := hc.position _ hm
    change u < i ∨ j ≤ u ∨ j=i+1 at hs
    rcases hs with he|he|he
    · have := Nat.mul_le_mul_left d (show u+1 ≤ i from he)
      omega
    · have := Nat.mul_le_mul_left d he
      omega
    · have hx : j-1 < rightSize (cells n h G d) := by omega
      obtain ⟨⟨l,r⟩,ht,hjr⟩ := Finset.lt_sup_iff.mp hx
      change j-1 < r at hjr
      have hr : j ≤ r := by omega
      have hgrid := hg ((mem_cells hd).mp ht).2.2.2
      have hp' : chargeR h d (i,j) ∈ edges (grid h d l r) := by
        change (h+d*i,h+d*j) ∈ _
        exact mem_edges.mpr ⟨in_right (hij.le.trans hr),in_right hr,by omega⟩
      obtain ⟨z,hz,h1,h2⟩ := (hc.inside _ hm _ hgrid hp').1
      change h+d*i < z at h1
      change z < h+d*j at h2
      rw [he] at h2
      exact no_gap hz h1 h2

lemma filled_charge (hc : Cut H D h c) (hd : 0 < d)
    (hu : ∀ p ∈ cells n h G d, u < p.2)
    (hp : (i,j) ∈ mixed (fill (cells n h G d) u)) :
    d*i < h ∧ chargeM h d (i,j) ∈ earnings G D h d := by
  obtain ⟨l,r,ht,hil,hjr⟩ := filled_shadow hu hp
  obtain ⟨_,hi,hj,hco⟩ := mem_mixed.mp hp
  obtain ⟨hl,_,_,hs⟩ := (mem_cells hd).mp ht
  have hi' := Nat.mul_pos hd hi
  have hj' := Nat.mul_pos hd hj
  have hi'' := (Nat.mul_le_mul_left d hil).trans_lt hl
  have he : (h-d*i,h+d*j) ∈ paid G h d := by
    refine pay (i:=i) (j:=j) hs (mem_edges.mpr ⟨in_left hil,in_right hjr,by omega⟩)
      ?_ ?_ hco
    · change Nat.dist h (h-d*i) = _
      unfold Nat.dist
      omega
    · change Nat.dist h (h+d*j) = _
      unfold Nat.dist
      omega
  refine ⟨hi'',mem_filter.mpr ⟨he,?_,?_,?_⟩⟩
  · change h-d*i ≠ h
    omega
  · change h+d*j ≠ h
    omega
  · intro hm
    have : h < h-d*i := (hc.position _ hm).1
    omega

end Erdos272.Star
