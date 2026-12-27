import Solution.CorePivot

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

lemma block_of (hp : Line P d) (hi : i+j+1 < #P) :
    Block P d j (first P+d*i) := by
  intro b hb
  exact (at_first hp _).mpr ⟨i+b,by omega,by rw [mul_add,add_assoc]⟩

lemma Pack.two_blocks (c : Pack F n d j l f) (hs : S ∈ F) (hz : z ∈ f S) :
    Block (f S) d j z ∨ Block (f S) d j (z-d*(j+1)) := by
  have hp := c.line _ hs
  obtain ⟨i,hi,he⟩ := (at_first hp z).mp hz
  by_cases hu : i+j+1 < #(f S)
  · exact Or.inl (he ▸ block_of hp hu)
  have hl := c.long _ hs
  have hw := c.width
  have hv : j+1 ≤ i := by omega
  have hh : z-d*(j+1) = first (f S)+d*(i-(j+1)) := by
    have := Nat.mul_le_mul_left d hv
    rw [Nat.mul_sub]
    omega
  right
  rw [hh]
  exact block_of hp (by omega)

lemma Pack.uses (c : Pack F n d j l f) (hc : Light F n d j f) (z : ℕ) :
    #(F.filter (fun S ↦ z ∈ f S)) ≤ 2*(n/d+1+j) := by
  let G := fun a ↦ F.filter fun S ↦ Block (f S) d j a
  have he (a : ℕ) : #(G a) ≤ n/d+1+j :=
    hc (G a) (filter_subset _ _) ⟨a,fun S h ↦ (mem_filter.mp h).2⟩
  have hs : F.filter (fun S ↦ z ∈ f S) ⊆ G z ∪ G (z-d*(j+1)) := by
    intro S h
    obtain ⟨hS,hz⟩ := mem_filter.mp h
    exact mem_union.mpr ((c.two_blocks hS hz).imp
      (fun h ↦ mem_filter.mpr ⟨hS,h⟩) (fun h ↦ mem_filter.mpr ⟨hS,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (he _) (he _)).trans (by omega)))

noncomputable def blocks (P : Row) (d j : ℕ) := P.filter (Block P d j)

lemma Pack.blocks_lower (c : Pack F n d j l f) (hs : S ∈ F) :
    l-j-1 ≤ #(blocks (f S) d j) := by
  have h := c.line _ hs
  have hh := c.long _ hs
  rw [← card_range (l-j-1)]
  apply card_le_card_of_injOn (fun i ↦ first (f S)+d*i)
  · intro i hi
    have := mem_range.mp hi
    have hb := block_of h (j:=j) (i:=i) (by omega)
    exact mem_filter.mpr ⟨hb.initial,hb⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left c.pos (Nat.add_left_cancel he)

lemma Pack.shared_limit (c : Pack F n d j l f) (z : ℕ) :
    #(F.filter (fun S ↦ z ∈ S \ f S)) ≤ n/(l-j-1) := by
  let G := F.filter fun S ↦ z ∈ S \ f S
  let g := fun S ↦ blocks (f S) d j
  have hg : G ⊆ F := filter_subset _ _
  have hu : G.biUnion g ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨S,hs,h⟩ := mem_biUnion.mp hx
    exact c.board (hg hs) (mem_filter.mp h).1
  have hp : (G : Set Row).PairwiseDisjoint g := by
    intro S hs T ht hn
    apply disjoint_left.mpr
    intro x hx hx'
    have hS := hg hs
    have hT := hg ht
    have he := Block.private_tag (mem_filter.mp hx).2 (mem_filter.mp hx').2 c.pos
      (c.line _ hS) (c.top _ hS) (board_sub c.legal _ hS) (c.top _ hT).sub
      (c.cheap _ hS) (c.legal.2 hS hT hn)
    exact disjoint_left.mp he (mem_filter.mp hs).2 (mem_sdiff.mp (mem_filter.mp ht).2).1
  have hb := card_le_card hu
  rw [card_biUnion hp,Nat.card_Icc,Nat.add_sub_cancel] at hb
  have hw := c.width
  apply (Nat.le_div_iff_mul_le (by omega : 0 < l-j-1)).mpr
  have hx := sum_le_sum (s:=G) (fun S hs ↦ c.blocks_lower (hg hs))
  rw [sum_const,smul_eq_mul] at hx
  exact hx.trans hb

end Erdos272.Core
