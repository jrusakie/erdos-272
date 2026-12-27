import Solution.WuSplit

namespace Erdos272.Wu
open Finset
open scoped Classical

variable {F : Family} {x g n z r s b c i j : ℕ} {S T E : Row}

/-- All layers with at least two intervals that occur in the board. -/
noncomputable def occupied (F : Family) (x g : ℕ) :=
  g.divisors.filter fun b ↦ 1 < b ∧ ∃ S ∈ F, Layer x g S b

def sites (x g b : ℕ) := (reduced b).image fun i ↦ x+g/b*i

lemma in_occupied (h : b ∈ occupied F x g) : 1 < b ∧ ∃ S ∈ F, Layer x g S b :=
  (mem_filter.mp h).2

lemma occupied_dvd (h : b ∈ occupied F x g) : b ∣ g :=
  (Nat.mem_divisors.mp (mem_filter.mp h).1).1

lemma sites_card (hg : 0 < g) (hd : b ∣ g) : #(sites x g b) = b.totient := by
  apply card_image_of_injective
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left (pitch_pos hg hd) (Nat.add_left_cancel h)

lemma site_denom (hg : 0 < g) (hd : b ∣ g) (hi : i ∈ reduced b) :
    g / Nat.gcd g (g / b * i) = b := by
  have he := Nat.gcd_mul_left (g/b) b i
  rw [Nat.div_mul_cancel hd,(mem_filter.mp hi).2.gcd_eq_one,mul_one] at he
  rw [he,Nat.div_div_self hd hg.ne']

lemma site_info (hg : 0 < g) (hb : 1 < b) (hd : b ∣ g) (hz : z ∈ sites x g b) :
    x < z ∧ z < x+g ∧ ∃ i ≤ b, z = x+g/b*i := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hu := mem_range.mp hi
  have h0 : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.coprime_zero_right] at hc
    omega
  have hl := pitch_pos hg hd
  have hp := Nat.mul_pos hl h0
  have hh := Nat.mul_lt_mul_of_pos_left hu hl
  rw [Nat.div_mul_cancel hd] at hh
  exact ⟨by omega,by omega,i,hu.le,rfl⟩

lemma occupied_disjoint (hg : 0 < g) :
    (occupied F x g : Set ℕ).PairwiseDisjoint (sites x g) := by
  intro b hb c hc hn
  apply disjoint_left.mpr
  intro z h h'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,he⟩ := mem_image.mp h'
  have hu := site_denom hg (occupied_dvd hc) hj
  rw [Nat.add_left_cancel he,site_denom hg (occupied_dvd hb) hi] at hu
  exact hn hu

lemma site_exclusive (hf : IsArithInterSet n F) (hg : 0 < g)
    (hc : ∀ S ∈ F, Layer x g S 1) :
    Disjoint (F.biUnion (direct F x g)) ((occupied F x g).biUnion (sites x g)) := by
  apply disjoint_left.mpr
  intro z h h'
  obtain ⟨S,hs,hz⟩ := mem_biUnion.mp h
  obtain ⟨b,hb,hz'⟩ := mem_biUnion.mp h'
  obtain ⟨hb,T,ht,hl⟩ := in_occupied hb
  obtain ⟨hl',hu,i,hi,he⟩ := site_info hg hb hl.1 hz'
  have hzt : z ∈ T := he.symm ▸ hl.2 i hi
  have heq := direct_inside hf hg hs ht (hc _ ht) hz hzt hl'.le hu.le
  subst T
  exact direct_out hg hz hl hi he

lemma direct_total (hf : IsArithInterSet n F) (hg : 0 < g)
    (hc : ∀ S ∈ F, Layer x g S 1) (hE : ∀ S ∈ F, S ⊆ E) :
    (∑ S ∈ F, #(direct F x g S)) + (∑ b ∈ occupied F x g, b.totient) ≤
      #(E \ {x,x+g}) := by
  have hu : F.biUnion (direct F x g) ∪ (occupied F x g).biUnion (sites x g) ⊆
      E \ {x,x+g} := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨S,hs,hz⟩ := mem_biUnion.mp h
      obtain ⟨h0,h1⟩ := direct_anchors hg hz (hc _ hs)
      exact mem_sdiff.mpr ⟨hE _ hs (direct_mem hz),by simp [h0,h1]⟩
    · obtain ⟨b,hb,hz⟩ := mem_biUnion.mp h
      obtain ⟨hb,T,ht,hl⟩ := in_occupied hb
      obtain ⟨h0,h1,i,hi,he⟩ := site_info hg hb hl.1 hz
      exact mem_sdiff.mpr ⟨hE _ ht (he.symm ▸ hl.2 i hi),by simp [h0.ne',h1.ne]⟩
  have h := card_le_card hu
  rw [card_union_of_disjoint (site_exclusive hf hg hc),card_biUnion (direct_disjoint hf hg),
    card_biUnion (occupied_disjoint hg),
    sum_congr rfl (fun b hb ↦ sites_card hg (occupied_dvd hb))] at h
  exact h

end Erdos272.Wu
