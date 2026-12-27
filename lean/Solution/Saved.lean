import Solution.Wings

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F : Family} {n h t x i j E : ℕ}

lemma product_sq (i j : ℕ) : 4*(i*j) ≤ (i+j)^2 := by
  linarith only [amgm i j]

lemma saving_loss (hx : x ≤ h-1) (ht : t+4 ≤ n) (hb : h-1+(i+j) ≤ n)
    (hs : (n-1-(t+3)).choose 2 ≤ E + i*j)
    (hw : (h-1+(i+j)).choose 2 ≤ E + i*j) :
    2*(n-t)^2-(n-x-t)^2 ≤ 4*E+18*n := by
  have he := product_sq i j
  rcases le_total (i+j) (n-x-t) with h|hv
  · have hh := he.trans (Nat.pow_le_pow_left h 2)
    have hu := lower_choose n t ht
    omega
  · have h1 := Nat.pow_le_pow_left (show n-t ≤ h-1+(n-x-t) by omega) 2
    have h2 := Nat.mul_le_mul_left (h-1) hv
    have h3 := Nat.pow_le_pow_left hv 2
    have h4 : 2*(n-t)^2+(i+j)^2 ≤ 2*(h-1+(i+j))^2+(n-x-t)^2 := by
      linarith only [h1,h2,h3]
    have h5 := twice_pairs (h-1+(i+j))
    omega

theorem unused_bound (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (ht : t+4 ≤ n) (hx : x=shortSide n h)
    (hl : ∃ S ∈ Omits F h, #S=t+3) :
    2*(n-t)^2-(n-x-t)^2 ≤ 4*#(unused n h F) + 18*n := by
  obtain ⟨S,hs,he⟩ := hl
  have hq := shortest_gap hf hm hh hs
  rw [he] at hq
  rcases ho with h|h
  · obtain ⟨c,v,hw⟩ := wing_exists hf hm h
    obtain ⟨h1,h2⟩ := wing_bounds hh hw
    have h3 := hw.left
    have h4 := hw.mid
    have h5 := hw.right
    have h6 := mem_Icc.mp hh
    exact saving_loss (by unfold shortSide at hx;omega) ht (by omega)
      (hq.trans (Nat.add_le_add_left h1 _)) h2
  · rw [no_reserve h,card_empty] at hq
    have hu := lower_choose n t ht
    omega

end Erdos272.Scale
