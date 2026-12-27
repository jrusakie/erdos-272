import Solution.Box
import Solution.Concentration

namespace Erdos272.Scale
open Finset Stock Erdos272.Star
open scoped Classical

variable {F : Family} {n a b c d h t w : ℕ} {S : Row}

def shortSide (n h : ℕ) := min (h-1) (n-h)
def Off (F : Family) (h d : ℕ) : Prop :=
  ∃ S ∈ lines F d, ∃ c ∈ S, c % d ≠ h % d

lemma same_line (hl : Line S d) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    x % d = y % d := by
  obtain ⟨_,a,he⟩ := hl
  obtain ⟨i,_,rfl⟩ := (he _).mp hx
  obtain ⟨j,_,rfl⟩ := (he _).mp hy
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

lemma displacement (hr : c % d = h % d) (hc : h ≤ c) :
    ∃ w, c = h+d*w := by
  refine ⟨c/d-h/d,?_⟩
  have he := Nat.mod_add_div c d
  rw [hr] at he
  rw [Nat.mul_sub]
  have := Nat.mod_add_div h d
  omega

lemma grid_size (c d i j : ℕ) : #(grid c d i j) ≤ i+j+1 := by
  let L := (range (i+1)).image (fun k ↦ c-d*k)
  let R := (range (j+1)).image (fun k ↦ c+d*k)
  have he : c ∈ L ∩ R := mem_inter.mpr ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩,
    mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩⟩
  have hL : #L ≤ i+1 := card_image_le.trans (card_range _).le
  have hR : #R ≤ j+1 := card_image_le.trans (card_range _).le
  have hp := card_pos.mpr (show (L ∩ R).Nonempty from ⟨c,he⟩)
  have hu := card_union_add_card_inter L R
  change #(L ∪ R) ≤ _
  omega

lemma pivot (hf : IsArithInterSet n F) (hm : Meets F) (hd : 0 < d)
    (hu : (lines F d).Nonempty) :
    ∃ c ∈ Icc 1 n, Centered (lines F d) c := by
  obtain ⟨c,hc,hs⟩ := common_pitch hd hm hu
  obtain ⟨S,hS,hc'⟩ := mem_biUnion.mp hc
  exact ⟨c,board_sub hf S (mem_filter.mp hS).1 hc',hs⟩

lemma spread_count (hf : IsArithInterSet n F) (hd : 0 < d)
    (hp : Centered (lines F d) c) (hl : ∀ S ∈ lines F d, t+3 ≤ #S)
    (hb : ∀ S ∈ lines F d, ∀ i j, S = grid c d i j → d*i < c → c+d*j ≤ n →
       d*i ≤ a ∧ d*j ≤ b) :
    4*d^2*#(lines F d) ≤ phi (a+b) (d*t) + 6*d*(a+b) := by
  have hu : lines F d ⊆ (box (a/d) (b/d) t).image (fun p ↦ grid c d p.1 p.2) := by
    intro S hS
    obtain ⟨hS',hs⟩ := mem_filter.mp hS
    obtain ⟨i,j,h1,h2,_,he⟩ := line_grid hs (board_sub hf _ hS') (hp S hS)
    obtain ⟨ha,hb'⟩ := hb S hS i j he h1 h2
    have hu := hl S hS
    rw [he] at hu
    have hh := grid_size c d i j
    exact mem_image.mpr ⟨(i,j),mem_box.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
      (by rw [mul_comm];exact ha),(Nat.le_div_iff_mul_le hd).mpr
      (by rw [mul_comm];exact hb'),by omega⟩,he.symm⟩
  have hs : d*(a/d+b/d) ≤ a+b := by
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)
  have hv := phi_mono_b hs (d*t)
  rw [phi_scale] at hv
  have hq := (card_le_card hu).trans card_image_le
  linarith only [hv,Nat.mul_le_mul_left (d^2) (box_count (a/d) (b/d) t),
    Nat.mul_le_mul_left (d^2) hq,Nat.mul_le_mul_left d hs]

lemma shift (hd : 0 < d) {i j : ℕ} (hl : d*i ≤ a+d*w) (hr : d*j+d*w ≤ b) :
    i ≤ a/d+w ∧ j ≤ b/d-w := by
  have h1 : i-w ≤ a/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.mul_sub]
    omega
  have h2 : j+w ≤ b/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,mul_add]
    exact hr
  omega

end Erdos272.Scale
