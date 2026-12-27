import Solution.Pivots

namespace Erdos272.Scale
open Finset Stock Erdos272.Star
open scoped Classical
variable {F : Family} {n a b c d h t w x k : ℕ}

lemma extend_shift (hd : 0 < d) (hdn : d ≤ n) (ha : a+b+1=n)
    (hx : x=min a b) (hw : d*w ≤ b)
    (hu : k ≤ #(crossed (a/d) (b/d) w t)) :
    4*d^2*k ≤ 4*x*(n-x) + phi (n-2*x) (d*t) + 23*d*n := by
  have hw' : w ≤ b/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];exact hw)
  have he := crossed_bound hw' (a/d) t
  have hs : d*(a/d+b/d+1) ≤ n+n := by
    rw [mul_add,mul_add,mul_one]
    have := Nat.mul_div_le a d
    have := Nat.mul_div_le b d
    omega
  have h1 : d*(b/d-a/d) ≤ n-2*x+d := by
    rw [Nat.mul_sub]
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a hd
    have := Nat.mul_div_le b d
    omega
  have h2 := phi_mono_b h1 (d*t)
  rw [phi_scale] at h2
  have h3 := phi_loss (show n-2*x ≤ n-2*x+d by omega) (d*t)
  have h4 : a*b ≤ x*(n-x) := by
    rcases le_total a b with hl|hl
    · rw [hx,min_eq_left hl]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [hx,min_eq_right hl,mul_comm a]
      exact Nat.mul_le_mul_left _ (by omega)
  have h5 := (Nat.mul_le_mul (Nat.mul_div_le a d) (Nat.mul_div_le b d)).trans h4
  linarith only [Nat.mul_le_mul_left (d^2) hu,Nat.mul_le_mul_left (d^2) he,
    Nat.mul_le_mul_left d hs,h2,h3,h5,Nat.mul_le_mul_left d hdn,
    Nat.mul_le_mul_left d (show n-2*x ≤ n by omega)]

lemma pivot_right (hf : IsArithInterSet n F) (hd : 0 < d) (hp : Centered (lines F d) c)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (he : c = h+d*w) :
    #(lines F d) ≤ #(crossed ((h-1)/d) ((n-h)/d) w t) := by
  let R := crossed ((h-1)/d) ((n-h)/d) w t
  have hu : lines F d ⊆ R.image (fun p ↦ grid c d p.1 p.2) := by
    intro S hS
    obtain ⟨hS',hs⟩ := mem_filter.mp hS
    obtain ⟨i,j,h1,h2,_,hgrid⟩ := line_grid hs (board_sub hf _ hS') (hp S hS)
    obtain ⟨ha,hb⟩ := shift hd (a:=h-1) (b:=n-h) (w:=w) (i:=i) (j:=j) (by omega) (by omega)
    refine mem_image.mpr ⟨(i,j),mem_crossed.mpr ⟨ha,hb,?_⟩,hgrid.symm⟩
    by_cases hsh : h ∈ S
    · rw [hgrid] at hsh
      simp only [grid,mem_union,mem_image,mem_range] at hsh
      rcases hsh with ⟨l,hl',hl⟩|⟨r,hr,hr'⟩
      · left
        exact (Nat.le_of_mul_le_mul_left (show d*w ≤ d*l by omega) hd).trans (by omega)
      · left
        apply Nat.le_of_mul_le_mul_left _ hd
        omega
    · have h := hl S (mem_filter.mpr ⟨hS',hsh⟩)
      rw [hgrid] at h
      have := grid_size c d i j
      right
      omega
  exact (card_le_card hu).trans card_image_le

lemma pivot_left (hf : IsArithInterSet n F) (hd : 0 < d) (hp : Centered (lines F d) c)
    (hl : ∀ S ∈ Omits F h, t+3 ≤ #S) (he : h = c+d*w) :
    #(lines F d) ≤ #(crossed ((n-h)/d) ((h-1)/d) w t) := by
  let R := crossed ((n-h)/d) ((h-1)/d) w t
  have hu : lines F d ⊆ R.image (fun p ↦ grid c d p.2 p.1) := by
    intro S hS
    obtain ⟨hS',hs⟩ := mem_filter.mp hS
    obtain ⟨i,j,h1,h2,_,hgrid⟩ := line_grid hs (board_sub hf _ hS') (hp S hS)
    obtain ⟨ha,hb⟩ := shift hd (a:=n-h) (b:=h-1) (w:=w) (i:=j) (j:=i) (by omega) (by omega)
    refine mem_image.mpr ⟨(j,i),mem_crossed.mpr ⟨ha,hb,?_⟩,hgrid.symm⟩
    by_cases hsh : h ∈ S
    · rw [hgrid] at hsh
      simp only [grid,mem_union,mem_image,mem_range] at hsh
      rcases hsh with ⟨l,hl',hl⟩|⟨r,hr,hr'⟩
      · left
        apply Nat.le_of_mul_le_mul_left _ hd
        omega
      · left
        exact (Nat.le_of_mul_le_mul_left (show d*w ≤ d*r by omega) hd).trans (by omega)
    · have h := hl S (mem_filter.mpr ⟨hS',hsh⟩)
      rw [hgrid] at h
      have := grid_size c d i j
      right
      omega
  exact (card_le_card hu).trans card_image_le

end Erdos272.Scale
