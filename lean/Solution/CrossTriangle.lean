import Solution.CrossSize

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D N s : ℕ} {S T : Row}

def height (n : ℕ) := (n+17)/18
def width (n d : ℕ) := n/d-height n

lemma Dual.coord (c : Dual n h x y F) (hn : 210 ≤ n-1) (hd : 0 < d)
    (hs : S ∈ rows F h d) {a : ℕ} (ha : S = Check.runs a d #S) :
    1 ≤ a ∧ (a-1)%d=(x-1)%d ∧ (a-1)/d+#S ≤ n/d+1 ∧ height n+3 ≤ #S := by
  obtain ⟨hx,_,h2,hb⟩ := c.touch hs
  have he := c.long hn (mem_filter.mp (mem_filter.mp hs).1).1
  have hl := (mem_Icc.mp (hb (ha.ge (mem_image.mpr
    ⟨0,mem_range.mpr (by omega),by simp⟩) : a ∈ S))).1
  have hu : a+d*(#S-1) ∈ S :=
    ha.ge (mem_image.mpr ⟨#S-1,mem_range.mpr (by omega),rfl⟩)
  have hr := (mem_Icc.mp (hb hu)).2
  obtain ⟨i,_,hx'⟩ := mem_image.mp (show x ∈ Check.runs a d #S from ha.le hx)
  have hv : (a-1)/d+(#S-1) ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,mul_add]
    have := Nat.mul_div_le (a-1) d
    omega
  unfold height
  refine ⟨hl,?_,by omega,by omega⟩
  rw [show x-1=a-1+d*i by omega,Nat.add_mul_mod_self_left]

lemma Dual.narrow (c : Dual n h x y F) (hn : 210 ≤ n-1) (hd : d ∈ steps F h (y-x)) :
    height n + 2 ≤ n/d ∧ d ≤ 18 := by
  obtain ⟨hd,S,hs⟩ := mem_filter.mp hd
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  obtain ⟨_,_,hh,hs'⟩ := c.coord hn (mem_Icc.mp hd).1 hs ha
  have h0 := Nat.zero_le ((a-1)/d)
  have hk : height n + 2 ≤ n/d := by omega
  refine ⟨hk,?_⟩
  by_contra! h
  have := (Nat.mul_le_mul (show 18 ≤ d by omega) hk).trans (Nat.mul_div_le _ _)
  unfold height at *
  omega

lemma Dual.triangle (c : Dual n h x y F) (hn : 210 ≤ n-1) (hd : d ∈ steps F h (y-x)) :
    #(rows F h d) ≤ (width n d).choose 2 := by
  have ht : ∀ S ∈ rows F h d, ∃ a, S = Check.runs a d #S := fun _ hS ↦ (mem_filter.mp hS).2
  choose! a ha using ht
  let i := fun S ↦ (a S-1)/d
  let j := fun S ↦ i S+#S-height n-2
  let g := fun S ↦ (i S,j S)
  have hp := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hh : ∀ S ∈ rows F h d, 1 ≤ a S ∧ (a S-1)%d=(x-1)%d ∧ i S < j S ∧ j S < width n d := by
    intro S hS
    obtain ⟨h1,h2,h3,h4⟩ := c.coord hn hp hS (ha _ hS)
    have h0 := Nat.zero_le ((a S-1)/d)
    unfold j i width
    exact ⟨h1,h2,by omega,by omega⟩
  rw [← card_range (width n d),← edges_exact]
  refine card_le_card_of_injOn g ?_ ?_
  · intro S hs
    obtain ⟨_,_,hl,hr⟩ := hh _ hs
    exact mem_edges.mpr ⟨mem_range.mpr (hl.trans hr),mem_range.mpr hr,hl⟩
  · intro S hs T ht he
    obtain ⟨h1,h2,h3,_⟩ := hh _ hs
    obtain ⟨h4,h5,h6,_⟩ := hh _ ht
    obtain ⟨hi,hj⟩ := Prod.mk.inj (show (i S,j S)=(i T,j T) from he)
    have hcard : #S=#T := by unfold j at hj h3 h6;omega
    have heq : a S = a T := by
      have hh := Nat.mod_add_div (a S-1) d
      unfold i at hi
      rw [h2,← h5,hi,Nat.mod_add_div] at hh
      omega
    exact (ha _ hs).trans (by rw [heq,hcard];exact (ha _ ht).symm)

end Erdos272.Cross
