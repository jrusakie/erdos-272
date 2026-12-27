import Solution.FlowGate
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

namespace Root
variable (p : Root N h F)
include p

lemma touch (hx : Centered (rows F h d) x) (hs : S ∈ rows F h d) :
    x ∈ S ∧ 3 ≤ #S ∧ S ⊆ Icc 1 (N+1) := by
  have ha := (mem_filter.mp (mem_filter.mp hs).1).1
  exact ⟨hx S hs,p.triple ha,board_sub p.legal _ (omit_sub _ _ ha)⟩

lemma lines (d : ℕ) : rows F h d ⊆ Stock.lines F d := by
  intro S hs
  obtain ⟨hs,a,ha⟩ := mem_filter.mp hs
  have ht := (mem_filter.mp hs).1
  refine mem_filter.mpr ⟨omit_sub _ _ ht,p.triple ht,a,?_⟩
  intro i
  exact (show i ∈ S ↔ i ∈ Check.runs a d #S by rw [← ha]).trans (by
    simp only [Check.runs,mem_image,mem_range])

lemma to_start (hx : Centered (rows F h d) x) (hd : 0 < d) (hs : S ∈ rows F h d) :
    S = Check.runs (first S) d #S ∧ first S + d*((x-first S)/d) = x ∧
    (x-first S)/d < #S ∧ first S+d*(#S-1) ≤ N+1 := by
  obtain ⟨hx,h2,hu⟩ := p.touch hx hs
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have he : S ⊆ Check.runs a d #S := ha.le
  have heq : first S = a := by
    have hl := (site_bounds (ha.ge (mem_image.mpr
      ⟨0,mem_range.mpr (by omega),by simp⟩) : a ∈ S)).1
    obtain ⟨i,_,hi⟩ := mem_image.mp (he (first_mem ⟨x,hx⟩))
    omega
  rw [heq]
  have hu' := (mem_Icc.mp (hu (ha.ge (mem_image.mpr
    ⟨#S-1,mem_range.mpr (by omega),rfl⟩) : a+d*(#S-1) ∈ S))).2
  obtain ⟨i,hk,hi⟩ := mem_image.mp (he hx)
  rw [show x-a=d*i by omega,Nat.mul_div_cancel_left _ hd]
  exact ⟨ha,hi,mem_range.mp hk,hu'⟩

lemma secondary_row (hs : S ∈ rows F h d) (hd : 2 ≤ d) : S ∈ secondary F h := by
  have hh := p.triple (mem_filter.mp (mem_filter.mp hs).1).1
  obtain ⟨hs,a,ha⟩ := mem_filter.mp hs
  obtain ⟨ht,hg⟩ := mem_filter.mp hs
  refine secondary_mem.mpr ⟨ht,hg,?_⟩
  intro hreg
  exact False.elim (by
    obtain ⟨i,j,h1,h2,h3⟩ : ∃ i j : ℕ, i ∈ S ∧ j ∈ S ∧ j=i+1 := by
      obtain ⟨r,t,_,he⟩ := hreg
      rw [he,Nat.card_Icc] at hh
      exact ⟨r,r+1,he.ge (mem_Icc.mpr ⟨le_rfl,by omega⟩),he.ge (mem_Icc.mpr ⟨by omega,by omega⟩),rfl⟩
    have := (Check.segment_iff (show 0<d by omega) (ha.le h1) (ha.le h2) (by omega) le_rfl).mp (ha.le h2)
    have := Nat.le_of_dvd (show 0 < j-i by omega) this
    omega)

lemma layer_card (hx : Centered (rows F h d) x) (hd : 0 < d) (hm : (N+1-w)/d+1 ≤ m)
    (hw : ∀ S ∈ rows F h d, w ≤ first S) (k : ℕ) :
    #((rows F h d).filter fun S ↦ #S=k) ≤ min (k-0) (m+1-k) := by
  let G := (rows F h d).filter fun S ↦ #S=k
  let f := fun S ↦ (x-first S)/d
  let r := fun S ↦ (first S-w)/d
  have hf : Set.InjOn f (↑G) := by
    intro S hs T ht he
    obtain ⟨hs,he1⟩ := mem_filter.mp hs
    obtain ⟨ht,he2⟩ := mem_filter.mp ht
    obtain ⟨hs',hsx,_⟩ := p.to_start hx hd hs
    obtain ⟨ht',htx,_⟩ := p.to_start hx hd ht
    have ha : first S = first T := by
      unfold f at he
      rw [he] at hsx
      omega
    exact hs'.trans (by rw [ha,he1,← he2];exact ht'.symm)
  have hr : ∀ S ∈ G, r S + f S = (x-w)/d := by
    intro S hs
    have hu := (mem_filter.mp hs).1
    have ht := (p.to_start hx hd hu).2.1
    have := hw S hu
    change (first S-w)/d + f S = _
    rw [show x-w = first S-w + d*f S by unfold f;omega,Nat.add_mul_div_left _ _ hd]
  apply le_min
  · rw [← card_range (k-0)]
    refine card_le_card_of_injOn f ?_ hf
    intro S hs
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    have ht := (p.to_start hx hd hs).2.2.1
    unfold f
    rw [mem_coe,mem_range]
    omega
  · rw [← card_range (m+1-k)]
    refine card_le_card_of_injOn r ?_ ?_
    · intro S hs
      obtain ⟨hs,hk⟩ := mem_filter.mp hs
      have h := (p.to_start hx hd hs).2.2.2
      have h1 := hw S hs
      have h2 : r S + (#S-1) ≤ (N+1-w)/d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [mul_comm,mul_add]
        have h3 := Nat.mul_div_le (first S-w) d
        unfold r
        omega
      rw [mem_coe,mem_range]
      have h3 := (p.touch hx hs).2.1
      omega
    intro S hs T ht he
    apply hf hs ht
    have := hr S hs
    have := hr T ht
    omega

end Root
end Erdos272.Flow
