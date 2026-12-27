import Solution.LeafQuota

namespace Erdos272.Cross
open Finset Intervals Lanes
open scoped Classical
variable {F : Family} {h n x y g m k s d w : ℕ} {S T : Row}

namespace Dual
variable (c : Dual n h x y F)
include c

lemma to_start (hd : 0 < d) (hs : S ∈ rows F h d) :
    S = Check.runs (first S) d #S ∧ first S + d*((x-first S)/d) = x ∧
    (x-first S)/d+(y-x)/d < #S ∧ first S+d*(#S-1) ≤ n := by
  obtain ⟨hx,hy,h2,hu⟩ := c.touch hs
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
  obtain ⟨i,_,hi⟩ := mem_image.mp (he hx)
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (he hy)
  have := mem_range.mp hj
  have hle : i ≤ j := le_of_not_gt (fun hl ↦ by
    have := c.order
    have := Nat.mul_le_mul_left d hl.le
    omega)
  rw [show x-a=d*i by omega,show y-x=d*(j-i) by rw [Nat.mul_sub];omega,
    Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ hd]
  exact ⟨ha,hi,by omega,hu'⟩

lemma layer_card (hd : 0 < d) (hm : (n-w)/d+1 ≤ m)
    (hw : ∀ S ∈ rows F h d, w ≤ first S) (k : ℕ) :
    #((rows F h d).filter fun S ↦ #S=k) ≤ min (k-(y-x)/d) (m+1-k) := by
  let G := (rows F h d).filter fun S ↦ #S=k
  let f := fun S ↦ (x-first S)/d
  let r := fun S ↦ (first S-w)/d
  have hf : Set.InjOn f (↑G) := by
    intro S hs T ht he
    obtain ⟨hs,he1⟩ := mem_filter.mp hs
    obtain ⟨ht,he2⟩ := mem_filter.mp ht
    obtain ⟨hs',hsx,_⟩ := c.to_start hd hs
    obtain ⟨ht',htx,_⟩ := c.to_start hd ht
    have ha : first S = first T := by
      unfold f at he
      rw [he] at hsx
      omega
    exact hs'.trans (by rw [ha,he1,← he2];exact ht'.symm)
  have hr : ∀ S ∈ G, r S + f S = (x-w)/d := by
    intro S hs
    have hu := (mem_filter.mp hs).1
    have ht := (c.to_start hd hu).2.1
    have := hw S hu
    change (first S-w)/d + f S = _
    rw [show x-w = first S-w + d*f S by unfold f;omega,Nat.add_mul_div_left _ _ hd]
  apply le_min
  · rw [← card_range (k-(y-x)/d)]
    refine card_le_card_of_injOn f ?_ hf
    intro S hs
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    have ht := (c.to_start hd hs).2.2.1
    unfold f
    rw [mem_coe,mem_range]
    omega
  · rw [← card_range (m+1-k)]
    refine card_le_card_of_injOn r ?_ ?_
    · intro S hs
      obtain ⟨hs,hk⟩ := mem_filter.mp hs
      have h := (c.to_start hd hs).2.2.2
      have h1 := hw S hs
      have h2 : r S + (#S-1) ≤ (n-w)/d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [mul_comm,mul_add]
        have h3 := Nat.mul_div_le (first S-w) d
        unfold r
        omega
      rw [mem_coe,mem_range]
      have h3 := (c.touch hs).2.2.1
      omega
    intro S hs T ht he
    apply hf hs ht
    have := hr S hs
    have := hr T ht
    omega

end Dual
end Erdos272.Cross
