import Solution.CoreDistant

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {n a b x y d g z k p i j l r m t u : ℕ} {S T P Q U : Row}

def Witnesses (F : Family) (n r : ℕ) :=
  ∀ x ∈ Icc 1 n, ∃ S ∈ Omits F x, #S ≤ r

lemma distant_cover (hf : IsArithInterSet n F) (hm : Meets F)
    (hA : A ⊆ F) (hn : ∀ S ∈ A, ¬ Almost S j)
    (hw : Witnesses F n r) (hS : S ∈ F) (hs : #S ≤ r)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3) :
    (j+1)*#A ≤ r^2*(n+12*j*t) := by
  let L := (n+12*j*t)/(j+1)
  have he (x : ℕ) (hx : x ∈ S) : #(Through A x) ≤ r*L := by
    obtain ⟨T,hT,hl⟩ := hw _ (board_sub hf _ hS hx)
    have hc : Covers (Through A x) T := fun _ h ↦
      hm _ (hA (through_sub A x h)) _ (omit_sub F x hT)
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    apply through_cover hc
    intro y hy
    let B := Through (Through A x) y
    have hb : B ⊆ A := (through_sub _ _).trans (through_sub _ _)
    have hp : ∀ U ∈ B, x ∈ U ∧ y ∈ U := by
      intro U hU
      exact ⟨(mem_filter.mp (through_sub _ _ hU)).2,(mem_filter.mp hU).2⟩
    have hd : x ≠ y := fun e ↦ (mem_filter.mp hT).2 (e.symm ▸ hy)
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
    rw [mul_comm]
    exact distant_pair (legal_sub hf (hb.trans hA)) (fun _ h ↦ hn _ (hb h)) hd hp hu ht
  have hc : Covers A S := fun _ h ↦ hm _ (hA h) _ hS
  have h := (through_cover hc he).trans (Nat.mul_le_mul_right _ hs)
  apply (Nat.mul_le_mul_left (j+1) h).trans
  have h1 : (j+1)*L ≤ n+12*j*t := Nat.mul_div_le _ _
  linarith only [Nat.mul_le_mul_left (r^2) h1]

theorem mixed (hf : IsArithInterSet n F) (hm : Meets F)
    (hA : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S) (hl : ∀ S ∈ A, l+j ≤ #S)
    (hw : Witnesses F n r) (hS : S ∈ F) (hs : #S ≤ r)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3)
    (hw' : 2*j+2 ≤ l) (h3 : 3 ≤ l) :
    (j+1)*#A ≤ (j+1)*total n j l + r^2*(n+12*j*t) := by
  let B := A.filter fun S ↦ Almost S j
  let C := A.filter fun S ↦ ¬ Almost S j
  have hb : B ⊆ A := filter_subset _ _
  have hc : C ⊆ A := filter_subset _ _
  have he : #B+#C=#A := card_filter_add_card_filter_not (s:=A) _
  have h := almost_bound (legal_sub hf (hb.trans hA)) (meets_sub hm (hb.trans hA))
    (fun _ hs ↦ hn _ (hb hs)) (fun _ hs ↦ hl _ (hb hs))
    (fun _ hs ↦ (mem_filter.mp hs).2) hw' h3
  have h' := distant_cover hf hm (hc.trans hA) (j:=j) (fun _ hs ↦ (mem_filter.mp hs).2)
    hw hS hs hu ht
  rw [← he,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) h'

end Erdos272.Core
