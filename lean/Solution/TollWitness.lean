import Solution.TollAll
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

lemma tested (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hl : ∀ S ∈ F, m ≤ #S) (hu : n ≤ 94000)
    (hc : Covers F T) (ht : T ⊆ Icc 1 n) (hs : #T ≤ r) (q : ℕ) :
    (m-1)*paid q F ≤ r*n*(n+168*q) := by
  have he (x : ℕ) (hx : x ∈ T) :
      (m-1)*paid q (Through F x) ≤ n*(n+168*q) := one_axis
    (legal_sub hf (through_sub _ _)) (fun _ hs ↦ hn _ (through_sub _ _ hs))
    (ht hx) (fun _ hs ↦ (mem_filter.mp hs).2) (fun _ hs ↦ hl _ (through_sub _ _ hs)) hu _
  have hh := sum_le_sum he
  rw [← mul_sum,sum_const,smul_eq_mul] at hh
  rw [mul_assoc r]
  apply ((Nat.mul_le_mul_left _ (from_cover hc q)).trans hh).trans
  exact Nat.mul_le_mul_right _ hs

lemma repeated (hf : IsArithInterSet n F) (hm : Meets F)
    (hA : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S)
    (hw : Witnesses F n r) (hS : S ∈ F) (hs : #S ≤ r)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3) (q : ℕ) :
    paid q A ≤ r^2*(n+12*q*t) := by
  have he (x : ℕ) (hx : x ∈ S) : paid q (Through A x) ≤ r*(n+12*q*t) := by
    obtain ⟨T,hT,hl⟩ := hw _ (board_sub hf _ hS hx)
    have hc : Covers (Through A x) T := fun _ h ↦
      hm _ (hA (through_sub A x h)) _ (omit_sub F x hT)
    apply (from_cover hc q).trans
    have hh (y : ℕ) (hy : y ∈ T) : paid q (Through (Through A x) y) ≤ n+12*q*t := by
      let B := Through (Through A x) y
      have hb : B ⊆ A := (through_sub _ _).trans (through_sub _ _)
      have hp : ∀ U ∈ B, x ∈ U ∧ y ∈ U :=
        fun _ h ↦ ⟨(mem_filter.mp (through_sub _ _ h)).2,(mem_filter.mp h).2⟩
      have hd : x ≠ y := fun e ↦ (mem_filter.mp hT).2 (e.symm ▸ hy)
      exact charge_unif (legal_sub hf (hb.trans hA)) (fun _ h ↦ hn _ (hb h)) hd hp hu ht _
    have hb := sum_le_sum hh
    rw [sum_const,smul_eq_mul] at hb
    exact hb.trans (Nat.mul_le_mul_right _ hl)
  have hc : Covers A S := fun _ h ↦ hm _ (hA h) _ hS
  have hh := sum_le_sum he
  rw [sum_const,smul_eq_mul] at hh
  rw [pow_two,mul_assoc]
  exact ((from_cover hc q).trans hh).trans (Nat.mul_le_mul_right _ hs)

def addition (n m q : ℕ) :=
  ∑ i ∈ segment q, Core.total n i (m-i)

theorem integrated (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, m ≤ #S) (hq : 3*q+2 ≤ m) :
    (q+1)*#F ≤ paid q F + addition n m q := by
  rw [← toll_eq,paid,addition]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  have hs : F.filter (fun S ↦ Almost S i) ⊆ F := filter_subset _ _
  apply almost_bound (legal_sub hf hs) (meets_sub hm hs) (fun _ h ↦ hn _ (hs h))
  · intro S h
    have := hl S (hs h)
    omega
  · exact fun _ h ↦ (mem_filter.mp h).2
  · omega
  · omega

end Erdos272.Integral

