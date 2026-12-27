import Solution.VacantCost
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

lemma balance (hn : 0 < n) (hm : 2 ≤ m)
    (he : ∀ D, k*((D+1)*m-(n+D)) ≤ D*(D+1)*t) :
    (m-1)^2*k ≤ 4*n*t := by
  let D := 2*n/(m-1)
  have h1 : (m-1)*D ≤ 2*n := Nat.mul_div_le _ _
  have h2 : 2*n < (m-1)*(D+1) := Nat.lt_mul_div_succ _ (by omega)
  let a := (D+1)*m-(n+D)
  have h3 : 0 < a ∧ (m-1)*(D+1) ≤ 2*a := by
    have := congrArg (·*(D+1)) (show (m-1)+1=m by omega)
    rw [add_mul,one_mul,mul_comm m] at this
    unfold a
    omega
  apply Nat.le_of_mul_le_mul_left _ h3.1
  have hh := Nat.mul_le_mul_right t (Nat.mul_le_mul h1 h3.2)
  have hc : k*a ≤ D*(D+1)*t := he D
  linarith only [hh,Nat.mul_le_mul_left ((m-1)^2) hc]

theorem square (h0 : 0 < n) (hf : IsArithInterSet n F)
    (ha : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S) (hi : I ⊆ F)
    (ho : ∀ S ∈ I, Ordinary S) (hm : 2 ≤ m) (hl : ∀ S ∈ A, m ≤ #S) (q : ℕ) :
    (m-1)^2*Integral.paid q A ≤ 4*n*#(emptySpans n I) :=
  balance h0 hm (cost hf ha hn hi ho hl q)

lemma sharpen (hn : 3 ≤ n) (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) :
    #(longAP F)+quota (n-1) ≤ stock (n-1)+#(lines F 1) := by
  have hsub : longAP F ⊆ (range ((n-1)/2)).biUnion fun i ↦ lines F (i+1) := by
    intro S hs
    obtain ⟨ht,h3,hg⟩ := mem_filter.mp hs
    obtain ⟨d,hd,he⟩ := line_exists h3 hg
    obtain ⟨a,ha⟩ := he.2
    have hu := mem_powerset.mp (hf ht)
    have h1 := (mem_Icc.mp (hu ((ha _).mpr ⟨0,by omega,rfl⟩))).1
    have h2 := (mem_Icc.mp (hu ((ha _).mpr ⟨2,h3,rfl⟩))).2
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact mem_filter.mpr ⟨ht,he⟩
  let E := range ((n-1)/2)
  have h0 : 0 ∈ E := mem_range.mpr (by omega)
  have hx := (card_le_card hsub).trans card_biUnion_le
  have he : (∑ i ∈ E.erase 0, #(lines F (i+1))) ≤ ∑ i ∈ E.erase 0, quota ((n-1)/(i+1)) :=
    sum_le_sum fun _ _ ↦ pitch_count hf hm (by omega)
  have ha := add_sum_erase E (fun i ↦ #(lines F (i+1))) h0
  have hb := add_sum_erase E (fun i ↦ quota ((n-1)/(i+1))) h0
  simp only [zero_add,Nat.div_one] at ha hb
  unfold stock
  unfold E at ha hb he
  omega

end Erdos272.Vacant

