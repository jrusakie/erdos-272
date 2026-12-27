import Solution.CoreCharge

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

lemma encounter_card {X Y : Row → Family}
    (he : ∀ S ∈ F, ∀ T ∈ F, T ∈ X S ∨ S ∈ X T ∨ T ∈ Y S)
    (hx : ∀ S ∈ F, #(X S) ≤ a) (hy : ∀ S ∈ F, #(Y S) ≤ b) : #F ≤ 2*a+b := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  have hh : #F * #F ≤
      ∑ S ∈ F, ∑ T ∈ F,
        ((if T ∈ X S then 1 else 0)+(if S ∈ X T then 1 else 0)+(if T ∈ Y S then 1 else 0)) := by
    have hi : ∑ _S ∈ F, ∑ _T ∈ F, (1:ℕ) = #F * #F := by simp
    rw [← hi]
    apply sum_le_sum
    intro S hs
    apply sum_le_sum
    intro T ht
    rcases he S hs T ht with h|h|h
    · rw [ite_eq_left h];omega
    · rw [ite_eq_left h];omega
    · rw [ite_eq_left h];omega
  simp only [sum_add_distrib] at hh
  rw [sum_comm (s:=F) (t:=F) (f:=fun S T ↦ if S ∈ X T then 1 else 0)] at hh
  have hw (Z : Row → Family) (m : ℕ) (hz : ∀ S ∈ F, #(Z S) ≤ m) :
      ∑ S ∈ F, ∑ T ∈ F, (if T ∈ Z S then 1 else 0) ≤ #F*m := by
    have hu (S : Row) (hs : S ∈ F) : (∑ T ∈ F, if T ∈ Z S then 1 else 0) ≤ m := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact (card_le_card (show F.filter (· ∈ Z S) ⊆ Z S from
        fun _ h ↦ (mem_filter.mp h).2)).trans (hz _ hs)
    simpa using sum_le_sum hu
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr h)
  linarith only [hh,hw X a hx,hw Y b hy]

lemma Pack.light_bound (c : Pack F n d j l f) (hc : Light F n d j f) :
    #F ≤ 4*(j+1)*(n/d+1+j)+j*(n/(l-j-1)) := by
  have hu := encounter_card (F:=F) (X:=fun S ↦ targets F (keys f S) f)
    (Y:=fun S ↦ targets F (S \ f S) (fun U ↦ U \ f U))
    (fun _ hs _ ht ↦ c.encounter hs ht)
    (fun _ hs ↦ c.term_cost hc hs) (fun _ hs ↦ c.tag_cost hs)
  linarith only [hu]

def cap (n d j l : ℕ) := 2*n+4*(j+1)*(n/d+1+j)+j*(n/(l-j-1))

theorem Pack.budget (c : Pack F n d j l f) : #F ≤ cap n d j l := by
  obtain ⟨A,hA,h,hc⟩ := c.remove
  unfold cap
  linarith only [h,(c.sub hA).light_bound hc]

end Erdos272.Core
