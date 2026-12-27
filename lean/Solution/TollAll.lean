import Solution.TollDivisors
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

noncomputable def paid (q : ℕ) (F : Family) := ∑ S ∈ F, toll q S

lemma incidence (F : Family) (U : Row) (q : ℕ) :
    ∑ S ∈ F, #(S ∩ U)*toll q S = ∑ x ∈ U, paid q (Through F x) := by
  have he (S : Row) : #(S ∩ U)*toll q S =
      ∑ x ∈ U, if x ∈ S then toll q S else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,show S ∩ U = U.filter (· ∈ S) by ext; simp [and_comm]]
  simp_rw [he]
  rw [sum_comm]
  simp only [paid,Through,sum_filter]

lemma from_cover (h : Covers F S) (q : ℕ) :
    paid q F ≤ ∑ x ∈ S, paid q (Through F x) := by
  rw [← incidence]
  apply sum_le_sum
  intro T ht
  exact Nat.le_mul_of_pos_left _ (card_pos.mpr (h T ht))

lemma one_axis (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hx : x ∈ Icc 1 n) (hr : Centered F x) (hl : ∀ S ∈ F, m ≤ #S)
    (hu : n ≤ 94000) (q : ℕ) :
    (m-1)*paid q F ≤ n*(n+168*q) := by
  have he (y : ℕ) (hy : y ∈ outside n x) :
      paid q (Through F y) ≤ n+12*q*#(Nat.dist x y).divisors := by
    exact charge_pair (legal_sub hf (through_sub _ _))
      (fun _ h ↦ hn _ (through_sub _ _ h)) (mem_erase.mp hy).1.symm
      (fun _ h ↦ ⟨hr _ (through_sub _ _ h),(mem_filter.mp h).2⟩) (by omega) _
  have hb (S : Row) (hs : S ∈ F) : m-1 ≤ #(S ∩ outside n x) := by
    have hc : S.erase x ⊆ S ∩ outside n x := by
      intro z hz
      obtain ⟨hn,hz⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨hz,mem_erase.mpr ⟨hn,board_sub hf _ hs hz⟩⟩
    have hv := card_le_card hc
    rw [card_erase_of_mem (hr S hs)] at hv
    exact (Nat.sub_le_sub_right (hl S hs) 1).trans hv
  have h1 := sum_le_sum (s:=F) (fun S hs ↦ Nat.mul_le_mul_right (toll q S) (hb S hs))
  rw [← mul_sum,incidence] at h1
  apply (h1.trans (sum_le_sum he)).trans
  rw [sum_add_distrib,sum_const,outside_card hx,smul_eq_mul,← mul_sum]
  have h2 := (divisor_sum hx).trans (Faults.harmonic14 n hu)
  linarith only [Nat.mul_le_mul_left (12*q) h2,Nat.mul_le_mul_right n (Nat.sub_le n 1)]

theorem spread (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hl : ∀ S ∈ F, m ≤ #S) (hu : n ≤ 94000) (q : ℕ) :
    m*(m-1)*paid q F ≤ n^2*(n+168*q) := by
  have he (x : ℕ) (hx : x ∈ Icc 1 n) :
      (m-1)*paid q (Through F x) ≤ n*(n+168*q) := one_axis
    (legal_sub hf (through_sub _ _)) (fun _ hs ↦ hn _ (through_sub _ _ hs))
    hx (fun _ hs ↦ (mem_filter.mp hs).2) (fun _ hs ↦ hl _ (through_sub _ _ hs)) hu _
  have hh (S : Row) (hs : S ∈ F) : m ≤ #(S ∩ Icc 1 n) := by
    rw [inter_eq_left.mpr (board_sub hf _ hs)]
    exact hl S hs
  have h1 := sum_le_sum (s:=F) (fun S hs ↦ Nat.mul_le_mul_right (toll q S) (hh S hs))
  rw [← mul_sum,incidence] at h1
  have h2 := sum_le_sum he
  rw [← mul_sum,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h2
  unfold paid at h1 h2 ⊢
  linarith only [Nat.mul_le_mul_left (m-1) h1,h2]

end Erdos272.Integral

