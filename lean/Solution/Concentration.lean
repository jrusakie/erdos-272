import Solution.SquareSum
import Solution.LargeOmission

namespace Erdos272
open Finset
open scoped Classical

variable {F : Family} {n h k s : ℕ}

lemma contact_linear (n k : ℕ) : contact n k ≤ k*n := by
  induction k generalizing n with
  | zero => simp [contact]
  | succ k ih =>
    by_cases hn : 2 ≤ n
    · rw [contact_step hn,Nat.succ_mul]
      have := (ih (n-1)).trans (Nat.mul_le_mul_left k (Nat.sub_le n 1))
      omega
    · have h : n-1=0 := by omega
      simp [contact,h]

lemma strict_eleven (hn : 80000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : 11*n^2 < 125*#(crooked F) := by
  have hs := strict_stock (by omega) hf hst
  rw [positive_rounding n (by omega)] at hs
  have he := twice_pairs n
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at hs
    have hh := Gaps.harmonic_cut N (N/2) 12
    norm_num only [Nat.reducePow,Nat.reduceAdd] at hh
    have ht := Nat.mul_le_mul (Nat.div_le_self N 2) (Nat.le_refl (N/4096))
    have hu := Nat.mul_div_le N 4096
    have hm := Nat.mul_le_mul_left N hu
    have h1 := Stock.stock_sharp N
    have hl := Nat.mul_le_mul_left N (show 79999 ≤ N by omega)
    linarith only [hs,he,hh,ht,hm,h1,hl,Nat.zero_le (N/4),show 79999 ≤ N by omega]

lemma all_short_omitters (hn : 1 ≤ n) (hf : IsArithInterSet n F) (hm : Meets F)
    (ha : ∀ h ∈ Icc 1 n, ∃ S ∈ Omits F h, #S ≤ k) :
    #(crooked F) ≤ k*(k*n) := by
  obtain ⟨S,hs,hk⟩ := ha 1 (mem_Icc.mpr ⟨le_rfl,hn⟩)
  have ht := omit_sub F 1 hs
  have hc : Covers (crooked F) S := fun _ hR ↦ hm _ (crooked_sub F hR) _ ht
  apply (through_cover hc (k:=k*n) ?_).trans (Nat.mul_le_mul_right _ hk)
  intro x hx
  have he := board_sub hf S ht hx
  obtain ⟨A,hA,hk'⟩ := ha x he
  exact (crooked_degree hf hm he hA).trans
    ((contact_mono n hk').trans (contact_linear _ _))

theorem common_short (hn : 80000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    ∃ h ∈ Icc 1 n, ∀ S ∈ Omits F h, n.sqrt/5 ≤ #S := by
  by_contra! h
  have hh : ∀ x ∈ Icc 1 n, ∃ S ∈ Omits F x, #S ≤ n.sqrt/5 := by
    intro x hx
    obtain ⟨S,hs,hle⟩ := h x hx
    exact ⟨S,hs,hle.le⟩
  have hu := all_short_omitters (by omega) hf (strict_meets (by omega) hf hst) hh
  have hl := Nat.pow_le_pow_left (Nat.mul_div_le n.sqrt 5) 2
  have h1 := Nat.mul_le_mul_right n (hl.trans (Nat.sqrt_le' n))
  linarith only [hu,h1,strict_eleven hn hf hst,sq_nonneg n]

/-- Every large strict family would be concentrated around a point.
    The number of crooked omitters can be reduced at will by increasing
    the size threshold. The genuine omitters are still to be counted. -/
theorem concentration (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) {j p : ℕ}
    (hn : 80000 ≤ n) (hv : 200 ≤ n.sqrt)
    (hj : 2048*p ≤ 2^j) (hp : (24*j+240)*p ≤ n.sqrt) :
    ∃ h ∈ Icc 1 n, (∀ S ∈ Omits F h, n.sqrt/5 ≤ #S) ∧
        p*#(Omits (crooked F) h) ≤ n^2 := by
  obtain ⟨h,hh,hl⟩ := common_short hn hf hst
  have hm := strict_meets (by omega) hf hst
  have hu := omit_sub (crooked F) h
  have hd := hu.trans (crooked_sub F)
  refine ⟨h,hh,hl,Gaps.long_sparse (legal_sub hf hd) (meets_sub hm hd)
    (fun _ hs ↦ crooked_rows F _ (hu hs)) ?_ hv hj hp⟩
  exact fun _ hs ↦ hl _ (mem_filter.mpr ⟨hd hs,(mem_filter.mp hs).2⟩)

theorem forced_root (hn : 10000000000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    ∃ h ∈ Icc 1 n, 78*n^2 < 1000*#(Through (crooked F) h) ∧
      (∀ S ∈ Omits F h, 78*n < 1000*#S) ∧
      (∃ S ∈ Omits F h, #S < (n+1)/2+12) := by
  have hv : 100000 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  obtain ⟨h,hh,_,hu⟩ := concentration hf hst (p:=100) (j:=18)
    (by omega) (by omega) (by decide) (by omega)
  have hb := strict_eleven (by omega) hf hst
  have hC : 78*n^2 < 1000*#(Through (crooked F) h) := by
    linarith only [hu,hb,split_card (crooked F) h]
  refine ⟨h,hh,hC,?_,?_⟩
  · intro S hs
    have ht := (crooked_degree hf (strict_meets (by omega) hf hst) hh hs).trans
      (contact_linear _ _)
    by_contra! he
    linarith only [hC,ht,Nat.mul_le_mul_right n he]
  · by_contra! he
    exact hst.not_ge (half_plus_twelve hf hh he)

end Erdos272
