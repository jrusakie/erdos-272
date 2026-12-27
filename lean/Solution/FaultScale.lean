import Solution.FaultPitch
import Solution.GapMean
namespace Erdos272.Faults
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver Flow
open scoped Classical
variable {F H : Family} {h n N x y k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}

lemma harmonic14 (a : ℕ) (hu : k ≤ 94000) : harmonic a k ≤ 14*a := by
  have hh : harmonic a k ≤ harmonic a (512*(512+1)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _
  have := harmonic_head a
  exact hh.trans ((harmonic_block a _ _).trans (by omega))

lemma global (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : 173*n^2 < 2000*#(crooked F) := by
  have hs := strict_stock (by omega) hf hst
  rw [positive_rounding n (by omega)] at hs
  have he := twice_pairs n
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at hs
    linarith only [hs,he,harmonic14 N (show N/2 ≤ 94000 by omega),Stock.stock_sharp N,
      Nat.mul_le_mul_left N hn,Nat.zero_le (N/4),hn]

lemma nine (hn : 8000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) :
    9*n < #(Omits (crooked F) h) := by
  have hf' := forced hf hst hh (by omega)
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at hf'
    linarith only [hf',Nat.mul_le_mul_left N hn,hn]

lemma enough (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hy : 60*#(Omits (crooked F) h) ≤ n^2) :
    ∀ S ∈ Omits F h, (n+14)/15+3 ≤ #S := by
  have hg := global hn hu hf hst
  intro S hs
  have he := (crooked_degree hf (strict_meets (by omega) hf hst) hh hs).trans (contact_linear _ _)
  have hc := split_card (crooked F) h
  by_contra! h
  have h1 := Nat.mul_le_mul_right n (show 15*#S ≤ n+44 by omega)
  linarith only [hg,he,hc,hy,h1,Nat.mul_le_mul_left n hn,hn]

lemma flat110 (hu : n ≤ 94000) (hh : h ∈ Icc 1 n) : flat n h ≤ 110*n := by
  have := mem_Icc.mp hh
  unfold flat
  linarith only [harmonic14 (h-1) hu,harmonic14 (n-h) hu,show h-1+(n-h)≤n by omega]

lemma profit_any (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F)
    (hh : h ∈ Icc 1 n) (hn : 8000 ≤ n) :
    (n-1).choose 2 + (n-1)/4 < #(longRows F h) + #(reserved (Omits F h)) +
      #(secondary F h) + #(Omits (crooked F) h) := by
  obtain ⟨S,hs⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (nine hn hf hst hh))
  have hs' : S ∈ Omits F h :=
    mem_filter.mpr ⟨crooked_sub _ (omit_sub _ _ hs),(mem_filter.mp hs).2⟩
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel]
    exact profit hf hst hh ⟨S,hs'⟩

lemma budget (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) (ho : Oriented F h) :
    (n-1).choose 2 + 9*#(crooked F) <
      #(reserved (Omits F h)) + 6*#(secondary F h) + 15*#(Omits (crooked F) h) + 480*n := by
  have hm := strict_meets (by omega) hf hst
  obtain ⟨h1,h2⟩ := part F h
  linarith only [h1,h2,split_card (crooked F) h,profit_any hf hst hh hn,
    straight_charge hf hm hh ho,bill_triple hf hm ho hh,flat110 hu hh,
    harmonic14 n hu,small_price hf hm (nine hn hf hst hh),Nat.zero_le ((n-1)/4)]

end Erdos272.Faults

