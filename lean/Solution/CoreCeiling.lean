import Solution.CorePeak
import Solution.GapCeiling

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c : ℕ} {S T P Q U : Row}

lemma harmonic_prefix (h : k ≤ 2^j) : harmonic n k ≤ (j+1)*n := by
  apply le_trans _ (harmonic_power n j)
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ ↦ Nat.zero_le _)

lemma total_eighty (hn : 94000 ≤ n) (hu : n < 384728) :
    1000*total n 11 80 ≤ 35*n^2 := by
  have hh := harmonic_prefix (n:=n) (k:=n/79) (j:=13) (by omega)
  have he : 100*(2*n+576+11*(n/68)) ≤ 217*n := by omega
  have h1 := Nat.mul_le_mul_right (n/79) he
  have h2 := Nat.mul_le_mul_left n (show 79*(n/79) ≤ n by omega)
  change 1000*(n/79*(2*n+576+11*(n/68))+48*harmonic n (n/79)) ≤ 35*n^2
  linarith only [h1,h2,hh,Nat.mul_le_mul_left n hn]

lemma large_root (hn : 94000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : ∃ h ∈ Icc 1 n, ∀ S ∈ Omits F h, 91 ≤ #S := by
  by_contra! h
  have hw : Witnesses F n 90 := by
    intro x hx
    obtain ⟨S,hs,hh⟩ := h x hx
    exact ⟨S,hs,by omega⟩
  have hc := all_short_omitters (by omega) hf (strict_meets (by omega) hf hst) hw
  linarith only [hc,strict_eleven (by omega) hf hst,Nat.mul_le_mul_left n hn,hn]

lemma short_degree (hf : IsArithInterSet n F) (hm : Meets F)
    (hw : Witnesses F n r) (hh : h ∈ Icc 1 n) :
    #(crooked F) ≤ r*n+#(Omits (crooked F) h) := by
  obtain ⟨T,ht,hu⟩ := hw h hh
  have he := ((crooked_degree hf hm hh ht).trans (contact_linear _ _)).trans
    (Nat.mul_le_mul_right n hu)
  have := split_card (crooked F) h
  omega

lemma no_middle (hn : 94000 ≤ n) (hu : n < 384728) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : False := by
  have hm := strict_meets (by omega) hf hst
  have hw := short_witness hn hf hst
  obtain ⟨h,hh,hl⟩ := large_root hn hf hst
  obtain ⟨S,hs,hk⟩ := hw h hh
  have ha := omit_sub (crooked F) h
  have hb := ha.trans (crooked_sub F)
  have he := mixed (j:=11) (l:=80) (t:=260) hf hm hb
    (fun _ hs ↦ crooked_rows F _ (ha hs))
    (fun _ hs ↦ hl _ (mem_filter.mpr ⟨hb hs,(mem_filter.mp hs).2⟩))
    hw (omit_sub F h hs) hk (by omega) (by omega) (by decide) (by decide)
  have h1 := Nat.mul_le_mul_left n hn
  have h2 := Nat.mul_le_mul_left 94000 hn
  linarith only [he,h1,h2,total_eighty hn hu,strict_eleven (by omega) hf hst,
    short_degree hf hm hw hh]

end Erdos272.Core

namespace Erdos272
open Finset
variable {F : Family} {n : ℕ}

theorem upper_94000 (hn : 94000 ≤ n) (hf : IsArithInterSet n F) :
    #F ≤ erdos_272.answer n := by
  rcases le_or_gt 384728 n with h|h
  · exact upper_384728 h hf
  by_contra! hst
  exact Core.no_middle hn h hf hst

theorem exact_94000 (hn : 94000 ≤ n) : maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr (fun _ hf ↦ upper_94000 hn hf))
    (lower_bound n (by omega))

end Erdos272
