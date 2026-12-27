import Solution.CrossCompare
import Solution.CrossFirst
import Solution.CrossRest
import Solution.Order8
import Solution.Order9
import Solution.Order10

namespace Erdos272
open Finset
open scoped Classical
variable {F : Family} {h n d x y m e : ℕ}

theorem exact_ten (hn : 1 ≤ n) (hu : n ≤ 10) :
    maxArithInterCard n = erdos_272.answer n := by
  by_cases h : n ≤ 7
  · exact exact_seven hn h
  have hh : n=8 ∨ n=9 ∨ n=10 := by omega
  rcases hh with rfl|rfl|rfl
  · exact Check.exact_8
  · exact Check.exact_9
  · exact Check.exact_10

namespace Cross

lemma Dual.large_bad (c : Dual n h x y F) (ho : displaced F h x (y-x)) (hn : 210 ≤ n-1) : False := by
  let V := steps F h (y-x)
  let m := V.min' c.occurs
  have hm : m ∈ V := min'_mem V c.occurs
  have hm1 := ho.nonunit hm
  have hm2 := (c.narrow hn hm).2
  have hl := c.pay_first hn ho hm
  have he := add_sum_erase V take hm
  change spend m < ∑ d ∈ V, take d at hl
  rcases (V.erase m).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,add_zero] at he
    exact (hl.trans_le (he.ge.trans (first_estimate hm1 hm2))).false
  let e := (V.erase m).min' h
  have he' : e ∈ V.erase m := min'_mem _ _
  obtain ⟨hne,hee⟩ := mem_erase.mp he'
  have hlt : m < e := lt_of_le_of_ne (min'_le V e hee) hne.symm
  have he2 := (c.narrow hn hee).2
  have hu : ∑ d ∈ V.erase m, take d ≤ rest e 19 := by
    rw [← sum_rest]
    apply le_trans (b:=∑ d ∈ V.erase m, if e ≤ d then take d else 0)
    · apply sum_le_sum
      intro i hi
      rw [ite_eq_left (show e ≤ i from min'_le (V.erase m) i hi)]
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (c.narrow hn (mem_erase.mp hi).2).2)
  have both := c.pay_both hn ho hm hee
  change spend m + spend e < (∑ d ∈ V, take d) + twice (m.lcm e) at both
  have := pair_estimate hm1 hlt he2
  omega

theorem Dual.aligned (c : Dual n h x y F) :
    ∃ d ∈ steps F h (y-x), x%d=h%d := by
  by_contra! hn
  have ho : displaced F h x (y-x) := hn
  by_cases hl : 11 ≤ n
  · rcases le_or_gt n 210 with hu|hu
    · exact c.small_bad ho hl hu (cut2.join cut17)
    exact c.large_bad ho (by omega)
  have he := exact_ten c.npos (by omega)
  exact c.strict.not_ge ((max_le_iff _ _).mp he.le F c.legal)

end Cross

theorem crossing_pairs_upper (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hx : x ∈ leaves n h F) (hy : y ∈ leaves n h F) (hl : x < h) (hr : h < y) :
    #F ≤ erdos_272.answer n := by
  by_contra! hst
  have c : Cross.Dual n h x y F := ⟨hh,hf,hst,hx,hy,hl.trans hr⟩
  obtain ⟨d,hd,he⟩ := c.aligned
  exact c.straddled hl hr d hd he

end Erdos272
