import Solution.Reserve
import Solution.Reflect

namespace Erdos272
open Finset
namespace Intervals

variable {F : Family} {n h : ℕ}

lemma flip_omit (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n) {S : Row}
    (hs : S ∈ Omits F h) : flipRow n S ∈ Omits (flipFamily n F) (mirror n h) := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_image_of_mem _ ht,mt (Reflection.mem (mem_powerset.mp (hf.1 ht)) hh).mp hn⟩

lemma pull_omit (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n) {A : Row}
    (ha : A ∈ Omits (flipFamily n F) (mirror n h)) :
    ∃ S ∈ Omits F h, A = flipRow n S := by
  obtain ⟨ht,hn⟩ := mem_filter.mp ha
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  exact ⟨S,mem_filter.mpr ⟨hs,mt (Reflection.mem (mem_powerset.mp (hf.1 hs)) hh).mpr hn⟩,rfl⟩

lemma flip_intervals (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hi : IntervalMeets (Omits F h)) :
    IntervalMeets (Omits (flipFamily n F) (mirror n h)) := by
  intro A ha B hb hne
  obtain ⟨S,hs,rfl⟩ := pull_omit hf hh ha
  obtain ⟨T,ht,rfl⟩ := pull_omit hf hh hb
  have hs' := mem_powerset.mp (hf.1 (omit_sub _ _ hs))
  have ht' := mem_powerset.mp (hf.1 (omit_sub _ _ ht))
  rw [Reflection.inter hs' ht']
  exact Reflection.ordinary (Subset.trans inter_subset_left hs')
    (hi S hs T ht (fun h ↦ hne (h ▸ rfl)))

theorem interval_present (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (h2 : 2 ≤ #F) (hi : IntervalMeets (Omits F h))
    (hI : ∃ T ∈ Omits F h, Ordinary T) :
    #F ≤ n.choose 2 + 1 := by
  obtain ⟨T,ht,ho⟩ := hI
  by_cases he : h < first T
  · exact right_bound hh hf (legal_meets hf h2) hi ⟨T,ht,ho,he⟩
  have ht' := mem_powerset.mp (hf.1 (omit_sub _ _ ht))
  have ho' := Reflection.ordinary ht' ho
  have hlt : last T < h := by
    by_contra! hle
    have hm : h ∈ Icc (first T) (last T) := mem_Icc.mpr ⟨le_of_not_gt he,hle⟩
    exact (mem_filter.mp ht).2 ((regular ho).symm ▸ hm)
  have he' : mirror n h < first (flipRow n T) := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (first_mem (ordinary_pos ho'))
    have hl := (site_bounds hi).2
    have hn := (mem_Icc.mp hh).2
    rw [flipRow,← eq]
    unfold mirror
    omega
  have hc := Reflection.card hf.1
  have hf' := Reflection.legal hf
  have hm := legal_meets hf' (hc.symm ▸ h2)
  exact hc.symm.le.trans (right_bound (Reflection.mirror_mem hh) hf' hm (flip_intervals hf hh hi)
    ⟨_,flip_omit hf hh ht,ho',he'⟩)

end Intervals

/-- A case of O'Keefe's interval-omitter reduction, at the strength
    needed for the proposed maximum. No lower bound on the size of a row. -/
theorem interval_omitters_upper {F : Family} {n h : ℕ} (hh : h ∈ Icc 1 n)
    (hf : IsArithInterSet n F) (hi : IntervalMeets (Omits F h)) :
    #F ≤ erdos_272.answer n := by
  have hn : 1 ≤ n := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hB := positive_rounding n hn
  by_cases h2 : 2 ≤ #F
  · have hm := legal_meets hf h2
    rcases (Omits F h).eq_empty_or_nonempty with h0|ho
    · have hC : Centered F h := by
        intro S hs
        by_contra he
        have hmem : S ∈ Omits F h := mem_filter.mpr ⟨hs,he⟩
        rw [h0] at hmem
        exact notMem_empty _ hmem
      exact centered_upper hn hf hC
    · by_cases he : ∃ T ∈ Omits F h, Ordinary T
      · have hb := Intervals.interval_present hh hf h2 hi he
        omega
      · have hd : Intervals.drop (Omits F h) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro S hs
          exact he ⟨S,Intervals.dropped hs⟩
        have hr := Intervals.rank_cost hh hf hm hi
        rw [hd,card_empty] at hr
        by_contra! hst
        have := root_omitters hh hf hm ho hst
        omega
  · omega

/-- A counterexample would require a pair of rows with a noninterval
    intersection avoiding each site. -/
theorem paired_omitters {F : Family} {n : ℕ} (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) :
    ∀ h ∈ Icc 1 n, ∃ S ∈ F, ∃ T ∈ F, h ∉ S ∧ h ∉ T ∧ S ≠ T ∧ ¬ Ordinary (S ∩ T) := by
  intro h hh
  have he : ¬ IntervalMeets (Omits F h) :=
    fun hi ↦ hst.not_ge (interval_omitters_upper hh hf hi)
  unfold IntervalMeets at he
  push Not at he
  obtain ⟨S,hs,T,ht,hne,ho⟩ := he
  obtain ⟨hs',hn⟩ := mem_filter.mp hs
  obtain ⟨ht',hn'⟩ := mem_filter.mp ht
  exact ⟨S,hs',T,ht',hn,hn',hne,ho⟩

end Erdos272
