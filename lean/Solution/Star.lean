import Solution.Charge
import Solution.Lower

namespace Erdos272
open Finset
namespace Star

def bonus (n h : ℕ) (G : Family) (d : ℕ) : Prop :=
  2 ≤ leftSize (cells n h G d) ∧ 2 ≤ rightSize (cells n h G d)

instance (n h : ℕ) (G : Family) (d : ℕ) : Decidable (bonus n h G d) := by
  unfold bonus
  infer_instance

def extra (n h : ℕ) (G : Family) := (segment n).filter (bonus n h G)

lemma bonus_limits {n h d : ℕ} {G : Family} (hd : 0 < d) (hb : bonus n h G d) :
    2*d < h ∧ h+2*d ≤ n := by
  obtain ⟨hl,hr⟩ := hb
  obtain ⟨⟨l,r⟩,hp,h1⟩ := Finset.lt_sup_iff.mp
    (show 1 < leftSize (cells n h G d) from hl)
  obtain ⟨⟨i,j⟩,hq,h2⟩ := Finset.lt_sup_iff.mp
    (show 1 < rightSize (cells n h G d) from hr)
  have he := Nat.mul_le_mul_left d (show 2 ≤ l from h1)
  have hf := Nat.mul_le_mul_left d (show 2 ≤ j from h2)
  have ha := ((mem_cells hd).mp hp).1
  have hb := ((mem_cells hd).mp hq).2.1
  omega

lemma bonus_count (n h : ℕ) (G : Family) : #(extra n h G) ≤ (n-1)/4 := by
  rw [← segment_card ((n-1)/4)]
  apply card_le_card
  intro d hd
  obtain ⟨ht,hb⟩ := mem_filter.mp hd
  have hp := (mem_Icc.mp ht).1
  obtain ⟨h1,h2⟩ := bonus_limits hp hb
  exact mem_Icc.mpr ⟨hp,by omega⟩

lemma all_charges (n h : ℕ) (G : Family) :
    ∑ d ∈ segment n, #(paid G h d) ≤ #(shadow G) := by
  have dis : (segment n : Set ℕ).PairwiseDisjoint (paid G h) := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro d _ e _ ⟨p,hp⟩
    obtain ⟨hd,he⟩ := mem_inter.mp hp
    exact (mem_filter.mp hd).2.symm.trans (mem_filter.mp he).2
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset_iff_forall_subset.mpr fun _ _ ↦ filter_subset _ _)

lemma grid_count {F : Family} {n h : ℕ} (hf : IsArithInterSet n F) (hc : Centered F h) :
    #((core F).erase {h}) ≤ #(shadow (core F)) + #(extra n h (core F)) := by
  apply (sum_cells hf hc).trans
  let G := core F
  calc
    _ ≤ ∑ d ∈ segment n, (#(paid G h d) + if bonus n h G d then 1 else 0) := by
      refine sum_le_sum ?_
      intro d hd
      have hpos := (mem_Icc.mp hd).1
      have hbound : ∀ p ∈ cells n h G d, 0 < p.1 + p.2 := by
        rintro ⟨l,r⟩ hp
        exact ((mem_cells hpos).mp hp).2.2.1
      apply (cell_card _ hbound).trans
      exact Nat.add_le_add_right (charge n h G hpos) _
    _ = (∑ d ∈ segment n, #(paid G h d)) + #(extra n h G) := by
      rw [sum_add_distrib,← sum_filter]
      simp [extra]
    _ ≤ _ := Nat.add_le_add_right (all_charges n h G) _

end Star

/-- A local form of the common-point bound. Only pairs actually used are
    counted. A singleton and the two-sided steps are tracked separately. -/
theorem centered_shadow {F : Family} {n h : ℕ}
    (hf : IsArithInterSet n F) (hc : Centered F h) :
    #F ≤ #(shadow F) + #(Star.extra n h (core F)) + if {h} ∈ F then 1 else 0 := by
  have he := peel F
  have hg := Star.grid_count hf hc
  by_cases hm : {h} ∈ core F
  · rw [ite_eq_left (core_sub F hm)]
    have := card_erase_add_one hm
    omega
  · rw [erase_eq_of_notMem hm] at hg
    omega

theorem centered_upper {F : Family} {n h : ℕ} (hn : 1 ≤ n)
    (hf : IsArithInterSet n F) (hc : Centered F h) :
    #F ≤ erdos_272.answer n := by
  rw [positive_rounding n hn]
  have h1 := centered_shadow hf hc
  have h2 := Star.bonus_count n h (core F)
  have h3 := shadow_card hf.1
  split at h1 <;> omega

theorem centered_exact (n : ℕ) (hn : 1 ≤ n) :
    (∃ F h, IsArithInterSet n F ∧ Centered F h ∧ #F = erdos_272.answer n) ∧
    ∀ F h, IsArithInterSet n F → Centered F h → #F ≤ erdos_272.answer n := by
  refine ⟨?_,fun _ _ hf hc ↦ centered_upper hn hf hc⟩
  have hf := Construction.legal hn
  have hc : Centered (Construction.exampleFamily n) (Construction.center n) := by
    intro S hs
    rcases mem_union.mp hs with h|h
    · exact (Construction.kept_spec hn h).1
    · obtain ⟨d,_,ht⟩ := mem_biUnion.mp h
      exact (Construction.mem_block ht).1
  exact ⟨_,_,hf,hc,le_antisymm (centered_upper hn hf hc) (Construction.size hn)⟩

end Erdos272
