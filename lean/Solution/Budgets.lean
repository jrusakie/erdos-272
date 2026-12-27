import Solution.SumRates

namespace Erdos272.Scale
open Finset Stock Gaps
open scoped Classical
variable {F : Family} {n a b c d h t w x k e : ℕ} {S : Row}

noncomputable def stray (F : Family) := F.filter (fun S ↦ Good S ∧ ¬ Ordinary S)
noncomputable def picked (F : Family) (d : ℕ) := if d=1 then ∅ else lines F d

lemma line_unit (hs : Line S 1) : Ordinary S := by
  obtain ⟨hl,a,he⟩ := hs
  refine ⟨a,a+(#S-1),by omega,?_⟩
  ext i
  rw [he,mem_Icc]
  simp only [one_mul]
  constructor
  · rintro ⟨j,hj,h⟩
    omega
  · intro h
    exact ⟨i-a,by omega,by omega⟩

lemma pitch_of (hf : IsArithInterSet n F) (hs : S ∈ F) (h3 : 3 ≤ #S) (hg : Good S) :
    ∃ d, 0 < d ∧ d ≤ n ∧ S ∈ lines F d := by
  obtain ⟨d,hd,he⟩ := line_exists h3 hg
  obtain ⟨a,ha⟩ := he.2
  have hh := (mem_Icc.mp (board_sub hf _ hs ((ha _).mpr ⟨1,by omega,rfl⟩))).2
  rw [mul_one] at hh
  exact ⟨d,hd,by omega,mem_filter.mpr ⟨hs,he⟩⟩

lemma total_cover {L : ℕ → Family} (hc : ∀ S ∈ F, ∃ d, 0 < d ∧ d ≤ n ∧ S ∈ L d) :
    #F ≤ total (fun d ↦ #(L d)) n := by
  rw [total_eq]
  have hs : F ⊆ (range n).biUnion (fun i ↦ L (i+1)) := by
    intro S hS
    obtain ⟨d,hd,hu,hl⟩ := hc S hS
    exact mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hd]⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem supply_bound (hn : 12 ≤ n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (ht : 77*n ≤ 1000*t) (hx : x=shortSide n h) :
    4*M*#(longAP F) ≤ supply n x t + M*23*allowance n := by
  have hu : #(longAP F) ≤ total (fun d ↦ #(lines F d)) n := by
    apply total_cover
    intro S hs
    obtain ⟨hS,h3,hg⟩ := mem_filter.mp hs
    exact pitch_of hf hS h3 hg
  apply (Nat.mul_le_mul_left (4*M) hu).trans
  unfold supply
  rw [mul_assoc (4*coeff)]
  rw [← truncate (g:=part (n-2*x) t) hn (fun _ hd ↦ extend_rate ht (Nat.sub_le _ _) hd)]
  apply common_sum
  intro d hd hdn
  rw [full_price ht (Nat.sub_le _ _) hd]
  have hv := Nat.mul_le_mul_left M (all_pitch hf hm hh hl hd hdn hx)
  linarith only [hv]

theorem extra_bound (hn : 12 ≤ n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (hl : ∀ S ∈ Omits F h, t+3 ≤ #S)
    (ht : 77*n ≤ 1000*t) (hx : x=shortSide n h) (he : Branch F h e) :
    4*M*#(stray (Omits F h)) ≤ extra e n x t + M*6*allowance n := by
  have hu : #(stray (Omits F h)) ≤ total (fun d ↦ #(picked (Omits F h) d)) n := by
    apply total_cover
    intro S hs
    obtain ⟨hS,hg,ho⟩ := mem_filter.mp hs
    obtain ⟨d,hd,hle,hline⟩ := pitch_of (legal_sub hf (omit_sub F h)) hS
      ((by omega : 3 ≤ t+3).trans (hl S hS)) hg
    refine ⟨d,hd,hle,?_⟩
    have hn' : d ≠ 1 := by rintro rfl;exact ho (line_unit (mem_filter.mp hline).2)
    rwa [picked,ite_eq_right hn']
  let g := fun d ↦ if d=1 then 0 else part (span e n x d) t d
  have hs : ∀ d, span e n x d ≤ n := by intro d;unfold span;split <;> omega
  have hcut : total g n = extra e n x t := by
    apply truncate hn
    intro d hd
    rw [show g d = part (span e n x d) t d from ite_eq_right (by omega : d ≠ 1)]
    exact extend_rate ht (hs d) hd
  apply (Nat.mul_le_mul_left (4*M) hu).trans
  rw [← hcut,← zero_add (total g n),← mul_zero (4*coeff)]
  apply common_sum
  intro d hd _
  by_cases hu' : d=1
  · simp [picked,hu']
  · simp only [picked,g,ite_eq_right hu',full_price ht (hs d) hd]
    linarith only [Nat.mul_le_mul_left M (omit_pitch hf hm hh hl hd hx he)]

end Erdos272.Scale
