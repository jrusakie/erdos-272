import Solution.StockMath

namespace Erdos272.Stock
open Finset Intervals Erdos272.Star
open scoped Classical

def Line (S : Row) (d : ℕ) : Prop :=
  3 ≤ #S ∧ ∃ a : ℕ, ∀ x, x ∈ S ↔ ∃ j < #S, a+d*j=x
noncomputable def lines (F : Family) (d : ℕ) := F.filter fun S ↦ Line S d
noncomputable def longAP (F : Family) := F.filter fun S ↦ 3 ≤ #S ∧ Good S

variable {F : Family} {n a d c : ℕ} {S T : Row}

lemma line_exists (hs : 3 ≤ #S) (hg : Good S) : ∃ d, 0 < d ∧ Line S d := by
  obtain ⟨a,d,hd,ha⟩ := Diagram.extract_run hg (by omega)
  let f := fun j ↦ a+d*j
  have hsub : (range #S).image f ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ha j (mem_range.mp hj)
  have he : (range #S).image f = S := by
    refine eq_of_subset_of_card_le hsub ?_
    have hi : Function.Injective f := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
    rw [card_image_of_injective _ hi,card_range]
  refine ⟨d,hd,hs,a,?_⟩
  intro x
  exact (show x ∈ S ↔ x ∈ (range #S).image f by rw [he]).trans (by
    simp only [mem_image,mem_range,f])

lemma line_last (hs : 3 ≤ #S)
    (ha : ∀ x, x ∈ S ↔ ∃ j < #S, a+d*j=x) :
    last S = a+d*(#S-1) := by
  have hpos : S.Nonempty := card_pos.mp (by omega)
  have hu : a+d*(#S-1) ∈ S := (ha _).mpr ⟨_,by omega,rfl⟩
  have hL := (site_bounds hu).2
  obtain ⟨i,hi,he⟩ := (ha _).mp (last_mem hpos)
  have ht := Nat.mul_le_mul_left d (show i ≤ #S-1 by omega)
  omega

lemma line_pivot (hd : 0 < d) (hS : Line S d) (hT : Line T d)
    (hx : (S ∩ T).Nonempty) (hl : last S ≤ last T) : last S ∈ T := by
  obtain ⟨hs,a,ha⟩ := hS
  obtain ⟨ht,b,hb⟩ := hT
  obtain ⟨x,hx⟩ := hx
  obtain ⟨i,hi,eq⟩ := (ha _).mp (mem_inter.mp hx).1
  obtain ⟨j,hj,eq'⟩ := (hb _).mp (mem_inter.mp hx).2
  let k := #S-1-i
  have hk : i+k = #S-1 := by unfold k; omega
  have he : b+d*(j+k) = last S := by
    rw [line_last hs ha,← hk,Nat.mul_add,Nat.mul_add]
    omega
  have hu : j+k ≤ #T-1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [line_last ht hb] at hl
    omega
  exact (hb _).mpr ⟨j+k,by omega,he⟩

lemma common_pitch (hd : 0 < d) (hm : Meets F) (hne : (lines F d).Nonempty) :
    ∃ c ∈ (lines F d).biUnion id, Centered (lines F d) c := by
  obtain ⟨T,ht,hmin⟩ := exists_min_image (lines F d) last hne
  have ht' := (mem_filter.mp ht).1
  refine ⟨last T,mem_biUnion.mpr ⟨T,ht,last_mem (meets_pos hm ht')⟩,?_⟩
  intro S hs
  exact line_pivot hd (mem_filter.mp ht).2 (mem_filter.mp hs).2
    (hm T ht' S (mem_filter.mp hs).1) (hmin S hs)

lemma line_grid (hS : Line S d) (hs : S ⊆ Icc 1 n) (hc : c ∈ S) :
    ∃ l r, d*l < c ∧ c+d*r ≤ n ∧ 2 ≤ l+r ∧ S = grid c d l r := by
  obtain ⟨h3,a,ha⟩ := hS
  obtain ⟨l,hl,he⟩ := (ha _).mp hc
  let r := #S-1-l
  have heq : l+r = #S-1 := by unfold r; omega
  have h1 := (mem_Icc.mp (hs ((ha a).mpr ⟨0,by omega,by simp⟩))).1
  have h2 := (mem_Icc.mp (hs ((ha _).mpr ⟨l+r,by omega,rfl⟩))).2
  rw [Nat.mul_add] at h2
  refine ⟨l,r,by omega,by omega,by omega,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := (ha _).mp hx
    rcases le_total j l with h|h
    · have hmul := Nat.mul_le_mul_left d h
      have hh : a+d*j = c-d*(l-j) := by rw [Nat.mul_sub]; omega
      rw [hh]
      exact in_left (by omega)
    · have hmul := Nat.mul_le_mul_left d h
      have hh : a+d*j = c+d*(j-l) := by rw [Nat.mul_sub]; omega
      rw [hh]
      exact in_right (by omega)
  · intro hx
    apply (ha _).mpr
    simp only [grid,mem_union,mem_image,mem_range,Nat.lt_succ_iff] at hx
    rcases hx with ⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
    · have hmul := Nat.mul_le_mul_left d hi
      exact ⟨l-i,by omega,by rw [Nat.mul_sub];omega⟩
    · exact ⟨l+j,by omega,by rw [Nat.mul_add];omega⟩

lemma pitch_count (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) (hd : 0 < d) :
    #(lines F d) ≤ quota ((n-1)/d) := by
  rcases (lines F d).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨c,hc,hs⟩ := common_pitch hd hm h
  obtain ⟨T,ht,hct⟩ := mem_biUnion.mp hc
  have hb := mem_Icc.mp (mem_powerset.mp (hf (mem_filter.mp ht).1) hct)
  let a := (c-1)/d
  let b := (n-c)/d
  have hu : lines F d ⊆ (slots a b).image (fun t ↦ grid c d t.1 t.2) := by
    intro S hS
    obtain ⟨hl,hr⟩ := mem_filter.mp hS
    obtain ⟨i,j,h1,h2,h3,he⟩ := line_grid hr (mem_powerset.mp (hf hl)) (hs S hS)
    have hia : i ≤ a := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    have hjb : j ≤ b := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_iff.mpr hia),mem_range.mpr (Nat.lt_succ_iff.mpr hjb)⟩,h3⟩,he.symm⟩
  have hq : a+b ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have h1 : a*d ≤ c-1 := Nat.div_mul_le_self _ _
    have h2 : b*d ≤ n-c := Nat.div_mul_le_self _ _
    omega
  exact (card_le_card hu).trans (card_image_le.trans ((slots_bound _ _).trans (quota_mono hq)))

theorem longAP_count (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) :
    #(longAP F) ≤ stock (n-1) := by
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
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ ↦ pitch_count hf hm (by omega)))

end Erdos272.Stock
