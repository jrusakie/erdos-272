import Solution.OctaveRank
import Solution.Boards

namespace Erdos272.Check
open Diagram Finset
variable {n a b i j u v : ℕ} {S T P Q : Row} {F : Family}

def NoNine (F : Family) : Prop := ∀ S ∈ F, ∀ a, ¬ runs a 1 9 ⊆ S

lemma get_eight (hn : n ≤ 14) (hb : S ⊆ Icc 1 n) (hg : Good S) (hh : 8 ≤ #S) :
    ∃ a, 1 ≤ a ∧ a+7 ≤ n ∧ S = runs a 1 #S := by
  obtain ⟨a,d,ha,hd,_,_,hu,he⟩ := parameters hb hg
  have := Nat.mul_le_mul_left d (show 7 ≤ #S-1 by omega)
  rw [show d=1 by omega] at he
  exact ⟨a,ha,by omega,he⟩

lemma nine_span (h : NoNine F) (hs : S ∈ F) (ha : runs a 1 8 ⊆ S)
    (hb : runs b 1 8 ⊆ S) (hl : a<b) (hr : b ≤ a+8) : False := by
  apply h S hs a
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  by_cases hh : i < 8
  · exact ha (at_run _ _ hh)
  apply hb
  exact mem_image.mpr ⟨a+8-b,mem_range.mpr (by omega),by omega⟩

theorem no_nine_octaves (hn : n ≤ 14) (hf : IsArithInterSet n F)
    (hh : NoNine F) : Octaves F := by
  have h8 : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → #(S ∩ T) ≤ 8 := by
    intro S hs T ht hne
    by_contra! h
    obtain ⟨a,_,_,he⟩ := get_eight hn (inter_subset_left.trans (mem_powerset.mp (hf.1 hs)))
      (hf.2 hs ht hne) (by omega)
    exact hh S hs a ((show runs a 1 9 ⊆ runs a 1 #(S ∩ T) from
      image_mono _ (range_mono h)).trans (he.ge.trans inter_subset_left))
  refine ⟨h8,?_⟩
  intro S hs T ht U hu ha hb
  by_cases h : S=T
  · subst S;exact hb
  by_cases h' : T=U
  · subst U;exact ha
  obtain ⟨a,ha',ha'',he⟩ := get_eight hn (inter_subset_left.trans (mem_powerset.mp (hf.1 hs)))
    (hf.2 hs ht h) ha
  obtain ⟨b,hb',hb'',he'⟩ := get_eight hn (inter_subset_left.trans (mem_powerset.mp (hf.1 ht)))
    (hf.2 ht hu h') hb
  rw [le_antisymm (h8 _ hs _ ht h) ha] at he
  rw [le_antisymm (h8 _ ht _ hu h') hb] at he'
  have eq : a=b := by
    rcases lt_trichotomy a b with hl|hl|hl
    · exact (nine_span hh ht (he.ge.trans inter_subset_right) (he'.ge.trans inter_subset_left) hl
        (by omega)).elim
    · exact hl
    exact (nine_span hh ht (he'.ge.trans inter_subset_left) (he.ge.trans inter_subset_right) hl
      (by omega)).elim
  subst b
  exact ha.trans (card_le_card (subset_inter inter_subset_left
    (he.le.trans (he'.ge.trans inter_subset_right))))

def nines (n : ℕ) := (List.range (n-8)).map fun i ↦ maskRun (i+1) 1 9

lemma nine_bounds (h : runs a 1 9 ⊆ Icc 1 n) : 1 ≤ a ∧ a+8 ≤ n := by
  have h1 := (mem_Icc.mp (h (at_run _ _ (show 0<9 by decide)))).1
  have h2 := (mem_Icc.mp (h (at_run _ _ (show 8<9 by decide)))).2
  omega

lemma has_nine (h : runs a 1 9 ⊆ Icc 1 n) : word (runs a 1 9) ∈ (nines n).toFinset := by
  have hm := nine_bounds h
  rw [mask_run hm.1]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),
    by rw [Nat.sub_add_cancel hm.1]⟩)

end Erdos272.Check
