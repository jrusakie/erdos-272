import Solution.TowerMarks

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma near_pivot (hp : Across F x) (hs : runs a d 7 ∈ F) : a ≤ x ∧ x ≤ a+6*d := by
  obtain ⟨i,hi,j,hj,h1,h2⟩ := hp _ hs
  have ha := (site_bounds hi).1
  have hb := (site_bounds hj).2
  rw [(run_ends a d 6).1] at ha
  rw [(run_ends a d 6).2] at hb
  omega

lemma no_copy (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F)
    (hp : Across F x) : Set.InjOn (index x n) ↑(marked F) := by
  intro S hs T ht he
  obtain ⟨hS,a,d,hd,rfl,h1⟩ := mem_filter.mp hs
  obtain ⟨hT,b,e,_,rfl,h2⟩ := mem_filter.mp ht
  simp only [index,stride_runs,(run_ends a d 6).1,(run_ends b e 6).1,Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  have ha := near_pivot hp hS
  have hb := near_pivot hp hT
  have h3 := active_bounds hf hS
  have h4 := active_bounds hf hT
  have hr := connect hm h1 h2
  rcases lt_trichotomy a b with hl|rfl|hl
  · have := apart hr hl
    split_ifs at he <;> omega
  · rfl
  · have := apart hr.symm hl
    split_ifs at he <;> omega

theorem marked_bound (hf : F ⊆ (Icc 1 n).powerset) (hm : Meets F) :
    #(marked F) ≤ (n-1)/6 + (n-1)/12 := by
  obtain ⟨p,hp⟩ := pivot hm
  have h := (card_le_card (located hf p)).trans (code_count _)
  rwa [card_image_of_injOn (no_copy hf hm hp)] at h

lemma clear_sdiff (F : Family) : Clear (F \ marked F) := by
  intro S hs
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hs
  rintro ⟨a,d,hd,rfl,b,k,hk,ha⟩
  exact hv (mem_filter.mpr ⟨hu,a,d,hd,rfl,b,k,(mem_sdiff.mp hk).1,ha⟩)

theorem binding (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hc : Nested (G \ marked G)) :
    #G ≤ #(shadow (G \ marked G)) + 1 + #(marked G) := by
  have hi : marked G ⊆ G := filter_subset _ _
  have h := off_shadow hf hm hnc (Subset.trans (sdiff_subset) hG) hc (clear_sdiff G)
  have := card_sdiff_add_card_eq_card hi
  omega

theorem ceiling (hn : 1 ≤ n) (hf : IsArithInterSet n F) (hc : Nested (F \ marked F)) :
    #F ≤ erdos_272.answer n := by
  by_contra! h
  have hm := strict_meets hn hf h
  have hh := binding hf hm (strict_no_center hn hf h) (Subset.refl _) hc
  have hr := marked_bound hf.1 hm
  have hs := shadow_card (Subset.trans (show F \ marked F ⊆ F from sdiff_subset) hf.1)
  rw [positive_rounding n hn] at h
  omega

end Tower
end Erdos272.Diagram
