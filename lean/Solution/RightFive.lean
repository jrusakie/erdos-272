import Solution.FiveSites
import Solution.LongScore

namespace Erdos272.Diagram
open Finset
variable {S : Row} {p a b c d e u v i j : ℕ}

lemma right_five (hh : 5 ≤ #(right S p)) :
    #(doubles S p) + 2 ≤ #(unfilled S p) := by
  by_contra! h
  have hh' : #(unfilled S p \ doubles S p) ≤ 1 := by
    have := card_sdiff_add_card_eq_card (show doubles S p ⊆ unfilled S p from filter_subset _ _)
    omega
  obtain ⟨i,j,he⟩ : ∃ i j, ∀ t ∈ unfilled S p \ doubles S p, t = (i,j) := by
    rcases (unfilled S p \ doubles S p).eq_empty_or_nonempty with hv|⟨⟨i,j⟩,ht⟩
    · exact ⟨0,0,by simp [hv]⟩
    exact ⟨i,j,fun _ hu ↦ card_le_one.mp hh' _ hu _ ht⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,hw,h1,h2,h3,h4,hf⟩ := five_positions hh
  have h0 := (mem_filter.mp ha).2
  refine no_one_error (i:=i) (j:=j) h0 h1 h2 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases charts he hf ha hb (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf ha hc (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf ha hd (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf ha hw (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf hb hc (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf hb hd (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega
  · rcases charts he hf hb hw (by omega) (by omega) with h|⟨t,h⟩|⟨t,h⟩ <;> omega

lemma ten_score (hn : S.Nonempty) (hs : 10 ≤ #S) : 2 ≤ corrected S := by
  obtain ⟨p,hp,hl,hr⟩ := median hn
  have := size_split hp
  have hv := (near_bound hp hl hr).1
  have hd := right_five (S:=S) (p:=p) (by omega)
  have hw := doubles_bound p S
  have hh : #S + #(tri S) + #(quad S) + #(windows S) + 2 ≤ 1 + #(edges S) + #(sept S) := by omega
  have hz : (#S : ℚ) + #(tri S) + #(quad S) + #(windows S) + 2 ≤ 1 + #(edges S) + #(sept S) :=
    by exact_mod_cast hh
  unfold corrected score defect
  linarith

end Erdos272.Diagram
