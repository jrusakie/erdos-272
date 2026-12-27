import Solution.TraceExact

namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {F G : Family} {S T P Q U : Row} {n a d e : ℕ}

def realized (F : Family) (P T : Row) : Prop := ∃ S ∈ F, P ∩ S = T

def threeOfFour (x y l r : Prop) : Prop := (x ∧ y ∧ (l ∨ r)) ∨ ((x ∨ y) ∧ l ∧ r)

lemma exact_trace (hf : IsArithInterSet n F) (hp : P ∈ reserve F) (h : ¬merged F P T)
    (ht : T = three (xCode P) ∨ T = four (yCode P) ∨ T = prefix6 P ∨ T = suffix6 P) :
    realized F P T := by
  unfold merged at h
  push Not at h
  obtain ⟨S,hs,hu,hn⟩ := h
  obtain ⟨R,hr,hw⟩ := mem_biUnion.mp hp
  obtain ⟨hu',hc,hg⟩ := mem_sept.mp hw
  obtain ⟨hx,hy,hl,hr'⟩ := trace_sub hp
  have hp' : T ⊆ P := by rcases ht with rfl|rfl|rfl|rfl <;> assumption
  have hsub : T ⊆ P ∩ S := subset_inter hp' hu
  refine ⟨S,hs,Subset.antisymm ?_ hsub⟩
  have hn' : ¬ P ⊆ P ∩ S := fun h ↦ hn (h.trans inter_subset_right)
  have he : #(P ∩ S) ≤ 6 := by
    have := card_lt_card (show P ∩ S ⊂ P from ⟨inter_subset_left,hn'⟩)
    omega
  obtain ⟨a,d,hd,rfl⟩ := sept_cases hp
  obtain ⟨h1,h2,h3,h4⟩ := codes_runs a hd
  rw [h1,h2,h3,h4] at ht
  have hsp (ha : a ∈ T) := sparse_index hd (S:=runs a d 7 ∩ S) inter_subset_left
    (covered hf hg hr hu' hs ⟨a,hsub ha⟩) hn'
  rcases ht with rfl|rfl|rfl|rfl
  · exact (hsp (by simp [three])).1 hsub
  · exact (hsp (by simp [four])).2 hsub
  · exact (eq_of_subset_of_card_le hsub (by rwa [run_card _ hd])).ge
  · exact (eq_of_subset_of_card_le hsub (by rwa [run_card _ hd])).ge

lemma enough_traces {x y l r X Y L R : Prop} (hx : ¬ x → X) (hy : ¬ y → Y)
    (hl : ¬ l → L) (hr : ¬ r → R) (h : ¬ twoOfFour x y l r) : threeOfFour X Y L R := by
  by_cases a : x
  · exact .inr ⟨.inr (hy fun b ↦ h (.inl ⟨a,b⟩)),hl fun c ↦ h (.inr (.inl ⟨a,c⟩)),
      hr fun d ↦ h (.inr (.inr (.inl ⟨a,d⟩)))⟩
  by_cases b : y
  · exact .inr ⟨.inl (hx a),hl fun c ↦ h (.inr (.inr (.inr (.inl ⟨b,c⟩)))),
      hr fun d ↦ h (.inr (.inr (.inr (.inr (.inl ⟨b,d⟩)))))⟩
  left
  refine ⟨hx a,hy b,?_⟩
  by_cases c : l
  · exact .inr (hr fun d ↦ h (.inr (.inr (.inr (.inr (.inr ⟨c,d⟩))))))
  exact .inl (hl c)

theorem critical_traces (hf : IsArithInterSet n F) (hp : P ∈ critical F) :
    threeOfFour (realized F P (three (xCode P))) (realized F P (four (yCode P)))
      (realized F P (prefix6 P)) (realized F P (suffix6 P)) := by
  obtain ⟨hw,hh⟩ := mem_filter.mp hp
  have hx : ¬ merged F P (three (xCode P)) → realized F P (three (xCode P)) :=
    fun h ↦ exact_trace hf hw h (.inl rfl)
  have hy : ¬ merged F P (four (yCode P)) → realized F P (four (yCode P)) :=
    fun h ↦ exact_trace hf hw h (.inr (.inl rfl))
  have hl : ¬ merged F P (prefix6 P) → realized F P (prefix6 P) :=
    fun h ↦ exact_trace hf hw h (.inr (.inr (.inl rfl)))
  have hr : ¬ merged F P (suffix6 P) → realized F P (suffix6 P) :=
    fun h ↦ exact_trace hf hw h (.inr (.inr (.inr rfl)))
  exact enough_traces hx hy hl hr hh

end Erdos272.Diagram
