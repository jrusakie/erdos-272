import Solution.Chain12
import Solution.Reflect

namespace Erdos272.Check.Twelve
open Finset Diagram
open scoped Classical
variable {F : Family} {k a b c : ℕ} {S P : Row}

def Contains (F : Family) (a k : ℕ) := ∃ S ∈ F, runs a 1 k ⊆ S

lemma turn (h : Contains F a k) (ha : 1 ≤ a) (hh : a+k ≤ 13) :
    Contains (flipFamily 12 F) (14-k-a) k := by
  obtain ⟨S,hs,hu⟩ := h
  refine ⟨_,mem_image_of_mem _ hs,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  refine mem_image.mpr ⟨_,hu (at_run a 1 (show k-1-i<k by omega)),?_⟩
  unfold mirror
  omega

lemma no_nine_flip (hf : IsArithInterSet 12 F) (hh : NoNine F) :
    NoNine (flipFamily 12 F) := by
  intro S hs a h
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hs
  have hb := mem_powerset.mp (hf.1 hu)
  obtain ⟨ha,ha'⟩ := nine_bounds (h.trans (Reflection.sub hb))
  apply hh U hu (5-a)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  apply (Reflection.mem hb (mem_Icc.mpr ⟨by omega,by omega⟩)).mp
  apply h
  exact mem_image.mpr ⟨8-i,mem_range.mpr (by omega),by unfold mirror;omega⟩

lemma starts (hf : IsArithInterSet 12 F) (h : P ∈ reserve F) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 6 ∧ P = runs a 1 7 ∧ Contains F a 7 := by
  obtain ⟨hb,hk,hg⟩ := mem_sept.mp (in_sevens hf h)
  obtain ⟨a,d,ha,hd,_,_,hu,he⟩ := parameters hb hg
  rw [hk] at hu he
  rw [show d=1 by omega] at he
  obtain ⟨S,hs,hh⟩ := mem_biUnion.mp h
  exact ⟨a,ha,by omega,he,S,hs,he ▸ (mem_sept.mp hh).1⟩

def HasThree (F : Family) (a b c : ℕ) :=
  Contains F a 7 ∧ Contains F b 7 ∧ Contains F c 7

def Ordered (F : Family) :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 6 ∧ HasThree F a b c

lemma order (hf : IsArithInterSet 12 F) (h : 2 < #(reserve F)) : Ordered F := by
  obtain ⟨P,Q,R,hp,hq,hr,hn1,hn2,hn3⟩ := two_lt_card_iff.mp h
  obtain ⟨a,ha,ha',rfl,hA⟩ := starts hf hp
  obtain ⟨b,hb,hb',rfl,hB⟩ := starts hf hq
  obtain ⟨c,hc,hc',rfl,hC⟩ := starts hf hr
  have e1 : a ≠ b := fun e ↦ hn1 (by rw [e])
  have e2 : a ≠ c := fun e ↦ hn2 (by rw [e])
  have e3 : b ≠ c := fun e ↦ hn3 (by rw [e])
  by_cases hab : a < b
  · by_cases hbc : b < c
    · exact ⟨a,b,c,ha,hab,hbc,hc',hA,hB,hC⟩
    by_cases hac : a < c
    · exact ⟨a,c,b,ha,hac,by omega,hb',hA,hC,hB⟩
    exact ⟨c,a,b,hc,by omega,hab,hb',hC,hA,hB⟩
  by_cases hac : a < c
  · exact ⟨b,a,c,hb,by omega,hac,hc',hB,hA,hC⟩
  by_cases hbc : b < c
  · exact ⟨b,c,a,hb,hbc,by omega,ha',hB,hC,hA⟩
  exact ⟨c,b,a,hc,by omega,by omega,ha',hC,hB,hA⟩

def Oriented (F : Family) : Prop :=
  (∃ a : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ Contains F a 9) ∨
  (NoNine F ∧ ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 6 ∧ a+b+c ≤ 10 ∧ HasThree F a b c)

lemma orient (hf : IsArithInterSet 12 F) (hst : erdos_272.answer 12 < #F) :
    Oriented F ∨ Oriented (flipFamily 12 F) := by
  by_cases hh : NoNine F
  · have hq : (12-1)/4 < #(reserve F) :=
      (octave_many (by decide) hf hst (no_nine_octaves (by decide) hf hh)).trans_le
        (card_le_card (filter_subset _ _))
    obtain ⟨a,b,c,ha,hb,hc,hd,hA,hB,hC⟩ := order hf hq
    by_cases hs : a+b+c ≤ 10
    · exact .inl (.inr ⟨hh,a,b,c,ha,hb,hc,hd,hs,hA,hB,hC⟩)
    exact .inr (.inr ⟨no_nine_flip hf hh,7-c,7-b,7-a,by omega,by omega,by omega,
      by omega,by omega,turn hC (by omega) (by omega),turn hB (by omega) (by omega),
      turn hA ha (by omega)⟩)
  unfold NoNine at hh
  push Not at hh
  obtain ⟨S,hs,a,h⟩ := hh
  obtain ⟨ha,ha'⟩ := nine_bounds (h.trans (mem_powerset.mp (hf.1 hs)))
  have he : Contains F a 9 := ⟨S,hs,h⟩
  by_cases he' : a ≤ 2
  · exact .inl (.inl ⟨a,ha,he',he⟩)
  exact .inr (.inl ⟨5-a,by omega,by omega,turn he ha (by omega)⟩)

end Erdos272.Check.Twelve
