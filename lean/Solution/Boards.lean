import Solution.Guard
import Solution.MeetRun
import Solution.PopMask
import Solution.Augment

namespace Erdos272.Check
open Finset Diagram
variable {n A k d X : ℕ} {S T P : Row} {F : Family} {L : List ℕ}

def sevenList (n : ℕ) (L : List ℕ) :=
  each (fun a ↦ each (fun d ↦
    if n < a+d*6 then true else (bits L).testBit (maskRun a d 7)) n) n

lemma has_seven (h : sevenList n L = true) (hs : P ∈ sept (Icc 1 n)) : word P ∈ L.toFinset := by
  obtain ⟨hb,hk,hg⟩ := mem_sept.mp hs
  obtain ⟨a,d,ha,hd,hdn,_,hu,he⟩ := parameters hb hg
  rw [hk] at hu he
  unfold sevenList at h
  have hh := each_mem h ha (by omega)
  have he' := each_mem hh hd hdn
  rw [ite_eq_right (not_lt.mpr hu),← mask_run ha,← he,bits_bit] at he'
  exact List.mem_toFinset.mpr he'

lemma in_sevens (hf : IsArithInterSet n F) (hp : P ∈ reserve F) :
    P ∈ sept (Icc 1 n) := by
  obtain ⟨S,hs,h⟩ := mem_biUnion.mp hp
  exact sept_mono (mem_powerset.mp (hf.1 hs)) h

lemma guarded (hc : catalogue n A (pool n) = true) (hf : IsArithInterSet n F)
    (hp : P ∈ reserve F) : Inside (F.image word) (guards n A (word P)) := by
  have hb := (mem_sept.mp (in_sevens hf hp)).1
  obtain ⟨S,hs,h⟩ := mem_biUnion.mp hp
  obtain ⟨hu,_,hg⟩ := mem_sept.mp h
  intro x hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hx
  have hv := mem_powerset.mp (hf.1 ht)
  apply fan_bit _ (word_lt hv)
  rw [← word_inter hb hv,Nat.testBit_or,Bool.or_eq_true]
  rcases (P ∩ T).eq_empty_or_nonempty with h|h
  · right;simp [h,word,bits]
  · exact .inl (valid_word hc (inter_subset_left.trans hb) (covered hf hg hs hu ht h))

lemma strict_size (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hs : S ∈ F) : 2 ≤ #S := by
  have hm := strict_meets hn hf hst
  have hp := card_pos.mpr (meets_pos hm hs)
  by_contra! h
  obtain ⟨p,he⟩ := card_eq_one.mp (show #S=1 by omega)
  apply strict_no_center hn hf hst p
  intro T ht
  obtain ⟨x,hx⟩ := hm S hs T ht
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  rwa [← mem_singleton.mp (he ▸ hx : x ∈ ({p} : Row))]

lemma start (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hc : catalogue n A (pool n) = true) :
    Clique A (F.image word) ∧ Inside (F.image word) (smallPool n) ∧
    SizeBits (F.image word) n ∧ #(F.image word) = #F := by
  have hb : ∀ S ∈ F, S ⊆ Icc 1 n := fun _ h ↦ mem_powerset.mp (hf.1 h)
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
    rw [← word_inter (hb _ hs) (hb _ ht)]
    apply valid_word hc (inter_subset_left.trans (hb _ hs))
    exact hf.2 hs ht (fun h ↦ hxy (congrArg word h))
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    rw [smallPool,Nat.testBit_and,Bool.and_eq_true,pool,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,mask_test (hb _ hs)]
    exact ⟨word_proper hf hn hst hs,strict_size hn hf hst hs⟩
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    exact word_lt (hb _ hs)
  · exact card_image_iff.mpr (fun _ hs _ ht ↦ word_inj (hb _ hs) (hb _ ht))

theorem from_boards (hn : 1 ≤ n) (hc : catalogue n A (pool n) = true)
    (hl : sevenList n L = true)
    (hbig : Bounded n A (atLeast n 9) (smallPool n) (erdos_272.answer n) 1)
    {f : Forest}
    (hsmall : validate n A (erdos_272.answer n) f L (boundedPool n) ((n-1)/4+1) = true) :
    maxArithInterCard n = erdos_272.answer n := by
  refine le_antisymm ((max_le_iff _ _).mpr ?_) (lower_bound _ hn)
  intro F hf
  by_contra! hst
  obtain ⟨hg,hi,hb,he⟩ := start hn hf hst hc
  suffices hh : #(F.image word) ≤ erdos_272.answer n by omega
  by_cases hu : Eight F
  · have hs : Inside (F.image word) (boundedPool n) := by
      intro x hx
      apply remove_spec (hi x hx)
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
      rw [ne_eq,mask_test (mem_powerset.mp (hf.1 hS))]
      have := hu S hS; omega
    let V := (reserve F).image word
    have hv : V ⊆ L.toFinset := by
      intro x hx
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hx
      exact has_seven hl (in_sevens hf hP)
    have hcard : #V = #(reserve F) := card_image_iff.mpr (fun _ hi _ hj ↦
      word_inj (mem_sept.mp (in_sevens hf hi)).1 (mem_sept.mp (in_sevens hf hj)).1)
    refine validation hsmall hg hb hs hv (by rw [hcard];exact reserve_many hn hf hst hu) ?_
    intro v hv
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hv
    exact guarded hc hf hP
  · unfold Eight at hu
    push Not at hu
    obtain ⟨S,hS,h9⟩ := hu
    apply hbig _ hg hi hb
    exact card_pos.mpr ⟨word S,mem_filter.mpr ⟨mem_image_of_mem _ hS,
      (mask_test (mem_powerset.mp (hf.1 hS)) 9).mpr h9⟩⟩

end Erdos272.Check
