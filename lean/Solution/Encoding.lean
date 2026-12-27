import Solution.Catalogue
import Solution.ShortRank

namespace Erdos272.Check
open Finset
variable {n A H X y : ℕ} {S T : Row} {F : Family} {G : Finset ℕ}

def Clique (A : ℕ) (G : Finset ℕ) :=
  ∀ x ∈ G, ∀ y ∈ G, x ≠ y → A.testBit (x &&& y) = true

def Inside (G : Finset ℕ) (X : ℕ) := ∀ x ∈ G, X.testBit x = true
def SizeBits (G : Finset ℕ) (n : ℕ) := ∀ x ∈ G, x < 2^n
def load (H : ℕ) (G : Finset ℕ) := #(G.filter fun x ↦ H.testBit x = true)

theorem encoding (hc : catalogue n A H = true) (hn : 1 ≤ n)
    (hf : IsArithInterSet n F) (hst : erdos_272.answer n < #F) :
    ∃ G, Clique A G ∧ Inside G (pool n) ∧ SizeBits G n ∧
      (n-1)/4 < load H G ∧ #G = #F := by
  have hb : ∀ S ∈ F, S ⊆ Icc 1 n := fun _ h ↦ mem_powerset.mp (hf.1 h)
  refine ⟨F.image word, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
    rw [← word_inter (hb _ hs) (hb _ ht)]
    apply valid_word hc (inter_subset_left.trans (hb _ hs))
    exact hf.2 hs ht (fun h ↦ hxy (congrArg word h))
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    rw [pool,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact word_proper hf hn hst hs
  · intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    exact word_lt (hb _ hs)
  · let G' := F.filter fun S ↦ H.testBit (word S) ≠ true
    have hg : G' ⊆ F := filter_subset _ _
    have hl : ∀ S ∈ G', ∀ T ∈ G', S ≠ T → #(S ∩ T) ≤ 5 := by
      intro S hs T ht hne
      by_contra! h
      have hgood : Good (S ∩ T) := hf.2 (hg hs) (hg ht) hne
      have hsmall : #S ≤ 6 := le_of_not_gt (fun h7 ↦ (mem_filter.mp hs).2
        (valid_big hc hn hf hst (hg hs) inter_subset_left hgood h h7))
      have hsmall' : #T ≤ 6 := le_of_not_gt (fun h7 ↦ (mem_filter.mp ht).2
        (valid_big hc hn hf hst (hg ht) inter_subset_right hgood h h7))
      have he := eq_of_subset_of_card_le inter_subset_left (hsmall.trans h)
      have he' := eq_of_subset_of_card_le inter_subset_right (hsmall'.trans h)
      exact hne (he.symm.trans he')
    refine (long_meet_cover hn hf hst hg hl).trans_le ?_
    apply card_le_card_of_injOn word
    · intro S hs
      obtain ⟨h,h'⟩ := mem_sdiff.mp hs
      exact mem_filter.mpr ⟨mem_image_of_mem _ h,Classical.byContradiction fun hn' ↦
        h' (mem_filter.mpr ⟨h,hn'⟩)⟩
    · intro S hs T ht
      exact word_inj (hb _ (mem_sdiff.mp hs).1) (hb _ (mem_sdiff.mp ht).1)
  · exact card_image_iff.mpr (fun _ hs _ ht ↦ word_inj (hb _ hs) (hb _ ht))

end Erdos272.Check
