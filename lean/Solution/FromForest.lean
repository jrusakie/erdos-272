import Solution.GuardNine
import Solution.TwoCovers

namespace Erdos272.Check
open Diagram Finset
variable {n a b i j u v A k X : ℕ} {S T P Q : Row} {F G : Family} {L : List ℕ}

theorem from_forests (hn : 1 ≤ n) (hu : n ≤ 14) (hc : catalogue n A (pool n) = true)
    (hl : sevenList n L = true) {f g : Forest}
    (hbig : validate n A k f (nines n) (pool n &&& atLeast n 3) 1 = true)
    (hsmall : validate n A k g L (avoid n (pool n &&& atLeast n 3) (nines n))
      ((n-1)/4+1) = true)
    (hk : k+1 ≤ erdos_272.answer n) : maxArithInterCard n = erdos_272.answer n := by
  refine le_antisymm ((max_le_iff _ _).mpr ?_) (lower_bound _ hn)
  intro F hf
  by_contra! hst
  let G := F.filter fun S ↦ 3 ≤ #S
  have hg : G ⊆ F := filter_subset _ _
  have hb : ∀ S ∈ F, S ⊆ Icc 1 n := fun _ h ↦ mem_powerset.mp (hf.1 h)
  have he : #(G.image word) = #G :=
    card_image_iff.mpr (fun _ hx _ hy ↦ word_inj (hb _ (hg hx)) (hb _ (hg hy)))
  have hi : Inside (G.image word) (pool n &&& atLeast n 3) := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    rw [Nat.testBit_and,Bool.and_eq_true,pool,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,mask_test (hb _ (hg hS))]
    exact ⟨word_proper hf hn hst (hg hS),(mem_filter.mp hS).2⟩
  have hs : F \ G ⊆ F.filter (fun S ↦ #S=2) := by
    intro S h
    obtain ⟨hS,hh⟩ := mem_sdiff.mp h
    have := strict_size hn hf hst hS
    exact mem_filter.mpr ⟨hS,by_contra fun h ↦ hh (mem_filter.mpr ⟨hS,by omega⟩)⟩
  have h1 := (card_le_card hs).trans (pairs_le_one hf hst)
  have h2 := card_sdiff_add_card_eq_card hg
  have := forests hn hu hc hl hbig hsmall hf hst hg hi
  omega

end Erdos272.Check
