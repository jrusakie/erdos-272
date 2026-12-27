import Solution.VacantStrict
namespace Erdos272.Nested
open Finset Stock Intervals Erdos272.Star Gaps Core
open scoped Classical
variable {F A B I : Family} {f : Row → Row} {n a b x y d g z k i j l r m t u h c p q D E V : ℕ}
    {S T P Q U J K : Row}

structure Buffer (F : Family) (n E V : ℕ) (J K : Row) : Prop where
  hit : Covers F J
  trace : ∀ S ∈ F, Good (S ∩ K)
  deep : ∀ x ∈ J, ∀ y ∈ Icc 1 n, Nat.dist x y ≤ V → y ∈ K
  small : #(J ∪ (Icc 1 n \ K)) ≤ E

lemma Buffer.sub (b : Buffer F n E V J K) (ha : A ⊆ F) : Buffer A n E V J K :=
  ⟨fun _ h ↦ b.hit _ (ha h),fun _ h ↦ b.trace _ (ha h),b.deep,b.small⟩

lemma deep_tag (c : Pack A n d j l f) (b : Buffer A n E V J K)
    (hu : d*(j+1) ≤ V) (hs : S ∈ A) (hx : x ∈ J) (hx' : x ∈ f S) :
    Disjoint (S \ f S) K := by
  obtain ⟨a,ha,hd⟩ : ∃ a, Block (f S) d j a ∧ a ≤ x ∧ x ≤ a+d*(j+1) := by
    rcases c.two_blocks hs hx' with h|h
    · exact ⟨x,h,by omega⟩
    exact ⟨_,h,by omega⟩
  have hh : Block K d j a := by
    intro i hi
    have := Nat.mul_le_mul_left d hi
    exact b.deep _ hx _ (c.board hs (ha i hi)) (by unfold Nat.dist;omega)
  exact ha.private_tag hh c.pos (c.line _ hs) (c.top _ hs) (board_sub c.legal _ hs)
    (Subset.refl _) (c.cheap _ hs) (b.trace _ hs)

lemma tag (c : Pack A n d j l f) (b : Buffer A n E V J K)
    (hu : d*(j+1) ≤ V) (hs : S ∈ A) :
    ∃ z ∈ S \ f S, z ∈ J ∪ (Icc 1 n \ K) := by
  obtain ⟨x,hx⟩ := b.hit _ hs
  obtain ⟨hS,hJ⟩ := mem_inter.mp hx
  by_cases hx' : x ∈ f S
  swap
  · exact ⟨_,mem_sdiff.mpr ⟨hS,hx'⟩,mem_union_left _ hJ⟩
  have hn : (S \ f S).Nonempty := by
    by_contra he
    have h := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
    exact c.crooked S hs ((Subset.antisymm (c.top S hs).sub h) ▸ (c.top S hs).good)
  obtain ⟨z,hz⟩ := hn
  exact ⟨z,hz,mem_union_right _ (mem_sdiff.mpr ⟨board_sub c.legal _ hs (mem_sdiff.mp hz).1,
    disjoint_left.mp (deep_tag c b hu hs hJ hx') hz⟩)⟩

lemma clique_price (c : Pack A n d j l f) (b : Buffer A n E V J K)
    (hu : d*(j+1) ≤ V) (hB : B ⊆ A) (hc : Clique B f d j) : #B ≤ E := by
  choose! g hg hl using fun S (h : S ∈ B) ↦ tag c b hu (hB h)
  apply le_trans _ b.small
  refine card_le_card_of_injOn g (fun S h ↦ hl S h) ?_
  intro S hs T ht he
  by_contra hn
  have hd := c.private_tag hB hc hs ht hn
  exact disjoint_left.mp hd (hg S hs) (he.symm ▸ (mem_sdiff.mp (hg T ht)).1)

end Erdos272.Nested

