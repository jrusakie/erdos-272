import Solution.CoreBlock

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

structure Pack (F : Family) (n d j l : ℕ) (f : Row → Row) : Prop where
  legal : IsArithInterSet n F
  meet : Meets F
  crooked : ∀ S ∈ F, ¬ Good S
  pos : 0 < d
  width : 2*j+2 ≤ l
  top : ∀ S ∈ F, Top S (f S)
  line : ∀ S ∈ F, Line (f S) d
  cheap : ∀ S ∈ F, #(S \ f S) ≤ j
  long : ∀ S ∈ F, l ≤ #(f S)

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

def Clique (A : Family) (f : Row → Row) (d j : ℕ) := ∃ a, ∀ S ∈ A, Block (f S) d j a

lemma Pack.sub (c : Pack F n d j l f) (h : A ⊆ F) : Pack A n d j l f :=
  ⟨legal_sub c.legal h,meets_sub c.meet h,fun _ hs ↦ c.crooked _ (h hs),c.pos,c.width,
    fun _ hs ↦ c.top _ (h hs),fun _ hs ↦ c.line _ (h hs),fun _ hs ↦ c.cheap _ (h hs),
    fun _ hs ↦ c.long _ (h hs)⟩

lemma Pack.board (c : Pack F n d j l f) (hs : S ∈ F) : f S ⊆ Icc 1 n :=
  (c.top _ hs).sub.trans (board_sub c.legal _ hs)

lemma Pack.sites (c : Pack F n d j l f) (hs : S ∈ F) : #(f S) ≤ n/d+1 := by
  have hp : (f S).Nonempty := card_pos.mp (by have := (c.line _ hs).1;omega)
  apply le_trans _ (column_size n d (first (f S)))
  exact card_le_card (fun _ hz ↦ mem_filter.mpr
    ⟨c.board hs hz,same_residue (c.line _ hs) hz (first_mem hp)⟩)

lemma Pack.size (c : Pack F n d j l f) (hs : S ∈ F) : #S ≤ n/d+1+j := by
  have hc := c.cheap _ hs
  rw [card_sdiff_of_subset (c.top _ hs).sub] at hc
  have := c.sites hs
  omega

lemma Pack.private_tag (c : Pack F n d j l f) (hA : A ⊆ F)
    (ha : Clique A f d j) (hs : S ∈ A) (ht : T ∈ A) (hn : S ≠ T) :
    Disjoint (S \ f S) T := by
  obtain ⟨a,h⟩ := ha
  exact (h _ hs).private_tag (h _ ht) c.pos (c.line _ (hA hs)) (c.top _ (hA hs))
    (board_sub c.legal _ (hA hs)) (c.top _ (hA ht)).sub (c.cheap _ (hA hs))
    (c.legal.2 (hA hs) (hA ht) hn)

lemma Pack.touched (c : Pack F n d j l f) (hA : A ⊆ F) (ha : Clique A f d j)
    (ht : ∀ S ∈ A, ∃ z ∈ S \ f S, z ∈ U) : #A ≤ #U := by
  choose! g h using ht
  apply card_le_card_of_injOn g (fun S hs ↦ (h _ hs).2)
  intro S hs T ht he
  by_contra hn
  exact disjoint_left.mp (c.private_tag hA ha hs ht hn) (h S hs).1
    (he.symm ▸ (mem_sdiff.mp (h T ht).1).1)

lemma Pack.must_hit (c : Pack F n d j l f) (hA : A ⊆ F) (ha : Clique A f d j)
    (hl : n/d+1+j < #A) (ht : T ∈ F) : ∃ z ∈ A.biUnion f, z ∈ T := by
  by_contra! h
  apply hl.not_ge
  apply le_trans _ (c.size ht)
  apply c.touched hA ha
  intro S hs
  obtain ⟨z,hz⟩ := c.meet _ (hA hs) _ ht
  obtain ⟨hS,hT⟩ := mem_inter.mp hz
  exact ⟨z,mem_sdiff.mpr ⟨hS,fun hu ↦ h z (mem_biUnion.mpr ⟨S,hs,hu⟩) hT⟩,hT⟩

lemma Pack.clique_meet (c : Pack F n d j l f) (hA : A ⊆ F) (ha : Clique A f d j)
    (hl : n/d+1+j < #A) (hB : B ⊆ F) (hb : Clique B f d j)
    (hk : n/d+1+j < #B) : (A.biUnion f ∩ B.biUnion f).Nonempty := by
  by_contra hn
  obtain ⟨a,h⟩ := ha
  have hu : A.biUnion f ⊆ column n d a := by
    intro z hz
    obtain ⟨S,hs,hu⟩ := mem_biUnion.mp hz
    exact mem_filter.mpr ⟨c.board (hA hs) hu,
      same_residue (c.line _ (hA hs)) hu (h S hs).initial⟩
  apply hk.not_ge
  apply (le_trans · ((card_le_card hu).trans ((column_size n d a).trans (Nat.le_add_right _ _))))
  apply c.touched hB hb
  intro S hs
  obtain ⟨z,hz,hS⟩ := c.must_hit hA ⟨a,h⟩ hl (hB hs)
  exact ⟨z,mem_sdiff.mpr ⟨hS,fun ht ↦ hn
    ⟨z,mem_inter.mpr ⟨hz,mem_biUnion.mpr ⟨S,hs,ht⟩⟩⟩⟩,hz⟩

end Erdos272.Core
