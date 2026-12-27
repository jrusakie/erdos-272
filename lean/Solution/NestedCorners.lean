import Solution.NestedCharge
namespace Erdos272.Nested
open Finset Stock Intervals Erdos272.Star Gaps Core
open scoped Classical
variable {F A B I : Family} {f : Row → Row} {n a b x y d g z k i j l r m t u h c p q D E V : ℕ}
    {S T P Q U J K : Row}
open Vacant
variable {v w : ℕ}

def corner (c v : ℕ) :=
  (edges (Icc 0 v)).image fun p ↦ (c-p.1,c+(v-p.2))
def outer (n w : ℕ) :=
  (edges (Icc 0 w)).image fun p ↦ (1+p.1,n-(w-p.2))

lemma corner_size (hv : v ≤ c) : #(corner c v) = (v+1).choose 2 := by
  unfold corner
  rw [card_image_of_injOn,Scale.edges_exact,Nat.card_Icc,Nat.sub_zero]
  rintro ⟨i,j⟩ h1 ⟨k,l⟩ h2 he
  simp only [Finset.mem_coe,mem_edges,mem_Icc] at h1 h2
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  exact Prod.ext (by dsimp at *;omega) (by dsimp at *;omega)

lemma outer_size (hw : w ≤ n) : #(outer n w) = (w+1).choose 2 := by
  unfold outer
  rw [card_image_of_injOn,Scale.edges_exact,Nat.card_Icc,Nat.sub_zero]
  rintro ⟨i,j⟩ h1 ⟨k,l⟩ h2 he
  simp only [Finset.mem_coe,mem_edges,mem_Icc] at h1 h2
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  exact Prod.ext (by dsimp at *;omega) (by dsimp at *;omega)

lemma corner_mem (hv : v < c) (hu : v+c ≤ n) (hp : (a,b) ∈ corner c v) :
    (a,b) ∈ Icc 1 c ×ˢ Icc c n ∧ b+1-a ≤ v := by
  obtain ⟨⟨i,j⟩,he,h⟩ := mem_image.mp hp
  simp only [mem_edges,mem_Icc] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  simp only [mem_product,mem_Icc]
  omega

lemma outer_mem (hw : w < c) (hu : w+c ≤ n) (hp : (a,b) ∈ outer n w) :
    (a,b) ∈ Icc 1 c ×ˢ Icc c n ∧ n < b+1-a+w := by
  obtain ⟨⟨i,j⟩,he,h⟩ := mem_image.mp hp
  simp only [mem_edges,mem_Icc] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  simp only [mem_product,mem_Icc]
  omega

lemma regular_size (hs : Ordinary S) : #S = last S+1-first S := by
  exact (congrArg card (regular hs)).trans (Nat.card_Icc _ _)

lemma corners (hf : IsArithInterSet n I) (hc : Centered I c)
    (ho : ∀ S ∈ I, Ordinary S) (hl : ∀ S ∈ I, v < #S) (hr : ∀ S ∈ I, #S+w ≤ n)
    (hv : v < c) (h1 : v+c ≤ n) (hw : w < c) (h2 : w+c ≤ n) :
    #I+(v+1).choose 2+(w+1).choose 2 ≤ c*(n+1-c) := by
  have hh : v+w < n := by omega
  have he (a b : ℕ) (hp : (a,b) ∈ I.image ends) :
      (a,b) ∈ Icc 1 c ×ˢ Icc c n ∧ v < b+1-a ∧ b+1-a+w ≤ n := by
    obtain ⟨S,hs,h⟩ := mem_image.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have hu := board_sub hf _ hs
    have hn : S.Nonempty := ⟨_,hc _ hs⟩
    have ht := site_bounds (hc _ hs)
    have hl := hl _ hs
    have hr := hr _ hs
    rw [regular_size (ho S hs)] at hl hr
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (hu (first_mem hn))).1,ht.1⟩,
      mem_Icc.mpr ⟨ht.2,(mem_Icc.mp (hu (last_mem hn))).2⟩⟩,hl,hr⟩
  have hd : Disjoint (I.image ends) (corner c v) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hx hy
    exact (he _ _ hx).2.1.not_ge (corner_mem hv h1 hy).2
  have hd' : Disjoint (I.image ends ∪ corner c v) (outer n w) := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hx hy
    have := (outer_mem hw h2 hy).2
    rcases mem_union.mp hx with h|h
    · exact this.not_ge (he _ _ h).2.2
    have := (corner_mem hv h1 h).2
    omega
  have ha : I.image ends ∪ corner c v ∪ outer n w ⊆ Icc 1 c ×ˢ Icc c n := by
    rintro ⟨x,y⟩ hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact (he _ _ h).1
      · exact (corner_mem hv h1 h).1
    exact (outer_mem hw h2 h).1
  have hb := card_le_card ha
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd,image_ends ho,corner_size hv.le,
    outer_size (by omega),card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel] at hb
  exact hb

end Erdos272.Nested

