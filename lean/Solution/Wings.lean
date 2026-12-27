import Solution.Missing

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {F : Family} {n h x y e c v : ℕ} {S T : Row}

def OnRight (F : Family) (h : ℕ) := ∃ T ∈ Omits F h, Ordinary T ∧ h < first T
def Oriented (F : Family) (h : ℕ) := OnRight F h ∨ ordinaryRows (Omits F h) = ∅

structure Wings (F : Family) (n h c v : ℕ) : Prop where
  left : h < c
  mid : c ≤ v
  right : v ≤ n
  contains : reserved (Omits F h) ⊆ Icc (h+1) (c-1) ×ˢ Icc (v+1) n
  contact : edges (outside n h \ Icc c v) ⊆ unused n h F ∪ (Icc (h+1) (c-1) ×ˢ Icc (v+1) n)

lemma wing_exists (hf : IsArithInterSet n F) (hm : Meets F) (ho : OnRight F h) :
    ∃ c v, Wings F n h c v := by
  let I := ordinaryRows (Omits F h)
  obtain ⟨R,hr,ho,hhr⟩ := ho
  have hn : I.Nonempty := ⟨R,mem_filter.mpr ⟨hr,ho⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image I first hn
  obtain ⟨B,hb,hmin⟩ := exists_min_image I last hn
  have hs : I ⊆ Omits F h := filter_subset _ _
  have hs' := hs.trans (omit_sub F h)
  let c := first A
  let v := last B
  have hl : h < c := hhr.trans_le (hmax R (mem_filter.mpr ⟨hr,ho⟩))
  have hlm : ∀ S ∈ I, c ≤ last S := by
    intro S hS
    obtain ⟨x,hx⟩ := hm A (hs' ha) S (hs' hS)
    exact (site_bounds (mem_inter.mp hx).1).1.trans (site_bounds (mem_inter.mp hx).2).2
  have hv : c ≤ v := hlm B hb
  have he : ∀ S ∈ I, h < first S := by
    intro S hS
    by_contra! hle
    apply (mem_filter.mp (hs hS)).2
    rw [regular (mem_filter.mp hS).2]
    exact mem_Icc.mpr ⟨hle,hl.le.trans (hlm S hS)⟩
  have hu : ∀ S ∈ I, last S ≤ n := fun S hS ↦
    (mem_Icc.mp (board_sub hf _ (hs' hS) (last_mem (meets_pos hm (hs' hS))))).2
  have hd : reserved (Omits F h) ⊆ Icc (h+1) (c-1) ×ˢ Icc (v+1) n := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,T,ht,hs',ht',he1,he2⟩ := mem_filter.mp hS
    have hsi : S ∈ I := mem_filter.mpr ⟨hs,hs'⟩
    have hti : T ∈ I := mem_filter.mpr ⟨ht,ht'⟩
    have h1 := he S hsi
    have h2 := he1.trans_le (hmax T hti)
    have h3 := (hmin T hti).trans_lt he2
    have h4 := hu S hsi
    simp only [ends,mem_product,mem_Icc,c,v]
    omega
  refine ⟨c,v,hl,hv,hu B hb,hd,?_⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp
  obtain ⟨hx',hxK⟩ := mem_sdiff.mp hx
  obtain ⟨hy',hyK⟩ := mem_sdiff.mp hy
  by_cases hq : (x,y) ∈ reserved (Omits F h)
  · exact mem_union_right _ (hd hq)
  by_cases ht : (x,y) ∈ actual n h F
  · have hhx : h < x ∧ x < c := by
      have hB := he B hb
      rcases real_contact hm ht (hs hb) with hmB|hmB
      · obtain ⟨h1,h2⟩ := site_bounds hmB
        rw [mem_Icc] at hxK
        unfold v at *
        omega
      · obtain ⟨h1,h2⟩ := site_bounds hmB
        have hA := real_contact hm ht (hs ha)
        rw [mem_Icc] at hyK
        unfold v at hyK
        rcases hA with hA|hA
        · have : c ≤ x := (site_bounds hA).1
          omega
        · have : c ≤ y := (site_bounds hA).1
          omega
    have hhy : v < y := by
      rw [mem_Icc] at hyK
      rcases real_contact hm ht (hs ha) with hA|hA
      · have : c ≤ x := (site_bounds hA).1
        omega
      · have : c ≤ y := (site_bounds hA).1
        omega
    have hyb := (mem_Icc.mp (outside_sub n h hy')).2
    exact mem_union_right _ (mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_edges.mpr ⟨hx',hy',hxy⟩,
      by rw [mem_union];exact not_or.mpr ⟨ht,hq⟩⟩)

lemma wing_bounds (hh : h ∈ Icc 1 n) (hw : Wings F n h c v) :
    #(reserved (Omits F h)) ≤ (c-h-1)*(n-v) ∧
    (h-1+(c-h-1+(n-v))).choose 2 ≤ #(unused n h F) + (c-h-1)*(n-v) := by
  have h1 := hw.left
  have h2 := hw.mid
  have h3 := hw.right
  have h4 := mem_Icc.mp hh
  have he : #(Icc (h+1) (c-1) ×ˢ Icc (v+1) n) = (c-h-1)*(n-v) := by
    rw [card_product,Nat.card_Icc,Nat.card_Icc]
    exact congrArg₂ (· * ·) (by omega) (by omega)
  have hk : Icc c v ⊆ outside n h := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have hu := (card_le_card hw.contact).trans (card_union_le _ _)
  rw [edges_exact,card_sdiff_of_subset hk,outside_card hh,Nat.card_Icc,he,
    show n-1-(v+1-c)=h-1+(c-h-1+(n-v)) by omega] at hu
  exact ⟨(card_le_card hw.contains).trans_eq he,hu⟩

lemma no_reserve (h0 : ordinaryRows (Omits F h) = ∅) : reserved (Omits F h) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨S,hS,_⟩ := mem_image.mp hp
  have hh : S ∈ ordinaryRows (Omits F h) := mem_filter.mpr (dropped hS)
  rw [h0] at hh
  exact notMem_empty _ hh

end Erdos272.Scale
