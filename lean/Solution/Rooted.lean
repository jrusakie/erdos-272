import Solution.Star
import Solution.Runs

namespace Erdos272
open Finset

def outside (n h : ℕ) := (Icc 1 n).erase h
def leaves (n h : ℕ) (F : Family) := (outside n h).filter fun x ↦ {h,x} ∈ F
def longRows (F : Family) (h : ℕ) := F.filter fun S ↦ h ∈ S ∧ 3 ≤ #S
def spokes (V : Row) (h : ℕ) := V.image fun x ↦ ({h,x} : Row)

variable {n h : ℕ} {S : Row} {F : Family}

lemma outside_card (hh : h ∈ Icc 1 n) : #(outside n h) = n-1 := by
  rw [outside,card_erase_of_mem hh,Nat.card_Icc]
  simp

lemma outside_sub (n h : ℕ) : outside n h ⊆ Icc 1 n := erase_subset _ _

lemma spokes_card (hh : h ∈ Icc 1 n) : #(spokes (outside n h) h) = n-1 := by
  rw [spokes,card_image_iff.mpr _,outside_card hh]
  intro x hx y _ he
  have hn := (mem_erase.mp hx).1
  change ({h,x} : Row) = {h,y} at he
  have hm : x ∈ ({h,y} : Row) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  exact (mem_singleton.mp ((mem_insert.mp hm).resolve_left hn))

lemma long_center (F : Family) (h : ℕ) : Centered (longRows F h) h :=
  fun _ hs ↦ (mem_filter.mp hs).2.1

lemma long_sub (F : Family) (h : ℕ) : longRows F h ⊆ F := filter_subset _ _

lemma omit_sub (F : Family) (h : ℕ) : Omits F h ⊆ F := filter_subset _ _

lemma long_size (F : Family) (h : ℕ) : ∀ S ∈ longRows F h, 3 ≤ #S :=
  fun _ hs ↦ (mem_filter.mp hs).2.2

lemma omit_outside (hf : IsArithInterSet n F) (hs : S ∈ Omits F h) : S ⊆ outside n h := by
  obtain ⟨hs',hn⟩ := mem_filter.mp hs
  intro i hi
  exact mem_erase.mpr ⟨fun he ↦ hn (he ▸ hi),mem_powerset.mp (hf.1 hs') hi⟩

lemma all_leaves (hf : Meets F) (hs : S ∈ Omits F h) : leaves n h F ⊆ S := by
  intro x hx
  obtain ⟨hs',hn⟩ := mem_filter.mp hs
  obtain ⟨y,hy⟩ := hf _ hs' _ (mem_filter.mp hx).2
  obtain ⟨hy',hh⟩ := mem_inter.mp hy
  rcases mem_insert.mp hh with rfl|he
  · exact (hn hy').elim
  · exact (mem_singleton.mp he) ▸ hy'

lemma root_partition (hf : IsArithInterSet n F) (hm : Meets F)
    (ho : (Omits F h).Nonempty) :
    #F ≤ #(Omits F h) + #(leaves n h F) + #(longRows F h) := by
  have sub : F ⊆ Omits F h ∪ spokes (leaves n h F) h ∪ longRows F h := by
    intro S hs
    simp only [mem_union]
    by_cases hh : h ∈ S
    · by_cases hc : 3 ≤ #S
      · exact .inr (mem_filter.mpr ⟨hs,hh,hc⟩)
      obtain ⟨T,ht⟩ := ho
      obtain ⟨ht',hn⟩ := mem_filter.mp ht
      obtain ⟨x,hx⟩ := hm S hs T ht'
      obtain ⟨hxs,hxt⟩ := mem_inter.mp hx
      have hxh : x ≠ h := fun he ↦ hn (he ▸ hxt)
      have he : ({h,x} : Row) = S := eq_of_subset_of_card_le
        (insert_subset hh (singleton_subset_iff.mpr hxs)) (by simp [hxh.symm]; omega)
      have hx' : x ∈ leaves n h F :=
        mem_filter.mpr ⟨omit_outside hf ht hxt,he.symm ▸ hs⟩
      exact .inl (.inr (mem_image.mpr ⟨x,hx',he⟩))
    · exact .inl (.inl (mem_filter.mpr ⟨hs,hh⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))

lemma spoke_mem {V : Row} (hs : S ∈ spokes V h) : h ∈ S ∧ #S ≤ 2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact ⟨mem_insert_self _ _, (card_insert_le _ _).trans (by simp)⟩

lemma legal_plus (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hr : Centered F h) :
    IsArithInterSet n (F ∪ spokes (outside n h) h) := by
  constructor
  · intro S hs
    rcases mem_union.mp hs with hs|hs
    · exact hf.1 hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (insert_subset hh (singleton_subset_iff.mpr (outside_sub _ _ hx)))
  · intro S hs T ht hn
    rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht
    · exact hf.2 hs ht hn
    · exact good_small ⟨h,mem_inter.mpr ⟨hr S hs,(spoke_mem ht).1⟩⟩
        ((card_le_card inter_subset_right).trans (spoke_mem ht).2)
    · exact good_small ⟨h,mem_inter.mpr ⟨(spoke_mem hs).1,hr T ht⟩⟩
        ((card_le_card inter_subset_left).trans (spoke_mem hs).2)
    · exact good_small ⟨h,mem_inter.mpr ⟨(spoke_mem hs).1,(spoke_mem ht).1⟩⟩
        ((card_le_card inter_subset_left).trans (spoke_mem hs).2)

lemma root_cost (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) :
    #(longRows F h) + (n-1) ≤ n.choose 2 + #(Star.extra n h
      (core (longRows F h ∪ spokes (outside n h) h))) := by
  let G := longRows F h ∪ spokes (outside n h) h
  have hg : IsArithInterSet n G := legal_plus hh (legal_sub hf (long_sub _ _)) (long_center _ _)
  have hc : Centered G h := by
    intro S hs
    rcases mem_union.mp hs with hs|hs
    · exact long_center _ _ _ hs
    · exact (spoke_mem hs).1
  have hn : ({h} : Row) ∉ G := by
    intro hs
    rcases mem_union.mp hs with hs|hs
    · have h' := long_size _ _ _ hs
      simp at h'
    · obtain ⟨x,hx,he⟩ := mem_image.mp hs
      have hxh := (mem_erase.mp hx).1
      have hm : x ∈ ({h} : Row) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      exact hxh (mem_singleton.mp hm)
  have dis : Disjoint (longRows F h) (spokes (outside n h) h) := by
    refine disjoint_left.mpr ?_
    intro S hs ht
    have := long_size _ _ _ hs
    have := (spoke_mem ht).2
    omega
  have hb := centered_shadow hg hc
  rw [ite_eq_right hn,Nat.add_zero] at hb
  have hcard : #G = #(longRows F h)+(n-1) :=
    (card_union_of_disjoint dis).trans (congrArg (_ + ·) (spokes_card hh))
  exact hcard.symm.le.trans (hb.trans (Nat.add_le_add_right (shadow_card hg.1) _))

lemma root_omitters (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hm : Meets F) (ho : (Omits F h).Nonempty) (hst : erdos_272.answer n < #F) :
    n < #(Omits F h) + #(leaves n h F) := by
  have hn : 1 ≤ n := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hp := root_partition hf hm ho
  have h1 := root_cost hh hf
  have h2 := Star.bonus_count n h (core (longRows F h ∪ spokes (outside n h) h))
  rw [positive_rounding n hn] at hst
  omega

end Erdos272
