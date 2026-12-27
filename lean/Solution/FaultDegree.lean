import Solution.FaultTrim

namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p q : Pair} {D : Finset Pair}

lemma forget (hp : p ∈ faults S h D) : p ∈ faults S h ∅ := by
  obtain ⟨he,⟨h1,h2,_⟩,hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨he,⟨h1,h2,notMem_empty _⟩,hw⟩

lemma all_at (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hu : ∀ p ∈ faults S h ∅, p.1=x ∨ p.2=x) : faults S h ∅ ⊆ faults S h D := by
  rintro ⟨a,b⟩ hp
  obtain ⟨he,⟨h1,h2,_⟩,hw⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨he,⟨h1,h2,?_⟩,hw⟩
  intro hd
  rcases hc with rfl|⟨c,hc⟩
  · exact notMem_empty _ hd
  obtain ⟨y,hay,hyb,hy⟩ := first_fault hc hs hh hd he hw
  obtain ⟨z,haz,_,hz⟩ := last_fault hc hs hd he hw
  have hzb := (mem_edges.mp (mem_filter.mp hz).1).2.2
  have ha := hu _ hp
  have hu' := hu _ (forget hy)
  have hv := hu _ (forget hz)
  simp only at ha hu' hv
  omega

lemma degree_two (hc : protectedCut H D h) (hs : S ∈ H) (hh : 0 < h)
    (hu : #(faults S h D) ≤ 2) (hT : ∀ z ∈ T, arc x z ∈ faults S h ∅) : #T ≤ 2 := by
  have hi : Function.Injective (arc x) := by
    intro a b he
    have := arc_inj he
    omega
  have hl : T.image (arc x) ⊆ faults S h ∅ := image_subset_iff.mpr hT
  by_contra! hsize
  have he : T.image (arc x) = faults S h ∅ := eq_of_subset_of_card_le hl (by
    rw [card_image_of_injective _ hi]
    have := four_to_three hc hs hh hu
    omega)
  have hv : ∀ p ∈ faults S h ∅, p.1=x ∨ p.2=x := by
    rw [← he]
    intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    simp only [arc]
    omega
  have ht := (card_le_card (hl.trans (all_at hc hs hh hv))).trans hu
  rw [card_image_of_injective _ hi] at ht
  omega

lemma rectangle {w : ℕ} (h1 : x ≠ w) (h2 : y ≠ z) (h3 : x ≠ y) (h4 : x ≠ z)
    (h5 : w ≠ y) (h6 : w ≠ z)
    (ha : arc x y ∈ D) (hb : arc x z ∈ D) (hc : arc w y ∈ D) (hd : arc w z ∈ D) :
    4 ≤ #D := by
  have hab : arc x y ≠ arc x z := fun e ↦ by have := arc_inj e;omega
  have hac : arc x y ≠ arc w y := fun e ↦ by have := arc_inj e;omega
  have had : arc x y ≠ arc w z := fun e ↦ by have := arc_inj e;omega
  have hbc : arc x z ≠ arc w y := fun e ↦ by have := arc_inj e;omega
  have hbd : arc x z ≠ arc w z := fun e ↦ by have := arc_inj e;omega
  have hcd : arc w y ≠ arc w z := fun e ↦ by have := arc_inj e;omega
  have hu : ({arc x y,arc x z,arc w y,arc w z} : Finset Pair) ⊆ D :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  simpa [hab,hac,had,hbc,hbd,hcd] using card_le_card hu

end Erdos272.Faults
