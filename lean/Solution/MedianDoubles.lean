import Solution.MedianSeven
namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {S T P Q : Row} {p a b d e i j x y : ℕ}

lemma meets_left (hd : 0 < d) (hp : a+3*d ≤ p) (hu : runs a d 6 ⊆ S)
    (hx : (a,a+2*d) ∈ (quad S).image (quadCode p)) :
    runs a d 6 ∈ (sept S).image (takeSix p) := by
  obtain ⟨⟨i,j⟩,hj,he⟩ := mem_image.mp hx
  obtain ⟨_,_,hi,_,hz⟩ := quad_mem.mp hj
  simp only [quadCode] at he
  have he' : 3*j-2*i=a+6*d := by split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  rw [he'] at hz
  exact mem_image.mpr ⟨_,mem_sept.mpr ⟨extend_end hu hz,run_card _ hd _,run_good _ hd (by decide)⟩,
    by rw [takeSix_run,ite_eq_left hp]⟩

lemma meets_right (hd : 0 < d) (hp : p < a+3*d) (hu : runs a d 6 ⊆ S)
    (hx : (a+3*d,a+5*d) ∈ (quad S).image (quadCode p)) :
    runs a d 6 ∈ (sept S).image (takeSix p) := by
  obtain ⟨⟨i,j⟩,hj,he⟩ := mem_image.mp hx
  obtain ⟨hz,_,hi,_,_⟩ := quad_mem.mp hj
  simp only [quadCode] at he
  have ⟨he',hp'⟩ : i+d=a ∧ ¬i+3*d ≤ p := by
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  exact mem_image.mpr ⟨_,mem_sept.mpr ⟨extend_start hu hz he',run_card _ hd _,run_good _ hd (by decide)⟩,
    by rw [takeSix_run,ite_eq_right hp',he']⟩

lemma doubles_map (p : ℕ) (S : Row) :
    windows S ⊆ (sept S).image (takeSix p) ∪ (doubles S p).image (recoverSix p) := by
  intro P hp
  obtain ⟨a,d,hd,rfl,hu⟩ := as_window hp
  have hc : ∀ i < 6, a+i*d ∈ S := fun i hi ↦ by rw [mul_comm i];exact hu (at_run _ _ hi)
  apply mem_union.mpr
  apply or_iff_not_imp_left.mpr
  intro hn
  by_cases hw : a+3*d ≤ p
  · have h0 := hc 0 (by decide)
    simp only [zero_mul,add_zero] at h0
    have hh : (a,a+2*d) ∈ unfilled S p :=
      mem_sdiff.mpr ⟨mem_union.mpr (.inl (mem_edges.mpr
        ⟨mem_filter.mpr ⟨h0,by omega⟩,mem_filter.mpr ⟨hc 2 (by decide),by omega⟩,by omega⟩)),
        fun h ↦ hn (meets_left hd hw hu h)⟩
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,_,hc 1 (by decide),?_⟩,?_⟩
    · dsimp;omega
    · simp [recoverSix,show a<p by omega,show 2*d/2=d by omega]
  have hh : (a+3*d,a+5*d) ∈ unfilled S p :=
    mem_sdiff.mpr ⟨mem_union.mpr (.inr (mem_edges.mpr
      ⟨mem_filter.mpr ⟨hc 3 (by decide),by omega⟩,mem_filter.mpr ⟨hc 5 (by decide),by omega⟩,by omega⟩)),
      fun h ↦ hn (meets_right hd (by omega) hu h)⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hh,_,hc 4 (by decide),?_⟩,?_⟩
  · dsimp;omega
  · simp only [recoverSix,ite_eq_right (by omega : ¬a+3*d<p),
      show (a+5*d-(a+3*d))/2=d by omega,Nat.add_sub_cancel]

lemma doubles_bound (p : ℕ) (S : Row) :
    #(windows S) ≤ #(sept S)+#(doubles S p) :=
  (card_le_card (doubles_map p S)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end Erdos272.Diagram
