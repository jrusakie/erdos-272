import Solution.SixWindows

namespace Erdos272.Diagram
open Finset Check
variable {S T P Q : Row} {a b d e i j k : ℕ}

lemma at_run (a d : ℕ) (h : i < k) : a+d*i ∈ runs a d k :=
  mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

lemma pitch_le (hd : 0 < d) (_he : 0 < e)
    (h : #(runs a d 6 \ runs b e 6) ≤ 2) : e ≤ d := by
  by_contra! hde
  have hn : ∀ i < 3, ∃ j ∈ ({2*i,2*i+1} : Row),
      a+d*j ∈ runs a d 6 \ runs b e 6 := by
    intro i hi
    by_cases h : a+d*(2*i) ∈ runs b e 6
    · refine ⟨2*i+1,by simp,mem_sdiff.mpr ⟨at_run _ _ (by omega),?_⟩⟩
      intro h'
      obtain ⟨u,_,hu⟩ := mem_image.mp h
      obtain ⟨v,_,hv⟩ := mem_image.mp h'
      rw [mul_add,mul_one] at hv
      have hvu : u < v := lt_of_not_ge (fun hh ↦ by
        have := Nat.mul_le_mul_left e hh;omega)
      have := Nat.mul_le_mul_left e (show u+1 ≤ v by omega)
      rw [mul_add,mul_one] at this
      omega
    · exact ⟨_,mem_insert_self _ _,mem_sdiff.mpr ⟨at_run _ _ (by omega),h⟩⟩
  obtain ⟨i,hi,hi'⟩ := hn 0 (by decide)
  obtain ⟨j,hj,hj'⟩ := hn 1 (by decide)
  obtain ⟨k,hk,hk'⟩ := hn 2 (by decide)
  simp only [mem_insert,mem_singleton] at hi hj hk
  have hij := Nat.mul_lt_mul_of_pos_left (show i<j by omega) hd
  have hjk := Nat.mul_lt_mul_of_pos_left (show j<k by omega) hd
  have hs : ({a+d*i,a+d*j,a+d*k} : Row) ⊆ runs a d 6 \ runs b e 6 :=
    insert_subset hi' (insert_subset hj' (singleton_subset_iff.mpr hk'))
  have hc := (card_le_card hs).trans h
  simp (disch := simp only [mem_insert,mem_singleton];omega) only
    [card_insert_of_notMem,card_singleton] at hc
  omega

lemma lost_two (h : #S ≤ 8) (hp : P ⊆ S) (hq : Q ⊆ S) (hc : #Q = 6) :
    #(P \ Q) ≤ 2 := by
  have ht := card_sdiff_add_card_eq_card hq
  have hu : P \ Q ⊆ S \ Q :=
    fun _ hx ↦ mem_sdiff.mpr ⟨hp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have := card_le_card hu
  omega

lemma overlap (h : #S ≤ 8) (hp : runs a d 6 ⊆ S) (hq : runs b e 6 ⊆ S)
    (hd : 0 < d) (he : 0 < e) : d=e :=
  le_antisymm (pitch_le he hd (lost_two h hq hp (run_card _ hd _)))
    (pitch_le hd he (lost_two h hp hq (run_card _ he _)))

lemma further (h : #S ≤ 8) (hp : runs a d 6 ⊆ S) (hq : runs b d 6 ⊆ S)
    (hd : 0 < d) (hab : a < b) : a+d*6 ∈ S := by
  have hi : (runs a d 6 ∩ runs b d 6).Nonempty := by
    apply card_pos.mp
    have := lost_two h hp hq (run_card _ hd _)
    have hh := card_sdiff_add_card_inter (runs a d 6) (runs b d 6)
    rw [run_card _ hd] at hh
    omega
  obtain ⟨u,hu⟩ := hi
  obtain ⟨hu,hv⟩ := mem_inter.mp hu
  obtain ⟨i,hi,hu⟩ := mem_image.mp hu
  obtain ⟨j,hj,hv⟩ := mem_image.mp hv
  have hij : j < i := lt_of_not_ge (fun h ↦ by have := Nat.mul_le_mul_left d h;omega)
  have := mem_range.mp hi
  apply hq
  refine mem_image.mpr ⟨j+(6-i),mem_range.mpr (by omega),?_⟩
  rw [mul_add]
  have hh := Nat.mul_sub_left_distrib d 6 i
  have := Nat.mul_le_mul_left d (show i ≤ 6 by omega)
  omega

end Erdos272.Diagram
