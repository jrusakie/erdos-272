import Solution.PeakBill
import Solution.AnyPitch

namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims
open scoped Classical
variable {F H K : Family} {h n d x y m : ℕ} {S T : Row} {P Q : ℕ → Prop}

lemma Full.pair (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : S ∈ Omits F h) (h2 : #S = 2)
    (hd : 0 < d) (ha : Full F h d) :
    (∃ i ∈ S, ∃ j ∈ S, i < h ∧ h < j) ∧
    (∀ i ∈ S, d ≤ Nat.dist h i) ∧ ∃ i ∈ S, Nat.dist h i = d := by
  obtain ⟨hl,hr,_⟩ := ha.toArms.trace hf hm hd hs
  have hh := (ha.toArms.bounds hf).1
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ S, i+d ≤ h :=
    hl.elim (fun h ↦ ⟨_,h,by omega⟩) (fun h ↦ ⟨_,h,by omega⟩)
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ S, h+d ≤ j :=
    hr.elim (fun h ↦ ⟨_,h,by omega⟩) (fun h ↦ ⟨_,h,by omega⟩)
  have he : S = ({i,j} : Row) := (eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [h2,show i ≠ j by omega])).symm
  have hc : h-d ∈ S ∨ h+d ∈ S := triplet hm hs ha.mid (by simp [middle_eq])
  refine ⟨⟨i,hi,j,hj,by omega,by omega⟩,?_,?_⟩
  · intro z hz
    rw [he,mem_insert,mem_singleton] at hz
    unfold Nat.dist
    omega
  · rcases hc with hw|hw
    · exact ⟨_,hw,by unfold Nat.dist;omega⟩
    exact ⟨_,hw,by unfold Nat.dist;omega⟩

lemma peak_single (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : S ∈ Omits F h) (h2 : #S = 2) (H : Family) (P Q : ℕ → Prop) :
    #(peaks n h F H P Q) ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hd,h1,_⟩ := mem_filter.mp hd
  obtain ⟨he,h2',_⟩ := mem_filter.mp he
  obtain ⟨_,h3,i,hi,hi'⟩ := Full.pair hf hm hs h2 (mem_Icc.mp (mem_filter.mp hd).1).1 h1
  obtain ⟨_,h4,j,hj,hj'⟩ := Full.pair hf hm hs h2 (mem_Icc.mp (mem_filter.mp he).1).1 h2'
  exact le_antisymm ((h3 j hj).trans_eq hj') ((h4 i hi).trans_eq hi')

lemma straddled_two (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hx : x ∈ leaves n h F) (hy : y ∈ leaves n h F)
    (hxy : y=x+2) (hx' : x < h) (hy' : h < y) : #F ≤ erdos_272.answer n := by
  apply one_pitch_upper hh (by decide : 0 < 2) hf
  intro S hs T ht hne
  have hg : Good (S ∩ T) := hf.2 (omit_sub _ _ hs) (omit_sub _ _ ht) hne
  have hx'' := mem_inter.mpr ⟨all_leaves hm hs hx,all_leaves hm ht hx⟩
  have hy'' := mem_inter.mpr ⟨all_leaves hm hs hy,all_leaves hm ht hy⟩
  have he : 2 ≤ #(S ∩ T) := by
    have hu : ({x,y} : Row) ⊆ S ∩ T := insert_subset hx'' (singleton_subset_iff.mpr hy'')
    simpa [show x ≠ y by omega] using card_le_card hu
  obtain ⟨a,e,he',heq⟩ := Check.run_set he hg
  have hu : S ∩ T ⊆ Check.runs a e #(S ∩ T) := heq.le
  have hd := (Check.segment_iff he' (hu hx'') (hu hy'') (hx'.trans hy').le le_rfl).mp (hu hy'')
  have hl := Nat.le_of_dvd (show 0 < y-x by omega) hd
  have hn : e ≠ 1 := by
    intro he
    have hu' := (Check.segment_iff he' (hu hx'') (hu hy'') hx'.le hy'.le).mpr
      (show e ∣ h-x by rw [he];exact one_dvd _)
    exact (mem_filter.mp hs).2 (mem_inter.mp (heq.ge hu')).1
  have hb := run_band a #(S ∩ T) he' (by omega)
  rw [show e=2 by omega] at hb heq
  exact (congrArg (Band 2) heq).mpr hb

lemma peak_zero (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hm : Meets F)
    (hst : erdos_272.answer n < #F) (hx : x ∈ leaves n h F) (hy : y ∈ leaves n h F)
    (hxy : y=x+2) (hs : ({x,y} : Row) ∈ Omits F h) (H : Family) (P Q : ℕ → Prop) :
    peaks n h F H P Q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hd,h1,_⟩ := mem_filter.mp hd
  obtain ⟨⟨i,hi,j,hj,hl,hr⟩,_⟩ :=
    Full.pair hf hm hs (by simp [show x ≠ y by omega]) (mem_Icc.mp (mem_filter.mp hd).1).1 h1
  simp only [mem_insert,mem_singleton] at hi hj
  exact hst.not_ge (straddled_two hh hf hm hx hy hxy (by omega) (by omega))

end Erdos272.Forks

