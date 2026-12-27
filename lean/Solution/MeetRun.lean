import Solution.SixWindows

namespace Erdos272.Check
open Finset Diagram
variable {S T P : Row} {n a d k u v x : ℕ} {F : Family}

lemma segment_iff (hd : 0 < d) (hu : u ∈ runs a d k) (hv : v ∈ runs a d k)
    (hux : u ≤ x) (hxv : x ≤ v) :
    x ∈ runs a d k ↔ d ∣ x-u := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  constructor
  · intro hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact ⟨t-i,by rw [Nat.mul_sub_left_distrib];omega⟩
  · rintro ⟨t,he⟩
    have hh : a+d*(i+t) = x := by rw [mul_add];omega
    have hle : i+t ≤ j := le_of_not_gt (fun h ↦ by
      have := Nat.mul_lt_mul_of_pos_left h hd;omega)
    exact mem_image.mpr ⟨i+t,mem_range.mpr (hle.trans_lt (mem_range.mp hj)),hh⟩

lemma meet_good (hs : Good S) (ht : Good T) (hn : (S ∩ T).Nonempty) :
    Good (S ∩ T) := by
  have hp := card_pos.mpr hn
  by_cases h : #(S ∩ T) = 1
  · obtain ⟨a,ha⟩ := card_eq_one.mp h
    simpa [ha,runs] using run_good a (show 0<1 by decide) (show 0<1 by decide)
  have hc : 2 ≤ #(S ∩ T) := by omega
  obtain ⟨a,d,hd,hs'⟩ := run_set (hc.trans (card_le_card inter_subset_left)) hs
  obtain ⟨b,e,he,ht'⟩ := run_set (hc.trans (card_le_card inter_subset_right)) ht
  let u := (S ∩ T).min' hn
  let v := (S ∩ T).max' hn
  have hu : u ∈ S ∩ T := min'_mem _ _
  have hv : v ∈ S ∩ T := max'_mem _ _
  have huv : u ≤ v := min'_le _ _ hv
  let q := d.lcm e
  have hq : 0 < q := Nat.lcm_pos hd he
  have hm (x : ℕ) (hux : u ≤ x) (hxv : x ≤ v) : x ∈ S ∩ T ↔ q ∣ x-u := by
    obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
    have hS : x ∈ S ↔ d ∣ x-u :=
      (congrArg (fun R ↦ x ∈ R) hs').to_iff.trans
        (segment_iff hd (hs' ▸ hu₁) (hs' ▸ hv₁) hux hxv)
    have hT : x ∈ T ↔ e ∣ x-u :=
      (congrArg (fun R ↦ x ∈ R) ht').to_iff.trans
        (segment_iff he (ht' ▸ hu₂) (ht' ▸ hv₂) hux hxv)
    rw [mem_inter,hS,hT,Nat.lcm_dvd_iff]
  have heq : S ∩ T = runs u q ((v-u)/q+1) := by
    ext x
    constructor
    · intro hx
      have hl : u ≤ x := min'_le _ _ hx
      have hr : x ≤ v := le_max' _ _ hx
      obtain ⟨i,hi⟩ := (hm x hl hr).mp hx
      have hi' : i ≤ (v-u)/q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm];omega)
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by omega⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hl := (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [mul_comm] at hl
      exact (hm _ (by omega) (by omega)).mpr ⟨i,by omega⟩
  rw [heq]
  exact run_good _ hq (Nat.succ_pos _)

lemma covered (hf : IsArithInterSet n F) (hp : Good P) (hs : S ∈ F)
    (hu : P ⊆ S) (ht : T ∈ F) (hn : (P ∩ T).Nonempty) : Good (P ∩ T) := by
  by_cases he : S=T
  · subst T; rwa [inter_eq_left.mpr hu]
  have heq : P ∩ T = P ∩ (S ∩ T) := by rw [← inter_assoc,inter_eq_left.mpr hu]
  exact heq.symm ▸ meet_good hp (hf.2 hs ht he) (heq ▸ hn)

end Erdos272.Check
