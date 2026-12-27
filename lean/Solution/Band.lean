import Solution.PitchOrder

namespace Erdos272.Lanes
open Finset Intervals

variable {n h x y z d : ℕ} {S T : Row} {F : Family}

lemma pack_as (n : ℕ) (hd : 0 < d) (hb : Band d S) :
    pack n d S = Icc (code n d (first S)) (code n d (last S)) := by
  have ha := first_mem hb.1
  have hc := last_mem hb.1
  ext u
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨(ordered hd (hb.2.1 _ ha _ hx)).mpr (site_bounds hx).1,
      (ordered hd (hb.2.1 _ hx _ hc)).mpr (site_bounds hx).2⟩
  · intro hu
    obtain ⟨hl,hr⟩ := mem_Icc.mp hu
    let j := u-code n d (first S)
    let w := first S+d*j
    have he : code n d w=u := (code_mul _ _ _ hd).trans (Nat.add_sub_of_le hl)
    have hm : w%d=first S%d := by simp [w,Nat.add_mul_mod_self_left]
    have hw : w ∈ S := hb.2.2 _ ha _ hc w (Nat.le_add_right _ _)
      ((ordered hd (hm.trans (hb.2.1 _ ha _ hc))).mp (he.le.trans hr)) hm
    exact mem_image.mpr ⟨w,hw,he⟩

lemma pack_ordinary (n : ℕ) (hd : 0 < d) (hb : Band d S) : Ordinary (pack n d S) := by
  have ha := first_mem hb.1
  have hc := last_mem hb.1
  exact ⟨_,_,(ordered hd (hb.2.1 _ ha _ hc)).mpr (site_bounds hc).1,pack_as n hd hb⟩

lemma same_lane (hs : S ⊆ Icc 1 n) (ho : Ordinary (pack n d S)) :
    ∀ x ∈ S, ∀ y ∈ S, x%d=y%d := by
  obtain ⟨a,b,hab,he⟩ := ho
  have hres : ∀ i, a ≤ i → i ≤ b →
      ∀ x ∈ S, code n d x=i → ∀ y ∈ S, code n d y=a → x%d=y%d := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hl hr x hx hx' y hy hy'
      by_cases hi : a=i
      · exact eqres (mem_Icc.mp (hs hx)).2 (mem_Icc.mp (hs hy)).2 (by omega) (by omega)
      have hm : i-1 ∈ pack n d S := by rw [he];exact mem_Icc.mpr (by omega)
      obtain ⟨z,hz,hz'⟩ := mem_image.mp hm
      have huu := eqres (mem_Icc.mp (hs hz)).2 (mem_Icc.mp (hs hx)).2
        (show code n d z ≤ code n d x by omega) (by omega)
      exact huu.symm.trans (ih (i-1) (by omega) (by omega) (by omega) _ hz hz' _ hy hy')
  have hp (x : ℕ) (hx : x ∈ S) : a ≤ code n d x ∧ code n d x ≤ b := by
    apply mem_Icc.mp
    rw [← he]; exact mem_image_of_mem _ hx
  have hb : a ∈ pack n d S := by
    rw [he]
    exact mem_Icc.mpr ⟨le_rfl,hab⟩
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hb
  intro x hx y hy
  exact (hres _ (hp _ hx).1 (hp _ hx).2 x hx rfl z hz hz').trans
    (hres _ (hp _ hy).1 (hp _ hy).2 y hy rfl z hz hz').symm

lemma band_pack (hd : 0 < d) (hs : S ⊆ Icc 1 n) (ho : Ordinary (pack n d S)) :
    Band d S := by
  have hu := same_lane hs ho
  have hn := ordinary_pos ho
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi,_⟩ := mem_image.mp hj
  refine ⟨⟨_,hi⟩,hu,?_⟩
  intro x hx y hy z hl hr he
  have hz : z ∈ Icc 1 n := mem_Icc.mpr ⟨(mem_Icc.mp (hs hx)).1.trans hl,
    hr.trans (mem_Icc.mp (hs hy)).2⟩
  apply lift_code hd hs _ hz
  have hm := site_bounds (show code n d x ∈ pack n d S from mem_image_of_mem _ hx)
  have hk := site_bounds (show code n d y ∈ pack n d S from mem_image_of_mem _ hy)
  rw [regular ho]
  exact mem_Icc.mpr ⟨hm.1.trans ((ordered hd he.symm).mpr hl),
    ((ordered hd (he.trans (hu x hx y hy))).mpr hr).trans hk.2⟩

lemma pack_ends (hd : 0 < d) (hb : Band d S) (n : ℕ) :
    first (pack n d S) = code n d (first S) ∧ last (pack n d S) = code n d (last S) := by
  have h0 := ordinary_pos (pack_ordinary n hd hb)
  have ha := first_mem h0
  have hc := last_mem h0
  have hi : ∀ t ∈ pack n d S, t ∈ Icc (code n d (first S)) (code n d (last S)) :=
    fun _ ht ↦ (pack_as n hd hb).le ht
  exact ⟨le_antisymm (site_bounds (show code n d (first S) ∈ pack n d S from
    mem_image_of_mem _ (first_mem hb.1))).1 (mem_Icc.mp (hi _ ha)).1,le_antisymm (mem_Icc.mp (hi _ hc)).2
    (site_bounds (show code n d (last S) ∈ pack n d S from mem_image_of_mem _ (last_mem hb.1))).2⟩

end Erdos272.Lanes
