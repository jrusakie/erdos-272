import Solution.Displaced

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale

variable {F H : Family} {n h x y z d c e : ℕ} {S T : Row}

lemma mirror_mod (hx : x ∈ Icc 1 n) (hy : y ∈ Icc 1 n)
    (he : x%d=y%d) : mirror n x % d = mirror n y % d := by
  apply residue_iff.mpr
  rw [show Nat.dist (mirror n y) (mirror n x) = Nat.dist y x by
    have := (mem_Icc.mp hx).2
    have := (mem_Icc.mp hy).2
    unfold Nat.dist mirror
    omega]
  exact residue_iff.mp he

lemma mirror_back (hx : x ∈ Icc 1 n) : mirror n (mirror n x)=x := by
  have := (mem_Icc.mp hx).2
  unfold mirror
  omega

lemma flip_band (hs : S ⊆ Icc 1 n) (hb : Band d S) : Band d (flipRow n S) := by
  refine ⟨hb.1.image _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mirror_mod (hs hi) (hs hj) (hb.2.1 _ hi _ hj)
  · intro x hx y hy z hl hr he
    have h1 := (mem_Icc.mp (Reflection.sub hs hx)).1
    have h2 := (mem_Icc.mp (Reflection.sub hs hy)).2
    have hz : z ∈ Icc 1 n := mem_Icc.mpr ⟨h1.trans hl,hr.trans h2⟩
    have he' := mirror_mod hz (Reflection.sub hs hx) he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [mirror_back (hs hi)] at he'
    have h3 := (mem_Icc.mp (hs hi)).2
    have h4 := (mem_Icc.mp (hs hj)).2
    have hz' : mirror n z ∈ S := hb.2.2 _ hj _ hi _
      (by unfold mirror at *;omega) (by unfold mirror at *;omega)
      (he'.trans (hb.2.1 _ hi _ hj))
    exact mem_image.mpr ⟨_,hz',mirror_back hz⟩

lemma flip_step (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hi : SameStep (Omits F h) d) : SameStep (Omits (flipFamily n F) (mirror n h)) d := by
  intro A ha B hb hne
  obtain ⟨S,hs,rfl⟩ := pull_omit hf hh ha
  obtain ⟨T,ht,rfl⟩ := pull_omit hf hh hb
  have hs' := board_sub hf _ (omit_sub F h hs)
  have ht' := board_sub hf _ (omit_sub F h ht)
  rw [Reflection.inter hs' ht']
  exact flip_band (inter_subset_left.trans hs') (hi hs ht (fun h ↦ hne (h ▸ rfl)))

lemma left_shell (hh : h ∈ Icc 1 n) (hd : 0 < d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hi : SameStep (Omits F h) d)
    (hr : S ∈ Omits F h) (hb : Band d S) (hl : last S < h) (he : h%d=first S%d) :
    #F ≤ n.choose 2 + 1 := by
  have ha := board_sub hf _ (omit_sub _ _ hr)
  have hb' := flip_band ha hb
  obtain ⟨x,hx,hx'⟩ := mem_image.mp (first_mem hb'.1)
  change mirror n x = first (flipRow n S) at hx'
  have hi' := flip_step hf hh hi
  have ht : mirror n h < first (flipRow n S) := by
    rw [← hx']
    have := (site_bounds hx).2
    have := (mem_Icc.mp hh).2
    unfold mirror
    omega
  have he' : mirror n h%d=first (flipRow n S)%d := by
    rw [← hx']
    exact mirror_mod hh (ha hx) (he.trans (hb.2.1 _ (first_mem hb.1) _ hx))
  have hm' : Meets (flipFamily n F) := by
    intro A hA B hB
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hB
    rw [Reflection.inter (board_sub hf _ hR) (board_sub hf _ hW)]
    exact (hm R hR W hW).image _
  have bound := right_shell (Reflection.mirror_mem hh) hd (Reflection.legal hf) hm' hi'
    (flip_omit hf hh hr) hb' ht he'
  rwa [Reflection.card hf.1] at bound

end Erdos272.Lanes
