import Solution.FaultScale
namespace Erdos272.Faults
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver Flow
open scoped Classical
variable {F H : Family} {h n N x y k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}

lemma facing (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n)
    (hy : 60*#(Omits (crooked F) h) ≤ n^2) (hdir : Face F h) : False := by
  have hm := strict_meets (by omega) hf hst
  have ho := faced hdir
  have he := budget hn hu hf hst hh ho
  have hr := reserve_price hf hm ho
  have hz := secondary_price hf hm (enough hn hu hf hst hh hy) (by omega)
  have hc := global hn hu hf hst
  have h2 := twice_pairs (n-1)
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at he hr h2
    linarith only [he,hr,hz,hc,h2,hy,Nat.mul_le_mul_left N hn,hn]

theorem sixty (hn : 8000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) :
    n^2 < 60*#(Omits (crooked F) h) := by
  by_contra! hy
  by_cases hdir : Face F h
  · exact facing hn hu hf hst hh hy hdir
  have hm := strict_meets (by omega) hf hst
  have hs : Omits (crooked (flipFamily n F)) (mirror n h) ⊆
      flipFamily n (Omits (crooked F) h) := by
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,hg⟩ := mem_filter.mp hs
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
    have hu := board_sub hf _ ht
    refine mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,fun he ↦ hg (Reflection.good hu he)⟩,
      fun hw ↦ hx (mem_image_of_mem _ hw)⟩,rfl⟩
  have hc := (card_le_card hs).trans card_image_le
  apply facing hn hu (Reflection.legal hf) (hst.trans_eq (Reflection.card hf.1).symm)
    (Reflection.mirror_mem hh) ((Nat.mul_le_mul_left _ hc).trans hy)
  unfold Face at hdir
  push Not at hdir
  obtain ⟨T,ht,hu⟩ := hdir
  intro S hs
  obtain ⟨R,hr,rfl⟩ := pull_omit hf hh hs
  obtain ⟨x,hx⟩ := hm T (omit_sub _ _ ht) R (omit_sub _ _ hr)
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have he := hu x hx
  have hn : x ≠ h := fun hi ↦ (mem_filter.mp ht).2 (hi ▸ hx)
  have := mem_Icc.mp hh
  exact ⟨mirror n x,mem_image_of_mem _ hx',by unfold mirror;omega⟩

end Erdos272.Faults

