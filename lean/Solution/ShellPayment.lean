import Solution.CrossReplace

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale Reflection
open scoped Classical
variable {F H : Family} {h n x y d : ℕ} {S T : Row}

lemma pay_right (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hm : Meets F) (hr : S ∈ Omits F h) (hb : Band d S)
    (hl : h < first S) (he : h%d=first S%d) :
    #(longRows F h) + #(shells (Omits F h) d) ≤ (n-1).choose 2 := by
  obtain ⟨c,hc⟩ := shell_cut hf hm hr hb hl he
  have h1 := flexible_cost hf hc
  have h2 := exterior hh hf (shell_edges (h:=h) (d:=d) hf)
  rw [distinct_ends (meets_sub hm (omit_sub _ _))] at h2
  omega

lemma flip_mono (hf : IsArithInterSet n F) (hs : H ⊆ F) {G : Family}
    (ht : ∀ S ∈ H, flipRow n S ∈ G) : #H ≤ #G := by
  refine card_le_card_of_injOn (flipRow n) ht ?_
  intro S hS T hT he
  exact (invol (board_sub hf _ (hs hS))).symm.trans
    ((congrArg (flipRow n) he).trans (invol (board_sub hf _ (hs hT))))

lemma flip_ends (_hu : S ⊆ Icc 1 n) (hs : S.Nonempty) :
    first (flipRow n S)=mirror n (last S) ∧ last (flipRow n S)=mirror n (first S) := by
  have he := site_bounds (mem_image_of_mem (mirror n) (last_mem hs))
  have he' := site_bounds (mem_image_of_mem (mirror n) (first_mem hs))
  have hp : (flipRow n S).Nonempty := hs.image _
  obtain ⟨x,hx,hx'⟩ := mem_image.mp (first_mem hp)
  obtain ⟨y,hy,hy'⟩ := mem_image.mp (last_mem hp)
  change mirror n x = first (flipRow n S) at hx'
  change mirror n y = last (flipRow n S) at hy'
  change first (flipRow n S) ≤ mirror n (last S) ∧ _ at he
  change _ ∧ mirror n (first S) ≤ last (flipRow n S) at he'
  exact ⟨le_antisymm he.1 (by rw [← hx'];unfold mirror;exact Nat.sub_le_sub_left (site_bounds hx).2 _),
    le_antisymm (by rw [← hy'];unfold mirror;exact Nat.sub_le_sub_left (site_bounds hy).1 _) he'.2⟩

lemma pay_left (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hm : Meets F) (hr : S ∈ Omits F h) (hb : Band d S)
    (hl : last S < h) (he : h%d=first S%d) :
    #(longRows F h) + #(shells (Omits F h) d) ≤ (n-1).choose 2 := by
  have ha := board_sub hf _ (omit_sub _ _ hr)
  have he' : mirror n h%d=first (flipRow n S)%d := by
    rw [(flip_ends ha hb.1).1]
    exact mirror_mod hh (ha (last_mem hb.1)) (he.trans (hb.2.1 _ (first_mem hb.1) _ (last_mem hb.1)))
  have ht : mirror n h < first (flipRow n S) := by
    rw [(flip_ends ha hb.1).1]
    have := (mem_Icc.mp hh).2
    unfold mirror
    omega
  have hm' : Meets (flipFamily n F) := by
    intro A hA B hB
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hA
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hB
    rw [Reflection.inter (board_sub hf _ hR) (board_sub hf _ hW)]
    exact (hm R hR W hW).image _
  apply le_trans _ (pay_right (mirror_mem hh) (Reflection.legal hf) hm' (flip_omit hf hh hr)
    (flip_band ha hb) ht he')
  apply Nat.add_le_add
  · apply flip_mono hf (long_sub _ _)
    intro R hR
    obtain ⟨hr,hh,h3⟩ := mem_filter.mp hR
    refine mem_filter.mpr ⟨mem_image_of_mem _ hr,mem_image_of_mem _ hh,?_⟩
    have hcard : #(flipRow n (flipRow n R)) ≤ #(flipRow n R) := card_image_le
    rw [invol (board_sub hf _ hr)] at hcard
    exact h3.trans hcard
  · apply flip_mono hf ((filter_subset _ _).trans (omit_sub _ _))
    intro R hR
    obtain ⟨hr,hb,T,ht,hb',h1,h2⟩ := mem_filter.mp hR
    have hu := board_sub hf _ (omit_sub _ _ hr)
    have hv := board_sub hf _ (omit_sub _ _ ht)
    refine mem_filter.mpr ⟨flip_omit hf hh hr,flip_band hu hb,_,flip_omit hf hh ht,flip_band hv hb',?_⟩
    rw [(flip_ends hu hb.1).1,(flip_ends hu hb.1).2,(flip_ends hv hb'.1).1,(flip_ends hv hb'.1).2]
    have := (mem_Icc.mp (hu (last_mem hb.1))).2
    have := (mem_Icc.mp (hv (first_mem hb'.1))).2
    unfold mirror
    omega

theorem pay_shells (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hm : Meets F) (hr : S ∈ Omits F h) (hb : Band d S) (he : h%d=first S%d) :
    #(longRows F h) + #(shells (Omits F h) d) ≤ (n-1).choose 2 := by
  rcases lt_or_ge h (first S) with hl|hl
  · exact pay_right hh hf hm hr hb hl he
  exact pay_left hh hf hm hr hb (lt_of_not_ge (fun hu ↦ (mem_filter.mp hr).2
    (hb.2.2 _ (first_mem hb.1) _ (last_mem hb.1) h hl hu he))) he

end Erdos272.Lanes
