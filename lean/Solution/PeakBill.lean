import Solution.NoSurplus

namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims
open scoped Classical
variable {F H K : Family} {h n d x y : ℕ} {S T : Row} {P Q : ℕ → Prop}

structure Full (F : Family) (h d : ℕ) : Prop extends Arms F h d where
  mid : grid h d 1 1 ∈ F

noncomputable def peaks (n h : ℕ) (F H : Family) (P Q : ℕ → Prop) :=
  (windows n h H).filter fun d ↦ Full F h d ∧ ¬ (P (2*d) ∧ Q (2*d))

lemma built_sub : slack n h H ⊆ windows n h H := by
  intro d hd
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  have hd' := (mem_Icc.mp hd).1
  obtain ⟨_,_,_,hm⟩ := (mem_cells hd').mp hb
  refine mem_filter.mpr ⟨hd,(mem_filter.mp ((mem_union.mp hm).resolve_right ?_)).1⟩
  intro hs
  obtain ⟨x,_,hx⟩ := mem_image.mp hs
  have hu : h+d*1 ∈ grid h d 2 2 := in_right (by decide)
  have hv : h+d*2 ∈ grid h d 2 2 := in_right le_rfl
  rw [← hx] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  omega

lemma extend_test (hf : IsArithInterSet n F) (hu : H ⊆ longRows F h)
    (ht : Test H h P) {D : Row} (hd : D ⊆ windows n h H)
    (hv : ∀ d ∈ D, Full F h d → P (2*d)) : Test (enlarge F H h D) h P := by
  refine ⟨fun _ _ hd ↦ ht.down hd,?_⟩
  intro S hs
  rcases mem_union.mp hs with h1|h1
  · exact ht.contact _ h1
  obtain ⟨d,hD,rfl⟩ := mem_image.mp h1
  obtain ⟨hd,hW⟩ := mem_filter.mp (hd hD)
  have hpos := (mem_Icc.mp hd).1
  have hF := long_sub _ _ (hu hW)
  have hh := (window_lim hf hF).1
  obtain ⟨x,hx,_,hx'⟩ := ht.contact _ hW
  have hp := ht.down (grid_dvd (show d*2 < h by omega) hx) hx'
  rcases vacancy_kind F h d hF with hl|hr|⟨_,hm⟩|⟨ha,hm,hw⟩
  · rw [hl,left_eq]
    exact ⟨h-d,by simp,by omega,by rwa [show Nat.dist h (h-d)=d by unfold Nat.dist;omega]⟩
  · rw [hr,right_eq]
    exact ⟨h+d,by simp,by omega,by rwa [show Nat.dist h (h+d)=d by unfold Nat.dist;omega]⟩
  · rw [hm,middle_eq]
    exact ⟨h+d,by simp,by omega,by rwa [show Nat.dist h (h+d)=d by unfold Nat.dist;omega]⟩
  · rw [hw,middle_eq]
    refine ⟨h+2*d,by simp,by omega,?_⟩
    rw [show Nat.dist h (h+2*d)=2*d by unfold Nat.dist;omega]
    exact hv d hD ⟨ha,hm⟩

theorem peak_bill (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hu : H ⊆ longRows F h)
    (hc : Test H h P) (he : Test H h Q) :
    #H ≤ #(allowance H h P Q) + #(peaks n h F H P Q) := by
  let D := windows n h H \ peaks n h F H P Q
  have hd : D ⊆ windows n h H := sdiff_subset
  have hre : ∀ d ∈ D, Full F h d → P (2*d) ∧ Q (2*d) :=
    fun d hD ht ↦ by_contra (fun hn ↦ (mem_sdiff.mp hD).2 (mem_filter.mpr ⟨hd hD,ht,hn⟩))
  obtain ⟨hg,hr,hl,hw,hp,hcard⟩ := enlargement hf hst hu hd
  let G := enlarge F H h D
  have hu' : G ⊆ longRows G h := fun _ h ↦ mem_filter.mpr ⟨h,hr _ h,hl _ h⟩
  have hc' := extend_test hf hu hc hd (fun _ hD ht ↦ (hre _ hD ht).1)
  have he' := extend_test hf hu he hd (fun _ hD ht ↦ (hre _ hD ht).2)
  have h1 := two_tests hh hg hu' hc' he'
  have h2 := card_le_card ((built_sub (h:=h) (n:=n) (H:=G)).trans hw)
  have h3 : allowance G h P Q ⊆ allowance H h P Q := filter_subset_filter _ hp
  have h4 := card_le_card h3
  have h5 : #D + #(peaks n h F H P Q) = #(windows n h H) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  change #G = #H + #D at hcard
  change #G ≤ #(allowance G h P Q) + #(slack n h G) at h1
  omega

end Erdos272.Forks

