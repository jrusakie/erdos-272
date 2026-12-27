import Solution.PitchOrder

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

structure ContactCut (F : Family) (D : Finset Pair) (h c : ℕ) : Prop where
  right : h < c
  reach : ∀ S ∈ longRows F h, ∃ y ∈ S, c ≤ y
  position : ∀ p ∈ D, h < p.1 ∧ p.1 < c ∧ c < p.2
  step : ∀ p ∈ D, ∀ S ∈ longRows F h, p ∈ edges S →
    ∃ z ∈ S, p.1 < z ∧ z < p.2 ∧ p.2-z ∣ p.2-p.1

variable {F H : Family} {n h x y z d c : ℕ} {S T : Row} {D : Finset Pair}

lemma short_fault (hf : IsArithInterSet n F) (hs : S ∈ longRows F h) (hg : ¬ Good S)
    (hc : ContactCut F D h c) : (faults S h D).Nonempty := by
  obtain ⟨p,hp,_⟩ := off_fault (D:=∅) (H:=longRows F h) (h:=h) (e:=0)
    (.inl rfl) hs (board_sub hf _ (long_sub _ _ hs)) (long_center _ _ _ hs) hg (by
      have hh := long_center _ _ _ hs
      have ht := long_size _ _ _ hs
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(S.erase h) by rw [card_erase_of_mem hh];omega)
      exact ⟨z,(mem_erase.mp hz).2,by simpa using (mem_erase.mp hz).1⟩)
  obtain ⟨⟨a,b⟩,hp,hmin⟩ := exists_min_image (faults S h ∅) (fun p ↦ p.2-p.1) ⟨p,hp⟩
  obtain ⟨he,⟨ha,hb,_⟩,hn⟩ := mem_filter.mp hp
  refine ⟨(a,b),mem_filter.mpr ⟨he,⟨ha,hb,?_⟩,hn⟩⟩
  intro hd
  obtain ⟨z,hz,hl,hr,hdv⟩ := hc.step _ hd _ hs he
  have hh : h < a := (hc.position _ hd).1
  have hb' := (mem_edges.mp he).2.1
  have hw : ¬ witnessed h S z b := by
    rintro ⟨A,hA,hgA,hhA,hzA,hbA⟩
    exact hn ⟨A,hA,hgA,hhA,close_step hgA hhA hzA hbA hh.le (hl.trans hr) hr hdv,hbA⟩
  have hu : (z,b) ∈ faults S h ∅ := mem_filter.mpr
    ⟨mem_edges.mpr ⟨hz,hb',hr⟩,⟨(hh.trans hl).ne',hb,notMem_empty _⟩,hw⟩
  have hbad : b-a ≤ b-z := hmin _ hu
  change a < z at hl
  change z < b at hr
  omega

lemma frame_all (hf : IsArithInterSet n F)
    (ha : ∀ S ∈ longRows F h, ¬ Good S → (faults S h D).Nonempty)
    (hs : S ∈ frame (longRows F h) h D) : Good S := by
  by_contra hn
  obtain ⟨ht,hu⟩ := mem_filter.mp hs
  obtain ⟨p,hp⟩ := ha _ ht hn
  obtain ⟨T,ht',hne,he⟩ := hu p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1
  exact hne (exclusive hf ht ht' hp he)

lemma good_interval (hl : x ≤ y) : Good (Icc x y) := by
  have he : Icc x y = Check.runs x 1 (y-x+1) := by
    ext z
    simp only [mem_Icc,Check.runs,mem_image,mem_range,one_mul]
    constructor
    · intro hz
      exact ⟨z-x,by omega,by omega⟩
    · rintro ⟨a,ha,rfl⟩
      omega
  rw [he]
  exact Diagram.run_good x (by decide) (by omega)

theorem flexible_cost (hf : IsArithInterSet n F) (hc : ContactCut F D h c) :
    #(longRows F h) ≤ #(budget (longRows F h) h D) := by
  let G := frame (longRows F h) h D
  have hsub : G ⊆ longRows F h := frame_sub _ _ _
  have hg : ∀ S ∈ G, Good S :=
    fun _ hs ↦ frame_all hf (fun _ ht hn ↦ short_fault hf ht hn hc) hs
  have hu : Cut G D h c := by
    refine ⟨hc.right,fun _ hs ↦ hc.reach _ (hsub hs),hc.position,?_⟩
    rintro ⟨a,b⟩ hp S hs he
    obtain ⟨z,hz,hl,hr,_⟩ := hc.step _ hp _ (hsub hs) he
    obtain ⟨hx,_,hab⟩ := mem_edges.mp he
    exact ⟨⟨z,hz,hl,hr⟩,Check.meet_good (hg _ hs) (good_interval hab.le)
      ⟨a,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨le_rfl,hab.le⟩⟩⟩⟩
  have h1 := cut_bound (legal_sub hf (hsub.trans (long_sub _ _)))
    (fun _ hs ↦ long_center _ _ _ (hsub hs)) hu (fun _ hs ↦ long_size _ _ _ (hsub hs))
  have h2 := peel_cut (longRows F h) h D
  unfold G at h1
  omega

end Erdos272.Lanes
