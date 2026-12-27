import Solution.BillTheorem
import Solution.TwoGenuine

namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance
open scoped Classical
variable {F H : Family} {h n x y g t d z : ℕ} {S T : Row}

lemma unit_band : Band 1 S ↔ Ordinary S := by
  constructor
  · intro hb
    have hu := first_mem hb.1
    have hv := last_mem hb.1
    refine ⟨first S,last S,(site_bounds hv).1,?_⟩
    ext z
    rw [mem_Icc]
    exact ⟨site_bounds,fun h ↦ hb.2.2 _ hu _ hv z h.1 h.2 (by omega)⟩
  rintro ⟨i,j,h,rfl⟩
  refine ⟨⟨i,mem_Icc.mpr ⟨le_rfl,h⟩⟩,fun _ _ _ _ ↦ by omega,?_⟩
  intro u hu v hv w h1 h2 _
  exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans h1,h2.trans (mem_Icc.mp hv).2⟩

lemma unit_shell (F : Family) : #(shells F 1) ≤ #(reserved F) := by
  rw [reserved_size]
  apply card_le_card
  intro S hs
  obtain ⟨hs,hb,T,ht,hc,h1,h2⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,T,ht,unit_band.mp hb,unit_band.mp hc,h1,h2⟩

lemma RailSet.unit (r : RailSet n h x g 1 t F H) :
    #(crooked (Omits F h)) + #(leaves n h F) + #H ≤ n + #(reserved (Omits F h)) := by
  obtain ⟨f,hf⟩ := r.select
  have he : RailSet.collisions n h x g F H f = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨_,hu,T,ht,hn,hz⟩ := r.free hf hs
    exact hu.odd r.gap r.span (by decide) (r.grid ht) (r.avoids ht) hn hz
  have h1 := r.spare hf
  rw [he,card_empty,RailSet.fringe,card_sdiff_of_subset r.contained] at h1
  have := r.strips
  have := unit_shell (Omits F h)
  have := r.c.npos
  omega

noncomputable def secondary (F : Family) (h : ℕ) := goodRows F h \ rail F h 1

lemma secondary_mem : S ∈ secondary F h ↔ S ∈ Omits F h ∧ Good S ∧ ¬ Ordinary S := by
  simp only [secondary,goodRows,rail,mem_sdiff,mem_filter,unit_band]
  exact ⟨fun ⟨⟨hs,hg⟩,hn⟩ ↦ ⟨hs,hg,fun ho ↦ hn ⟨⟨hs,hg⟩,ho⟩⟩,
    fun ⟨hs,hg,hn⟩ ↦ ⟨⟨hs,hg⟩,fun ht ↦ hn ht.2⟩⟩

namespace Dual
variable (c : Dual n h x y F)
include c

theorem unit_cover : #(Omits F h)+#(leaves n h F) ≤
    n + #(reserved (Omits F h)) + #(secondary F h) := by
  have hu : rail F h 1 ⊆ goodRows F h := filter_subset _ _
  have h1 : #(goodRows F h) + #(crooked (Omits F h)) = #(Omits F h) :=
    card_filter_add_card_filter_not (s:=Omits F h) Good
  rw [secondary,card_sdiff_of_subset hu]
  rcases (rail F h 1).eq_empty_or_nonempty with h0|⟨S,hs⟩
  · rw [h0,card_empty]
    have := c.avoid
    have := c.npos
    omega
  obtain ⟨_,_,_,ha⟩ := c.makeRail (by decide : 0<1) (by omega) (mem_filter.mp hs).1 (mem_filter.mp hs).2
  have := ha.unit
  omega

theorem pressure : (n-1).choose 2 + (n-1)/4 <
    #(longRows F h) + #(reserved (Omits F h)) + #(secondary F h) := by
  have hf := root_partition c.legal c.meet (card_pos.mp ((by decide : 0 < 2).trans_le c.multi))
  have hs := c.strict.trans_le hf
  have hn := c.npos
  rw [positive_rounding n hn] at hs
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  have := c.unit_cover
  omega

lemma ordinary_right (hx : h < x) : Oriented F h := by
  rcases (ordinaryRows (Omits F h)).eq_empty_or_nonempty with h0|⟨S,hs⟩
  · exact Or.inr h0
  obtain ⟨hs,ho⟩ := mem_filter.mp hs
  have ht := all_leaves c.meet hs c.left
  refine Or.inl ⟨S,hs,ho,?_⟩
  by_contra! hu
  apply (mem_filter.mp hs).2
  rw [regular ho]
  exact mem_Icc.mpr ⟨hu,hx.le.trans (site_bounds ht).2⟩

lemma aligned_right (hx : h < x) (hb : Band d S) (he : x%d=h%d) (hs : S ∈ Omits F h) :
    ∀ z ∈ S, h < z := by
  have hx' := all_leaves c.meet hs c.left
  intro z hz
  exact lt_of_not_ge (fun hu ↦ (mem_filter.mp hs).2
    (hb.2.2 z hz x hx' h hu hx.le (he.symm.trans (hb.2.1 _ hx' _ hz))))

lemma no_triangle (hx : h < x) (hs : S ∈ Omits F h) : 3 ≤ #S := by
  by_contra! hl
  have hc := all_leaves (n:=n) c.meet hs
  have he : ({x,y} : Row) = S := eq_of_subset_of_card_le
    (insert_subset (hc c.left) (singleton_subset_iff.mpr (hc c.right))) (by simp [c.order.ne];omega)
  have hxb := outside_sub _ _ (mem_filter.mp c.left).1
  have h1 : h ∈ leaves n x F := mem_filter.mpr ⟨mem_erase.mpr ⟨hx.ne,c.board⟩,
    by rw [pair_comm];exact (mem_filter.mp c.left).2⟩
  have h2 : y ∈ leaves n x F := mem_filter.mpr ⟨mem_erase.mpr
    ⟨c.order.ne',outside_sub _ _ (mem_filter.mp c.right).1⟩,he.symm ▸ omit_sub _ _ hs⟩
  exact c.strict.not_ge (crossing_pairs_upper hxb c.legal h1 h2 hx c.order)

end Dual
end Erdos272.Cross
