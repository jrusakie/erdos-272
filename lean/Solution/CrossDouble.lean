import Solution.CrossRuns

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D N s : ℕ} {S T : Row}

lemma toll_max (hh : h ∈ Icc 1 n) (d : ℕ) : #(toll n h d) ≤ (n/d).choose 2 := by
  have he : insert h (Scale.aligned h d (outside n h)) ⊆ column n d h := by
    refine insert_subset (mem_filter.mpr ⟨hh,rfl⟩) ?_
    exact filter_subset_filter _ (outside_sub n h)
  have hn : h ∉ Scale.aligned h d (outside n h) :=
    fun ht ↦ notMem_erase h _ (mem_filter.mp ht).1
  have hu := (card_le_card he).trans (column_size _ _ _)
  rw [card_insert_of_notMem hn] at hu
  rw [toll,edges_exact]
  exact Nat.choose_le_choose 2 (by omega)

lemma Dual.double (c : Dual n h x y F) (ho : displaced F h x (y-x))
    (hm : m ∈ steps F h (y-x)) (he : e ∈ steps F h (y-x)) :
    rate n m + rate n e < #(goodRows F h) + (n/m.lcm e).choose 2 := by
  have h1 := c.room (fees_bound c.board c.legal (Subset.refl _) (c.test ho hm) (c.test ho he))
  have h2 := toll_min c.board (mem_Icc.mp (mem_filter.mp hm).1).1
  have h3 := toll_min c.board (mem_Icc.mp (mem_filter.mp he).1).1
  have h4 := card_le_card (toll_sub n h m e)
  have hs : toll n h m ∩ toll n h e ⊆ toll n h (m.lcm e) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hl,hr⟩ := mem_inter.mp hp
    exact toll_mem.mpr ⟨(toll_mem.mp hl).1,Nat.lcm_dvd (toll_mem.mp hl).2 (toll_mem.mp hr).2⟩
  have h5 := (card_le_card hs).trans (toll_max c.board _)
  have h6 := card_union_add_card_inter (toll n h m) (toll n h e)
  have h7 := save n h e (mem_Icc.mp (mem_filter.mp hm).1).1
  have h8 := Nat.zero_le ((n-1)/4/m)
  omega

end Erdos272.Cross
