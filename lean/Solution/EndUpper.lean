import Solution.EndMerge
import Solution.TwoCovers
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


theorem two_left (hf : IsArithInterSet n F)
    (hl : ∀ S ∈ F, 3 ≤ #S) (hr : #(F.image first) ≤ 2) :
    #F ≤ 1+n.choose 2 := by
  by_cases h2 : #F ≤ 1
  · omega
  have hm := legal_meets hf (by omega)
  obtain ⟨R,hr',hmin⟩ := exists_min_image F first (card_pos.mp (by omega))
  let h := first R
  have hh : h ∈ Icc 1 n := board_sub hf R hr'
    (first_mem (card_pos.mp (by have := hl R hr';omega)))
  have hb : Base (Through F h) h := by
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    exact ⟨hl S hs,(site_bounds hx).1.antisymm (hmin S hs)⟩
  have he (S : Row) (hs : S ∈ Omits F h) : h < first S := by
    have hu := omit_sub _ _ hs
    apply lt_of_le_of_ne (hmin S hu)
    intro hh'
    apply (mem_filter.mp hs).2
    rw [show h=first S from hh']
    exact first_mem (card_pos.mp (by have := hl _ hu;omega))
  rcases eq_empty_or_nonempty (Omits F h) with ha|⟨T,ht⟩
  · exact uniform hf hm hb (by rw [ha];simp [Base]) hh (Nat.lt_succ_self h)
  have hc : #(F.image first |>.erase h) ≤ 1 := by
    rw [card_erase_of_mem (show h ∈ F.image first from mem_image_of_mem _ hr')]
    omega
  have hu (S : Row) (hs : S ∈ Omits F h) : first S ∈ (F.image first).erase h :=
    mem_erase.mpr ⟨(he S hs).ne',mem_image_of_mem _ (omit_sub _ _ hs)⟩
  exact uniform hf hm hb (fun _ hs ↦
    ⟨hl _ (omit_sub _ _ hs),card_le_one.mp hc _ (hu _ hs) _ (hu T ht)⟩) hh (he T ht)

def largeRows (F : Family) := F.filter fun S ↦ 3 ≤ #S

theorem two_minima_upper (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hl : #((largeRows F).image first) ≤ 2) : #F ≤ erdos_272.answer n := by
  by_cases h7 : n ≤ 7
  · exact upper_seven hn h7 hf
  by_contra! hst
  have he : F ⊆ largeRows F ∪ pairRows F := by
    intro S hs
    have := strict_minimum hn hf hst S hs
    simp only [largeRows,pairRows,mem_union,mem_filter,hs,true_and]
    omega
  have hs := (card_le_card he).trans (card_union_le _ _)
  have hp : #(pairRows F) ≤ 1 := pairs_le_one hf hst
  have hv := two_left (legal_sub hf (show largeRows F ⊆ F from filter_subset _ _))
    (fun _ h ↦ (mem_filter.mp h).2) hl
  rw [positive_rounding n hn] at hst
  omega

end Erdos272.EndTransfer
