import Solution.EndUpper
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


lemma first_flip (hs : S.Nonempty) : first (flipRow n S) = mirror n (last S) := by
  have he : mirror n (last S) ∈ flipRow n S := mem_image_of_mem _ (last_mem hs)
  apply (site_bounds he).1.antisymm
  obtain ⟨x,hx,hx'⟩ := mem_image.mp (first_mem (show (flipRow n S).Nonempty from ⟨_,he⟩))
  exact hx' ▸ Nat.sub_le_sub_left (site_bounds hx).2 (n+1)

theorem two_maxima_upper (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hl : #((largeRows F).image last) ≤ 2) : #F ≤ erdos_272.answer n := by
  rw [← Reflection.card hf.1]
  apply two_minima_upper hn (Reflection.legal hf)
  apply le_trans _ (card_image_le (f:=mirror n) |>.trans hl)
  apply card_le_card
  intro i hi
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,h3⟩ := mem_filter.mp hs
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
  have ht' : 3 ≤ #T := h3.trans card_image_le
  exact mem_image.mpr ⟨last T,mem_image_of_mem _ (show T ∈ largeRows F from
    mem_filter.mpr ⟨ht,ht'⟩),(first_flip (card_pos.mp (by omega))).symm⟩

theorem two_left_mass (hn : 1 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hG : G ⊆ F) (hl : ∀ S ∈ G, 3 ≤ #S)
    (hr : #(G.image first) ≤ 2) : (n-1)/4 < #(F \ G) := by
  have := two_left (legal_sub hf hG) hl hr
  have := card_sdiff_add_card_eq_card hG
  rw [positive_rounding n hn] at hst
  omega

end Erdos272.EndTransfer
