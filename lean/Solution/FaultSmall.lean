import Solution.FaultPrice
import Solution.GapUniform

namespace Erdos272.Faults
open Finset Intervals Erdos272.Star Scale Balance
open scoped Classical
variable {F H : Family} {n h x y z d k t : ℕ} {S T : Row}

lemma separate_covers (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hs : Covers F S) (ht : Covers F T) (hd : ∀ x ∈ S, ∀ y ∈ T, x ≠ y) :
    #F ≤ #S*(#T*n) := by
  apply through_cover hs
  intro x hx
  apply through_cover (show Covers (Through F x) T from fun _ h ↦ ht _ (through_sub _ _ h))
  intro y hy
  have ha := (through_sub (Through F x) y).trans (through_sub F x)
  exact Duel.through_two (legal_sub hf ha) (fun _ h ↦ hn _ (ha h))
    (fun _ h ↦ ⟨(mem_filter.mp (through_sub _ _ h)).2,(mem_filter.mp h).2⟩)
    (fun _ ↦ hd x hx y hy)

lemma avoid_cover (hm : Meets F) (hs : S ∈ F) (h : ℕ) :
    Covers (Omits (crooked F) h) (S.erase h) := by
  intro T ht
  obtain ⟨x,hx⟩ := hm _ (crooked_sub _ (omit_sub _ _ ht)) _ hs
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have hn : x ≠ h := fun he ↦ (mem_filter.mp ht).2 (he ▸ hx)
  exact ⟨_,mem_inter.mpr ⟨hx,mem_erase.mpr ⟨hn,hx'⟩⟩⟩

lemma common_two (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : S ∈ F) (ht : T ∈ F)
    (hu : #(S.erase h)*(#(T.erase h)*n) < #(Omits (crooked F) h)) :
    (T ∩ S.erase h).Nonempty := by
  by_contra he
  have ha := (omit_sub (crooked F) h).trans (crooked_sub F)
  refine hu.not_ge (separate_covers (legal_sub hf ha) (fun _ h ↦ crooked_rows _ _ (omit_sub _ _ h))
    (avoid_cover hm hs h) (avoid_cover hm ht h) ?_)
  rintro x hx y hy rfl
  exact he ⟨_,mem_inter.mpr ⟨(mem_erase.mp hy).2,hx⟩⟩

lemma small_price (hf : IsArithInterSet n F) (hm : Meets F)
    (hu : 9*n < #(Omits (crooked F) h)) :
    #(small F h) ≤ 3*n := by
  let G := small F h
  have ha : G ⊆ longRows F h := (filter_subset _ _).trans (crooked_sub _)
  have hb : ∀ S ∈ G, #(S.erase h) ≤ 3 := by
    intro S hs
    rw [card_erase_of_mem (long_center _ _ _ (ha hs))]
    have : #S ≤ 4 := (mem_filter.mp hs).2
    omega
  rcases G.eq_empty_or_nonempty with h0|⟨S,hs⟩
  · simpa only [show small F h = ∅ from h0,card_empty] using Nat.zero_le (3*n)
  have hc : Covers G (S.erase h) := by
    intro T ht
    apply common_two hf hm (long_sub _ _ (ha hs)) (long_sub _ _ (ha ht))
    exact lt_of_le_of_lt (Nat.mul_le_mul (hb S hs) (Nat.mul_le_mul_right _ (hb T ht))) (by omega)
  apply (through_cover hc (k:=n) ?_).trans (Nat.mul_le_mul_right _ (hb S hs))
  intro x hx
  have hs' := (through_sub G x).trans ha
  exact Duel.through_two (legal_sub hf (hs'.trans (long_sub _ _)))
    (fun _ h ↦ crooked_rows _ _ (mem_filter.mp (through_sub _ _ h)).1)
    (fun _ h ↦ ⟨(mem_filter.mp h).2,long_center _ _ _ (hs' h)⟩)
    (fun _ ↦ (mem_erase.mp hx).1)

end Erdos272.Faults

