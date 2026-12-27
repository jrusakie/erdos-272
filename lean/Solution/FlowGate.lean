import Solution.FlowBase
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

theorem plain_gap (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (ht : T ∈ Omits F h) :
    (n-1-#T).choose 2 ≤ #(unused n h F) + (n-1-#T)^2/4 := by
  rcases ho with hR|h0
  · obtain ⟨c,v,hw⟩ := wing_exists hf hm hR
    have hu := combined_size hf hm hh hw ht
    have hl := hw.left
    have hv := hw.right
    have hc := hw.mid
    have hn := mem_Icc.mp hh
    have hk : Icc c v ⊆ outside n h := by
      intro x hx
      have := mem_Icc.mp hx
      exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
    have h1 := card_sdiff_add_card_inter T (Icc c v)
    have h5 := card_le_card (show T ∩ Icc c v ⊆ Icc c v from inter_subset_right)
    have h2 := card_le_card (sdiff_subset_sdiff (omit_outside hf ht) (Subset.refl (Icc c v)))
    rw [card_sdiff_of_subset hk,outside_card hh] at h2
    have h3 := Nat.card_Icc c v
    have h4 := shrink_product (i:=c-h-1) (j:=n-v) (r:=n-1-#T) (by omega) h2 (by omega)
    omega
  · have := shortest_gap hf hm hh ht
    rw [no_reserve h0,card_empty] at this
    omega


def mask (e d : ℕ) := e=0 ∨ ¬e ∣ d

namespace Root
variable (p : Root N h F)
include p

lemma test (he : e≠0 → Off F h e) : Test (longRows F h) h (mask e) := by
  refine ⟨?_,?_⟩
  · rintro d k hd (hk|hk)
    · exact .inl hk
    exact .inr (fun hr ↦ hk (hr.trans hd))
  intro S hs
  by_cases hv : e=0
  · obtain ⟨T,ht,_⟩ := p.small
    obtain ⟨w,hw,hn,_⟩ := (test_of_omit p.meet ht).contact _ hs
    exact ⟨w,hw,hn,Or.inl hv⟩
  obtain ⟨w,hw,hn⟩ := disjoint_off (he hv) p.meet (long_sub _ _ hs)
  exact ⟨w,hw,fun hw' ↦ hn (by rw [hw']),Or.inr (fun hd ↦ hn (residue_iff.mpr hd))⟩

lemma issue (ho : Oriented F h) : (secondary F h).Nonempty := by
  obtain ⟨T,hT,hk⟩ := p.small
  have hn := p.large
  have hh := p.flat_limit ho (p.test (e:=0) (by simp))
  have he := plain_gap p.legal p.meet p.board ho hT
  rw [Nat.add_sub_cancel] at he
  have hm := Nat.pow_le_pow_left (show 49*N ≤ 100*(N-#T) by omega) 2
  have hb : (N-#T)^2 ≤ 4*#(unused (N+1) h F)+2*N := by
    have := twice_pairs (N-#T)
    omega
  by_contra! h0
  rw [h0,card_empty] at hh
  linarith only [hm,hb,hh,Nat.mul_le_mul_right N hn,Nat.zero_le N,
    Nat.zero_le (#(held (N+1) h F (mask 0) (mask 0)))]

end Root
end Erdos272.Flow
