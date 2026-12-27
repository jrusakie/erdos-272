import Solution.InteriorOffset

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.tight (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (hu : U ∈ F)
    (lt : Line T e) (lu : Line U e)
    (hmin : ∀ S ∈ F, Line S e → first T ≤ first S)
    (hmax : ∀ S ∈ F, Line S e → last S ≤ last U) :
    ∃ S ∈ F, Line S e ∧ #S=4 ∧ first S=first T ∧ last S=last U := by
  obtain ⟨⟨A,ha,la,ha',ha3⟩,⟨B,hb,lb,hb',hb4⟩⟩ := h.pair_left hp ht lt hmin
  obtain ⟨⟨P,hp',lp,hp'',hp3⟩,⟨Q,hq,lq,hq',hq4⟩⟩ := h.pair_right hp hu lu hmax
  have he := hp.1
  obtain ⟨x,hx⟩ := h.meets A ha P hp'
  have hu' := (site_bounds (mem_inter.mp hx).1).2
  have hl' := (site_bounds (mem_inter.mp hx).2).1
  have h1 := line_final la (by omega)
  have h2 := line_final lp (by omega)
  have h3 := line_final lb (by omega)
  have h4 := line_final lq (by omega)
  have h5 := hmin Q hq lq
  have heq : first Q = first B := by
    by_contra hn
    obtain ⟨z,hz⟩ := h.meets B hb Q hq
    have hu := same_residue lb (first_mem ⟨z,(mem_inter.mp hz).1⟩) (mem_inter.mp hz).1
    have hv := same_residue lq (first_mem ⟨z,(mem_inter.mp hz).2⟩) (mem_inter.mp hz).2
    have hxq := Core.interval lb he (show first B ≤ first Q by omega) (by omega)
      (hv.trans hu.symm)
    have hgap := in_gap lb (first_mem ⟨z,(mem_inter.mp hz).1⟩) (show first B < first Q by omega)
    exact h.offset hp hb hq lb lq hb4 hq4 (by
      by_contra! hne
      exact hgap (by omega) hxq)
  exact ⟨B,hb,lb,hb4,hb',by omega⟩

lemma aligned (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (hu : U ∈ F)
    (lt : Line T e) (lu : Line U e) (ht4 : #T=4)
    (hl : first T ≤ first U) (hr : last U ≤ last T) :
    U=T ∨ (#U=3 ∧ first U=first T) ∨ (#U=3 ∧ first U=first T+e) := by
  have he := hp.1
  have h3 := line_final lt (by omega)
  have h4 := line_final lu (h.four hp hu lu)
  by_cases hh : #U=4
  · exact Or.inl (line_unique lu lt (by omega) (by omega) he)
  by_cases ha : first U=first T
  · exact Or.inr (Or.inl ⟨by omega,ha⟩)
  obtain ⟨z,hz⟩ := h.meets T ht U hu
  have hu' := same_residue lt (first_mem ⟨z,(mem_inter.mp hz).1⟩) (mem_inter.mp hz).1
  have hv := same_residue lu (first_mem ⟨z,(mem_inter.mp hz).2⟩) (mem_inter.mp hz).2
  have hxu := Core.interval lt he hl (by omega) (hv.trans hu'.symm)
  have hgap := in_gap lt (first_mem ⟨z,(mem_inter.mp hz).1⟩) (show first T < first U by omega)
  exact Or.inr (Or.inr ⟨by omega,le_antisymm (by omega) (le_of_not_gt fun h ↦ hgap h hxu)⟩)

lemma start_next (lt : Line T e) (he : 0 < e) (hi : i+1 < #T) : Next T (first T+e*i) e := by
  have hlast := (site_bounds (index_mem lt hi)).2
  rw [Nat.mul_succ] at hlast
  exact advance lt he (index_mem lt (show i < #T by omega)) (by omega)

end Interior
end Erdos272.Diagram
