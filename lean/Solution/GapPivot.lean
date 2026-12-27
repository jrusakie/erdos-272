import Solution.GapDuel

namespace Erdos272.Duel
open Finset Gaps Intervals
open scoped Classical

variable {F A B : Family} {n x y d e z k p : ℕ} {S T : Row}

def Neighbor (S : Row) (p d : ℕ) := p ∈ S ∧ (p-d ∈ S ∨ p+d ∈ S)

lemma displace (hr : p % d = x % d) (hc : x ≤ p) :
    ∃ w, p = x+d*w := by
  refine ⟨p/d-x/d,?_⟩
  have he := Nat.mod_add_div p d
  rw [hr] at he
  rw [Nat.mul_sub]
  have := Nat.mod_add_div x d
  omega

lemma above (hd : 0 < d) (hr : p % d = x % d) (hp : x < p) (hz : z ∈ axis S x d)
    (hu : p ≤ z) : Neighbor S p d := by
  obtain ⟨i,hi⟩ := displace hr hp.le
  rcases (mem_filter.mp hz).2 with ⟨j,hj,_⟩|⟨j,hj,h⟩
  · omega
  have h0 : i ≠ 0 := by intro e;rw [e,mul_zero] at hi;omega
  have he : i ≤ j := Nat.le_of_mul_le_mul_left (by omega) hd
  refine ⟨hi.symm ▸ h i he,Or.inl ?_⟩
  have he' : p-d = x+d*(i-1) := by
    have := Nat.mul_le_mul_left d (show 1 ≤ i by omega)
    rw [Nat.mul_sub,mul_one]
    rw [mul_one] at this
    omega
  exact he'.symm ▸ h (i-1) (by omega)

lemma below (hd : 0 < d) (hr : p % d = x % d) (hp : p < x) (hz : z ∈ axis S x d)
    (hl : z ≤ p) : Neighbor S p d := by
  obtain ⟨i,hi⟩ := displace hr.symm hp.le
  rcases (mem_filter.mp hz).2 with ⟨j,hj,h⟩|⟨j,hj,_⟩
  swap
  · omega
  have h0 : i ≠ 0 := by intro e;rw [e,mul_zero] at hi;omega
  have he : i ≤ j := Nat.le_of_mul_le_mul_left (by omega) hd
  have he' : p+d = x-d*(i-1) := by
    have := Nat.mul_le_mul_left d (show 1 ≤ i by omega)
    rw [Nat.mul_sub,mul_one]
    rw [mul_one] at this
    omega
  exact ⟨(show x-d*i=p by omega) ▸ h i he,Or.inr (he'.symm ▸ h (i-1) (by omega))⟩

lemma spread_line (hz : z ∈ spread A x d) : z % d = x % d := by
  obtain ⟨S,_,hs⟩ := mem_biUnion.mp hz
  exact residue (mem_filter.mp hs).2

lemma pivot (hf : IsArithInterSet n F) (hm : Meets F)
    (hk : ∀ S ∈ F, #S ≤ k) (hd : 0 < d) :
    ∃ p, ∀ x A, A ⊆ group F d x → 2*k < #A → ∃ S ∈ A, Neighbor S p d := by
  let P := fun u ↦ ∃ x A, A ⊆ group F d x ∧ 2*k < #A ∧ last (spread A x d) = u
  by_cases h : ∃ u, P u
  swap
  · exact ⟨0,fun x A hA ha ↦ (h ⟨_,x,A,hA,ha,rfl⟩).elim⟩
  let p := Nat.find h
  obtain ⟨y,B,hB,hb,hp⟩ := Nat.find_spec h
  change last (spread B y d) = p at hp
  refine ⟨p,?_⟩
  intro x A hA ha
  obtain ⟨z,hz⟩ := duel hf hm hk hd hd hA hB ha hb
  obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
  have hBp : p ∈ spread B y d := hp ▸ last_mem ⟨z,hzB⟩
  have hr : p % d = x % d :=
    (spread_line hBp).trans ((spread_line hzB).symm.trans (spread_line hzA))
  rcases lt_trichotomy x p with hlt|heq|hgt
  · have hu : p ≤ last (spread A x d) := Nat.find_min' h ⟨x,A,hA,ha,rfl⟩
    obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp (last_mem (show (spread A x d).Nonempty from ⟨z,hzA⟩))
    exact ⟨S,hs,above hd hr hlt hz' hu⟩
  · subst x
    obtain ⟨S,hs,_⟩ := mem_biUnion.mp hzA
    have hn := group_next F d p S (hA hs)
    exact ⟨S,hs,hn.1,Or.inr hn.2.1⟩
  · have hl := (site_bounds hzB).2.trans hp.le
    obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hzA
    exact ⟨S,hs,below hd hr hgt hz' hl⟩

end Erdos272.Duel
