import Solution.CorePack

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

lemma Pack.common_line (c : Pack F n d j l f) (hA : A ⊆ F)
    (h : ∀ S ∈ A, Block (f S) d j a) (hz : z ∈ A.biUnion f) : z%d=a%d := by
  obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
  exact same_residue (c.line _ (hA hs)) hz (h S hs).initial

lemma inner (hd : 0 < d) (hp : Line P d)
    (hx : x ∈ P) (hy : y ∈ P) (h1 : x ≤ p) (h2 : p ≤ y) (hr : p%d=x%d) : p ∈ P :=
  interval hp hd ((site_bounds hx).1.trans h1) (h2.trans (site_bounds hy).2)
    (hr.trans (same_residue hp hx (first_mem ⟨x,hx⟩)))

lemma Pack.pivot (c : Pack F n d j l f) :
    ∃ p, ∀ A ⊆ F, Clique A f d j → n/d+1+j < #A → p ∈ A.biUnion f := by
  let P := fun u ↦ ∃ B ⊆ F, Clique B f d j ∧ n/d+1+j < #B ∧ last (B.biUnion f) = u
  by_cases h : ∃ u, P u
  swap
  · exact ⟨0,fun A hA ha hl ↦ (h ⟨_,A,hA,ha,hl,rfl⟩).elim⟩
  let p := Nat.find h
  obtain ⟨B,hB,hb,hk,hp⟩ := Nat.find_spec h
  change last (B.biUnion f) = p at hp
  refine ⟨p,?_⟩
  intro A hA ha hl
  obtain ⟨z,hz⟩ := c.clique_meet hA ha hl hB hb hk
  obtain ⟨hzA,hzB⟩ := mem_inter.mp hz
  have hh : p ≤ last (A.biUnion f) := Nat.find_min' h ⟨A,hA,ha,hl,rfl⟩
  have hpB : p ∈ B.biUnion f := hp ▸ last_mem ⟨z,hzB⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hr := (c.common_line hB hb hpB).trans (c.common_line hB hb hzB).symm
  rcases le_total a p with ht|ht
  · obtain ⟨S,hs,hu⟩ := mem_biUnion.mp (last_mem (show (A.biUnion f).Nonempty from ⟨z,hzA⟩))
    exact mem_biUnion.mpr ⟨S,hs,inner c.pos (c.line _ (hA hs)) (ha S hs).initial hu ht hh
      (hr.trans (c.common_line hA ha hzA))⟩
  · obtain ⟨S,hs,hu⟩ := mem_biUnion.mp hzA
    exact mem_biUnion.mpr ⟨S,hs,inner c.pos (c.line _ (hA hs)) hu (ha _ hs).initial
      ((site_bounds hzB).2.trans hp.le) ht hr⟩

lemma Pack.neighbor (c : Pack F n d j l f) (hs : S ∈ F) (hp : p ∈ f S) :
    Duel.Neighbor S p d := by
  have h := c.line _ hs
  have hl := h.1
  have hu := (c.top _ hs).sub
  refine ⟨hu hp,?_⟩
  obtain ⟨i,hi,he⟩ := (at_first h _).mp hp
  cases i with
  | zero =>
    rw [mul_zero,add_zero] at he
    exact Or.inr (hu ((at_first h _).mpr ⟨1,by omega,by rw [mul_one,he]⟩))
  | succ i =>
    rw [Nat.mul_succ,← add_assoc] at he
    exact Or.inl (hu ((at_first h _).mpr ⟨i,by omega,by omega⟩))

def Light (F : Family) (n d j : ℕ) (f : Row → Row) :=
  ∀ A ⊆ F, Clique A f d j → #A ≤ n/d+1+j

lemma Pack.remove (c : Pack F n d j l f) :
    ∃ A ⊆ F, #F ≤ 2*n + #A ∧ Light A n d j f := by
  obtain ⟨p,hp⟩ := c.pivot
  let A := F.filter fun S ↦ ¬ Duel.Neighbor S p d
  have hs : A ⊆ F := filter_subset _ _
  refine ⟨A,hs,?_,?_⟩
  · have he : #(F.filter (fun S ↦ Duel.Neighbor S p d)) + #A = #F :=
      card_filter_add_card_filter_not (s:=F) _
    have := Duel.neighbor_limit c.legal c.crooked c.pos p
    omega
  · intro B hB hb
    by_contra! h
    obtain ⟨S,hS,he⟩ := mem_biUnion.mp (hp B (hB.trans hs) hb h)
    exact (mem_filter.mp (hB hS)).2 (c.neighbor (hs (hB hS)) he)

end Erdos272.Core
