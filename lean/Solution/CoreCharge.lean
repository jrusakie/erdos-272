import Solution.CoreTerms

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

def keys (f : Row → Row) (S : Row) := insert (first (f S)) (S \ f S)
noncomputable def targets (F : Family) (U : Row) (g : Row → Row) :=
  U.biUnion fun z ↦ F.filter fun T ↦ z ∈ g T

lemma target_hit {g : Row → Row} (ht : T ∈ F) (hz : z ∈ U) (hz' : z ∈ g T) :
    T ∈ targets F U g := mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨ht,hz'⟩⟩

lemma target_card {g : Row → Row} (h : ∀ z, #(F.filter (fun T ↦ z ∈ g T)) ≤ k) :
    #(targets F U g) ≤ #U*k := by
  have he := sum_le_sum (s:=U) (fun z _ ↦ h z)
  rw [sum_const,smul_eq_mul] at he
  exact card_biUnion_le.trans he

lemma common_first (hd : 0 < d) (hp : Line P d) (hq : Line Q d)
    (hz : z ∈ P) (hz' : z ∈ Q) (hh : first Q ≤ first P) : first P ∈ Q := by
  have hu := first_mem (show P.Nonempty from ⟨_,hz⟩)
  have hv := first_mem (show Q.Nonempty from ⟨_,hz'⟩)
  exact inner hd hq hv hz' hh (site_bounds hz).1
    ((same_residue hp hu hz).trans (same_residue hq hz' hv))

lemma Pack.encounter (c : Pack F n d j l f) (hs : S ∈ F) (ht : T ∈ F) :
    T ∈ targets F (keys f S) f ∨ S ∈ targets F (keys f T) f ∨
      T ∈ targets F (S \ f S) (fun U ↦ U \ f U) := by
  obtain ⟨z,hz⟩ := c.meet _ hs _ ht
  obtain ⟨hzs,hzt⟩ := mem_inter.mp hz
  by_cases hu : z ∈ f S
  · by_cases hv : z ∈ f T
    · rcases le_total (first (f T)) (first (f S)) with h|h
      · exact Or.inl (target_hit ht (mem_insert_self _ _)
          (common_first c.pos (c.line _ hs) (c.line _ ht) hu hv h))
      · exact Or.inr (Or.inl (target_hit hs (mem_insert_self _ _)
          (common_first c.pos (c.line _ ht) (c.line _ hs) hv hu h)))
    · exact Or.inr (Or.inl (target_hit hs (mem_insert_of_mem (mem_sdiff.mpr ⟨hzt,hv⟩)) hu))
  · by_cases hv : z ∈ f T
    · exact Or.inl (target_hit ht (mem_insert_of_mem (mem_sdiff.mpr ⟨hzs,hu⟩)) hv)
    · exact Or.inr (Or.inr (target_hit ht (mem_sdiff.mpr ⟨hzs,hu⟩) (mem_sdiff.mpr ⟨hzt,hv⟩)))

lemma Pack.term_cost (c : Pack F n d j l f) (hc : Light F n d j f) (hs : S ∈ F) :
    #(targets F (keys f S) f) ≤ (j+1)*(2*(n/d+1+j)) :=
  (target_card (c.uses hc)).trans (Nat.mul_le_mul_right _
    ((card_insert_le _ _).trans (Nat.succ_le_succ (c.cheap _ hs))))

lemma Pack.tag_cost (c : Pack F n d j l f) (hs : S ∈ F) :
    #(targets F (S \ f S) (fun U ↦ U \ f U)) ≤ j*(n/(l-j-1)) :=
  (target_card (g:=fun U ↦ U \ f U) c.shared_limit).trans (Nat.mul_le_mul_right _ (c.cheap _ hs))

end Erdos272.Core
