import Solution.GapWeight

/- A double count under a uniform size bound. The two gap groups
   may use different pitches. A site outside its row's axis can
   serve as a contact in at most one row of a group. -/
namespace Erdos272.Duel
open Finset Gaps
open scoped Classical

variable {F A B : Family} {n x y d e z k : ℕ} {S T : Row}

noncomputable def spread (A : Family) (x d : ℕ) := A.biUnion fun S ↦ axis S x d

noncomputable def outHits (S : Row) (B : Family) (y e : ℕ) :=
  B.filter fun T ↦ (S ∩ loose T y e).Nonempty

lemma hits_small (hf : IsArithInterSet n F) (he : 0 < e) (hB : B ⊆ group F e y)
    (S : Row) : #(outHits S B y e) ≤ #S := by
  have hh : ∀ T ∈ outHits S B y e, ∃ z, z ∈ S ∧ z ∈ loose T y e := by
    intro T ht
    obtain ⟨z,hz⟩ := (mem_filter.mp ht).2
    exact ⟨z,mem_inter.mp hz⟩
  choose! f h using hh
  apply card_le_card_of_injOn f (fun T ht ↦ (h _ ht).1)
  intro T ht U hu heq
  have ht' := hB (mem_filter.mp ht).1
  have hu' := hB (mem_filter.mp hu).1
  by_contra hn
  have ha := loose_away he (legal_sub hf (group_sub F e y)) (group_next F e y)
    ht' hu' hn
  exact disjoint_left.mp ha (h T ht).2 (heq.symm ▸ (mem_sdiff.mp (h U hu).2).1)

lemma duel_site (hm : Meets F) (hA : A ⊆ group F d x) (hB : B ⊆ group F e y)
    (hd : Disjoint (spread A x d) (spread B y e)) (hs : S ∈ A) (ht : T ∈ B) :
    T ∈ outHits S B y e ∨ S ∈ outHits T A x d := by
  obtain ⟨z,hz⟩ := hm S (group_sub F d x (hA hs)) T (group_sub F e y (hB ht))
  obtain ⟨hzs,hzt⟩ := mem_inter.mp hz
  by_cases hu : z ∈ axis T y e
  · have hn : z ∉ axis S x d := fun h ↦ disjoint_left.mp hd
      (mem_biUnion.mpr ⟨S,hs,h⟩) (mem_biUnion.mpr ⟨T,ht,hu⟩)
    exact Or.inr (mem_filter.mpr ⟨hs,z,mem_inter.mpr ⟨hzt,mem_sdiff.mpr ⟨hzs,hn⟩⟩⟩)
  · exact Or.inl (mem_filter.mpr ⟨ht,z,mem_inter.mpr ⟨hzs,mem_sdiff.mpr ⟨hzt,hu⟩⟩⟩)

lemma duel_count (hf : IsArithInterSet n F) (hm : Meets F)
    (hk : ∀ S ∈ F, #S ≤ k) (hd : 0 < d) (he : 0 < e)
    (hA : A ⊆ group F d x) (hB : B ⊆ group F e y)
    (hu : Disjoint (spread A x d) (spread B y e)) :
    #A * #B ≤ #A*k + #B*k := by
  have hh : #A * #B ≤
      ∑ S ∈ A, ∑ T ∈ B,
        ((if T ∈ outHits S B y e then 1 else 0)+(if S ∈ outHits T A x d then 1 else 0)) := by
    have hi : ∑ _S ∈ A, ∑ _T ∈ B, (1:ℕ) = #A * #B := by simp
    rw [← hi]
    apply sum_le_sum
    intro S hs
    apply sum_le_sum
    intro T ht
    rcases duel_site hm hA hB hu hs ht with h|h
    · rw [ite_eq_left h];omega
    · rw [ite_eq_left h];omega
  simp only [sum_add_distrib] at hh
  rw [sum_comm (s:=A) (t:=B) (f:=fun S T ↦ if S ∈ outHits T A x d then 1 else 0)] at hh
  have hx : ∀ S ∈ A, (∑ T ∈ B, if T ∈ outHits S B y e then 1 else 0) ≤ k := by
    intro S hs
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card (show B.filter (· ∈ outHits S B y e) ⊆ outHits S B y e from
      fun _ h ↦ (mem_filter.mp h).2)).trans ((hits_small hf he hB S).trans
        (hk _ (group_sub F d x (hA hs))))
  have hy : ∀ T ∈ B, (∑ S ∈ A, if S ∈ outHits T A x d then 1 else 0) ≤ k := by
    intro T ht
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card (show A.filter (· ∈ outHits T A x d) ⊆ outHits T A x d from
      fun _ h ↦ (mem_filter.mp h).2)).trans ((hits_small hf hd hA T).trans
        (hk _ (group_sub F e y (hB ht))))
  simpa only [sum_const,smul_eq_mul] using hh.trans (Nat.add_le_add (sum_le_sum hx) (sum_le_sum hy))

theorem duel (hf : IsArithInterSet n F) (hm : Meets F)
    (hk : ∀ S ∈ F, #S ≤ k) (hd : 0 < d) (he : 0 < e)
    (hA : A ⊆ group F d x) (hB : B ⊆ group F e y)
    (ha : 2*k < #A) (hb : 2*k < #B) :
    (spread A x d ∩ spread B y e).Nonempty := by
  by_contra hn
  have hu := duel_count hf hm hk hd he hA hB (disjoint_left.mpr (fun _ hz hz' ↦ hn ⟨_,mem_inter.mpr ⟨hz,hz'⟩⟩))
  have h1 := Nat.mul_lt_mul_of_pos_left hb (show 0 < #A by omega)
  have h2 := Nat.mul_lt_mul_of_pos_left ha (show 0 < #B by omega)
  linarith only [hu,h1,h2]

end Erdos272.Duel
