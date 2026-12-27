import Solution.Shapes

namespace Erdos272.Diagram
open Finset
variable {S : Row}

lemma tight_of_counts (hn : S.Nonempty)
    (hc : 1 + (#S).choose 2 ≤ #S + #(tri S) + #(quad S)) : Tight S := by
  rw [← edge_exact] at hc
  exact le_antisymm (diagram_bound hn) hc

lemma extract_run (hg : Good S) (h : 2 ≤ #S) :
    ∃ a d, 0 < d ∧ ∀ j < #S, a+d*j ∈ S := by
  obtain ⟨l,_,hl⟩ := hg
  have he : (#S : ℕ∞) = l := by simpa using hl.card
  obtain ⟨a,d,heq⟩ := hl.eq
  have hd : 0 < d := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at heq
    have hu : S ⊆ {a} := by
      intro x hx
      change x ∈ SetLike.coe S at hx
      rw [heq] at hx
      obtain ⟨i,_,rfl⟩ := hx
      simp
    have hc := card_le_card hu
    rw [card_singleton] at hc
    omega
  refine ⟨a,d,hd,?_⟩
  intro i hi
  change _ ∈ SetLike.coe S
  rw [heq]
  exact ⟨i,he ▸ ENat.natCast_lt_natCast.mpr hi,by simp [Nat.mul_comm]⟩

lemma triplet {a b c : ℕ} (i : a ∈ S) (j : b ∈ S) (k : c ∈ S)
    (h : a < b) (e : a+c = 2*b) : (a,b) ∈ tri S :=
  tri_mem.mpr ⟨i,j,h,by rwa [show 2*b-a=c by omega]⟩

lemma quartet {a b c d : ℕ} (i : a ∈ S) (j : b ∈ S) (k : c ∈ S) (l : d ∈ S)
    (h : a < b) (e : a+c = 2*b) (e' : b+d=2*c) : (a,b) ∈ quad S :=
  mem_filter.mpr ⟨triplet i j k h e,by change 3*b-2*a ∈ S; rwa [show 3*b-2*a=d by omega]⟩

lemma tight3 {a b c : ℕ} (hs : #S = 3) (i : a ∈ S) (j : b ∈ S) (k : c ∈ S)
    (h : a < b) (e : a+c = 2*b) : Tight S := by
  apply tight_of_counts ⟨a,i⟩
  have ht := card_pos.mpr (show (tri S).Nonempty from ⟨_,triplet i j k h e⟩)
  rw [hs,show (3:ℕ).choose 2 = 3 by decide]
  omega

lemma tight4 {a b c d : ℕ} (hs : #S = 4) (i : a ∈ S) (j : b ∈ S) (k : c ∈ S)
    (l : d ∈ S) (h : a < b) (e : a+c = 2*b) (e' : b+d=2*c) : Tight S := by
  apply tight_of_counts ⟨a,i⟩
  have hu : ({(a,b),(b,c)} : Finset (ℕ × ℕ)) ⊆ tri S :=
    insert_subset (triplet i j k h e) (singleton_subset_iff.mpr (triplet j k l (by omega) e'))
  have ht : 2 ≤ #(tri S) := by simpa [h.ne] using card_le_card hu
  have hq := card_pos.mpr (show (quad S).Nonempty from ⟨_,quartet i j k l h e e'⟩)
  rw [hs,show (4:ℕ).choose 2 = 6 by decide]
  omega

lemma tight5 {a b c d e : ℕ} (hs : #S = 5) (i : a ∈ S) (j : b ∈ S) (k : c ∈ S)
    (l : d ∈ S) (m : e ∈ S) (h : a < b) (u : a+c=2*b) (v : b+d=2*c)
    (w : c+e=2*d) : Tight S := by
  apply tight_of_counts ⟨a,i⟩
  have hu : ({(a,b),(b,c),(c,d),(a,c)} : Finset (ℕ × ℕ)) ⊆ tri S :=
    insert_subset (triplet i j k h u) (insert_subset (triplet j k l (by omega) v)
      (insert_subset (triplet k l m (by omega) w) (singleton_subset_iff.mpr
      (triplet i k m (by omega) (by omega)))))
  have hv : ({(a,b),(b,c)} : Finset (ℕ × ℕ)) ⊆ quad S :=
    insert_subset (quartet i j k l h u v) (singleton_subset_iff.mpr (quartet j k l m (by omega) v w))
  have ht : 4 ≤ #(tri S) := by
    simpa [h.ne,show b ≠ c by omega,show a ≠ c by omega,show c ≠ a by omega,show b ≠ a by omega]
      using card_le_card hu
  have hq : 2 ≤ #(quad S) := by simpa [h.ne] using card_le_card hv
  rw [hs,show (5:ℕ).choose 2 = 10 by decide]
  omega

theorem short_tight (hg : Good S) (h : #S ≤ 5) : Tight S := by
  have hn := good_nonempty hg
  have hp := card_pos.mpr hn
  by_cases hs : #S ≤ 2
  · apply tight_of_counts hn
    rcases (show #S = 1 ∨ #S = 2 by omega) with he|he <;>
      rw [he] <;> norm_num [Nat.choose] <;> omega
  obtain ⟨a,d,hd,ha⟩ := extract_run hg (by omega)
  have i := ha 0 (by omega)
  have j := ha 1 (by omega)
  have k := ha 2 (by omega)
  by_cases h3 : #S = 3
  · exact tight3 h3 i j k (by omega) (by omega)
  have l := ha 3 (by omega)
  by_cases h4 : #S = 4
  · exact tight4 h4 i j k l (by omega) (by omega) (by omega)
  have m := ha 4 (by omega)
  exact tight5 (by omega) i j k l m (by omega) (by omega) (by omega) (by omega)

end Erdos272.Diagram
