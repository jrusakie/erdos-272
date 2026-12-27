import Solution.Encoding

namespace Erdos272.Check
open Finset
variable {n A H X x y k : ℕ} {G : Finset ℕ} {C : List ℕ} {L : List (List ℕ)}

def stable (A : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => vs.all (fun w ↦ !(A.testBit (v &&& w))) && stable A vs

def paint (A X k : ℕ) (L : List (List ℕ)) :=
  decide (L.length ≤ k) && subBits X (bits L.flatten) && L.all (stable A)

lemma stable_spec (h : stable A C = true) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    A.testBit (x &&& y) ≠ true := by
  induction C with
  | nil => simp at hx
  | cons v C ih =>
    rw [stable,Bool.and_eq_true,List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl|hx'
    · have h' := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      simpa using h.1 _ h'
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [Nat.and_comm]
      simpa using h.1 _ hx'
    exact ih h.2 hx' hy

lemma colors_bound (hg : Clique A G) (hc : L.all (stable A) = true)
    (hu : ∀ x ∈ G, x ∈ L.flatten) : #G ≤ L.length := by
  induction L generalizing G with
  | nil =>
    have he : G = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by simpa using hu x hx
    simp [he]
  | cons c L ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    let P := G ∩ c.toFinset
    have h1 : #P ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      exact Classical.byContradiction fun hn ↦ stable_spec hc.1
        (List.mem_toFinset.mp hx') (List.mem_toFinset.mp hy') hn (hg x hx y hy hn)
    have h2 : #(G \ P) ≤ L.length := by
      refine ih (fun _ hx _ hy ↦ hg _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1) hc.2 ?_
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      have hh := hu _ hx
      rw [List.flatten_cons,List.mem_append] at hh
      exact hh.resolve_left fun he ↦ hx' (mem_inter.mpr ⟨hx,List.mem_toFinset.mpr he⟩)
    have he := card_sdiff_add_card_eq_card (show P ⊆ G from inter_subset_left)
    rw [List.length_cons]
    omega

theorem paint_sound (h : paint A X k L = true) (hg : Clique A G) (hi : Inside G X) :
    #G ≤ k := by
  simp only [paint,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (colors_bound hg h.2 (fun x hx ↦ (bits_bit _ _).mp
    (subBits_spec h.1.2 (hi x hx)))).trans h.1.1

end Erdos272.Check
