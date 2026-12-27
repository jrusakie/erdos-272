import Solution.BillGroups

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims
open scoped Classical
variable {F : Family} {n h a b : ℕ} {P Q : ℕ → Prop}

noncomputable def held (n h : ℕ) (F : Family) (P Q : ℕ → Prop) :=
  unused n h F ∩ forbidden n h P Q

noncomputable def store (n h : ℕ) (F : Family) :=
  edges (outside n h) \ (crookedTri n h F ∪ reserved (Omits F h))

lemma store_size (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) :
    #(store n h F) + #(crookedTri n h F) + #(reserved (Omits F h)) = (n-1).choose 2 := by
  have hx : crookedTri n h F ⊆ actual n h F := sdiff_subset
  have hd := Disjoint.mono_left hx (reserve_clean hm n (h:=h))
  have hs : crookedTri n h F ∪ reserved (Omits F h) ⊆ edges (outside n h) :=
    union_subset (hx.trans (filter_subset _ _)) (reserved_edges hf)
  rw [store,add_assoc,← card_union_of_disjoint hd,card_sdiff_add_card_eq_card hs,
    edges_exact,outside_card hh]

lemma used_both (hf : IsArithInterSet n F) (h : ℕ) (P Q : ℕ → Prop) :
    #(bill F h)+#(supportFund F h P Q) ≤ #(store n h F) := by
  rw [← card_union_of_disjoint (disjoint_bills hf h P Q)]
  exact card_le_card (funding hf h P Q)

lemma used_free (hf : IsArithInterSet n F) (h : ℕ) (P Q : ℕ → Prop) :
    #(bill F h \ forbidden n h P Q)+#(supportFund F h P Q)+#(held n h F P Q) ≤ #(store n h F) := by
  let A := bill F h \ forbidden n h P Q
  let G := supportFund F h P Q
  have ha : A ⊆ bill F h := sdiff_subset
  have hd : Disjoint A G := Disjoint.mono_left ha (disjoint_bills hf h P Q)
  have he : Disjoint (A ∪ G) (held n h F P Q) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have hu := (mem_inter.mp hq).2
    rcases mem_union.mp hp with hi|hi
    · exact (mem_sdiff.mp hi).2 hu
    exact (mem_filter.mp hu).2 (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hsub : held n h F P Q ⊆ store n h F := by
    intro p hp
    obtain ⟨hb,hn⟩ := mem_sdiff.mp (mem_inter.mp hp).1
    exact mem_sdiff.mpr ⟨hb,fun ht ↦ hn (union_subset_union
      (show crookedTri n h F ⊆ actual n h F from sdiff_subset) (Subset.refl _) ht)⟩
  rw [← card_union_of_disjoint hd,← card_union_of_disjoint he]
  exact card_le_card (union_subset ((union_subset_union ha (Subset.refl G)).trans
    (funding hf h P Q)) hsub)

def Rate (h : ℕ) (F : Family) (P Q : ℕ → Prop) (a b C : ℕ) : Prop :=
  (a+b)*#(centerAP F h)+a*#(straight F h) ≤ (a+b)*#(supportFund F h P Q)+C

theorem from_rate (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) (ho : Oriented F h)
    (hc : Test (longRows F h) h P) (he : Test (longRows F h) h Q)
    {C : ℕ} (ht : Rate h F P Q a b C) :
    (2*a+b)*(#(longRows F h)+#(reserved (Omits F h))) +
      a*#(unused n h F) + b*#(held n h F P Q) ≤
      (2*a+b)*(n-1).choose 2 + a*exceptionCount (h-1) (n-h) + C := by
  have h1 := rooted_size F hf h
  have h2 := high_split F h
  have h3 := unused_size hf hm hh
  have h4 := store_size hf hm hh
  unfold Rate at ht
  linarith only [Nat.mul_le_mul_left (a+b) (divide_cost hf h),Nat.mul_le_mul_left a h1,
    congrArg (a*·) h2,congrArg (a*·) h3,congrArg ((a+b)*·) h4,ht,
    Nat.mul_le_mul_left a (bill_double hf hm ho),Nat.mul_le_mul_left b (bill_first hf hm ho hc he),
    Nat.mul_le_mul_left a (used_both hf h P Q),Nat.mul_le_mul_left b (used_free hf h P Q)]

end Erdos272.Balance
