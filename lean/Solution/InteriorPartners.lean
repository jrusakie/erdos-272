import Solution.InteriorSquare

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.balance (h : System n F w) (hd : 0 < d) (hs : S ∈ F) (he : Next S x d) :
    ∑ T ∈ F, (if Next T x d then w T else 0) = 0 := by
  have hp := mem_edges.mpr ⟨board_sub h.legal S hs he.1,board_sub h.legal S hs he.2.1,
    Nat.lt_add_of_pos_right hd⟩
  have heq : weight F w (two (x,x+d)) =
      (∑ T ∈ F, (if Filled (x,x+d) T then w T else 0)) +
      (∑ T ∈ F, (if Next T x d then w T else 0)) := by
    rw [weight,← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    by_cases h1 : x ∈ T
    · by_cases h2 : x+d ∈ T
      · have hu : Next T x d ↔ ¬Filled (x,x+d) T := by
          rw [vacant (mem_edges.mpr ⟨h1,h2,by omega⟩)]
          simp [Next,h1,h2]
        by_cases ht : Filled (x,x+d) T <;> simp [hu,inc,two,insert_subset_iff,singleton_subset_iff,h1,h2,ht]
      simp [inc,two,insert_subset_iff,singleton_subset_iff,h2,Filled,Next]
    simp [inc,two,insert_subset_iff,singleton_subset_iff,h1,Filled,Next]
  rw [h.kills.2 _ hp,h.zero hp,zero_add] at heq
  exact heq.symm

lemma System.more (h : System n F w) (hs : S ∈ F)
    {C : Row → Prop} [DecidablePred C] (hc : C S)
    (hz : ∑ T ∈ F, (if C T then w T else 0) = 0) :
    ∃ T ∈ F, T ≠ S ∧ C T := by
  by_contra! hne
  rw [sum_eq_single_of_mem S hs,ite_eq_left hc] at hz
  · exact h.active _ hs hz
  intro T ht hn
  exact ite_eq_right (hne T ht hn)

lemma System.partner (h : System n F w) (hd : 0 < d) (hs : S ∈ F) (he : Next S x d) :
    ∃ T ∈ F, T ≠ S ∧ Next T x d :=
  h.more hs he (h.balance hd hs he)

lemma System.other (h : System n F w) (hs : S ∈ F) (he : Filled p S) :
    ∃ T ∈ F, T ≠ S ∧ Filled p T :=
  h.more hs he (h.zero (he.mono (board_sub h.legal S hs)).edge)

lemma after (hx : x ∈ S) (hl : x < last S) : ∃ d, 0 < d ∧ Next S x d := by
  have hp : (S.filter fun z ↦ x < z).Nonempty :=
    ⟨_,mem_filter.mpr ⟨last_mem ⟨x,hx⟩,hl⟩⟩
  let y := first (S.filter fun z ↦ x < z)
  have hy : y ∈ S ∧ x < y := mem_filter.mp (first_mem hp)
  refine ⟨y-x,by omega,?_⟩
  unfold Next
  rw [show x+(y-x)=y by omega]
  exact ⟨hx,hy.1,fun z hz h ↦ (site_bounds (mem_filter.mpr ⟨hz,h⟩ : z ∈ S.filter fun k ↦ x < k)).1⟩

lemma System.forward (h : System n F w) (hs : S ∈ F) (hd : 0 < d) (he : Next S x d)
    (hl : x+d < last S) : Next S (x+d) d := by
  obtain ⟨e,he',hh⟩ := after he.2.1 hl
  have hf : Filled (x,x+d+e) S := ⟨he.1,hh.2.1,x+d,he.2.1,
    Nat.lt_add_of_pos_right hd,Nat.lt_add_of_pos_right he'⟩
  obtain ⟨T,ht,hn,hu⟩ := h.coupled hs hf
  obtain ⟨z,hz,hz1,hz2⟩ := hu.2.2
  change x < z at hz1
  change z < x+d+e at hz2
  have hzs := (mem_inter.mp hz).1
  have hz3 := he.2.2 _ hzs hz1
  have hz4 := hh.2.2 _ hzs
  rw [show z=x+d by omega] at hz
  have hp := (mem_filter.mp
    (fixed_gap (h.legal.2 hs ht hn) hd he (mem_inter.mp hu.1).2
      (mem_inter.mp hz).2 hu.2.1)).2
  change Star.path x d S (x+d+e) at hp
  rcases hp with ⟨k,hk,_⟩|⟨k,hk,hk'⟩
  · omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hk <;> omega
  have hu' := hk' 2 hk2
  have hu'' := hh.2.2 _ hu' (by omega)
  have := Nat.mul_le_mul_left d hk2
  rw [show e=d by omega] at hh
  exact hh

end Interior
end Erdos272.Diagram
