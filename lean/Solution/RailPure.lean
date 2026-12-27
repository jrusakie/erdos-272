import Solution.RailBudget
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes
open scoped Classical

variable {F H K J : Family} {h d v t x y z n a e s b c u w : ℕ} {S T E : Row}

lemma Rail.repeated (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hm : Meets F) (h2 : 2 ≤ #H) : leaves n h F ⊆ column n v x := by
  obtain ⟨S,hS⟩ := card_pos.mp (show 0 < #H by omega)
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < #(H.erase S) by rw [card_erase_of_mem hS];omega)
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  exact (subset_inter (all_leaves hm (hr.sub ht)) (all_leaves hm (hr.sub hS))).trans
    (hr.joint hf ht hS hne)

lemma Rail.capacity (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hs : J ⊆ H) (hd : Disjoint E (column n v x))
    (he : ∀ S ∈ J, ∃ z ∈ S, z ∈ E) : #J ≤ #E := by
  choose! f hf' hu using he
  refine card_le_card_of_injOn f (fun S hS ↦ hu _ hS) ?_
  intro S hS T hT eq
  exact hr.own hf (hs hS) (hs hT) (disjoint_left.mp hd (hu _ hS))
    (hf' _ hS) (eq.symm ▸ hf' _ hT)

lemma Rail.contact_two (hr : Rail n h x y v t F H) (hs : S ∈ H) : ({x,y} : Row) ⊆ S :=
  insert_subset (hr.left _ hs) (singleton_subset_iff.mpr (hr.right _ hs))

lemma Rail.contact_size (hr : Rail n h x y v t F H) : #({x,y} : Row) = 2 := by
  have he := hr.ends.edge
  simp [(he.2.1.trans he.2.2.1).ne]

lemma System.avoid (hp : System n h x y u w v t b F H K) (ht : T ∈ K) {z : ℕ} (hz : z ∈ T) :
    z ∉ ({x,y} : Row) := by
  obtain ⟨h1,h2⟩ := hp.miss' T ht
  simp only [mem_insert,mem_singleton]
  exact fun h ↦ h.elim (fun h ↦ h1 (h ▸ hz)) (fun h ↦ h2 (h ▸ hz))

lemma System.hit (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : S ∈ H) (hr : S ⊆ column n v x) (hK : K.Nonempty) :
    #K + #(leaves n h F) + 1 ≤ #S := by
  let V := S \ ({x,y} : Row)
  have hc : #V + 2 = #S := by
    rw [← hp.a.contact_size]
    exact card_sdiff_add_card_eq_card (hp.a.contact_two hs)
  have hd : Disjoint S (column n v u) := hp.apart.mono_left hr
  by_cases h2 : 2 ≤ #K
  · have h1 : #K ≤ #V := by
      apply hp.c.capacity hf (Subset.refl _) (hd.mono_left sdiff_subset)
      intro T hT
      obtain ⟨z,hz⟩ := hm S (hp.a.all hs) T (hp.c.all hT)
      obtain ⟨h1,h2⟩ := mem_inter.mp hz
      exact ⟨_,h2,mem_sdiff.mpr ⟨h1,hp.avoid hT h2⟩⟩
    have hu : leaves n h F = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hz ↦ disjoint_left.mp hd
        (all_leaves hm (hp.a.sub hs) hz) (hp.c.repeated hf hm h2 hz)
    rw [hu,card_empty]
    omega
  obtain ⟨T,hT⟩ := hK
  have h1 : leaves n h F ⊆ V := fun _ hz ↦ mem_sdiff.mpr
    ⟨all_leaves hm (hp.a.sub hs) hz,hp.avoid hT (all_leaves hm (hp.c.sub hT) hz)⟩
  have := card_le_card h1
  omega

lemma spare (k : ℕ) : k ≤ k.choose 2 + 1 := by
  have he := twice_pairs k
  rcases le_or_gt k 2 with h|h
  · interval_cases k <;> decide
  have ht := Nat.mul_le_mul_right k (show 3 ≤ k by omega)
  linarith

lemma System.with_pure (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F)
    (hm : Meets F) (hst : erdos_272.answer n < #F) (hs : S ∈ H)
    (hr : S ⊆ column n v x) (hK : K.Nonempty) : False := by
  have hc := hp.cover
  have ht := hp.a.two hf ⟨_,hs⟩
  have hn := (mem_Icc.mp hp.a.ends.board).1.trans (mem_Icc.mp hp.a.ends.board).2
  have hu := pure_large hf hm hst hp.a.toRail hs hr
  rcases (H.filter Good).eq_empty_or_nonempty with h0|hne
  · rw [h0,card_empty] at ht
    have h1 := (card_le_card hr).trans hp.a.ends.column
    have h2 := hp.hit hf hm hs hr hK
    have h3 := spare (railSize n h v)
    omega
  obtain ⟨T,hT,hmin⟩ := exists_min_image (H.filter Good) card hne
  obtain ⟨hT,hg⟩ := mem_filter.mp hT
  have h1 := hp.hit hf hm hT (hp.a.pure hf hT hg) hK
  have hw := hp.a.width hT
  have h2 := hp.a.price hf hne (s:=#T-2) (fun R hR hg ↦ by
    rw [Nat.sub_add_cancel hw]
    exact hmin R (mem_filter.mpr ⟨hR,hg⟩))
  omega

end Erdos272.Forks

