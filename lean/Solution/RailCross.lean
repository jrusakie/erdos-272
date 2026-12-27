import Solution.RailPure
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes
open scoped Classical

variable {F H K J : Family} {h d v t x y z n a e s b c u w : ℕ} {S T E : Row}

def rest (n h v x u : ℕ) := outside n h \ (Gaps.column n v x ∪ Gaps.column n v u)

lemma Anchors.col_out (ha : Anchors n h x y v t) : Gaps.column n v x ⊆ outside n h := by
  intro z hz
  obtain ⟨hb,hr⟩ := mem_filter.mp hz
  exact mem_erase.mpr ⟨fun he ↦ ha.off (hr.symm.trans (congrArg (· % v) he)),hb⟩

lemma Anchors.in_col (ha : Anchors n h x y v t) : ({x,y} : Row) ⊆ Gaps.column n v x := by
  have he := ha.edge
  have hx : x ∈ Gaps.column n v x := mem_filter.mpr ⟨mem_Icc.mpr (by omega),rfl⟩
  have hy : y ∈ Gaps.column n v x := mem_filter.mpr ⟨mem_Icc.mpr (by omega),
    by rw [ha.span,Nat.add_mul_mod_self_left]⟩
  exact insert_subset hx (singleton_subset_iff.mpr hy)

lemma System.account (hp : System n h x y u w v t b F H K) :
    #(rest n h v x u) + #(Gaps.column n v x) + #(Gaps.column n v u) = n-1 := by
  rw [add_assoc,← card_union_of_disjoint hp.apart,rest,card_sdiff_add_card_eq_card
    (union_subset hp.a.ends.col_out hp.c.ends.col_out),outside_card hp.a.ends.board]

lemma System.hitting (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F) :
    #H + 2 ≤ #(skip H (Gaps.column n v u)) + #(Gaps.column n v u) := by
  let V := Gaps.column n v u \ ({u,w} : Row)
  let J := H.filter fun S ↦ ¬ Disjoint S (Gaps.column n v u)
  have hc : #J ≤ #V := by
    refine hp.a.capacity hf (show J ⊆ H from filter_subset _ _)
      (hp.apart.symm.mono_left sdiff_subset) ?_
    intro S hS
    obtain ⟨hS,hd⟩ := mem_filter.mp hS
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
    exact ⟨_,hz,mem_sdiff.mpr ⟨hz',hp.swap.avoid hS hz⟩⟩
  have h1 : #(skip H (Gaps.column n v u)) + #J = #H :=
    card_filter_add_card_filter_not (s:=H) (fun S ↦ Disjoint S (Gaps.column n v u))
  have h2 : #V + 2 = #(Gaps.column n v u) := by
    rw [← hp.c.contact_size]
    exact card_sdiff_add_card_eq_card hp.c.ends.in_col
  omega

lemma System.skip_bound (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F)
    (hn : ∀ S ∈ H, ¬ S ⊆ Gaps.column n v x) :
    #(skip H (Gaps.column n v u)) ≤ #(rest n h v x u) := by
  have hd : Disjoint (rest n h v x u) (Gaps.column n v x) := disjoint_left.mpr
    fun _ hz h ↦ (mem_sdiff.mp hz).2 (mem_union_left _ h)
  apply hp.a.capacity hf (filter_subset _ _) hd
  intro S hS
  obtain ⟨hS,hd⟩ := mem_filter.mp hS
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (hn S hS)
  exact ⟨z,hz,mem_sdiff.mpr ⟨omit_outside hf (hp.a.sub hS) hz,fun h ↦
    disjoint_left.mp hd hz ((mem_union.mp h).resolve_left hz')⟩⟩

lemma System.product (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F) (hm : Meets F) :
    #(skip H (Gaps.column n v u)) * #(skip K (Gaps.column n v x)) ≤ #(rest n h v x u) := by
  let A := skip H (Gaps.column n v u)
  let B := skip K (Gaps.column n v x)
  have he : ∀ p ∈ A ×ˢ B, ∃ z, z ∈ p.1 ∧ z ∈ p.2 ∧ z ∈ rest n h v x u := by
    rintro ⟨S,T⟩ hp'
    obtain ⟨ha,hb⟩ := mem_product.mp hp'
    obtain ⟨hs,hsy⟩ := mem_filter.mp ha
    obtain ⟨ht,htx⟩ := mem_filter.mp hb
    obtain ⟨z,hz⟩ := hm S (hp.a.all hs) T (hp.c.all ht)
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    refine ⟨z,h1,h2,mem_sdiff.mpr ⟨omit_outside hf (hp.a.sub hs) h1,?_⟩⟩
    exact fun h ↦ (mem_union.mp h).elim (disjoint_left.mp htx h2) (disjoint_left.mp hsy h1)
  choose! f hu using he
  rw [← card_product]
  refine card_le_card_of_injOn f (fun p h ↦ (hu p h).2.2) ?_
  rintro ⟨S,T⟩ hs ⟨R,U⟩ ht eq
  obtain ⟨hS,hT⟩ := mem_product.mp hs
  obtain ⟨hR,hU⟩ := mem_product.mp ht
  obtain ⟨h1,h2,h3⟩ := hu _ hs
  have hn := (mem_sdiff.mp h3).2
  obtain ⟨h4,h5,_⟩ := hu _ ht
  exact Prod.ext (hp.a.own hf (mem_filter.mp hS).1 (mem_filter.mp hR).1
    (fun h ↦ hn (mem_union_left _ h)) h1 (eq.symm ▸ h4))
    (hp.c.own hf (mem_filter.mp hT).1 (mem_filter.mp hU).1
    (fun h ↦ hn (mem_union_right _ h)) h2 (eq.symm ▸ h5))

lemma System.balance (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F)
    (hm : Meets F) (hH : ∀ S ∈ H, ¬ S ⊆ Gaps.column n v x) (hK : ∀ T ∈ K, ¬ T ⊆ Gaps.column n v u) :
    #H + #K + 3 ≤ n-1 := by
  have hs := hp.skip_bound hf hH
  have ht := hp.swap.skip_bound hf hK
  rw [show rest n h v u x = rest n h v x u by rw [rest,rest,union_comm]] at ht
  have h1 := hp.product hf hm
  have h2 : #(skip H (Gaps.column n v u)) + #(skip K (Gaps.column n v x)) ≤ #(rest n h v x u) + 1 := by
    by_cases h : #(skip H (Gaps.column n v u)) = 0
    · omega
    by_cases h' : #(skip K (Gaps.column n v x)) = 0
    · omega
    have := Nat.zero_le ((#(skip H (Gaps.column n v u))-1)*(#(skip K (Gaps.column n v x))-1))
    have h3 := Nat.sub_add_cancel (show 1 ≤ #(skip H (Gaps.column n v u)) by omega)
    have h4 := Nat.sub_add_cancel (show 1 ≤ #(skip K (Gaps.column n v x)) by omega)
    apply le_trans _ (Nat.add_le_add_right h1 1)
    generalize #(skip H (Gaps.column n v u)) = a at *
    generalize #(skip K (Gaps.column n v x)) = e at *
    nlinarith
  have h3 := hp.hitting hf
  have h4 := hp.swap.hitting hf
  have h5 := hp.account
  omega

end Erdos272.Forks

