import Solution.AnchorBill

namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes
open scoped Classical

variable {F H K : Family} {h d v t x y z n a e s b c u w : ℕ} {S T E : Row}

/-- The two sites of the opposite pattern, and one more site if an
    exceptional omitter occurs, have been removed from the board. -/
structure Lane (n h x y v t b : ℕ) (F H : Family) : Prop extends Rail n h x y v t F H where
  room : ∃ U : Row, #U + 2 + b ≤ n-1 ∧ ∀ S ∈ H, S ⊆ U

structure System (n h x y u w v t b : ℕ) (F H K : Family) : Prop where
  a : Lane n h x y v t b F H
  c : Lane n h u w v t b F K
  apart : Disjoint (column n v x) (column n v u)
  miss : ∀ S ∈ H, u ∉ S ∧ w ∉ S
  miss' : ∀ T ∈ K, x ∉ T ∧ y ∉ T
  cover : #(Omits F h) ≤ #H + #K + b
  extra : b ≤ 1

lemma System.swap (hp : System n h x y u w v t b F H K) :
    System n h u w x y v t b F K H :=
  ⟨hp.c,hp.a,hp.apart.symm,hp.miss',hp.miss,by rw [Nat.add_comm (Finset.card K)];exact hp.cover,hp.extra⟩

lemma Lane.all (ha : Lane n h x y v t b F H) : H ⊆ F := ha.sub.trans (omit_sub _ _)

lemma Lane.bill (ha : Lane n h x y v t b F H) (hf : IsArithInterSet n F)
    (hne : H.Nonempty) (he : 2 ≤ #E) (hu : ∀ S ∈ H, E ⊆ S)
    (hs : ∀ S ∈ crooked H, S ≠ E) :
    #H + #E + 2 + b ≤ n-1 + #(H.filter Good) := by
  obtain ⟨U,hU,hU'⟩ := ha.room
  obtain ⟨S,hS⟩ := hne
  have heU := (hu S hS).trans (hU' S hS)
  have hc := wu_board (legal_sub hf ((crooked_sub H).trans ha.all)) (crooked_rows H)
    (fun _ h ↦ hU' _ (crooked_sub _ h)) heU he (fun _ h ↦ hu _ (crooked_sub _ h)) hs
  have h1 : #(H.filter Good) + #(crooked H) = #H :=
    card_filter_add_card_filter_not (s:=H) Good
  have := card_le_card heU
  omega

lemma Lane.two (ha : Lane n h x y v t b F H) (hf : IsArithInterSet n F) (hne : H.Nonempty) :
    #H + 4 + b ≤ n-1 + #(H.filter Good) := by
  have hx := ha.ends.edge.2.1
  have hy := ha.ends.edge.2.2.1
  have he : #({x,y} : Row) = 2 := by simp [(hx.trans hy).ne]
  have hc := ha.bill hf hne he.ge
    (fun _ hS ↦ insert_subset (ha.left _ hS) (singleton_subset_iff.mpr (ha.right _ hS))) (by
      intro S hS hq
      exact crooked_rows H _ hS (hq.symm ▸ good_small ⟨_,mem_insert_self _ _⟩ he.le))
  omega

lemma Lane.leaf (ha : Lane n h x y v t b F H) (hf : IsArithInterSet n F)
    (hm : Meets F) (hne : 2 ≤ #H) :
    #H + #(leaves n h F) + 2 + b ≤ n-1 + #(H.filter Good) := by
  have hH : H.Nonempty := card_pos.mp (by omega)
  by_cases he : 2 ≤ #(leaves n h F)
  · apply ha.bill hf hH he (fun _ hS ↦ all_leaves hm (ha.sub hS))
    intro S hS hq
    have hs := crooked_sub H hS
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < #(H.erase S) by rw [card_erase_of_mem hs];omega)
    obtain ⟨hne',ht⟩ := mem_erase.mp ht
    have hg : Good (S ∩ T) := hf.2 (ha.all hs) (ha.all ht) hne'.symm
    rw [inter_eq_left.mpr (show S ⊆ T from hq.symm ▸ all_leaves hm (ha.sub ht))] at hg
    exact crooked_rows _ _ hS hg
  have := ha.two hf hH
  omega

lemma Lane.leaf_size (ha : Lane n h x y v t b F H) (hm : Meets F) (hne : H.Nonempty) :
    #(leaves n h F) + 2 + b ≤ n-1 := by
  obtain ⟨U,hU,hU'⟩ := ha.room
  obtain ⟨S,hS⟩ := hne
  have := card_le_card ((all_leaves (n:=n) hm (ha.sub hS)).trans (hU' S hS))
  omega

lemma pure_large (hf : IsArithInterSet n F) (hm : Meets F)
    (hst : erdos_272.answer n < #F)
    (hr : Rail n h x y v t F H) (hs : S ∈ H) (hc : S ⊆ column n v x) :
    n + (railSize n h v).choose 2 < #(Omits F h) + #(leaves n h F) := by
  have hh := hr.ends.board
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have h1 := root_partition hf hm ⟨S,hr.sub hs⟩
  have h2 := displaced_loss hf hm hr hs hc
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  rw [positive_rounding n hn] at hst
  omega

lemma Rail.width (hr : Rail n h x y v t F H) (hs : S ∈ H) : 2 ≤ #S := by
  have hx := hr.ends.edge.2.1
  have hy := hr.ends.edge.2.2.1
  have hu : ({x,y} : Row) ⊆ S :=
    insert_subset (hr.left _ hs) (singleton_subset_iff.mpr (hr.right _ hs))
  simpa [(hx.trans hy).ne] using card_le_card hu

lemma System.only (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F)
    (hm : Meets F) (hst : erdos_272.answer n < #F) (hne : (Omits F h).Nonempty)
    (hK : #K = 0) : False := by
  have hn := (mem_Icc.mp hp.a.ends.board).1.trans (mem_Icc.mp hp.a.ends.board).2
  have ht := hp.cover
  have ho := root_omitters hp.a.ends.board hf hm hne hst
  by_cases h2 : 2 ≤ #H
  · have hb := hp.a.leaf hf hm h2
    rcases (H.filter Good).eq_empty_or_nonempty with h0|hg
    · rw [h0,card_empty] at hb
      omega
    have he := hp.a.price hf hg (s:=0) (fun _ h _ ↦ hp.a.width h)
    obtain ⟨S,hS⟩ := hg
    obtain ⟨hs,hg⟩ := mem_filter.mp hS
    have := pure_large hf hm hst hp.a.toRail hs (hp.a.pure hf hs hg)
    omega
  by_cases he : #H=0
  · have := hp.extra
    have := leaves_card hp.a.ends.board F
    omega
  have := hp.a.leaf_size hm (card_pos.mp (by omega))
  omega

end Erdos272.Forks

