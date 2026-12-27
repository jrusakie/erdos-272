import Solution.TwoTests

namespace Erdos272.Claims
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d i j : ℕ} {S T : Row} {p : Pair}
variable {P Q : ℕ → Prop}

noncomputable def windfall (n h : ℕ) (P Q : ℕ → Prop) :=
  (segment ((n-1)/4)).filter fun d ↦ 2*d < h ∧ h+2*d ≤ n ∧ P d ∧ Q d

lemma slack_bound (n : ℕ) (hc : Test H h P) (he : Test H h Q) :
    slack n h H ⊆ windfall n h P Q := by
  intro d hd
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  have hd' := (mem_Icc.mp hd).1
  obtain ⟨hl,hu,_,hm⟩ := (mem_cells hd').mp hb
  have ht : grid h d 2 2 ∈ H := by
    refine (mem_filter.mp ((mem_union.mp hm).resolve_right ?_)).1
    intro hs
    obtain ⟨x,_,hx⟩ := mem_image.mp hs
    have hu : h+d*1 ∈ grid h d 2 2 := in_right (by decide)
    have hv : h+d*2 ∈ grid h d 2 2 := in_right le_rfl
    rw [← hx] at hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    omega
  have h1 : 2*d < h := by omega
  have h2 : h+2*d ≤ n := by omega
  obtain ⟨x,hx,_,hx'⟩ := hc.contact _ ht
  obtain ⟨y,hy,_,hy'⟩ := he.contact _ ht
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd',by omega⟩,h1,h2,hc.down (grid_dvd hl hx) hx',
    he.down (grid_dvd hl hy) hy'⟩

lemma view_subset (hf : IsArithInterSet n F) (hu : H ⊆ longRows F h) :
    visible H h ⊆ edges (outside n h) := by
  rintro ⟨i,j⟩ hp
  obtain ⟨ht,hi,hj⟩ := mem_filter.mp hp
  obtain ⟨R,hs,hh⟩ := mem_biUnion.mp ht
  obtain ⟨hx,hy,hl⟩ := mem_edges.mp hh
  have hb := board_sub hf _ (long_sub _ _ (hu hs))
  exact mem_edges.mpr ⟨mem_erase.mpr ⟨hi,hb hx⟩,mem_erase.mpr ⟨hj,hb hy⟩,hl⟩

noncomputable def forbidden (n h : ℕ) (P Q : ℕ → Prop) :=
  (edges (outside n h)).filter fun p ↦ ¬ (P (pitch h p) ∧ Q (pitch h p))

lemma fees_bound (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F) (hu : H ⊆ longRows F h)
    (hc : Test H h P) (he : Test H h Q) :
    #H + #(forbidden n h P Q) ≤ (n-1).choose 2 + #(windfall n h P Q) := by
  have hu' : allowance H h P Q ⊆ (edges (outside n h)).filter
      (fun p ↦ P (pitch h p) ∧ Q (pitch h p)) := filter_subset_filter _ (view_subset hf hu)
  have h1 := (two_tests hh hf hu hc he).trans
    (Nat.add_le_add (card_le_card hu') (card_le_card (slack_bound n hc he)))
  have h2 := card_filter_add_card_filter_not (s:=edges (outside n h))
    (fun p ↦ P (pitch h p) ∧ Q (pitch h p))
  have h3 := edge_card (outside n h)
  rw [outside_card hh] at h3
  have h4 : #((edges (outside n h)).filter (fun p ↦ P (pitch h p) ∧ Q (pitch h p))) +
      #(forbidden n h P Q) = #(edges (outside n h)) := by
    unfold forbidden
    convert h2 using 1
  omega

def accepts (h : ℕ) (S : Row) (d : ℕ) := ∃ x ∈ S, d ∣ Nat.dist h x

lemma test_of_omit (hm : Meets F) (hs : S ∈ Omits F h) :
    Test (longRows F h) h (accepts h S) := by
  constructor
  · rintro d e hd ⟨x,hx,he⟩
    exact ⟨x,hx,hd.trans he⟩
  · intro R hr
    obtain ⟨x,hx⟩ := hm R (long_sub _ _ hr) S (omit_sub _ _ hs)
    obtain ⟨hr',hs'⟩ := mem_inter.mp hx
    exact ⟨x,hr',fun he ↦ (mem_filter.mp hs).2 (he ▸ hs'),x,hs',dvd_refl _⟩

theorem strict_two (hh : h ∈ Icc 1 n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hs : S ∈ Omits F h) (ht : T ∈ Omits F h) :
    n + (n-1)/4 + #(forbidden n h (accepts h S) (accepts h T)) <
      #(Omits F h) + #(leaves n h F) + #(windfall n h (accepts h S) (accepts h T)) := by
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hm := strict_meets hn hf hst
  have hc := root_partition hf hm ⟨_,hs⟩
  have hl := fees_bound hh hf (Subset.refl _) (test_of_omit hm hs) (test_of_omit hm ht)
  have he := Nat.choose_succ_succ (n-1) 1
  rw [show (n-1).succ = n by omega,Nat.choose_one_right] at he
  change n.choose 2 = (n-1) + (n-1).choose 2 at he
  rw [positive_rounding n hn] at hst
  omega

end Erdos272.Claims

