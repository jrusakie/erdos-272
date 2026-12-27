import Explora.ReservaBase

/- lem:three:reserved: for each pitch `d`, the rows in progression through the root and the gaps left by the
   reserved deficient pairs fit together in the segments `F_d(m)`. -/
namespace Erdos272.Reserva
open Finset Intervals Erdos272.Star Erdos272.Plano
open scoped Classical

variable {n h c k m d x y i j u : ℕ} {F G : Family} {S T : Row} {p : ℕ × ℕ} {P : Finset (ℕ × ℕ)}

lemma segs_count (hP : ∀ q ∈ P, q.1 ≤ i ∧ u ≤ q.2 ∧ q.2 ≤ j ∧ m ≤ 1+q.1+q.2) : #P ≤ segs i j u m := by
  unfold segs boxCount
  refine card_le_card_of_injOn (fun q ↦ (q.1,q.2-u)) ?_ ?_
  · intro q hq
    have := hP q hq
    simp only [coe_filter,Set.mem_ofPred_eq,mem_product,mem_range]
    omega
  · intro q hq q' hq' he
    have h1 := hP q hq
    have h2 := hP q' hq'
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (by omega)

/-- Deficient pairs of some row through the root. -/
def Broken (F : Family) (h : ℕ) (p : ℕ × ℕ) : Prop := ∃ S ∈ F, h ∈ S ∧ p ∈ Scale.faults S h ∅

/-- The pair lies in the grid of pitch `d` and between the arms for that pitch. -/
def Fits (F : Family) (h k d : ℕ) (p : ℕ × ℕ) : Prop :=
  d ∣ Nat.dist h p.1 ∧ d ∣ Nat.dist h p.2 ∧ Within h d (armL F h k d) (armR F h k d) p

theorem box_pitch (hf : IsArithInterSet n F) (hd : 0 < d) (hhc : h ≤ c) (hc : Spans F c)
    (hk : k ≤ m) (hm : m ≤ 4) (hP : ∀ p ∈ P, Broken F h p ∧ Fits F h k d p) :
    #(Stock.lines (rooted F h m) d) + #P ≤ slots F h c k d m := by
  let A := (Stock.lines (rooted F h m) d).image (arms h d)
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ ((h-p.1)/d,(p.2-h)/d)
  let B := P.image f
  have gap : ∀ p ∈ P, ∃ i j, p.1+d*i = h ∧ h+d*j = p.2 ∧ f p = (i,j) ∧ i ≤ armL F h k d ∧
      j ≤ armR F h k d ∧ steps (c-h) d ≤ j ∧ 4 ≤ 1+i+j ∧
      ∀ T ∈ Stock.lines (rooted F h k) d, arms h d T ≠ (i,j) := by
    intro p hp
    obtain ⟨⟨S,hS,hh,hb⟩,h1,h2,h3⟩ := hP p hp
    obtain ⟨i,j,hi,hj,h4⟩ := fault_gap hf hd hhc hc hS hh hb h1 h2 h3
    refine ⟨i,j,hi,hj,?_,h4⟩
    change ((h-p.1)/d,(p.2-h)/d) = (i,j)
    rw [show h-p.1 = d*i by omega,show p.2-h = d*j by omega,Nat.mul_div_cancel_left _ hd,
      Nat.mul_div_cancel_left _ hd]
  have hA : #A = #(Stock.lines (rooted F h m) d) := by
    apply card_image_of_injOn
    intro S hS T hT he
    obtain ⟨h1,h2⟩ := mem_lines.mp hS
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    exact arms_inj hd h2 h4 (mem_rooted.mp h1).2.1 (mem_rooted.mp h3).2.1 he
  have hB : #B = #P := by
    apply card_image_of_injOn
    intro p hp q hq he
    obtain ⟨i,j,h1,h2,h3,_⟩ := gap p hp
    obtain ⟨i',j',h4,h5,h6,_⟩ := gap q hq
    have he' : (i,j) = (i',j') := h3.symm.trans (he.trans h6)
    obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. ▸ he'
    exact Prod.ext (by omega) (by omega)
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hq
    obtain ⟨p,hp,he⟩ := mem_image.mp hq'
    obtain ⟨i,j,_,_,h3,_,_,_,_,h4⟩ := gap p hp
    exact h4 T (lines_mono hk hT) (he.symm.trans h3)
  rw [← hA,← hB,← card_union_of_disjoint hAB]
  apply segs_count
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨T,hT,rfl⟩ := mem_image.mp hq
    obtain ⟨h1,h2⟩ := arms_le (lines_mono hk hT)
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    obtain ⟨h5,h6,h7⟩ := mem_rooted.mp h3
    obtain ⟨_,h8,h9,_⟩ := line_arms hd h4 h6
    have h10 := (hc T h5).2
    refine ⟨h1,?_,h2,by omega⟩
    unfold steps
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,Nat.mul_comm _ d]
    omega
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨i,j,_,_,h3,h4,h5,h6,h7,_⟩ := gap p hp
    rw [h3]
    exact ⟨h4,h6,h5,hm.trans h7⟩

/-- Pitch assigned to a reserved pair that is not in progression with the root. -/
noncomputable def scale (F : Family) (h k : ℕ) (p : ℕ × ℕ) : ℕ :=
  if Within h 1 (armL F h k 1) (armR F h k 1) p then 1 else pitch h p

lemma scale_fits (hb : Broken F h p) (hp : Held F h k p) : Fits F h k (scale F h k p) p := by
  unfold scale
  obtain ⟨S,_,hh,hb⟩ := hb
  split
  · next hw => exact ⟨one_dvd _,one_dvd _,hw⟩
  · next hw =>
    refine ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,?_⟩
    rcases hp with hp|hp|hp
    · exact (fault_level (x:=p.1) (y:=p.2) hh hb hp).elim
    · exact (hw hp).elim
    · exact hp

lemma scale_pos (hb : Broken F h p) : 0 < scale F h k p := by
  unfold scale
  obtain ⟨S,_,hh,hb⟩ := hb
  split
  · exact Nat.one_pos
  · exact Nat.gcd_pos_of_pos_left _ (Nat.dist_pos_of_ne (fault_data (x:=p.1) (y:=p.2) hb).2.2.2.1.symm)

lemma scale_range (hf : IsArithInterSet n F) (hhc : h ≤ c) (hc : Spans F c)
    (hb : Broken F h p) (hp : Held F h k p) :
    scale F h k p ∈ insert 1 (Icc 2 ((n-1)/2)) := by
  have hd := scale_pos (k:=k) hb
  obtain ⟨h1,h2,h3⟩ := scale_fits hb hp
  obtain ⟨S,hS,hh,hb⟩ := hb
  obtain ⟨i,j,hi,hj,_,_,_,h4,_⟩ := fault_gap (x:=p.1) (y:=p.2) hf hd hhc hc hS hh hb h1 h2 h3
  obtain ⟨hx,hy,_⟩ := fault_data (x:=p.1) (y:=p.2) hb
  have h5 := (mem_Icc.mp (board_sub hf _ hS hx)).1
  have h6 := (mem_Icc.mp (board_sub hf _ hS hy)).2
  have h7 := Nat.mul_le_mul_left (scale F h k p) (show 3 ≤ i+j by omega)
  rw [Nat.mul_add] at h7
  rw [mem_insert,mem_Icc]
  omega

/-- The rows in progression with three or more sites are distributed by pitch. -/
lemma good_lines (hf : IsArithInterSet n F) (hG : G ⊆ F) (h3 : ∀ S ∈ G, 3 ≤ #S) :
    #(G.filter Good) ≤ ∑ d ∈ insert 1 (Icc 2 ((n-1)/2)), #(Stock.lines G d) := by
  have hsub : G.filter Good ⊆ (insert 1 (Icc 2 ((n-1)/2))).biUnion fun d ↦ Stock.lines G d := by
    intro S hS
    obtain ⟨h1,hg⟩ := mem_filter.mp hS
    obtain ⟨d,hd,hl⟩ := Stock.line_exists (h3 S h1) hg
    refine mem_biUnion.mpr ⟨d,?_,mem_lines.mpr ⟨h1,hl⟩⟩
    obtain ⟨h4,a,ha⟩ := hl
    have h5 := (mem_Icc.mp (board_sub hf _ (hG h1) ((ha a).mpr ⟨0,by omega,by simp⟩))).1
    have h6 := (mem_Icc.mp (board_sub hf _ (hG h1) ((ha _).mpr ⟨2,by omega,rfl⟩))).2
    rw [mem_insert,mem_Icc]
    omega
  exact (card_le_card hsub).trans card_biUnion_le

/-- Sum over the pitches: rows in progression and reserved deficient pairs, one pair per row. -/
theorem boxes (hf : IsArithInterSet n F) (hhc : h ≤ c) (hc : Spans F c) (h3 : 3 ≤ m)
    (hk : k ≤ m) (hm : m ≤ 4) (hP : ∀ p ∈ P, Broken F h p ∧ Held F h k p) :
    #((rooted F h m).filter Good) + #P ≤
      slots F h c k 1 m + ∑ d ∈ Icc 2 ((n-1)/2), slots F h c k d m := by
  have h1 : (1:ℕ) ∉ Icc 2 ((n-1)/2) := by simp
  rw [← sum_insert (f:=fun d ↦ slots F h c k d m) h1]
  have h2 := good_lines (G:=rooted F h m) hf (filter_subset _ _)
    (fun S hS ↦ h3.trans (mem_rooted.mp hS).2.2)
  have h4 : #P = ∑ d ∈ insert 1 (Icc 2 ((n-1)/2)), #(P.filter fun p ↦ scale F h k p = d) :=
    card_eq_sum_card_fiberwise fun p hp ↦ scale_range hf hhc hc (hP p hp).1 (hP p hp).2
  rw [h4]
  refine (Nat.add_le_add_right h2 _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := by
    rcases mem_insert.mp hd with rfl|hd
    · exact Nat.one_pos
    · exact (by decide : 0 < 2).trans_le (mem_Icc.mp hd).1
  apply box_pitch hf hd0 hhc hc hk hm
  intro p hp
  obtain ⟨h5,rfl⟩ := mem_filter.mp hp
  exact ⟨(hP p h5).1,scale_fits (hP p h5).1 (hP p h5).2⟩

end Erdos272.Reserva
