import Explora.ReservaCaja
import Solution.Budgets
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/- lem:three:reserved of D. O'Keefe (three/links.tex): theorem `reservado`. A crooked row through the root
   with some reserved deficient pair pays with the gap of that pair; the others pay with their deficient
   pairs, which are not reserved. -/
namespace Erdos272.Reserva
open Finset Intervals Erdos272.Star Erdos272.Plano
open scoped Classical

variable {n h c k m d x y i j u : ℕ} {F G : Family} {S T : Row} {p : ℕ × ℕ} {O : ℕ → ℕ}

/-- Crooked rows through the root with some reserved deficient pair. -/
noncomputable def heldRows (F : Family) (h k m : ℕ) : Family :=
  (rooted F h m).filter fun S ↦ ¬ Good S ∧ ∃ p ∈ Scale.faults S h ∅, Held F h k p

/-- Crooked rows through the root without reserved deficient pairs. -/
noncomputable def freeRows (F : Family) (h k m : ℕ) : Family :=
  (rooted F h m).filter fun S ↦ ¬ Good S ∧ ∀ p ∈ Scale.faults S h ∅, ¬ Held F h k p

lemma rooted_split (F : Family) (h k m : ℕ) :
    #(rooted F h m) = #((rooted F h m).filter Good) + #(heldRows F h k m) + #(freeRows F h k m) := by
  have h1 := card_filter_add_card_filter_not (s:=rooted F h m) Good
  have h2 := card_filter_add_card_filter_not (s:=(rooted F h m).filter fun S ↦ ¬ Good S)
    (fun S ↦ ∃ p ∈ Scale.faults S h ∅, Held F h k p)
  have h3 : ((rooted F h m).filter fun S ↦ ¬ Good S).filter
      (fun S ↦ ∃ p ∈ Scale.faults S h ∅, Held F h k p) = heldRows F h k m := by
    rw [heldRows,filter_filter]
  have h4 : ((rooted F h m).filter fun S ↦ ¬ Good S).filter
      (fun S ↦ ¬ ∃ p ∈ Scale.faults S h ∅, Held F h k p) = freeRows F h k m := by
    rw [freeRows,filter_filter]
    apply filter_congr
    intro S _
    simp only [not_exists,not_and]
  rw [h3,h4] at h2
  omega

lemma root_unique (hf : IsArithInterSet n F) (h3 : 3 ≤ m) (hS : S ∈ rooted F h m)
    (hT : T ∈ rooted F h m) (hp : p ∈ Scale.faults S h ∅) (hq : p ∈ edges T) : S = T := by
  obtain ⟨h1,h2,h4⟩ := mem_rooted.mp hS
  obtain ⟨h5,h6,h7⟩ := mem_rooted.mp hT
  exact Scale.exclusive hf (mem_filter.mpr ⟨h1,h2,h3.trans h4⟩) (mem_filter.mpr ⟨h5,h6,h3.trans h7⟩)
    hp hq

/-- Full box: progressions and crooked rows with a reserved pair. -/
lemma held_boxes (hf : IsArithInterSet n F) (hhc : h ≤ c) (hc : Spans F c) (h3 : 3 ≤ m)
    (hk : k ≤ m) (hm : m ≤ 4) :
    #((rooted F h m).filter Good) + #(heldRows F h k m) ≤
      slots F h c k 1 m + ∑ d ∈ Icc 2 ((n-1)/2), slots F h c k d m := by
  have hex : ∀ S ∈ heldRows F h k m, ∃ p ∈ Scale.faults S h ∅, Held F h k p :=
    fun S hS ↦ (mem_filter.mp hS).2.2
  choose! e he using hex
  have hinj : Set.InjOn e (heldRows F h k m) := by
    intro S hS T hT heq
    have h1 := (he T hT).1
    rw [← heq] at h1
    exact root_unique hf h3 (mem_filter.mp hS).1 (mem_filter.mp hT).1 (he S hS).1 (mem_filter.mp h1).1
  rw [← card_image_of_injOn hinj]
  apply boxes hf hhc hc h3 hk hm
  intro p hp
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
  obtain ⟨h1,h2,_⟩ := mem_rooted.mp (mem_filter.mp hS).1
  exact ⟨⟨S,h1,h2,(he S hS).1⟩,(he S hS).2⟩

/-- The deficient pairs of the free crooked rows are distinct and not reserved. -/
lemma free_faults (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n) (h3 : 3 ≤ k) :
    ∑ S ∈ freeRows F h k k, #(Scale.faults S h ∅) + #(held n F h k) ≤ (n-1).choose 2 := by
  have hd : (freeRows F h k k : Set Row).PairwiseDisjoint fun S ↦ Scale.faults S h ∅ := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne (root_unique hf h3 (mem_filter.mp hS).1 (mem_filter.mp hT).1 hp (mem_filter.mp hq).1)
  rw [← card_biUnion hd]
  have hsub : (freeRows F h k k).biUnion (fun S ↦ Scale.faults S h ∅) ⊆
      edges (outside n h) \ held n F h k := by
    intro p hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    obtain ⟨h1,_,h2⟩ := mem_filter.mp hS
    exact mem_sdiff.mpr ⟨Scale.faults_outside (board_sub hf _ (mem_rooted.mp h1).1) hp,
      fun hu ↦ h2 p hp (mem_filter.mp hu).2⟩
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_eq_card (show held n F h k ⊆ edges (outside n h) from filter_subset _ _)
  have h4 := edge_card (outside n h)
  rw [outside_card hh] at h4
  omega

lemma free_fault (hf : IsArithInterSet n F) (h3 : 3 ≤ m) (hS : S ∈ freeRows F h k m) :
    1 ≤ #(Scale.faults S h ∅) := by
  obtain ⟨h1,hg,_⟩ := mem_filter.mp hS
  obtain ⟨h2,h4,h5⟩ := mem_rooted.mp h1
  obtain ⟨⟨x,y⟩,he,_,hw⟩ := Bracket.bad_exists (board_sub hf _ h2) h4 (by omega) hg
  obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
  obtain ⟨hx0,hx⟩ := mem_erase.mp hx
  obtain ⟨hy0,hy⟩ := mem_erase.mp hy
  exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_edges.mpr ⟨hx,hy,hxy⟩,⟨hx0,hy0,notMem_empty _⟩,hw⟩⟩

/-- First inequality. -/
theorem first_bound (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n) (hhc : h ≤ c) (hc : Spans F c)
    (h3 : 3 ≤ k) (h4 : k ≤ 4) :
    #(rooted F h k) + #(held n F h k) ≤ (n-1).choose 2 + slots F h c k 1 k +
      ∑ d ∈ Icc 2 ((n-1)/2), slots F h c k d k := by
  have h5 := rooted_split F h k k
  have h6 := held_boxes hf hhc hc h3 le_rfl h4
  have h7 := free_faults hf hh h3
  have h8 : #(freeRows F h k k) ≤ ∑ S ∈ freeRows F h k k, #(Scale.faults S h ∅) := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun S hS ↦ free_fault hf h3 hS
  omega

/-! ### Crooked rows with a single deficient pair -/

/-- `{0,1,2,4}` and `{0,1,2,3,4,6}`, to the right. -/
def TailR (h d : ℕ) (S : Row) : Prop := (h+d,h+4*d) ∈ Scale.faults S h ∅ ∨
  (h+d,h+6*d) ∈ Scale.faults S h ∅ ∧ h+4*d ∈ S
/-- The same ones, to the left. -/
def TailL (h d : ℕ) (S : Row) : Prop := 4*d < h ∧ (h-4*d,h-d) ∈ Scale.faults S h ∅ ∨
  6*d < h ∧ (h-6*d,h-d) ∈ Scale.faults S h ∅ ∧ h-4*d ∈ S
/-- `{-2,0,1,2}` and its reflection. -/
def AcrossR (n h d : ℕ) (S : Row) : Prop :=
  (2*d < h ∧ h+2*d ≤ n) ∧ (h-2*d,h+d) ∈ Scale.faults S h ∅
def AcrossL (n h d : ℕ) (S : Row) : Prop :=
  (2*d < h ∧ h+2*d ≤ n) ∧ (h-d,h+2*d) ∈ Scale.faults S h ∅

lemma lone_types (hf : IsArithInterSet n F) (hS : S ∈ F) (hh : h ∈ S) (hg : ¬ Good S) (h4 : 4 ≤ #S)
    (h1 : #(Scale.faults S h ∅) ≤ 1) :
    ∃ d, 0 < d ∧ (TailR h d S ∨ TailL h d S ∨ AcrossR n h d S ∨ AcrossL n h d S) := by
  have hb := board_sub hf _ hS
  obtain ⟨x,y,d,he,ha⟩ := Scale.lone_of_small (D:=∅) (Or.inl rfl) hS hb hh hg h4 h1
  have hd := ha.pos
  refine ⟨d,hd,?_⟩
  have hx := ha.value
  have hx1 := (mem_Icc.mp (hb ha.hx)).1
  have hy1 := (mem_Icc.mp (hb ha.hy)).1
  have hp := ha.even_path
  unfold Nat.dist at hx
  rcases ha.shape hb with ⟨hy,hs,hl,hr⟩|⟨hy,hs⟩ <;> unfold Nat.dist at hy
  · rcases hs with ⟨h5,h6⟩|⟨h5,h6⟩
    · rw [show x = h-d by omega,show y = h+2*d by omega,Scale.arc_eq (by omega)] at he
      exact Or.inr (Or.inr (Or.inr ⟨⟨hl,hr⟩,he⟩))
    · rw [show x = h+d by omega,show y = h-2*d by omega,Scale.arc_comm,Scale.arc_eq (by omega)] at he
      exact Or.inr (Or.inr (Or.inl ⟨⟨hl,hr⟩,he⟩))
  · rcases hs with ⟨h5,h6⟩|⟨h5,h6⟩
    · refine Or.inr (Or.inl ?_)
      rcases hy with hy|hy
      · rw [show x = h-d by omega,show y = h-4*d by omega,Scale.arc_comm,Scale.arc_eq (by omega)] at he
        exact Or.inl ⟨by omega,he⟩
      · rw [show x = h-d by omega,show y = h-6*d by omega,Scale.arc_comm,Scale.arc_eq (by omega)] at he
        refine Or.inr ⟨by omega,he,?_⟩
        rcases hp with ⟨t,ht,hp⟩|⟨t,ht,_⟩
        · have h7 : 2 ≤ t := by
            by_contra! hu
            have := Nat.mul_le_mul_left (2*d) (Nat.lt_succ_iff.mp hu)
            omega
          have h8 := hp 2 h7
          rwa [show 2*d*2 = 4*d by ring] at h8
        · omega
    · refine Or.inl ?_
      rcases hy with hy|hy
      · rw [show x = h+d by omega,show y = h+4*d by omega,Scale.arc_eq (by omega)] at he
        exact Or.inl he
      · rw [show x = h+d by omega,show y = h+6*d by omega,Scale.arc_eq (by omega)] at he
        refine Or.inr ⟨he,?_⟩
        rcases hp with ⟨t,ht,_⟩|⟨t,ht,hp⟩
        · omega
        · have h7 : 2 ≤ t := by
            by_contra! hu
            have := Nat.mul_le_mul_left (2*d) (Nat.lt_succ_iff.mp hu)
            omega
          have h8 := hp 2 h7
          rwa [show 2*d*2 = 4*d by ring] at h8

lemma fault_edge (hf : IsArithInterSet n F) (h3 : 3 ≤ m) (hS : S ∈ rooted F h m)
    (hT : T ∈ rooted F h m) (hp : (x,y) ∈ Scale.faults S h ∅) (hx : x ∈ T) (hy : y ∈ T) : S = T :=
  root_unique hf h3 hS hT hp (mem_edges.mpr ⟨hx,hy,(fault_data hp).2.2.1⟩)

lemma tailR_one (hf : IsArithInterSet n F) (h3 : 3 ≤ m) (hS : S ∈ rooted F h m)
    (hT : T ∈ rooted F h m) (h1 : TailR h d S) (h2 : TailR h d T) : S = T := by
  rcases h1 with h1|⟨h1,h1'⟩ <;> rcases h2 with h2|⟨h2,h2'⟩
  · exact root_unique hf h3 hS hT h1 (mem_filter.mp h2).1
  · exact fault_edge hf h3 hS hT h1 (fault_data h2).1 h2'
  · exact (fault_edge hf h3 hT hS h2 (fault_data h1).1 h1').symm
  · exact root_unique hf h3 hS hT h1 (mem_filter.mp h2).1

lemma tailL_one (hf : IsArithInterSet n F) (h3 : 3 ≤ m) (hS : S ∈ rooted F h m)
    (hT : T ∈ rooted F h m) (h1 : TailL h d S) (h2 : TailL h d T) : S = T := by
  rcases h1 with ⟨_,h1⟩|⟨_,h1,h1'⟩ <;> rcases h2 with ⟨_,h2⟩|⟨_,h2,h2'⟩
  · exact root_unique hf h3 hS hT h1 (mem_filter.mp h2).1
  · exact fault_edge hf h3 hS hT h1 h2' (fault_data h2).2.1
  · exact (fault_edge hf h3 hT hS h2 h1' (fault_data h1).2.1).symm
  · exact root_unique hf h3 hS hT h1 (mem_filter.mp h2).1

/-- At most `e` free crooked rows with four or more sites have a single deficient pair. -/
theorem lone_count (hf : IsArithInterSet n F) :
    #((freeRows F h k 4).filter fun S ↦ #(Scale.faults S h ∅) ≤ 1) ≤ odd n F h k := by
  let V := (freeRows F h k 4).filter fun S ↦ #(Scale.faults S h ∅) ≤ 1
  have hV : ∀ S ∈ V, S ∈ rooted F h 4 ∧ (∀ p ∈ Scale.faults S h ∅, ¬ Held F h k p) ∧
      ∃ d, 0 < d ∧ (TailR h d S ∨ TailL h d S ∨ AcrossR n h d S ∨ AcrossL n h d S) := by
    intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    obtain ⟨h3,hg,h4⟩ := mem_filter.mp h1
    obtain ⟨h5,h6,h7⟩ := mem_rooted.mp h3
    exact ⟨h3,h4,lone_types hf h5 h6 hg h7 h2⟩
  have up : ∀ S ∈ V, ∀ x y, (x,y) ∈ Scale.faults S h ∅ → 1 ≤ x ∧ y ≤ n := by
    intro S hS x y hp
    have hb := board_sub hf _ (mem_rooted.mp (hV S hS).1).1
    exact ⟨(mem_Icc.mp (hb (fault_data hp).1)).1,(mem_Icc.mp (hb (fault_data hp).2.1)).2⟩
  have hsub : V ⊆ ((V.filter fun S ↦ ∃ d, 0 < d ∧ TailR h d S) ∪
      (V.filter fun S ↦ ∃ d, 0 < d ∧ TailL h d S)) ∪
      (V.filter fun S ↦ ∃ d, 0 < d ∧ AcrossR n h d S) ∪
      (V.filter fun S ↦ ∃ d, 0 < d ∧ AcrossL n h d S) := by
    intro S hS
    obtain ⟨_,_,d,hd,h1⟩ := hV S hS
    simp only [mem_union,mem_filter]
    rcases h1 with h1|h1|h1|h1
    · exact Or.inl (Or.inl (Or.inl ⟨hS,d,hd,h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hS,d,hd,h1⟩))
    · exact Or.inl (Or.inr ⟨hS,d,hd,h1⟩)
    · exact Or.inr ⟨hS,d,hd,h1⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)) ?_))
  · apply card_le_card_of_forall_subsingleton (fun S d ↦ 0 < d ∧ TailR h d S)
    · intro S hS
      obtain ⟨h1,d,hd,h2⟩ := mem_filter.mp hS
      obtain ⟨_,h3,_⟩ := hV S h1
      refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,?_⟩,hd,h2⟩
      · rcases h2 with h2|⟨h2,_⟩ <;> have := up S h1 _ _ h2 <;> omega
      · rcases h2 with h2|⟨h2,_⟩
        · exact Or.inl ⟨(up S h1 _ _ h2).2,h3 _ h2⟩
        · exact Or.inr ⟨(up S h1 _ _ h2).2,h3 _ h2⟩
    · intro d _ S hS T hT
      exact tailR_one hf (by decide) (hV S (mem_filter.mp hS.1).1).1 (hV T (mem_filter.mp hT.1).1).1
        hS.2.2 hT.2.2
  · apply card_le_card_of_forall_subsingleton (fun S d ↦ 0 < d ∧ TailL h d S)
    · intro S hS
      obtain ⟨h1,d,hd,h2⟩ := mem_filter.mp hS
      obtain ⟨_,h3,_⟩ := hV S h1
      have hn : h ≤ n := (mem_Icc.mp (board_sub hf _ (mem_rooted.mp (hV S h1).1).1
        (mem_rooted.mp (hV S h1).1).2.1)).2
      refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,?_⟩,hd,h2⟩
      · rcases h2 with ⟨h4,_⟩|⟨h4,_⟩ <;> omega
      · rcases h2 with ⟨h4,h2⟩|⟨h4,h2,_⟩
        · exact Or.inl ⟨h4,h3 _ h2⟩
        · exact Or.inr ⟨h4,h3 _ h2⟩
    · intro d _ S hS T hT
      exact tailL_one hf (by decide) (hV S (mem_filter.mp hS.1).1).1 (hV T (mem_filter.mp hT.1).1).1
        hS.2.2 hT.2.2
  · apply card_le_card_of_forall_subsingleton (fun S d ↦ 0 < d ∧ AcrossR n h d S)
    · intro S hS
      obtain ⟨h1,d,hd,h2⟩ := mem_filter.mp hS
      obtain ⟨_,h3,_⟩ := hV S h1
      exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by have := h2.1; omega⟩,h2.1,h3 _ h2.2⟩,hd,h2⟩
    · intro d _ S hS T hT
      exact root_unique hf (by decide) (hV S (mem_filter.mp hS.1).1).1
        (hV T (mem_filter.mp hT.1).1).1 hS.2.2.2 (mem_filter.mp hT.2.2.2).1
  · apply card_le_card_of_forall_subsingleton (fun S d ↦ 0 < d ∧ AcrossL n h d S)
    · intro S hS
      obtain ⟨h1,d,hd,h2⟩ := mem_filter.mp hS
      obtain ⟨_,h3,_⟩ := hV S h1
      exact ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by have := h2.1; omega⟩,h2.1,h3 _ h2.2⟩,hd,h2⟩
    · intro d _ S hS T hT
      exact root_unique hf (by decide) (hV S (mem_filter.mp hS.1).1).1
        (hV T (mem_filter.mp hT.1).1).1 hS.2.2.2 (mem_filter.mp hT.2.2.2).1

/-- Second inequality: rows with four or more sites count twice. -/
theorem second_bound (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n) (hhc : h ≤ c) (hc : Spans F c)
    (h3 : 3 ≤ k) (h4 : k ≤ 4) :
    #(rooted F h k) + #(rooted F h 4) + #(held n F h k) ≤ (n-1).choose 2 + odd n F h k +
      slots F h c k 1 k + slots F h c k 1 4 +
      ∑ d ∈ Icc 2 ((n-1)/2), (slots F h c k d k + slots F h c k d 4) := by
  have h5 := rooted_split F h k k
  have h6 := rooted_split F h k 4
  have h7 := held_boxes hf hhc hc h3 le_rfl h4
  have h8 := held_boxes hf hhc hc (by decide : 3 ≤ 4) h4 le_rfl
  have h9 := free_faults hf hh h3
  have h10 := lone_count (h:=h) (k:=k) hf
  have he : freeRows F h k 4 = (freeRows F h k k).filter fun S ↦ 4 ≤ #S := by
    ext S
    simp only [freeRows,rooted,mem_filter]
    constructor
    · rintro ⟨⟨a,b,e⟩,f⟩
      exact ⟨⟨⟨a,b,h4.trans e⟩,f⟩,e⟩
    · rintro ⟨⟨⟨a,b,_⟩,f⟩,e⟩
      exact ⟨⟨a,b,e⟩,f⟩
  have h11 : #(freeRows F h k k) + #(freeRows F h k 4) ≤
      ∑ S ∈ freeRows F h k k, #(Scale.faults S h ∅) +
        #((freeRows F h k 4).filter fun S ↦ #(Scale.faults S h ∅) ≤ 1) := by
    rw [he,filter_filter,card_filter,card_filter,card_eq_sum_ones,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have := free_fault hf h3 hS
    split_ifs <;> omega
  rw [sum_add_distrib]
  omega

/-- Progressions of pitch greater than one that omit the root. -/
lemma coarse_count (hf : IsArithInterSet n F) (h3 : ∀ S ∈ Omits F h, 3 ≤ #S)
    (hO : ∀ d, 2 ≤ d → #(Stock.lines (Omits F h) d) ≤ O d) :
    #(coarse (Omits F h)) ≤ ∑ d ∈ Icc 2 ((n-1)/2), O d := by
  have hsub : coarse (Omits F h) ⊆ (Icc 2 ((n-1)/2)).biUnion fun d ↦ Stock.lines (Omits F h) d := by
    intro S hS
    obtain ⟨h1,hg,hn⟩ := mem_filter.mp hS
    obtain ⟨d,hd,hl⟩ := Stock.line_exists (h3 S h1) hg
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hn (Scale.line_unit hl)
    refine mem_biUnion.mpr ⟨d,?_,mem_lines.mpr ⟨h1,hl⟩⟩
    obtain ⟨h4,a,ha⟩ := hl
    have hb := board_sub hf _ (mem_filter.mp h1).1
    have h5 := (mem_Icc.mp (hb ((ha a).mpr ⟨0,by omega,by simp⟩))).1
    have h6 := (mem_Icc.mp (hb ((ha _).mpr ⟨2,by omega,rfl⟩))).2
    rw [mem_Icc]
    omega
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun d hd ↦ hO d (mem_Icc.mp hd).1))

lemma short_rows (F : Family) (h : ℕ) (h3 : 3 ≤ k) (h4 : k ≤ 4) :
    #(rooted F h k) = #(rooted F h 4) + (4-k)*#(rooted F h 3 \ rooted F h 4) := by
  rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
  · have hs : rooted F h 4 ⊆ rooted F h 3 := by
      intro S hS
      obtain ⟨a,b,e⟩ := mem_rooted.mp hS
      exact mem_rooted.mpr ⟨a,b,by omega⟩
    have := card_sdiff_add_card_eq_card hs
    omega
  · omega

/-- **lem:three:reserved**. -/
theorem reservado : Reservado := by
  intro n h c k F O hf hh h3 hhc hc hk hO
  have h5 := coarse_count hf h3 hO
  have h6 := first_bound hf hh hhc hc (by omega : 3 ≤ k) (by omega)
  have h7 := second_bound hf hh hhc hc (by omega : 3 ≤ k) (by omega)
  have h8 := short_rows F h (by omega : 3 ≤ k) (by omega)
  unfold total
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
  rw [sum_add_distrib] at h7
  omega

end Erdos272.Reserva

#print axioms Erdos272.Reserva.reservado
