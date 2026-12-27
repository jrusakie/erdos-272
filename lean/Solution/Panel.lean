import Solution.OctaveRank
import Solution.Rooted

/- Extra linear relations on the columns for an arbitrary subfamily.
   A certificate need only recover columns on pairs of the chosen board.
   Constant sites and sites outside the board need no coordinates. -/
namespace Erdos272.Panel
open Finset Diagram
open scoped Classical
variable {F G : Family} {n h x y : ℕ} {S T U P : Row} {e : Cord} {w : Row → ℚ}
  {D : Finset Cord}

structure Vanish (G : Family) (w : Row → ℚ) : Prop where
  const : ∑ S ∈ G, w S = 0
  site : ∀ i, weight G w (one i) = 0

def Recovers (G : Family) (U : Row) (D : Finset Cord) : Prop :=
  ∀ w, Vanish G w → (∀ e ∈ edges U \ D, weight G w (two e) = 0) →
    ∀ e ∈ edges U, weight G w (two e) = 0

noncomputable def panel (G : Family) (U P : Row) (D : Finset Cord) (S : Row) :
    (Option ↥(U \ P)) ⊕ (↥(edges U \ D) ⊕ ↥(critical G)) → ℚ
  | .inl none => 1
  | .inl (some i) => inc (one i.val) S
  | .inr (.inl e) => inc (two e.val) S
  | .inr (.inr A) => inc A.val S

lemma vanishing (hu : ∀ S ∈ G, S ⊆ U) (hp : ∀ S ∈ G, P ⊆ S)
    (hz : ∑ S ∈ G, w S • panel G U P D S = 0) : Vanish G w := by
  have hc : ∑ S ∈ G, w S = 0 := by
    simpa [sum_apply,panel] using congrFun hz (.inl none)
  refine ⟨hc,fun i ↦ ?_⟩
  by_cases hi : i ∈ U
  · by_cases hi' : i ∈ P
    · have he : weight G w (one i) = ∑ S ∈ G, w S :=
        sum_congr rfl fun S hS ↦ by simp [inc,one,hp S hS hi']
      exact he.trans hc
    · simpa [sum_apply,panel,weight] using congrFun hz (.inl (some ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩))
  · exact sum_eq_zero fun S hS ↦ by simp [inc,one,show i ∉ S from fun h ↦ hi (hu S hS h)]

theorem recovery_bound (hf : IsArithInterSet n F) (hm : Meets F)
    (hnc : ∀ p, ¬ Centered F p) (hG : G ⊆ F) (hg : Octaves G)
    (hu : ∀ S ∈ G, S ⊆ U) (hp : ∀ S ∈ G, P ⊆ S) (hpu : P ⊆ U)
    (hd : D ⊆ edges U) (hr : Recovers G U D) :
    #G + #P + #D ≤ 1 + #U + (#U).choose 2 + #(critical G) := by
  have hlin : LinearIndepOn ℚ (panel G U P D) ↑G := by
    apply linearIndepOn_finset_iff.mpr
    intro w hz
    have hv := vanishing hu hp hz
    have he : ∀ e ∈ edges U, weight G w (two e) = 0 := by
      refine hr w hv ?_
      intro e he
      simpa [sum_apply,panel,weight] using congrFun hz (.inr (.inl ⟨e,he⟩))
    apply linearIndepOn_finset_iff.mp (octave_independent hf hm hnc hG hg) w
    funext j
    rcases j with (_ | ⟨⟨x,y⟩,hj⟩) | ⟨A,hA⟩
    · simpa [sum_apply,selected,row] using hv.const
    · obtain ⟨S,hS,hxy⟩ := mem_biUnion.mp hj
      obtain ⟨hx,hy,hlt⟩ := mem_edges.mp hxy
      simpa [sum_apply,selected,row,weight] using
        he (x,y) (mem_edges.mpr ⟨hu S hS hx,hu S hS hy,hlt⟩)
    · simpa [sum_apply,panel,selected] using congrFun hz (.inr (.inr ⟨A,hA⟩))
  have hl : LinearIndependent ℚ (fun x : ↥G ↦ panel G U P D x.val) := hlin
  have hb := hl.fintype_card_le_finrank
  simp only [Module.finrank_pi,Fintype.card_sum,Fintype.card_option,Fintype.card_coe] at hb
  have := card_sdiff_add_card_eq_card hpu
  have := card_sdiff_add_card_eq_card hd
  have := edge_card U
  omega

theorem omitted_bound (hf : IsArithInterSet n F) (hs : erdos_272.answer n < #F)
    (hh : h ∈ Icc 1 n) (hG : G ⊆ Omits F h) (hg : Octaves G)
    (hd : D ⊆ edges (outside n h)) (hr : Recovers G (outside n h) D) :
    #G + #(leaves n h F) + #D ≤ 1 + n.choose 2 + #(critical G) := by
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hm := strict_meets hn hf hs
  have hp : leaves n h F ⊆ outside n h := filter_subset _ _
  have hb := recovery_bound hf hm (strict_no_center hn hf hs) (hG.trans (omit_sub _ _)) hg
    (fun _ hS ↦ omit_outside hf (hG hS)) (fun _ hS ↦ all_leaves hm (hG hS)) hp hd hr
  have he := Nat.choose_succ_succ (n-1) 1
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hn,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at he
  rw [outside_card hh] at hb
  omega

end Erdos272.Panel
