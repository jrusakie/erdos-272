import Solution.EndGenuine
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}
variable {s : ℚ}


abbrev Atoms (U : Row) := Option (↥U ⊕ ↥(edges U))
abbrev Space (U : Row) := Atoms U → ℚ

def stamp (U : Row) (s : ℚ) (c : Row → Cord → ℚ) (S : Row) : Space U
  | none => 1
  | some (.inl i) => s * inc (one i.val) S
  | some (.inr e) => c S e.val * inc (two e.val) S

def visible (G : Family) (a : ℕ) (U : Row) : Prop :=
  ∀ S ∈ G, ∀ i ∈ S, a < i → i ∈ U

lemma independent (hf : IsArithInterSet n G) (hb : Base G a)
    (hu : visible G a U) (hc : ∀ S ∈ G, Fixed S (c S)) (hs : s ≠ 0) :
    LinearIndepOn ℚ (stamp U s c) ↑G := by
  apply linearIndepOn_finset_iff.mpr
  intro w hz S hS
  by_contra hn
  let A := G.filter (fun T ↦ w T ≠ 0)
  have ha : S ∈ A := mem_filter.mpr ⟨hS,hn⟩
  have ht : A ⊆ G := filter_subset _ _
  have hx (T : Row) (hT : T ∈ A) (i : Atoms U) (hb : stamp U s c T i ≠ 0)
      (hp : ∀ R ∈ A, stamp U s c R i ≠ 0 → R=T) : False := by
    have hu : ∑ R ∈ G, w R * stamp U s c R i = 0 :=
      (Finset.sum_apply (M:=fun _ : Atoms U ↦ ℚ) i G (fun R ↦ w R • stamp U s c R)).symm.trans
        (congrFun hz i)
    rw [sum_eq_single_of_mem T (ht hT)] at hu
    · exact mul_ne_zero (mem_filter.mp hT).2 hb hu
    intro R hr hne
    by_cases hw : w R = 0
    · simp [hw]
    have hm : R ∈ A := mem_filter.mpr ⟨hr,hw⟩
    have he := not_not.mp (mt (hp R hm) hne)
    simp [he]
  rcases choose_private (legal_sub hf ht) (a:=a) (fun _ h ↦ hb _ (ht h)) ⟨S,ha⟩ with
    ⟨T,hT,x,hx',hl,hp⟩|⟨T,hT,x,hx',y,hy,hl,hlt,hf',hp⟩
  · apply hx T hT (some (.inl ⟨x,hu _ (ht hT) _ hx' hl⟩))
    · simp [stamp,inc,one,hx',hs]
    intro R hr he
    exact hp R hr (by by_contra h; simp [stamp,inc,one,h] at he)
  · have he : (x,y) ∈ edges U := mem_edges.mpr
      ⟨hu _ (ht hT) _ hx' hl,hu _ (ht hT) _ hy (hl.trans hlt),hlt⟩
    apply hx T hT (some (.inr ⟨(x,y),he⟩))
    · simp [stamp,hc _ (ht hT) _ hf',inc,two,insert_subset_iff,hx',hy]
    intro R hr he'
    by_cases h : x ∈ R ∧ y ∈ R
    · exact hp R hr h.1 h.2
    simp [stamp,inc,two,insert_subset_iff,h] at he'

end Erdos272.EndTransfer
