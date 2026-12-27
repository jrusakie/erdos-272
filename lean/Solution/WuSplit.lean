import Solution.Consecutive

/- Pricing several sites per row, inspired by Wu's injection and O'Keefe §4.
   Instead of pruning private sites we keep the input family. We use a
   site outside the principal run only in a row with no available slot. -/
namespace Erdos272.Wu
open Finset
open scoped Classical

variable {F : Family} {x g n z r s b p i : ℕ} {S T E : Row}

/-- The whole run of the principal order, if it exists. -/
def Bill (F : Family) (x g : ℕ) (S : Row) : Prop :=
  ∃ b p i, Cost F x g S b p i

noncomputable def direct (F : Family) (x g : ℕ) (S : Row) : Row :=
  S.filter fun z ↦ ¬Bill F x g S ∧ ∃ r, Principal x g S r ∧ ¬Star.path x (g/r) S z

lemma direct_mem (h : z ∈ direct F x g S) : z ∈ S := (mem_filter.mp h).1

lemma principal_direct (ho : Principal x g S r) (hn : ¬Bill F x g S) :
    loose S x (g/r) ⊆ direct F x g S := by
  intro z hz
  obtain ⟨hs,hp⟩ := mem_sdiff.mp hz
  exact mem_filter.mpr ⟨hs,hn,r,ho,fun h ↦ hp (mem_filter.mpr ⟨hs,h⟩)⟩

lemma direct_no_bid (hf : IsArithInterSet n F) (hg : 0 < g) (hs : S ∈ F)
    (hz : z ∈ direct F x g S) :
    ∃ r, Principal x g S r ∧ ¬ ∃ u, Bid F x g S z r u := by
  obtain ⟨hS,hn,r,ho,hp⟩ := mem_filter.mp hz
  refine ⟨r,ho,?_⟩
  intro hw
  obtain ⟨u,p,hp',hd,hu,hv,hor,hmax⟩ := winning hf hg hs ho hS hp hw
  have hnz : z ≠ x := by
    intro he
    subst z
    apply hp
    right
    exact ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj];simpa⟩
  exact hn ⟨u*p,p,side x z,Or.inr
    ⟨u,z,rfl,rfl,mk_repeated hg ho hnz hp' hd hu hv hor hmax⟩⟩

lemma direct_disjoint (hf : IsArithInterSet n F) (hg : 0 < g) :
    (F : Set Row).PairwiseDisjoint (direct F x g) := by
  intro S hs T ht hne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨r,hr,hb⟩ := direct_no_bid hf hg hs hz
  obtain ⟨s,hss,hb'⟩ := direct_no_bid hf hg ht hz'
  have hr0 := Nat.pos_of_dvd_of_pos hr.1.1 hg
  have hs0 := Nat.pos_of_dvd_of_pos hss.1.1 hg
  rcases le_total (valTwo r) (valTwo s) with h|h
  · exact hb ⟨Nat.gcd r s,Nat.gcd_dvd_left _ _,val_gcd hr0 hs0 h,T,ht,hne,direct_mem hz',
      hss.1.down hg (Nat.gcd_dvd_right _ _)⟩
  · exact hb' ⟨Nat.gcd s r,Nat.gcd_dvd_left _ _,val_gcd hs0 hr0 h,S,hs,hne.symm,direct_mem hz,
      hr.1.down hg (Nat.gcd_dvd_right _ _)⟩

lemma direct_inside (hf : IsArithInterSet n F) (hg : 0 < g) (hs : S ∈ F)
    (ht : T ∈ F) (hc : Layer x g T 1) (hz : z ∈ direct F x g S) (hz' : z ∈ T)
    (hl : x ≤ z) (hu : z ≤ x+g) : S=T := by
  by_contra hn
  obtain ⟨hS,_,r,ho,hp⟩ := mem_filter.mp hz
  exact hp (inside_linked hg ho (mem_inter.mpr ⟨hS,hz'⟩) hl hu hc (hf.2 hs ht hn))

lemma direct_out (hg : 0 < g) (hz : z ∈ direct F x g S) (hc : Layer x g S b)
    (hi : i ≤ b) : z ≠ x+g/b*i := by
  obtain ⟨hS,_,r,ho,hp⟩ := mem_filter.mp hz
  have hl := Nat.mul_le_mul_left (g/b) hi
  rw [Nat.div_mul_cancel hc.1] at hl
  intro he
  subst z
  obtain ⟨k,hk⟩ := Nat.div_dvd_div_left ho.1.1 (ho.2 _ hc)
  apply hp
  right
  rw [hk,mul_assoc] at hl ⊢
  have hil : k*i ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (pitch_pos hg ho.1.1)
    rwa [Nat.div_mul_cancel ho.1.1]
  exact ⟨k*i,rfl,fun j hj ↦ ho.1.2 j (hj.trans hil)⟩

lemma direct_anchors (hg : 0 < g) (hz : z ∈ direct F x g S)
    (hc : Layer x g S 1) : z ≠ x ∧ z ≠ x+g := by
  exact ⟨by simpa using direct_out hg hz hc (Nat.zero_le _),
    by simpa using direct_out hg hz hc le_rfl⟩

end Erdos272.Wu
