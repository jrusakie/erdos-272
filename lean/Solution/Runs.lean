import Solution.Small

namespace Erdos272
open Finset

def Ordinary (S : Row) : Prop := ∃ a b, a ≤ b ∧ S = Icc a b

def Omits (F : Family) (h : ℕ) := F.filter fun S ↦ h ∉ S

def Through (F : Family) (h : ℕ) := F.filter fun S ↦ h ∈ S

def Meets (F : Family) : Prop := ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty

def IntervalMeets (F : Family) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Ordinary (S ∩ T)

theorem good_nonempty {S : Row} (hg : Good S) : S.Nonempty := by
  obtain ⟨m,hm,ha⟩ := hg
  obtain ⟨a,d,he⟩ := ha.eq
  refine ⟨a,?_⟩
  change a ∈ SetLike.coe S
  rw [he]
  exact ⟨0,by simpa using hm,by simp⟩

lemma legal_meets {n : ℕ} {F : Family} (hf : IsArithInterSet n F)
    (h2 : 2 ≤ #F) : Meets F := by
  have hn : ∀ S ∈ F, S.Nonempty := by
    intro S hs
    have hc : (F.erase S).Nonempty := card_pos.mp (by rw [card_erase_of_mem hs]; omega)
    obtain ⟨T,ht⟩ := hc
    obtain ⟨hne,ht'⟩ := mem_erase.mp ht
    obtain ⟨x,hx⟩ := good_nonempty (hf.2 hs ht' hne.symm)
    exact ⟨x,(mem_inter.mp hx).1⟩
  intro S hs T ht
  by_cases he : S=T
  · rw [he,inter_self]
    exact hn _ ht
  exact good_nonempty (hf.2 hs ht he)

lemma legal_sub {n : ℕ} {F G : Family} (hf : IsArithInterSet n F) (h : G ⊆ F) :
    IsArithInterSet n G :=
  ⟨Subset.trans h hf.1,fun _ hs _ ht he ↦ hf.2 (h hs) (h ht) he⟩

lemma meets_sub {F G : Family} (hf : Meets F) (h : G ⊆ F) : Meets G :=
  fun _ hs _ ht ↦ hf _ (h hs) _ (h ht)

lemma meets_pos {F : Family} (hf : Meets F) {S : Row} (hs : S ∈ F) : S.Nonempty := by
  simpa using hf S hs S hs

namespace Intervals

def tops (S : Row) := S.filter fun x ↦ x+1 ∉ S

lemma last_top {S : Row} (hne : S.Nonempty) : S.max' hne ∈ tops S := by
  refine mem_filter.mpr ⟨max'_mem S hne,?_⟩
  intro hh
  have h := le_max' S _ hh
  omega

lemma tops_pos {S : Row} (hne : S.Nonempty) : 1 ≤ #(tops S) :=
  card_pos.mpr ⟨_,last_top hne⟩

lemma tops_ordinary {S : Row} (ho : Ordinary S) : #(tops S) = 1 := by
  obtain ⟨a,b,hab,rfl⟩ := ho
  apply card_eq_one.mpr
  use b
  ext i
  simp only [tops,mem_filter,mem_Icc,mem_singleton]
  omega

lemma ordinary_of_tops {S : Row} (hne : S.Nonempty) (ht : #(tops S) = 1) :
    Ordinary S := by
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := min'_mem S hne
  have hb : b ∈ S := max'_mem S hne
  obtain ⟨z,hz⟩ := card_eq_one.mp ht
  have he : b=z := mem_singleton.mp (hz ▸ last_top hne)
  have hall : ∀ i, a ≤ i → i ≤ b → i ∈ S := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact fun _ ↦ ha
    | succ i _ ih =>
      intro hib
      have hi' := ih (by omega)
      by_contra hn
      have hm : i ∈ tops S := mem_filter.mpr ⟨hi',hn⟩
      rw [hz,mem_singleton] at hm
      omega
  refine ⟨a,b,le_max' _ _ ha,?_⟩
  ext i
  rw [mem_Icc]
  exact ⟨fun hi ↦ ⟨min'_le _ _ hi,le_max' _ _ hi⟩,fun hi ↦ hall i hi.1 hi.2⟩

lemma bounds {S : Row} (ho : Ordinary S) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ S = Icc a b := by
  obtain ⟨a,b,hab,rfl⟩ := ho
  exact ⟨a,b,mem_Icc.mpr ⟨le_rfl,hab⟩,mem_Icc.mpr ⟨hab,le_rfl⟩,rfl⟩

end Intervals
end Erdos272
