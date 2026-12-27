import Solution.Wu
import Solution.Short

namespace Erdos272
open Finset
open scoped Classical

variable {F G : Family} {n h k : ℕ} {S T E A : Row}

lemma split_card (F : Family) (h : ℕ) :
    #(Through F h) + #(Omits F h) = #F :=
  card_filter_add_card_filter_not (s:=F) (fun S ↦ h ∈ S)

lemma through_sub (F : Family) (h : ℕ) : Through F h ⊆ F := filter_subset _ _

lemma omits_board (hF : ∀ S ∈ F, S ⊆ E) : ∀ S ∈ Omits F h, S ⊆ E.erase h := by
  intro S hs x hx
  obtain ⟨hs',hn⟩ := mem_filter.mp hs
  exact mem_erase.mpr ⟨fun e ↦ hn (e ▸ hx),hF _ hs' hx⟩

lemma omit_covers (hc : Covers F A) (h : ℕ) : Covers (Omits F h) (A.erase h) := by
  intro S hs
  obtain ⟨hS,hn⟩ := mem_filter.mp hs
  obtain ⟨x,hx⟩ := hc S hS
  obtain ⟨hxS,hxA⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨hxS,mem_erase.mpr ⟨fun e ↦ hn (e ▸ hxS),hxA⟩⟩⟩

lemma crooked_sub (F : Family) : crooked F ⊆ F := filter_subset _ _
lemma crooked_rows (F : Family) : ∀ S ∈ crooked F, ¬ Good S := fun _ h ↦ (mem_filter.mp h).2

lemma board_sub (hf : IsArithInterSet n F) : ∀ S ∈ F, S ⊆ Icc 1 n :=
  fun _ hs ↦ mem_powerset.mp (hf.1 hs)

lemma wu_board (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬Good S)
    (he : ∀ S ∈ F, S ⊆ E) (ha : A ⊆ E) (h2 : 2 ≤ #A) (hc : ∀ S ∈ F, A ⊆ S)
    (hne : ∀ S ∈ F, S ≠ A) : #F ≤ #E-#A := by
  have hh : F.biUnion id ⊆ E := by
    intro x hx
    obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hx
    exact he _ hs hx
  rw [← card_sdiff_of_subset ha]
  exact (Wu.sparse hf h2 hc hne hn).trans (card_le_card (sdiff_subset_sdiff hh (Subset.rfl)))

def contact (n k : ℕ) := (n-1).choose 2 - (n-1-k).choose 2

lemma contact_mono (n : ℕ) {u v : ℕ} (h : u ≤ v) : contact n u ≤ contact n v :=
  Nat.sub_le_sub_left (Nat.choose_le_choose 2 (Nat.sub_le_sub_left h _)) _

lemma contact_step (hn : 2 ≤ n) (k : ℕ) :
    contact n (k+1) = n-2 + contact (n-1) k := by
  have hu : (n-1).choose 2 = (n-2).choose 2 + (n-2) := by
    have := Nat.choose_succ_succ (n-2) 1
    rw [show (n-2).succ = n-1 by omega,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at this
    omega
  have ht := Nat.choose_le_choose 2 (Nat.sub_le (n-2) k)
  unfold contact
  rw [hu,show n-1-1 = n-2 by omega,show n-1-(k+1) = n-2-k by omega]
  omega

/-- Count by the first contact with a set covering a rooted family.
    The rest of the board loses one site at each step. -/
theorem first_contact (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬Good S)
    (he : ∀ S ∈ F, S ⊆ E) (hh : h ∈ E) (ha : A ⊆ E) (hha : h ∉ A)
    (hr : Centered F h) (hc : Covers F A) : #F ≤ contact #E #A := by
  induction A using Finset.induction_on generalizing E F with
  | empty =>
    have hu : F = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro S hs
      have := hc S hs
      simp at this)
    simp [hu]
  | @insert x A hx ih =>
    have hxE := ha (mem_insert_self _ _)
    have hne : h ≠ x := fun e ↦ hha (e.symm ▸ mem_insert_self _ _)
    have hsub : ({h,x} : Row) ⊆ E := insert_subset hh (singleton_subset_iff.mpr hxE)
    have h2 : #({h,x} : Row) = 2 := by simp [hne]
    have hL : 2 ≤ #E := h2 ▸ card_le_card hsub
    have hth := through_sub F x
    have hfirst := wu_board (legal_sub hf hth) (fun S hS ↦ hn S (hth hS))
      (fun S hS ↦ he S (hth hS)) hsub h2.ge
      (fun S hs ↦ insert_subset (hr S (hth hs)) (singleton_subset_iff.mpr (mem_filter.mp hs).2))
      (fun S hs e ↦ hn S (hth hs) (e.symm ▸ good_pair h x))
    rw [h2] at hfirst
    have hom := omit_sub F x
    have hA : A ⊆ E.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e ↦ hx (e ▸ hy),ha (mem_insert_of_mem hy)⟩
    have htail := ih (legal_sub hf hom) (fun S hS ↦ hn S (hom hS)) (omits_board he)
      (mem_erase.mpr ⟨hne,hh⟩) hA (fun h ↦ hha (mem_insert_of_mem h))
      (fun S hs ↦ hr _ (hom hs)) (by simpa [hx] using omit_covers hc x)
    rw [card_erase_of_mem hxE] at htail
    rw [card_insert_of_notMem hx,contact_step hL,← split_card F x]
    exact Nat.add_le_add hfirst htail

lemma crooked_degree (hf : IsArithInterSet n F) (hm : Meets F)
    (hh : h ∈ Icc 1 n) (ha : A ∈ Omits F h) :
    #(Through (crooked F) h) ≤ contact n #A := by
  have ht : Through (crooked F) h ⊆ crooked F := through_sub _ _
  have hs := Subset.trans ht (crooked_sub F)
  have he := first_contact (legal_sub hf hs) (fun _ t ↦ crooked_rows F _ (ht t))
    (fun _ t ↦ board_sub hf _ (hs t)) hh (board_sub hf _ (omit_sub F h ha))
    (mem_filter.mp ha).2 (fun _ hs ↦ (mem_filter.mp hs).2)
    (fun _ t ↦ hm _ (hs t) _ (omit_sub F h ha))
  simpa [Nat.card_Icc] using he

end Erdos272
