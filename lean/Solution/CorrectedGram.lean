import Solution.SevenScore
import Solution.WindowGram

namespace Erdos272.Diagram
open Finset
variable {F G : Family} {w : Row → ℚ} {S T U : Row} {n : ℕ}

noncomputable def reserve (F : Family) := F.biUnion sept

def Eight (F : Family) := ∀ S ∈ F, #S ≤ 8

lemma count_sept (hs : S ∈ F) (T : Row) :
    (#(sept (S ∩ T)) : ℚ) = ∑ P ∈ reserve F, inc P S * inc P T := by
  refine card_features (reserve F) id _ ?_
  intro P
  constructor
  · intro h
    exact ⟨mem_biUnion.mpr ⟨_,hs,sept_mono inter_subset_left h⟩,(mem_sept.mp h).1⟩
  · rintro ⟨hp,hp'⟩
    obtain ⟨R,_,h⟩ := mem_biUnion.mp hp
    exact mem_sept.mpr ⟨hp',(mem_sept.mp h).2⟩

lemma size_meet (hc : Eight F) (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T) :
    #(S ∩ T) ≤ 7 := by
  by_contra! h
  have he := eq_of_subset_of_card_le inter_subset_left ((hc _ hs).trans h)
  have he' := eq_of_subset_of_card_le inter_subset_right ((hc _ ht).trans h)
  exact hne (he.symm.trans he')

lemma corr_diagonal (hf : IsArithInterSet n F) (hc : Eight F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * corrected (S ∩ T)) =
    ∑ S ∈ F, w S ^ 2 * corrected S := by
  refine sum_congr rfl ?_
  intro S hs
  rw [sum_eq_single_of_mem S hs,inter_self,sq]
  intro T ht hn
  rw [corrected_zero (hf.2 hs ht hn.symm) (size_meet hc hs ht hn.symm),mul_zero]

lemma corr_form (hf : IsArithInterSet n F) (hc : Eight F) (w : Row → ℚ)
    (hz : ∀ P ∈ reserve F, weight F w P = 0) :
    (∑ S ∈ F, w S ^ 2 * corrected S) =
    (∑ S ∈ F, w S)^2 + (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) -
    ((∑ x ∈ Icc 1 n, weight F w (one x)^2) + (∑ x ∈ edges (Icc 1 n), weight F w (three x)^2) +
      (∑ x ∈ edges (Icc 1 n), weight F w (four x)^2)) -
    (∑ P ∈ windows (Icc 1 n), weight F w P ^ 2) := by
  rw [← corr_diagonal hf hc,← window_form hf.1 w]
  have hg := gram F w (reserve F) id
  simp only [id_eq] at hg
  rw [sum_eq_zero (s:=reserve F) (f:=fun i ↦ weight F w i ^ 2)
    (fun i hi ↦ by rw [hz i hi];norm_num)] at hg
  conv => rhs; rw [← add_zero (∑ S ∈ F, ∑ T ∈ F, w S * w T * score (S ∩ T)),← hg,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [corrected,count_sept hs,mul_add]

lemma peel_top {m : ℕ} (hm : ∀ R ∈ F, w R ≠ 0 → #R ≤ m)
    (hs : S ∈ F) (hw : w S ≠ 0) (hp : T ⊆ S) (ht : #T = m)
    (hz : weight F w T = 0) : False := by
  have he := eq_of_subset_of_card_le hp ((hm S hs hw).trans ht.ge)
  subst T
  rw [weight,sum_eq_single_of_mem S hs] at hz
  · exact hw (by simpa [inc] using hz)
  · intro T hT hn'
    by_cases h : w T = 0
    · simp [h]
    have h' : ¬ S ⊆ T := fun hh ↦ hn' (eq_of_subset_of_card_le hh ((hm T hT h).trans ht.ge)).symm
    simp [inc,h']

lemma corr_eliminate (hf : IsArithInterSet n F) (hm : Meets F) (hc : Eight F)
    (hs : ∀ S ∈ F, w S ≠ 0 → corrected S = 0)
    (hz : ∀ P ∈ reserve F, weight F w P = 0)
    (hw : ∀ P ∈ windows (Icc 1 n), weight F w P = 0) : Restricted F w := by
  have h7 : ∀ R ∈ F, w R ≠ 0 → #R ≤ 7 := fun R hR h ↦
    size_corrected (meets_pos hm hR) (hc _ hR) (hs _ hR h)
  have hnone : ∀ R ∈ F, w R ≠ 0 → sept R = ∅ := by
    intro R hR h
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hp',hp7,_⟩ := mem_sept.mp hp
    exact peel_top h7 hR h hp' hp7 (hz P (mem_biUnion.mpr ⟨_,hR,hp⟩))
  have hscore : ∀ R ∈ F, w R ≠ 0 → score R = 0 := by
    intro R hR h
    simpa [corrected,hnone _ hR h] using hs _ hR h
  have h6 : ∀ R ∈ F, w R ≠ 0 → #R ≤ 6 := by
    intro R hR h
    have hu := excess (hc _ hR)
    rw [hnone _ hR h,card_empty] at hu
    exact score_bound (meets_pos hm hR) hu (hscore _ hR h)
  intro S hS h
  have hu : windows S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro P hp
    obtain ⟨hp',hp6,_⟩ := mem_windows.mp hp
    exact peel_top h6 hS h hp' hp6 (hw P (windows_mono (mem_powerset.mp (hf.1 hS)) hp))
  have hh : defect S = 0 := by simpa [score,hu] using hscore S hS h
  exact tight_shape (meets_pos hm hS) (defect_zero.mp hh)

end Erdos272.Diagram
