import Solution.SixScore

namespace Erdos272.Diagram
open Finset
variable {F G : Family} {w : Row → ℚ} {S T U : Row}

def Thin (F : Family) := ∀ S ∈ F, #(windows S) ≤ 1

lemma count_windows (hs : S ⊆ U) (T : Row) :
    (#(windows (S ∩ T)) : ℚ) = ∑ P ∈ windows U, inc P S * inc P T := by
  refine card_features (windows U) id _ ?_
  intro P
  exact ⟨fun h ↦ ⟨windows_mono (inter_subset_left.trans hs) h,(mem_windows.mp h).1⟩,
    fun h ↦ mem_windows.mpr ⟨h.2,(mem_windows.mp h.1).2⟩⟩

lemma score_diagonal {n : ℕ} (hf : IsArithInterSet n F) (hc : Thin F) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * score (S ∩ T)) =
    ∑ S ∈ F, w S ^ 2 * score S := by
  refine sum_congr rfl ?_
  intro S hs
  rw [sum_eq_single_of_mem S hs,inter_self,sq]
  intro T ht hn
  have hw : #(windows (S ∩ T)) ≤ 1 :=
    (card_le_card (windows_mono inter_subset_left)).trans (hc _ hs)
  rw [score_zero (hf.2 hs ht hn.symm) hw,mul_zero]

lemma window_form (hf : F ⊆ U.powerset) (w : Row → ℚ) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * score (S ∩ T)) =
    (∑ S ∈ F, w S)^2 + (∑ x ∈ edges U, weight F w (two x)^2) -
    ((∑ x ∈ U, weight F w (one x)^2) + (∑ x ∈ edges U, weight F w (three x)^2) +
      (∑ x ∈ edges U, weight F w (four x)^2)) -
    (∑ P ∈ windows U, weight F w P ^ 2) := by
  rw [← signed hf w]
  have hg := gram F w (windows U) id
  simp only [id_eq] at hg
  rw [← hg,← sum_sub_distrib]
  apply sum_congr rfl
  intro S hs
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [score,count_windows (mem_powerset.mp (hf hs)),mul_sub]

lemma eliminate (hf : F ⊆ U.powerset) (hm : Meets F) (hc : Thin F)
    (hs : ∀ S ∈ F, w S ≠ 0 → score S = 0)
    (hz : ∀ P ∈ windows U, weight F w P = 0) : Restricted F w := by
  intro S hS hw
  have he := hs _ hS hw
  have hn := meets_pos hm hS
  have hu := score_bound hn (hc _ hS) he
  rw [score,sub_eq_zero] at he
  rcases (windows S).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero] at he
    exact tight_shape hn (defect_zero.mp he)
  obtain ⟨P,hP⟩ := h
  obtain ⟨hp,hp6,_⟩ := mem_windows.mp hP
  have hm' := eq_of_subset_of_card_le hp (by omega)
  subst P
  have ht := hz S (windows_mono (mem_powerset.mp (hf hS)) hP)
  rw [weight,sum_eq_single_of_mem S hS] at ht
  · exact (hw (by simpa [inc] using ht)).elim
  · intro T hT hn'
    by_cases h : w T = 0
    · simp [h]
    have h' : ¬ S ⊆ T := by
      intro hh
      have hh' := score_bound (meets_pos hm hT) (hc _ hT) (hs _ hT h)
      exact hn' (eq_of_subset_of_card_le hh (by omega)).symm
    simp [inc,h']

theorem thin_support {n : ℕ} (hf : IsArithInterSet n F) (hm : Meets F)
    (hc : Thin F) (hk : Kills F w (Icc 1 n)) : Restricted F w ∧ Relation F w := by
  have hs := window_form hf.1 w
  rw [score_diagonal hf hc, hk.1,show (∑ x ∈ edges (Icc 1 n), weight F w (two x)^2) = 0 from
    sum_eq_zero fun x hx ↦ by rw [hk.2 x hx]; norm_num] at hs
  have hD : ∀ S ∈ F, 0 ≤ w S ^ 2 * score S :=
    fun S hS ↦ mul_nonneg (sq_nonneg _) (nonneg (meets_pos hm hS) (hc _ hS))
  have h0 := sum_nonneg hD
  have h1 : 0 ≤ ∑ i ∈ Icc 1 n, weight F w (one i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (three i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ i ∈ edges (Icc 1 n), weight F w (four i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h6 : 0 ≤ ∑ i ∈ windows (Icc 1 n), weight F w i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · apply eliminate hf.1 hm hc
    · have he : (∑ S ∈ F, w S ^ 2 * score S) = 0 := by linarith
      intro S hS hw
      have hz := (sum_eq_zero_iff_of_nonneg hD).mp he S hS
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hw)
    · apply squares (f:=fun i ↦ weight F w i)
      linarith
  · apply recover hf.1 hk
    · apply squares (f:=fun i ↦ weight F w (one i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (three i))
      linarith
    · apply squares (f:=fun i ↦ weight F w (four i))
      linarith

end Erdos272.Diagram
