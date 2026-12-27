import Solution.Five

namespace Erdos272.Diagram
open Finset Construction
open scoped Classical

def Test (F : Family) (w : Row → ℚ) (f : Row → ℚ) : Prop :=
  (∑ S ∈ F, w S * f S) = 0 ∧ Exchange f

def Selects (U T : Row) (f : Row → ℚ) : Prop :=
  ∀ R ⊆ U, FirstFour R → f R = if R = T then 1 else 0

variable {F : Family} {w : Row → ℚ} {f g : Row → ℚ} {T U : Row}

lemma test_sub (hf : Test F w f) (hg : Test F w g) :
    Test F w (fun x ↦ f x - g x) := by
  constructor
  · simp_rw [mul_sub,sum_sub_distrib,hf.1,hg.1,sub_zero]
  · intro h d hd hh
    dsimp only
    rw [hf.2 h d hd hh,hg.2 h d hd hh]
    ring

lemma test_sum (D : Family) (G : Row → Row → ℚ) (hg : ∀ A ∈ D, Test F w (G A)) :
    Test F w (fun S ↦ ∑ A ∈ D, G A S) := by
  constructor
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun A ha ↦ (hg A ha).1
  · intro h d hd hh
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib,
      ← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro A ha
    exact (hg A ha).2 _ _ hd hh

lemma selector_aux (hrel : Relation F w) (U : Row) (k : ℕ) :
    ∀ T, FirstFour T → 4 < #T+k → ∃ f, Test F w f ∧ Selects U T f := by
  induction k with
  | zero =>
    intro T ht hk
    have := four_size ht
    omega
  | succ k ih =>
    intro T ht hk
    let D := U.powerset.filter fun A ↦ FirstFour A ∧ T ⊂ A
    have hD : ∀ A ∈ D, ∃ f, Test F w f ∧ Selects U A f := by
      intro A ha
      obtain ⟨_,hf,hs⟩ := mem_filter.mp ha
      exact ih A hf (by have := card_lt_card hs; omega)
    choose! G hgood hsel using hD
    have hsum := test_sum D G hgood
    have hc : Test F w (inc T) := ⟨hrel T ht,column_exchange ht⟩
    refine ⟨_,test_sub hc hsum,?_⟩
    intro R hr hf
    have he : (∑ A ∈ D, G A R) = if R ∈ D then 1 else 0 := by
      calc
        _ = ∑ A ∈ D, if R = A then (1:ℚ) else 0 :=
          sum_congr rfl fun A ha ↦ hsel A ha R hr hf
        _ = _ := by rw [sum_ite_eq]
    change inc T R - (∑ A ∈ D, G A R) = _
    rw [he]
    by_cases h : R = T
    · subst R
      simp [inc,D]
    · by_cases h' : T ⊆ R
      · have hm : R ∈ D := mem_filter.mpr ⟨mem_powerset.mpr hr,hf,
          ssubset_of_subset_of_ne h' (Ne.symm h)⟩
        simp [h,h',hm,inc]
      · have hm : R ∉ D := fun he ↦ h' (mem_filter.mp he).2.2.1
        simp [h,h',hm,inc]

lemma selector (hrel : Relation F w) (U : Row) (ht : FirstFour T) :
    ∃ f, Test F w f ∧ Selects U T f := selector_aux hrel U 5 T ht (by omega)

lemma test_isolate {A : Row} (ha : A ∈ F) (hw : w A ≠ 0)
    (ht : Test F w f) (hz : f A ≠ 0) :
    ∃ B ∈ F, B ≠ A ∧ w B ≠ 0 ∧ f B ≠ 0 := by
  by_contra! h
  have he := ht.1
  rw [sum_eq_single_of_mem A ha] at he
  · exact (mul_ne_zero hw hz) he
  · intro B hb hba
    by_cases h0 : w B = 0
    · rw [h0,zero_mul]
    · rw [h B hb hba h0,mul_zero]

end Erdos272.Diagram
