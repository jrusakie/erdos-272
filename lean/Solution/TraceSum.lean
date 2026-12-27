import Solution.TraceCost

namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {F G : Family} {S T P Q U : Row} {n a d : ℕ} {w : Row → ℚ}

lemma push_price {α β : Type} {D : Finset α} {E : Finset β} (f : α → β) (g : β → ℚ)
    (hi : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a=b) (hf : ∀ a ∈ D, f a ∈ E)
    (hg : ∀ b ∈ E, 0 ≤ g b) :
    (∑ a ∈ D, g (f a)) ≤ ∑ b ∈ E, g b := by
  have he : D.image f ⊆ E := image_subset_iff.mpr hf
  rw [← sum_image (show Set.InjOn f ↑D from fun a ha b hb ↦ hi a ha b hb)]
  exact sum_le_sum_of_subset_of_nonneg he (fun b hb _ ↦ hg b hb)

lemma trace_sum (hu : F ⊆ (Icc 1 n).powerset) (w : Row → ℚ) :
    (∑ P ∈ reserve F, price n F w P) ≤
    (n+1 : ℚ)*((∑ x ∈ edges (Icc 1 n), weight F w (three x)^2) +
      (∑ x ∈ edges (Icc 1 n), weight F w (four x)^2) +
      (∑ P ∈ windows (Icc 1 n), weight F w P^2)) := by
  have hx := push_price (D:=reserve F) (E:=edges (Icc 1 n)) xCode
    (fun x ↦ (n+1 : ℚ) * weight F w (three x)^2)
    (fun _ hp _ hq h ↦ codes_inj hp hq (.inl h))
    (fun _ hp ↦ (code_bounds hu hp).1) (fun _ _ ↦ by positivity)
  have hy := push_price (D:=reserve F) (E:=edges (Icc 1 n)) yCode
    (fun x ↦ (n+1 : ℚ) * weight F w (four x)^2)
    (fun _ hp _ hq h ↦ codes_inj hp hq (.inr (.inl h)))
    (fun _ hp ↦ (code_bounds hu hp).2.1) (fun _ _ ↦ by positivity)
  have hl := push_price (D:=reserve F) (E:=windows (Icc 1 n)) prefix6
    (fun P ↦ ((n+1 : ℚ)-first P) * weight F w P^2)
    (fun _ hp _ hq h ↦ codes_inj hp hq (.inr (.inr (.inl h))))
    (fun _ hp ↦ (code_bounds hu hp).2.2.1)
    (fun _ hp ↦ mul_nonneg (sub_nonneg.mpr (first_bounds hp).2.le) (sq_nonneg _))
  have hr := push_price (D:=reserve F) (E:=windows (Icc 1 n)) suffix6
    (fun P ↦ (first P : ℚ) * weight F w P^2)
    (fun _ hp _ hq h ↦ codes_inj hp hq (.inr (.inr (.inr h))))
    (fun _ hp ↦ (code_bounds hu hp).2.2.2.1) (fun _ _ ↦ by positivity)
  have he := add_le_add hl hr
  conv at he => rhs; rw [← sum_add_distrib]
  simp_rw [← add_mul,sub_add_cancel] at he
  simp only [price,sum_add_distrib]
  rw [add_assoc (_+_) (∑ P ∈ reserve F, ((n+1:ℚ) - first (prefix6 P)) * weight F w (prefix6 P)^2),
    mul_add,mul_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact add_le_add (add_le_add hx hy) he

lemma all_zero (hu : F ⊆ (Icc 1 n).powerset)
    (hz : ∀ R ∈ critical F, weight F w R = 0)
    (he : (∑ x ∈ edges (Icc 1 n), weight F w (three x)^2) +
      (∑ x ∈ edges (Icc 1 n), weight F w (four x)^2) +
      (∑ P ∈ windows (Icc 1 n), weight F w P^2) ≤ (∑ P ∈ reserve F, weight F w P ^ 2)) :
    ∀ P ∈ reserve F, weight F w P = 0 := by
  intro P hp
  by_contra hn
  have hh := (trace_sum hu w).trans (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (n+1:ℚ)))
  rw [Finset.mul_sum] at hh
  apply hh.not_gt
  refine sum_lt_sum ?_ ⟨P,hp,(debit hu hp hz).resolve_right (fun h ↦ hn h.1)⟩
  intro Q hq
  rcases debit hu hq hz with h|⟨h,h'⟩
  · exact h.le
  simpa only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] using h'

end Erdos272.Diagram
