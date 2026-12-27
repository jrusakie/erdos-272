import Solution.InteriorUnique

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma expand (hf : F ⊆ U.powerset) (hm : Meets F) (hc : Unique F) (w : Row → ℚ) :
    (∑ p ∈ edges U, charge F w p) =
      (∑ S ∈ F, w S)^2 + (∑ p ∈ edges U, weight F w (two p)^2) -
        ∑ x ∈ U, weight F w (one x)^2 := by
  trans ∑ S ∈ F, ∑ T ∈ F, w S * w T * ((1+(#(edges (S ∩ T)) : ℚ)) - #(S ∩ T))
  · simp_rw [← column hc]
    rw [sum_comm]
    apply sum_congr rfl
    intro S hs
    rw [sum_comm]
    apply sum_congr rfl
    intro T ht
    rw [filled_count (hm _ hs _ ht) (inter_subset_left.trans (mem_powerset.mp (hf hs))),mul_sum]
  rw [sq,sum_mul,← gram,← gram,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  have hu := mem_powerset.mp (hf hs)
  rw [card_one hu T,card_two hu T]
  ring

lemma zeroes (hf : F ⊆ U.powerset) (hm : Meets F) (hc : Unique F)
    (hk : Kills F w U) (hp : p ∈ edges U) :
    total F w p = 0 ∧ ∀ S ∈ F, w S ≠ 0 → Filled p S → Coupled F p S := by
  have hn {p : Cord} {S : Row} : 0 ≤ w S ^ 2 * slip F p S := by
    refine mul_nonneg (sq_nonneg _) ?_
    unfold slip
    split <;> norm_num
  have hh : ∀ p ∈ edges U, 0 ≤ charge F w p := fun p _ ↦
    add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ hn)
  have he := expand hf hm hc w
  rw [hk.1,show (∑ i ∈ edges U,weight F w (two i)^2)=0 from
    sum_eq_zero fun i hi ↦ by rw [hk.2 i hi];norm_num] at he
  have hs : 0 ≤ ∑ x ∈ U, weight F w (one x)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hl := sum_nonneg hh
  have hz := (sum_eq_zero_iff_of_nonneg hh).mp (by linarith) p hp
  rw [charge] at hz
  have hu : ∀ S ∈ F, 0 ≤ w S ^ 2 * slip F p S := fun _ _ ↦ hn
  have ht := sum_nonneg hu
  refine ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (total F w p)]),?_⟩
  intro S h hw hq
  have hr := (sum_eq_zero_iff_of_nonneg hu).mp (by linarith [sq_nonneg (total F w p)]) S h
  by_contra hb
  simp [slip,hq,hb,hw] at hr

structure System (n : ℕ) (F : Family) (w : Row → ℚ) : Prop where
  legal : IsArithInterSet n F
  meets : Meets F
  large : ∀ S ∈ F, 3 ≤ #S
  uniq : Unique F
  kills : Kills F w (Icc 1 n)
  active : ∀ S ∈ F, w S ≠ 0

lemma System.coupled (h : System n F w) (hs : S ∈ F) (hp : Filled p S) : Coupled F p S :=
  (zeroes h.legal.1 h.meets h.uniq h.kills (hp.mono (board_sub h.legal _ hs)).edge).2 S hs
    (h.active _ hs) hp

lemma System.unite (h : System n F w) (hs : S ∈ F) (ht : T ∈ F)
    (hp : Filled p S) (hq : Filled p T) : Filled p (S ∩ T) :=
  common h.uniq hs ht (h.coupled hs hp) (h.coupled ht hq)

lemma System.zero (h : System n F w) (hp : p ∈ edges (Icc 1 n)) :
    ∑ S ∈ F, (if Filled p S then w S else 0) = 0 := by
  refine Eq.trans ?_ (zeroes h.legal.1 h.meets h.uniq h.kills hp).1
  rw [total]
  apply sum_congr rfl
  intro S hs
  have he : Filled p S ↔ Coupled F p S := ⟨h.coupled hs,Coupled.filled⟩
  simp [flag,he]

end Interior
end Erdos272.Diagram
