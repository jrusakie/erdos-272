import Solution.TowerSigns

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma test_sum (ht : Trace F w) (hd : 0 < d) (n : ℕ) :
    ∑ S ∈ F, w S * test n d S = 0 := by
  simp only [test,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  calc
    _ = sign d x * ∑ S ∈ F, w S * delta x d S := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [delta_sum ht hd,mul_zero]

lemma test_hit (hd : 0 < d) (hs : runs a d 7 ⊆ Icc 1 n) :
    test n d (runs a d 7) ≠ 0 := by
  have ha : a ∈ Icc 1 n := hs (by simpa using at_seven a d 0 (by decide))
  rw [test,sum_eq_single_of_mem a ha,at_long hd]
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  intro x _ h
  have hh : delta x d (runs a d 7) = 0 := by
    by_contra hn
    obtain ⟨hx,hy⟩ := delta_ends hn
    have hu := tail_lower hx
    have hv := (site_bounds hy).2
    rw [(run_ends a d 6).2] at hv
    omega
  rw [hh,mul_zero]

lemma detect (ht : Trace F w) (hf : IsArithInterSet n F) (hm : Meets F)
    (hr : ∀ S ∈ F, #S ≠ 2) (hd : 0 < d) (hb : Top F w d)
    (hs : runs a d 7 ∈ F) (hw : w (runs a d 7) ≠ 0) : False := by
  have he := test_sum ht hd n
  rw [sum_eq_single_of_mem _ hs] at he
  · exact mul_ne_zero hw (test_hit hd (mem_powerset.mp (hf.1 hs))) he
  intro T hu hn
  by_cases hv : w T = 0
  · rw [hv,zero_mul]
  suffices hh : test n d T = 0 by rw [hh,mul_zero]
  by_contra hh
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hp := right_ne_zero_of_mul hx
  have hne : T ≠ runs x d 7 := by
    intro he
    subst T
    exact hn (by rw [unique_long ht hf hm hd hb hs hw hu hv])
  obtain ⟨b,he⟩ := other_row ht hf hd hb hu hv hne hp
  obtain ⟨hx,hy⟩ := delta_ends hp
  have hc : 2 ≤ #T := (card_pair (show x ≠ x+6*d by omega)).symm.le.trans
    (card_le_card (insert_subset hx (singleton_subset_iff.mpr hy)))
  have hz : 3 ≤ #T := by have := hr T hu;omega
  have hsub := mem_powerset.mp (hf.1 hu)
  exact hh (by rw [he];exact line_zero hd hz (by rwa [← he]))

lemma no_pairs (ht : Trace F w) (hf : IsArithInterSet n F) (hm : Meets F)
    (hr : ∀ S ∈ F, #S ≠ 2) (hs : S ∈ F) (hw : w S ≠ 0) : #S ≠ 7 := by
  intro he
  let G := F.filter fun T ↦ w T ≠ 0 ∧ #T = 7
  have hh : S ∈ G := mem_filter.mpr ⟨hs,hw,he⟩
  obtain ⟨T,hu,hv⟩ := exists_max_image G stride ⟨S,hh⟩
  obtain ⟨hT,hw',he'⟩ := mem_filter.mp hu
  obtain ⟨a,d,hd,ht'⟩ := repr_good (ht.seven hT hw' he') (by omega)
  rw [he'] at ht'
  have hb : Top F w d := by
    intro Q hQ hw he
    have := hv Q (mem_filter.mpr ⟨hQ,hw,he⟩)
    rwa [ht',stride_runs] at this
  exact detect ht hf hm hr hd hb (ht' ▸ hT) (ht' ▸ hw')

end Tower
end Erdos272.Diagram
