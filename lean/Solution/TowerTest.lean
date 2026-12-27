import Solution.TowerPrice

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def sampler (x m : ℕ) (S : Row) : ℚ :=
  inc {x,x+m} S -
   (if 2 ∣ m then inc {x,x+m/2,x+m} S else 0) -
   (if 3 ∣ m then inc {x,x+m/3,x+2*(m/3),x+m} S else 0)

lemma sample_sum (ht : Trace F w) (x : ℕ) (hm : 0 < m) :
    ∑ S ∈ F, w S * sampler x m S = 0 := by
  have hp := ht.short ({x,x+m}) (.inl card_le_two)
  have h2 : 2 ∣ m → weight F w {x,x+m/2,x+m} = 0 :=
    fun h ↦ ht.short _ (.inr (.inl ⟨_,_,_,by omega,by omega,rfl⟩))
  have h3 : 3 ∣ m → weight F w {x,x+m/3,x+2*(m/3),x+m} = 0 :=
    fun h ↦ ht.short _ (.inr (.inr ⟨_,_,_,_,by omega,by omega,by omega,rfl⟩))
  unfold sampler
  split_ifs with h h' h'
  · simp_rw [mul_sub,sum_sub_distrib]
    rw [← weight,← weight,← weight,hp,h2 h,h3 h']
    norm_num
  · simp_rw [sub_zero,mul_sub,sum_sub_distrib]
    rw [← weight,← weight,hp,h2 h]
    norm_num
  · simp_rw [sub_zero,mul_sub,sum_sub_distrib]
    rw [← weight,← weight,hp,h3 h']
    norm_num
  simpa only [sub_zero,weight] using hp

lemma sample_ends (hp : sampler x m S ≠ 0) : x ∈ S ∧ x+m ∈ S := by
  by_contra! h
  rcases em (x ∈ S) with ha|ha
  · have := h ha
    simp [sampler,inc,insert_subset_iff,singleton_subset_iff,this] at hp
  simp [sampler,inc,insert_subset_iff,singleton_subset_iff,ha] at hp

lemma sample_next (ht : Trace F w) (hm : 0 < m) (hs : S ∈ F)
    (hw : w S ≠ 0) (hh : sampler x m S ≠ 0) :
    ∃ T ∈ F, T ≠ S ∧ w T ≠ 0 ∧ sampler x m T ≠ 0 := by
  by_contra! h
  have he := sample_sum ht x hm
  rw [sum_eq_single_of_mem _ hs] at he
  · exact mul_ne_zero hw hh he
  intro T hT hn
  by_cases hu : w T = 0
  · rw [hu,zero_mul]
  rw [h _ hT hn hu,mul_zero]

end Tower
end Erdos272.Diagram
