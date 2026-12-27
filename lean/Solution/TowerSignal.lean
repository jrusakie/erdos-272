import Solution.TowerRepresent

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def probes (a d : ℕ) (T : Row) : ℚ :=
  inc {a,a+6*d} T - inc {a,a+3*d,a+6*d} T - inc {a,a+2*d,a+4*d,a+6*d} T

lemma probe_zero (ht : Trace F w) (a : ℕ) (hd : 0 < d) :
    ∑ S ∈ F, w S * probes a d S = 0 := by
  simp_rw [probes,mul_sub,sum_sub_distrib]
  rw [← weight,← weight,← weight,
      ht.short _ (.inl card_le_two),
      ht.short _ (.inr (.inl ⟨_,_,_,by omega,by omega,rfl⟩)),
      ht.short _ (.inr (.inr ⟨_,_,_,_,by omega,by omega,by omega,rfl⟩))]
  norm_num

lemma at_seven (a d : ℕ) (j : ℕ) (h : j ≤ 6) : a+j*d ∈ runs a d 7 := by
  rw [mul_comm j]
  exact run_mem _ _ (by omega)

lemma full_probe (a d : ℕ) : probes a d (runs a d 7) = -1 := by
  have ha : a ∈ runs a d 7 := by simpa using at_seven a d 0 (by decide)
  simp [probes,inc,insert_subset_iff,singleton_subset_iff,ha,at_seven a d 2 (by decide),at_seven a d 3 (by decide),
    at_seven a d 4 (by decide),at_seven a d 6 (by decide)]

lemma probe_next (ht : Trace F w) (hd : 0 < d) (hs : runs a d 7 ∈ F)
    (hw : w (runs a d 7) ≠ 0) :
    ∃ T ∈ F, T ≠ runs a d 7 ∧ w T ≠ 0 ∧ probes a d T ≠ 0 := by
  by_contra! h
  have he := probe_zero ht a hd
  rw [sum_eq_single_of_mem _ hs,full_probe] at he
  · exact hw (by linarith)
  intro T hT hn
  by_cases hu : w T = 0
  · rw [hu,zero_mul]
  rw [h _ hT hn hu,mul_zero]

lemma probe_ends (hp : probes a d T ≠ 0) : a ∈ T ∧ a+6*d ∈ T := by
  by_contra! h
  rcases em (a ∈ T) with ha|ha
  · have := h ha
    simp [probes,inc,insert_subset_iff,singleton_subset_iff,this] at hp
  simp [probes,inc,insert_subset_iff,singleton_subset_iff,ha] at hp

end Tower
end Erdos272.Diagram
