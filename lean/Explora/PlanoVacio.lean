import Explora.PlanoAhorro

/- Two leaves of the tree closed in their upper range without enumerating positions, by lem:witness and the
   saving by intervals: `t_vacio` for all n ≥ 74 and `u_vacio` for all n ≥ 44. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F : Family} {n h x k L : ℕ} {S T K A : Row}

/-! ### Closed form of `S(L,k)` -/

/-- Closed form of `lineCount`: `⌊(L+1)²/4⌋ - C(k,2)` if `2k ≤ L+1`, and `C(L+2-k,2)` otherwise. -/
def lineFast (L k : ℕ) : ℕ :=
  if 2*k ≤ L+1 then (L+1)^2/4 - k*(k-1)/2 else (L+1-k)*(L+2-k)/2

lemma tri_step (k : ℕ) : (k+1)*k/2 = k*(k-1)/2 + k := by
  have h1 : (k+1)*k = k*(k-1) + 2*k := by
    rcases k with _|j
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  rw [h1]
  omega

lemma tri_small (h : 2*k ≤ L+1) : k*(k-1)/2 + k ≤ (L+1)^2/4 := by
  have h1 : (2*k)^2 ≤ (L+1)^2 := Nat.pow_le_pow_left h 2
  have h2 : k*(k-1) + k ≤ k*k := by
    rcases k with _|j
    · simp
    · rw [Nat.add_sub_cancel]; exact (by ring : (j+1)*j+(j+1) = (j+1)*(j+1)).le
  have h3 : (2*k)^2 = 4*(k*k) := by ring
  have h4 : k ≤ k*k := by
    rcases k with _|j
    · simp
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

lemma fast_step (h : k ≤ L) : lineFast L k = min k (L+1-k) + lineFast L (k+1) := by
  unfold lineFast
  have ht := tri_step k
  by_cases h1 : 2*(k+1) ≤ L+1
  · rw [ite_eq_left (show 2*k ≤ L+1 by omega),ite_eq_left h1,Nat.add_sub_cancel,ht]
    have h2 := tri_small h1
    rw [Nat.add_sub_cancel,ht] at h2
    omega
  · rw [ite_eq_right h1,show L+1-(k+1) = L-k by omega,show L+2-(k+1) = L+1-k by omega]
    by_cases h2 : 2*k ≤ L+1
    · rw [ite_eq_left h2]
      have h3 := tri_small h2
      rcases (show L+1 = 2*k ∨ L+1 = 2*k+1 by omega) with he|he
      · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
        rw [he,show L-(j+1) = j by omega,show 2*(j+1)-(j+1) = j+1 by omega,Nat.add_sub_cancel]
        rw [he,Nat.add_sub_cancel] at h3
        have h4 : (2*(j+1))^2/4 = (j+1)*(j+1) := by
          rw [show (2*(j+1))^2 = (j+1)*(j+1)*4 by ring]; exact Nat.mul_div_cancel _ (by decide)
        have h5 : (j+1)*(j+1) = (j+1)*j + (j+1) := by ring
        have h6 : j*(j+1) = (j+1)*j := Nat.mul_comm _ _
        have h7 : 2 ∣ (j+1)*j := (Nat.even_mul_succ_self j).two_dvd |>.trans (by rw [Nat.mul_comm])
        omega
      · rw [he,show L-k = k by omega,show 2*k+1-k = k+1 by omega]
        rw [he] at h3
        have h4 : (2*k+1)^2/4 = k*k+k := by
          rw [show (2*k+1)^2 = 1+4*(k*k+k) by ring]; omega
        have h5 : k*(k+1) = (k+1)*k := Nat.mul_comm _ _
        have h6 : k*k+k = (k+1)*k := by ring
        have h7 : 2 ∣ (k+1)*k := (Nat.even_mul_succ_self k).two_dvd |>.trans (by rw [Nat.mul_comm])
        have h8 : (k+1)*k = k*(k-1)+2*k := by
          rcases k with _|j
          · rfl
          · rw [Nat.add_sub_cancel]; ring
        omega
    · rw [ite_eq_right h2]
      obtain ⟨j,hj⟩ : ∃ j, L = k+j := ⟨L-k,by omega⟩
      subst hj
      rw [show k+j+1-k = j+1 by omega,show k+j+2-k = j+2 by omega,show k+j-k = j by omega]
      have h3 : (j+1)*(j+2) = j*(j+1)+2*(j+1) := by ring
      omega

theorem line_fast (L k : ℕ) : lineCount L k = lineFast L k := by
  by_cases h : k ≤ L
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    induction d generalizing k with
    | zero =>
      rw [Nat.add_zero]
      unfold lineCount lineFast
      rw [Icc_self,sum_singleton]
      split_ifs with h1
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> decide
      · rw [show k+1-k = 1 by omega,show k+2-k = 2 by omega]
        omega
    | succ d ih =>
      rw [fast_step h]
      have h1 := ih (k+1) (by omega)
      rw [show k+1+d = k+(d+1) by omega] at h1
      rw [← h1]
      have he : Icc k (k+(d+1)) = insert k (Icc (k+1) (k+(d+1))) := by
        ext j
        simp only [mem_insert,mem_Icc]
        omega
      unfold lineCount
      rw [he,sum_insert (by simp)]
  · unfold lineCount lineFast
    rw [Icc_eq_empty h,sum_empty]
    split_ifs with h1
    · omega
    · rw [show L+1-k = 0 by omega,Nat.zero_mul,Nat.zero_div]

/-- Running sum for evaluating `stockLen` in the kernel. -/
def lenAccum (N k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => lenAccum N k i + lineFast (N/(i+1)+1) k

lemma len_accum (N k j : ℕ) :
    ∑ i ∈ range j, lineCount (N/(i+1)+1) k = lenAccum N k j := by
  induction j with
  | zero => simp [lenAccum]
  | succ j ih => rw [lenAccum,sum_range_succ,ih,line_fast]

lemma stock_len (n k : ℕ) : stockLen n k = lenAccum (n-1) k ((n-1)/2) := len_accum _ _ _

lemma line_quota (hk : 2 ≤ k) : lineCount (k+1) 4 ≤ Stock.quota k := by
  rw [line_fast]
  by_cases h : 6 ≤ k
  · unfold lineFast Stock.quota
    rw [ite_eq_left (by omega)]
    have h1 : (k+1+1)^2 = k^2+4*(k+1) := by ring
    rw [h1]
    omega
  · interval_cases k <;> decide

lemma len_stock (n : ℕ) : stockLen n 4 ≤ Stock.stock (n-1) := by
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  exact line_quota ((Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr (by omega))

lemma answer_low (n : ℕ) : 2*erdos_272.answer n + n ≥ n^2 + n/2 := by
  unfold erdos_272.answer
  rw [Nat.choose_two_right]
  have h1 : 2 ∣ n*(n-1) := (Nat.even_mul_pred_self n).two_dvd
  have h2 : n*(n-1) + n = n^2 := by
    rcases n with _|j
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  omega

theorem pair_arith (hn : 44 ≤ n) : 4*n + 1 + stockLen n 4 ≤ erdos_272.answer n := by
  by_cases h : n < 130
  · rw [stock_len]
    unfold erdos_272.answer
    rw [Nat.choose_two_right]
    interval_cases n <;> decide +kernel
  · have h1 := len_stock n
    have h2 := Stock.stock_uniform (n-1) (by omega)
    have h3 := answer_low n
    obtain ⟨N,rfl⟩ : ∃ N, n = N+1 := ⟨n-1,by omega⟩
    rw [Nat.add_sub_cancel] at h1 h2
    have h4 : 129 ≤ N := by omega
    have h5 : 129*N ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h4
    have h6 : (N+1)^2 = N^2+2*N+1 := by ring
    rw [h6] at h3
    omega

theorem triple_arith (hn : 74 ≤ n) : 6*n + stockLen n 4 ≤ erdos_272.answer n + 3 := by
  by_cases h : n < 170
  · rw [stock_len]
    unfold erdos_272.answer
    rw [Nat.choose_two_right]
    interval_cases n <;> decide +kernel
  · have h1 := len_stock n
    have h2 := Stock.stock_uniform (n-1) (by omega)
    have h3 := answer_low n
    obtain ⟨N,rfl⟩ : ∃ N, n = N+1 := ⟨n-1,by omega⟩
    rw [Nat.add_sub_cancel] at h1 h2
    have h4 : 169 ≤ N := by omega
    have h5 : 169*N ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h4
    have h6 : (N+1)^2 = N^2+2*N+1 := by ring
    rw [h6] at h3
    omega

/-- The intervals save `n-1` in total as long as there are at most `(n-12)/2` slots. -/
lemma saving_room (hn : 2*k+12 ≤ n) : (n-1+1)^2 + 4*k < 4*lineCount n 4 + 4 := by
  rw [line_fast]
  unfold lineFast
  rw [ite_eq_left (by omega),Nat.sub_add_cancel (by omega)]
  have h1 : (n+1)^2 = n^2+2*n+1 := by ring
  omega

/-! ### The leaves -/

lemma contact_three (hn : 4 ≤ n) : contact n 3 + 9 = 3*n := by
  have h0 : contact (n-3) 0 = 0 := by unfold contact; simp
  rw [contact_step (by omega),contact_step (by omega),contact_step (by omega),
    show n-1-1-1 = n-3 by omega,h0]
  omega

lemma contact_two (hn : 3 ≤ n) : contact n 2 + 5 = 2*n := by
  have h0 : contact (n-2) 0 = 0 := by unfold contact; simp
  rw [contact_step (by omega),contact_step (by omega),show n-1-1 = n-2 by omega,h0]
  omega

/-- Leaf `t_vacio` for all `n ≥ 74`: `|F| + 3 ≤ 6n + stockLen n 4`. -/
theorem t_vacio_alto (hn : 74 ≤ n) (c : TripleCase n F) (h0 : Common n F 3 = ∅) : False := by
  have hm := c.strict.meets (by omega)
  obtain ⟨K,hK,hKc⟩ := c.short
  have h1 := empty_count c.strict.legal hm c.three (Subset.refl F) c.strict.legal hm h0
    (board_sub c.strict.legal K hK) (card_pos.mp (by omega)) (fun S hS ↦ hm S hS K hK) (by omega)
    (saving_room (n:=n) (by omega))
  rw [hKc,sum_Ico_succ_top (by decide),sum_Ico_succ_top (by decide),Ico_self,sum_empty,
    sum_Ico_succ_top (by decide),sum_Ico_succ_top (by decide),Ico_self,sum_empty] at h1
  have h2 := contact_three (n:=n) (by omega)
  have h3 := contact_two (n:=n-1) (by omega)
  have h4 := contact_two (n:=n-2) (by omega)
  have h5 := triple_arith hn
  have h6 := c.strict.size
  omega

/-- Leaf `u_vacio` for all `n ≥ 44`: `|F| ≤ 4n + 1 + stockLen n 4`. -/
theorem u_vacio_alto (hn : 44 ≤ n) (c : PairCase n F h x) (h0 : Common n F 3 = ∅) : False := by
  have hm := c.strict.meets (by omega)
  have hsub : F.erase {h,x} ⊆ F := erase_subset _ _
  have h2 : #({h,x} : Row) = 2 := card_pair c.ne.symm
  have h1 := empty_count (F:=F.erase {h,x}) (K:={h,x}) (legal_sub c.strict.legal hsub)
    (fun S hS T hT ↦ hm S (hsub hS) T (hsub hT))
    (fun S hS ↦ c.rest S (mem_of_mem_erase hS) (ne_of_mem_erase hS)) hsub c.strict.legal hm h0
    (insert_subset c.hh (singleton_subset_iff.mpr c.hx)) (card_pos.mp (by omega))
    (fun S hS ↦ hm S hS _ c.mem) (by omega) (saving_room (n:=n) (by omega))
  rw [card_erase_of_mem c.mem,h2,sum_Ico_succ_top (by decide),Ico_self,sum_empty,
    sum_Ico_succ_top (by decide),Ico_self,sum_empty] at h1
  have h3 := contact_three (n:=n) (by omega)
  have h4 := contact_two (n:=n-1) (by omega)
  have h5 := pair_arith hn
  have h6 := c.strict.size
  omega

end Erdos272.Plano
