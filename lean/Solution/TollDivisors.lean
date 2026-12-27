import Solution.Toll
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

lemma equal_quotient (hr : d ∣ Nat.dist x y) (he : y/d=x/d) : y=x := by
  have ha := Scale.residue_iff.mpr hr
  rw [← Nat.mod_add_div y d,← Nat.mod_add_div x d,ha,he]

lemma aligned_out (hx : x ∈ Icc 1 n) (d : ℕ) :
    #((outside n x).filter fun y ↦ d ∣ Nat.dist x y) ≤ n/d := by
  have h : x/d ∈ Icc 0 (n/d) := mem_Icc.mpr
    ⟨Nat.zero_le _,Nat.div_le_div_right (mem_Icc.mp hx).2⟩
  have he : #((Icc 0 (n/d)).erase (x/d)) = n/d := by
    rw [card_erase_of_mem h,Nat.card_Icc,Nat.sub_zero,Nat.add_sub_cancel]
  apply le_trans _ he.le
  refine card_le_card_of_injOn (fun y ↦ y/d) ?_ ?_
  · intro y hy
    obtain ⟨hy,hd⟩ := mem_filter.mp hy
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun h ↦ hn (equal_quotient hd h),
      mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right (mem_Icc.mp hy).2⟩⟩
  · intro y hy z hz he
    have hr := (Scale.residue_iff.mpr (mem_filter.mp hy).2).trans
      (Scale.residue_iff.mpr (mem_filter.mp hz).2).symm
    exact equal_quotient (Scale.residue_iff.mp hr) he

lemma divisor_sum (hx : x ∈ Icc 1 n) :
    ∑ y ∈ outside n x, #(Nat.dist x y).divisors ≤ harmonic n n := by
  have he (y : ℕ) (hy : y ∈ outside n x) :
      #(Nat.dist x y).divisors = #((segment n).filter fun d ↦ d ∣ Nat.dist x y) := by
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    have hp := Nat.dist_pos_of_ne hn.symm
    have hu : Nat.dist x y ≤ n := by
      have := mem_Icc.mp hx
      have := mem_Icc.mp hy
      unfold Nat.dist
      omega
    congr 1
    ext d
    rw [Nat.mem_divisors,mem_filter]
    exact ⟨fun h ↦ ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hp,
      (Nat.le_of_dvd hp h.1).trans hu⟩,h.1⟩,fun h ↦ ⟨h.2,hp.ne'⟩⟩
  rw [sum_congr rfl he,← Flow.harmonic_eq]
  apply le_trans _ (sum_le_sum (s:=segment n) (fun d _ ↦ aligned_out hx d))
  simp only [card_filter]
  exact sum_comm.le

lemma charge_unif (hf : IsArithInterSet n F) (hn : ∀ S ∈ F, ¬ Good S)
    (hxy : x ≠ y) (hc : ∀ S ∈ F, x ∈ S ∧ y ∈ S)
    (hu : n < 510510) (ht : 1536*n ≤ 35*t^3) (q : ℕ) :
    ∑ S ∈ F, toll q S ≤ n+12*q*t := by
  rcases F.eq_empty_or_nonempty with h|⟨U,hU⟩
  · simp [h]
  have h1 := (mem_Icc.mp (board_sub hf _ hU (hc U hU).1)).2
  have h2 := (mem_Icc.mp (board_sub hf _ hU (hc U hU).2)).2
  have he := Nat.dist_pos_of_ne hxy
  have hd : Nat.dist x y ≤ n := by unfold Nat.dist;omega
  have hh : #(Nat.dist x y).divisors ≤ t := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (show 3 ≠ 0 by decide)
    have := divisor_cube he
    omega
  exact (charge_pair hf hn hxy hc hu q).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)

end Erdos272.Integral

