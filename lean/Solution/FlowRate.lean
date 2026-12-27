import Solution.FlowDensity
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

lemma harmonic_cost (hn : 5000 ≤ N) (L : ℕ) : 1000*harmonic L (N+1) ≤ 4*N*L := by
  have hh : harmonic L (N+1) ≤ harmonic L (512+(N+1)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _)) fun _ _ _ ↦ Nat.zero_le _
  have hb : (∑ i ∈ range (N+1), L/(512+i+1)) ≤ (N+1)*(L/512) := by
    refine le_trans (b:=∑ _ ∈ range (N+1), L/512) (sum_le_sum (fun i _ ↦ ?_)) ?_
    · exact Nat.div_le_div_left (by omega) (by decide)
    rw [sum_const,card_range,smul_eq_mul]
  have ha := harmonic_head L
  unfold harmonic at *
  conv_rhs at hh => rw [sum_range_add]
  linarith only [hh,hb,ha,Nat.mul_le_mul_right L hn,
    Nat.mul_le_mul (show 1000*(N+1) ≤ 2*N*512 by omega) (le_refl (L/512)),
    Nat.mul_le_mul_left N (Nat.mul_div_le L 512)]

lemma harmonic_eq (L n : ℕ) : (∑ d ∈ segment n, L/d) = harmonic L n := by
  rw [← total_segment,total_eq,harmonic]

lemma one_fee (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) (ho : Oriented F h)
    (ht : Test (longRows F h) h P) (hd : d ∈ segment n) :
    6*#(cells n h (centerAP F h) d) ≤ 5*#(pot F h P P d) +
      (6*((h-1)/d+(n-h)/d)+26) := by
  rcases (cells n h (centerAP F h) d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  have h1 := (mem_Icc.mp hd).1
  have h2 := Flow.grid_cost hh h1 (protected_of hf hm ho) (cap_sub _ _) (long_size _ _)
  have h3 := card_le_card (pot_mem ht ht h1 hne)
  exact h2.trans (by linarith only [h3])

def flat (n h : ℕ) := 6*(harmonic (h-1) n+harmonic (n-h) n)+26*n

lemma flat_rate (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n) (ho : Oriented F h)
    (ht : Test (longRows F h) h P) : Rate h F P P 1 4 (flat n h) := by
  have he := sum_le_sum (s:=segment n) (fun d hd ↦ one_fee hf hm hh ho ht hd)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    harmonic_eq,harmonic_eq,sum_const,smul_eq_mul,segment_card] at he
  unfold Rate flat
  linarith only [he,sum_pot F n h P P,card_le_card (st_sub F h),
    cap_cover hf (h:=h) (Subset.refl (centerAP F h))]

lemma flat_bound (hh : h ∈ Icc 1 (N+1)) (hn : 5000 ≤ N) :
    1000*(flat (N+1) h + exceptionCount (h-1) (N+1-h)) ≤ 30*N^2 := by
  have h0 := mem_Icc.mp hh
  have he : h-1+(N+1-h) = N := by omega
  have hu : exceptionCount (h-1) (N+1-h) ≤ N := by unfold exceptionCount;omega
  have hp := congrArg (N*·) he
  rw [mul_add] at hp
  unfold flat
  linarith only [hu,hp,harmonic_cost hn (h-1),harmonic_cost hn (N+1-h),
    Nat.mul_le_mul_right N hn,hn]

end Erdos272.Flow
