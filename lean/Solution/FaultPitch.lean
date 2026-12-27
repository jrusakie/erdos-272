import Solution.FaultTotal
namespace Erdos272.Faults
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver Flow
open scoped Classical
variable {F H : Family} {h n N x y k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}

open Stock

def coeff15 (d : ℕ) :=
  if d < 2 then 0 else (100000*phi 15 d + (900*d^2-1))/(900*d^2)
def linear15 (d : ℕ) :=
  if d < 2 then 0 else (150+(d-1))/d

lemma estimate15 (hn : n ≤ 15*t) (hd : 2 ≤ d) (hu : d ≤ 14)
    (h : 4*d^2*k ≤ phi n (d*t)+6*d*n) :
    100000*k ≤ coeff15 d*n^2+1000*linear15 d*n := by
  have he : 100000*phi 15 d ≤ 900*d^2*coeff15 d ∧ 150 ≤ d*linear15 d := by
    interval_cases d <;> decide +kernel
  have hx : 15^2*phi n (d*t) ≤ n^2*phi 15 d := by
    rw [← phi_scale,← phi_scale n 15 d,mul_comm n 15]
    refine phi_mono_t _ (by linarith only [Nat.mul_le_mul_right d hn])
  have hd' : 0 < 900*d^2 := by positivity
  apply Nat.le_of_mul_le_mul_left _ hd'
  linarith only [h,hx,Nat.mul_le_mul_right (n^2) he.1,
    Nat.mul_le_mul_right (d*n) he.2]

lemma lines15 (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : ∀ S ∈ F, t+3 ≤ #S) (hn : n ≤ 15*t) (hd : d ∈ Icc 2 14) :
    100000*#(lines F d) ≤ coeff15 d*n^2+1000*linear15 d*n := by
  rcases (lines F d).eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  have hd0 : 0 < d := by omega
  obtain ⟨c,hc,hp⟩ := pivot hf hm hd0 hne
  exact estimate15 hn hl hu (spread_span hf hd0 hc hp (fun _ h ↦ hs _ (mem_filter.mp h).1))

lemma max_pitch (hl : Line S d) (hs : t+3 ≤ #S) (hn : n ≤ 15*t)
    (hb : S ⊆ Icc 1 n) : d ≤ 14 := by
  obtain ⟨_,a,he⟩ := hl
  have hu := (mem_Icc.mp (hb ((he _).mpr ⟨t+1,by omega,rfl⟩))).2
  by_contra! h
  have hv := Nat.mul_le_mul_right (t+1) h
  omega

theorem secondary_price (hf : IsArithInterSet n F) (hm : Meets F)
    (hs : ∀ S ∈ Omits F h, t+3 ≤ #S) (hn : n ≤ 15*t) :
    100000*#(secondary F h) ≤ 11842*n^2+341000*n := by
  have ha := legal_sub hf (omit_sub F h)
  have hc : secondary F h ⊆ (Icc 2 14).biUnion (lines (Omits F h)) := by
    intro S hS
    obtain ⟨ht,hg,ho⟩ := secondary_mem.mp hS
    have hh := hs _ ht
    obtain ⟨d,hd,hl⟩ := line_exists (by omega) hg
    have hd' : d ≠ 1 := fun e ↦ ho (line_unit (e ▸ hl))
    have hu := max_pitch hl hh hn (board_sub ha _ ht)
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,hu⟩,mem_filter.mpr ⟨ht,hl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hc).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=Icc 2 14) (fun d hd ↦
    lines15 ha (meets_sub hm (omit_sub _ _)) hs hn hd)).trans
  have hi : Icc 2 14 ⊆ segment 14 := Icc_subset_Icc (by decide) le_rfl
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ ↦ Nat.zero_le _)).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← total_segment,← total_segment,
    show Scale.total coeff15 14 = 11842 by decide +kernel,
    show Scale.total linear15 14 = 341 by decide +kernel]
  exact le_rfl

end Erdos272.Faults

