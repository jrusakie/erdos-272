import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Explora.CertTernas

/-! Simultaneous phase: rows that are progressions and meet pairwise share a residue class. -/
namespace Cert
open Finset

lemma gcd_lcm_dvd {p m d t : ℕ} (hp : p ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0)
    (h1 : Nat.gcd p d ∣ t) (h2 : Nat.gcd m d ∣ t) : Nat.gcd (Nat.lcm p m) d ∣ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact dvd_zero _
  have hl : Nat.lcm p m ≠ 0 := Nat.lcm_ne_zero hp hm
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_right hd) ht]
  intro q hq
  have h1' := (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_right hd) ht).mpr h1 q hq
  have h2' := (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_right hd) ht).mpr h2 q hq
  rw [Nat.factorization_gcd hp hd, Finsupp.inf_apply] at h1'
  rw [Nat.factorization_gcd hm hd, Finsupp.inf_apply] at h2'
  rw [Nat.factorization_gcd hl hd, Finsupp.inf_apply, Nat.factorization_lcm hp hm, Finsupp.sup_apply]
  omega

/-- Least common multiple of the pitches. -/
def mcm : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: L => Nat.lcm p.2 (mcm L)

lemma mcm_ne {L : List (ℕ × ℕ)} (h : ∀ p ∈ L, p.2 ≠ 0) : mcm L ≠ 0 := by
  induction L with
  | nil => exact one_ne_zero
  | cons p L ih => exact Nat.lcm_ne_zero (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma dvd_mcm {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : p ∈ L) : p.2 ∣ mcm L := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons q L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

lemma gcd_mcm_dvd {L : List (ℕ × ℕ)} {d t : ℕ} (hd : d ≠ 0) (h0 : ∀ p ∈ L, p.2 ≠ 0)
    (h : ∀ p ∈ L, Nat.gcd p.2 d ∣ t) : Nat.gcd (mcm L) d ∣ t := by
  induction L with
  | nil => simp [mcm]
  | cons p L ih =>
    have h0' := fun q hq => h0 q (List.mem_cons_of_mem p hq)
    exact gcd_lcm_dvd (h0 p List.mem_cons_self) (mcm_ne h0') hd (h p List.mem_cons_self)
      (ih h0' fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **Chinese remainder theorem for a finite family of pairwise compatible congruences.** -/
theorem crt_familia (L : List (ℕ × ℕ)) (h0 : ∀ p ∈ L, p.2 ≠ 0)
    (h : ∀ p ∈ L, ∀ q ∈ L, ∃ c, c ≡ p.1 [MOD p.2] ∧ c ≡ q.1 [MOD q.2]) :
    ∃ x, ∀ p ∈ L, x ≡ p.1 [MOD p.2] := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p L ih =>
    have h0' := fun q hq => h0 q (List.mem_cons_of_mem p hq)
    obtain ⟨x,hx⟩ := ih h0' fun q hq r hr => h q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
    have conv : ∀ m, (x ≡ p.1 [MOD m]) ↔ m ∣ ((p.1 : ℤ) - x).natAbs := fun m => by
      rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
    have hc : x ≡ p.1 [MOD Nat.gcd (mcm L) p.2] := by
      rw [conv]
      refine gcd_mcm_dvd (h0 p List.mem_cons_self) h0' fun q hq => ?_
      rw [← conv]
      obtain ⟨c,hc1,hc2⟩ := h p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
      exact ((hx q hq).of_dvd (Nat.gcd_dvd_left _ _)).trans
        ((hc2.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hc1.of_dvd (Nat.gcd_dvd_right _ _)))
    obtain ⟨y,hy1,hy2⟩ := Nat.chineseRemainder' hc
    refine ⟨y, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hy2
    · exact (hy1.of_dvd (dvd_mcm hq)).trans (hx q hq)

end Cert
