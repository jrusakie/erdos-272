import Solution.FlowPressure
namespace Erdos272.Flow
open Finset Intervals Lanes Scale Balance Wu Claims Erdos272.Star Gaps Cross Cross.Solver
open scoped Classical
variable {F H : Family} {h n N x y g m k s d w t z L R D Z u a b e r c : ℕ} {S T : Row}
variable {P Q : ℕ → Prop}

variable {l : ℕ}
lemma excludes (p : Pressure e N L s) (hp : 0 < n)
    (hw : Within N L s n l k t w) (ho : OK e n l k t w a r = true) : False := by
  let b := 100-2*a
  have hh : Regime a b r ∧ price e n l k t a b r ≤ 1000*boost a b r*value e n w a b :=
    of_decide_eq_true ho
  have h1 := Nat.mul_lt_mul_of_pos_left (p a b r hh.1) (pow_pos hp 2)
  rw [← price_scale,mul_left_comm,← value_scale,mul_comm n N] at h1
  have h2 := Nat.mul_le_mul_left (N^2) hh.2
  rw [← price_scale,mul_left_comm,← value_scale] at h2
  exact h1.not_ge ((price_mono e _ a b r hw.left hw.right hw.start).trans
    (h2.trans (Nat.mul_le_mul_left _ (value_mono e _ a b hw.last))))

lemma fan_sound (p : Pressure e N L s) (hp : 0 < n)
    (hw : Within N L s n l k t w) (z : Fan) (ho : verifyFan e n z l k t w = true) : False := by
  induction z generalizing l k t w with
  | point a r => exact Flow.excludes p hp hw ho
  | side x y ih jh =>
    rw [verifyFan,Bool.and_eq_true] at ho
    rcases le_total (n*L) (N*((l+k)/2)) with h1|h1
    · exact ih {hw with right := h1} ho.1
    exact jh {hw with left := h1} ho.2
  | depth x y ih jh =>
    rw [verifyFan,Bool.and_eq_true] at ho
    rcases le_total (n*(s-2)) (N*((t+w)/2)) with h1|h1
    · exact ih {hw with last := h1} ho.1
    exact jh {hw with start := h1} ho.2

def Closed (e : ℕ) := ∀ ⦃N L s⦄, L ≤ N → 81*N ≤ 1000*(s-2) → s ≤ N/2+1 → Pressure e N L s → False

lemma proof (e : ℕ) (z : Fan) (ho : verifyFan e 100000 z 0 100000 8100 50000 = true) :
    Closed e := by
  intro N L s hl ht hh p
  exact Flow.fan_sound p (by decide : 0 < 100000)
    ⟨by omega,by omega,by omega,by omega⟩ z ho

end Erdos272.Flow
