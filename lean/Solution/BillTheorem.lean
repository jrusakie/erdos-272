import Solution.BillFull

namespace Erdos272.Balance
open Finset Intervals Erdos272.Star Scale Claims Lanes
open scoped Classical
variable {F H : Family} {n h x y z d c a b u i j r s : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}
variable {P Q : ℕ → Prop} {f : ℕ → ℕ}

def Controls (n h a b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ d ∈ segment n, Control a b ((h-1)/d) ((n-h)/d) (f d)

theorem rate_sum (hf : IsArithInterSet n F) (hh : h ∈ Icc 1 n)
    (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hcst : Controls n h a b f) :
    Rate h F P Q a b (∑ d ∈ segment n, f d) := by
  have he := sum_le_sum (s:=segment n) (fun d hd ↦
    full_charge hh hc hP hQ (mem_Icc.mp hd).1 (hcst d hd))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at he
  exact ((Nat.add_le_add (Nat.mul_le_mul_left (a+b)
    (cap_cover hf (h:=h) (Subset.refl (centerAP F h))))
    (Nat.mul_le_mul_left a (cap_cover hf (st_sub F h)))).trans he).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_pot _ _ _ _ _)) _)

lemma right_cut (hf : IsArithInterSet n F) (hm : Meets F) (ho : Oriented F h)
    (hs : S ∈ Omits F h) (hr : ∀ z ∈ S, h < z) :
    ∃ c, Cut (longRows F h) (reserved (Omits F h)) h c := by
  rcases ho with hR|h0
  · exact cut_exists hf hm hR
  rw [no_reserve h0]
  refine ⟨h+1,by omega,?_,by simp,by simp⟩
  intro T ht
  obtain ⟨z,hz⟩ := hm T (long_sub _ _ ht) S (omit_sub _ _ hs)
  exact ⟨z,(mem_inter.mp hz).1,hr _ (mem_inter.mp hz).2⟩

theorem weighted_bill (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hcst : Controls n h a b f) :
    (2*a+b)*(#(longRows F h)+#(reserved (Omits F h))) +
      a*#(unused n h F) + b*#(held n h F P Q) ≤
      (2*a+b)*(n-1).choose 2 + a*exceptionCount (h-1) (n-h) + ∑ d ∈ segment n, f d :=
  from_rate hf hm hh ho hP hQ (rate_sum hf hh hc hP hQ hcst)

theorem separated_bill (hf : IsArithInterSet n F) (hm : Meets F) (hh : h ∈ Icc 1 n)
    (ho : Oriented F h) (hc : Cut (longRows F h) (reserved (Omits F h)) h c)
    (hP : Test (longRows F h) h P) (hQ : Test (longRows F h) h Q)
    (hcst : Controls n h a b f) (ht : T ∈ Omits F h) (hs : Separated T) :
    (2*a+b)*(#(longRows F h)+#(reserved (Omits F h))) +
      a*(n-1-#T).choose 2 + b*#(held n h F P Q) ≤
      (2*a+b)*(n-1).choose 2 + a*(exceptionCount (h-1) (n-h)+(n-h+1-2*#T)^2/4) +
        ∑ d ∈ segment n, f d := by
  have hu := weighted_bill hf hm hh ho hc hP hQ hcst
  have hv := Nat.mul_le_mul_left a (separated_gap hf hm hh ho ht hs)
  rw [Nat.mul_add] at hv
  rw [Nat.mul_add a (exceptionCount _ _)]
  omega

end Erdos272.Balance
