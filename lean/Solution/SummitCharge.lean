import Solution.SummitRebate
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}
variable {e v : ℕ}

variable {f g' : ℕ}

lemma reduction (hk : k ≤ D)
    (hu : x ≤ f*n^2) (hx : k*x+D*y < D*z) :
    x+y < z + (f-(f*k)/D)*n^2 := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
  have he' := congrArg (·*x) (Nat.sub_add_cancel hk)
  have hv := Nat.mul_le_mul_right (f*n^2) (Nat.sub_add_cancel hk).le
  have hh : D*((f*k)/D) ≤ f*k := Nat.mul_div_le _ _
  have h1 := Nat.mul_le_mul_left D (show f ≤ f-(f*k)/D+(f*k)/D by omega)
  linarith only [hx,he',hv,Nat.mul_le_mul_right (n^2) hh,
    Nat.mul_le_mul_right (n^2) h1,Nat.mul_le_mul_left (D-k) hu]

def fraction (a q M : ℕ) := min ((q+1)*(a-1)^2) (8*M)
def remainder (f a q M : ℕ) := f-(f*fraction a q M)/(8*M)

lemma Summit.clipped (p : Summit F n h m) (hu : n ≤ M) (ha : a ≤ m)
    (hf : 1000000*paid q (Omits (crooked F) h) ≤ f*n^2) :
    1000000*paid q (Omits (crooked F) h) + (q+1)*86000*n^2 <
      (q+1)*1000000*#(crooked F) + remainder f a q M*n^2 := by
  have hn := p.lower
  have hx := p.left
  have hl := p.upper
  have hh := Vacant.floor hn (by omega) p.legal p.strict (omit_sub _ _)
    (by omega : 2 ≤ m) p.length q
  have hm : 86000*n^2 ≤ 1000000*#(crooked F) := by
    have := p.mass
    omega
  have hv := Nat.mul_le_mul_left (M-n) hm
  have ht := Nat.sub_add_cancel hu
  have ht' := congrArg (·*n^2) ht
  have ht'' := congrArg (·*#(crooked F)) ht
  have he : 1000*(m-1)^2*paid q (Omits (crooked F) h)+688*M*n^2 < 8000*M*#(crooked F) := by
    linarith only [ht',ht'',hh,hv]
  apply reduction (D:=8*M) (min_le_right _ _) hf
  have hk : fraction a q M ≤ (q+1)*(m-1)^2 :=
    (min_le_left _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  unfold fraction at hk
  linarith only [Nat.mul_lt_mul_of_pos_left he (Nat.succ_pos q),
    Nat.mul_le_mul_right (paid q (Omits (crooked F) h)) hk]

lemma Summit.rebated (p : Summit F n h m) (h0 : 0 < N) (hn : N ≤ n)
    (hb : m ≤ b) (hq : 3*q+2 ≤ m)
    (hB : Buffer F n (slack n e) (reach n v) J K) :
    1000000*((q+1)*#(Omits (crooked F) h))+saving N b e v q*n^2 ≤
      1000000*(paid q (Omits (crooked F) h)+addition n m q) := by
  let A := Omits (crooked F) h
  have ha := omit_sub (crooked F) h
  have ht := ha.trans (crooked_sub F)
  rw [← toll_eq,paid,addition,saving,Cross.Solver.total_segment,mul_add,mul_add,add_assoc]
  apply Nat.add_le_add_left
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hs : A.filter (fun S ↦ Almost S i) ⊆ A := filter_subset _ _
  have hs' := hs.trans ht
  have h := improved (j:=i) (l:=m-i) (legal_sub p.legal hs') (meets_sub p.meet hs')
    (fun _ h ↦ crooked_rows _ _ (ha (hs h))) (fun _ h ↦ by have := p.length _ (hs h); omega)
    (fun _ h ↦ (mem_filter.mp h).2) (by omega) (by omega) (hB.sub hs')
  have hv := discount_bound h0 hn hb (by omega : i+2 ≤ m) e v
  apply (Nat.add_le_add (le_refl _) hv).trans
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ h

end Erdos272.Integral
