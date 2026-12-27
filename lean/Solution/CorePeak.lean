import Solution.CoreWitness
import Solution.GapInverse
import Solution.Flow
import Solution.Concentration

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c : ℕ} {S T P Q U : Row}

lemma peak_limit (hl : 1 ≤ l) (hc : 125*(l+2)*l + 2000*n ≤ 11*l*n)
    (hu : 125*(m+l) ≤ 11*n)
    (hy : (m-2)*y ≤ 16*n^2) (he : 11*n^2 < 125*c)
    (hb : c ≤ m*n+y) : m ≤ l+1 := by
  by_contra! h
  have hh := Nat.mul_le_mul_right (m-2-l) hu
  have hm : m-2-l + (l+2) = m := by omega
  have hm' : m-2-l + l = m-2 := by omega
  have h1 : 125*m*(m-2)+2000*n ≤ 11*(m-2)*n := by
    linarith only [hc,hh,congrArg (·*m) hm',congrArg (·*l) hm,congrArg (·*n) hm']
  linarith only [hy,Nat.mul_le_mul_left n h1,Nat.mul_le_mul_right (m-2) hb,
    Nat.mul_lt_mul_of_pos_right he (by omega : 0 < m-2)]

lemma peak_small (hn : 94000 ≤ n) (hy : (n-1)^2 < 500*y)
    (hu : (m-2)*y ≤ 16*n^2) : m ≤ 8002 := by
  have he := Cross.Solver.diff_sq (x:=n) (y:=n-1) (z:=1) (by omega) (by omega)
  have hl := Nat.mul_le_mul_left n hn
  by_contra! h
  have hq := Nat.mul_le_mul_right y (show 8001 ≤ m-2 by omega)
  linarith only [he,hl,hy,hq,hu,hn]

lemma chosen_omitter (hn : 5000 ≤ n-1) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) :
    ∃ S ∈ Omits F h, (∀ T ∈ Omits (crooked F) h, #S ≤ #T) ∧
      (#S-2)*#(Omits (crooked F) h) ≤ 16*n^2 ∧
      #(crooked F) ≤ #S*n+#(Omits (crooked F) h) := by
  have hy := Flow.forced hf hst hh hn
  have hu := omit_sub (crooked F) h
  have hd := hu.trans (crooked_sub F)
  have hm := strict_meets (by omega) hf hst
  have hv : (Omits (crooked F) h).Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hs,hmin⟩ := exists_min_image (Omits (crooked F) h) card hv
  have he := Duel.inverse (legal_sub hf hd) (meets_sub hm hd)
    (fun _ hs ↦ crooked_rows F _ (hu hs)) hmin
  have ho : S ∈ Omits F h := mem_filter.mpr ⟨hd hs,(mem_filter.mp hs).2⟩
  have hr := (crooked_degree hf hm hh ho).trans (contact_linear _ _)
  exact ⟨S,ho,hmin,he,by have := split_card (crooked F) h;omega⟩

theorem short_witness (hn : 94000 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : Witnesses F n 190 := by
  intro h hh
  obtain ⟨S,hs,_,he,hb⟩ := chosen_omitter (by omega) hf hst hh
  have hu := peak_small hn (Flow.forced hf hst hh (by omega)) he
  exact ⟨S,hs,peak_limit (l:=189) (by decide) (by omega) (by omega) he
    (strict_eleven (by omega) hf hst) hb⟩

end Erdos272.Core
