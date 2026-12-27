import Solution.TollWitness
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu
open scoped Classical
variable {F A B : Family} {n a b x y d g z k p i j l r m t u h c q : ℕ} {S T P Q U : Row}

structure Peak (F : Family) (n h m : ℕ) : Prop where
  lower : 25000 ≤ n
  upper : n ≤ 94000
  legal : IsArithInterSet n F
  strict : erdos_272.answer n < #F
  point : h ∈ Icc 1 n
  small : Witnesses F n m
  large : ∀ S ∈ Omits F h, m ≤ #S
  mass : 877*n^2 < 10000*#(crooked F)
  left : 47 ≤ m
  right : m ≤ 207

lemma mass877 (hn : 25000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : 877*n^2 < 10000*#(crooked F) := by
  have hs := strict_stock (by omega) hf hst
  rw [positive_rounding n (by omega)] at hs
  have he := twice_pairs n
  cases n with
  | zero => omega
  | succ N =>
    rw [Nat.add_sub_cancel] at hs
    linarith only [hs,he,Faults.harmonic14 N (show N/2 ≤ 94000 by omega),Stock.stock_sharp N,
      Nat.mul_le_mul_left N hn,Nat.zero_le (N/4),hn]

lemma summit (hl : 1 ≤ l) (hc : 10000*(l+2)*l + 160000*n ≤ 877*l*n)
    (hu : 10000*(m+l) ≤ 877*n)
    (hy : (m-2)*y ≤ 16*n^2) (he : 877*n^2 < 10000*c)
    (hb : c ≤ m*n+y) : m ≤ l+1 := by
  by_contra! h
  have hh := Nat.mul_le_mul_right (m-2-l) hu
  have hm : m-2-l + (l+2) = m := by omega
  have hm' : m-2-l + l = m-2 := by omega
  have h1 : 10000*m*(m-2)+160000*n ≤ 877*(m-2)*n := by
    linarith only [hc,hh,congrArg (·*m) hm',congrArg (·*l) hm,congrArg (·*n) hm']
  linarith only [hy,Nat.mul_le_mul_left n h1,Nat.mul_le_mul_right (m-2) hb,
    Nat.mul_lt_mul_of_pos_right he (by omega : 0 < m-2)]

lemma witnesses207 (hn : 25000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : Witnesses F n 207 := by
  intro h hh
  obtain ⟨S,hs,_,he,hb⟩ := chosen_omitter (by omega) hf hst hh
  have hy := Faults.sixty (by omega) hu hf hst hh
  have hv : #S ≤ 962 := by
    by_contra! hsize
    linarith only [hy,he,Nat.mul_le_mul_right #(Omits (crooked F) h)
      (show 960 ≤ #S-2 by omega)]
  exact ⟨S,hs,summit (l:=206) (by decide) (by omega) (by omega) he
    (mass877 hn hu hf hst) hb⟩

theorem peak_exists (hn : 25000 ≤ n) (hu : n ≤ 94000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : ∃ h m, Peak F n h m := by
  have hc := mass877 hn hu hf hst
  have hw := witnesses207 hn hu hf hst
  have he : ∀ x ∈ Icc 1 n, ∃ S ∈ Omits F x, ∀ T ∈ Omits F x, #S ≤ #T := by
    intro x hx
    obtain ⟨S,hs,_⟩ := hw _ hx
    exact exists_min_image (Omits F x) card ⟨_,hs⟩
  choose! f hmem hmin using he
  obtain ⟨h,hh,hmax⟩ := exists_max_image (Icc 1 n) (fun x ↦ #(f x))
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hs : Witnesses F n #(f h) := fun x hx ↦ ⟨_,hmem x hx,hmax x hx⟩
  obtain ⟨T,ht,hT⟩ := hw _ hh
  refine ⟨h,#(f h),hn,hu,hf,hst,hh,hs,hmin h hh,hc,?_,(hmin _ hh T ht).trans hT⟩
  by_contra! hl
  have hb : Witnesses F n 46 := by
    intro x hx
    obtain ⟨S,hS,h⟩ := hs _ hx
    exact ⟨_,hS,by omega⟩
  have h := all_short_omitters (by omega) hf (strict_meets (by omega) hf hst) hb
  linarith only [hc,h,Nat.mul_le_mul_left n hn,hn]

end Erdos272.Integral

