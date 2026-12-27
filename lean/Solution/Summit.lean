import Solution.SlotPair
namespace Erdos272.Integral
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Nested
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q : ℕ} {S T P Q U J K : Row}
variable {N M L V W D E : ℕ}

structure Summit (F : Family) (n h m : ℕ) : Prop where
  lower : 8000 ≤ n
  upper : n ≤ 25000
  legal : IsArithInterSet n F
  strict : erdos_272.answer n < #F
  point : h ∈ Icc 1 n
  small : Witnesses F n m
  large : ∀ S ∈ Omits F h, m ≤ #S
  mass : 173*n^2 < 2000*#(crooked F)
  left : 27 ≤ m
  right : m ≤ 962

lemma witnesses962 (hn : 8000 ≤ n) (hu : n ≤ 25000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : Witnesses F n 962 := by
  intro h hh
  obtain ⟨S,hs,_,he,hb⟩ := chosen_omitter (by omega) hf hst hh
  have hy := Faults.sixty hn (by omega) hf hst hh
  have hv : #S ≤ 962 := by
    by_contra! hsize
    linarith only [hy,he,Nat.mul_le_mul_right #(Omits (crooked F) h)
      (show 960 ≤ #S-2 by omega)]
  exact ⟨S,hs,hv⟩

theorem summit_exists (hn : 8000 ≤ n) (hu : n ≤ 25000) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) : ∃ h m, Summit F n h m := by
  have hc := Faults.global hn (by omega) hf hst
  have hw := witnesses962 hn hu hf hst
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
  have hb : Witnesses F n 26 := by
    intro x hx
    obtain ⟨S,hS,h⟩ := hs _ hx
    exact ⟨_,hS,by omega⟩
  have h := all_short_omitters (by omega) hf (strict_meets (by omega) hf hst) hb
  linarith only [hc,h,Nat.mul_le_mul_left n hn,hn]


namespace Summit
variable (p : Summit F n h m)
include p

lemma meet : Meets F := strict_meets (by have := p.lower;omega) p.legal p.strict

lemma root : #(crooked F) ≤ m*n+#(Omits (crooked F) h) := by
  obtain ⟨S,hs,hk⟩ := p.small h p.point
  have hh := ((crooked_degree p.legal p.meet p.point hs).trans (contact_linear _ _)).trans
    (Nat.mul_le_mul_right n hk)
  have := split_card (crooked F) h
  omega

lemma length : ∀ S ∈ Omits (crooked F) h, m ≤ #S := by
  intro S hs
  exact p.large S (mem_filter.mpr ⟨crooked_sub F (omit_sub _ _ hs),(mem_filter.mp hs).2⟩)


lemma sixty : n^2 < 60*#(Omits (crooked F) h) :=
  Faults.sixty p.lower (p.upper.trans (by decide)) p.legal p.strict p.point

lemma cost (q : ℕ) :
    paid q (Omits (crooked F) h) ≤ m^2*(n+q*(n/18)) ∧
    (m-1)*paid q (Omits (crooked F) h) ≤ m*n*(n+168*q) ∧
    m*(m-1)*paid q (Omits (crooked F) h) ≤ n^2*(n+168*q) := by
  have ha := omit_sub (crooked F) h
  have hb := ha.trans (crooked_sub F)
  obtain ⟨S,hs,hk⟩ := p.small h p.point
  have hs' := omit_sub F h hs
  have hu := p.upper
  exact ⟨scaled_repeat p.legal p.meet hb (fun _ h ↦ crooked_rows _ _ (ha h))
      p.small hs' hk (by omega) p.lower q,
    tested (legal_sub p.legal hb) (fun _ h ↦ crooked_rows _ _ (ha h)) p.length (by omega)
      (fun _ h ↦ p.meet _ (hb h) _ hs') (board_sub p.legal _ hs') hk q,
    spread (legal_sub p.legal hb) (fun _ h ↦ crooked_rows _ _ (ha h)) p.length (by omega) q⟩

end Summit
end Erdos272.Integral
