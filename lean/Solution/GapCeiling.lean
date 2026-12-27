import Solution.GapInverse
import Solution.Flow
import Solution.Concentration

namespace Erdos272.Duel
open Finset
variable {F : Family} {n h m u y c : ℕ}

lemma average (hn : 384728 ≤ n) (hy : (n-1)^2 < 500*y)
    (hu : u*y ≤ 16*n^2) : u ≤ 16000 := by
  have he : n^2 ≤ 2*(n-1)^2 := by
    have h1 := Cross.Solver.diff_sq (x:=n) (y:=n-1) (z:=1) (by omega) (by omega)
    have h2 := Nat.mul_le_mul_left n (show 4 ≤ n by omega)
    linarith only [h1,h2]
  have h : u*y ≤ 16000*y := by omega
  exact Nat.le_of_mul_le_mul_right h (by omega)

lemma peak (hn : 384728 ≤ n) (hl : 183 ≤ u) (hh : u ≤ 16000) :
    125*(u+2)*u + 2000*n ≤ 11*n*u := by
  have hx := Nat.mul_le_mul_right (11*u-2000) hn
  have hu : 2000 ≤ 11*u := by omega
  rw [Nat.mul_sub,Nat.mul_sub] at hx
  have h1 := Nat.sub_add_cancel (Nat.mul_le_mul_left n hu)
  have h2 := Nat.sub_add_cancel (Nat.mul_le_mul_left 384728 hu)
  have he : 384728*(11*u)+n*2000 ≤ n*(11*u)+384728*2000 := by omega
  have hh' := Nat.mul_le_mul_right (u-183) hh
  have he' : u*u+16000*183 ≤ 16000*u+u*183 := by
    rw [Nat.mul_sub,Nat.mul_sub] at hh'
    have h3 := Nat.sub_add_cancel (Nat.mul_le_mul_left u hl)
    have h4 := Nat.sub_add_cancel (Nat.mul_le_mul_left 16000 hl)
    omega
  linarith only [he,he',hl]

lemma strict_impossible (hn : 384728 ≤ n) (hy : (n-1)^2 < 500*y)
    (hu : (m-2)*y ≤ 16*n^2) (hc : 11*n^2 < 125*c)
    (hb : c ≤ m*n+y) : m ≤ 184 := by
  by_contra! h
  have hh := peak hn (u:=m-2) (by omega) (average hn hy hu)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hh
  linarith only [Nat.mul_le_mul_left n hh,Nat.mul_le_mul_right (m-2) hb,hu,
    Nat.mul_lt_mul_of_pos_right hc (by omega : 0 < m-2)]

theorem short_counterpart (hn : 384728 ≤ n) (hf : IsArithInterSet n F)
    (hst : erdos_272.answer n < #F) (hh : h ∈ Icc 1 n) :
    ∃ S ∈ Omits F h, #S ≤ 184 := by
  have hy := Flow.forced hf hst hh (by omega)
  have hu := omit_sub (crooked F) h
  have hd := hu.trans (crooked_sub F)
  have hm := strict_meets (by omega) hf hst
  have hv : (Omits (crooked F) h).Nonempty := card_pos.mp (by omega)
  obtain ⟨S,hs,hmin⟩ := exists_min_image (Omits (crooked F) h) card hv
  have he := inverse (legal_sub hf hd) (meets_sub hm hd)
    (fun _ hs ↦ crooked_rows F _ (hu hs)) hmin
  have ho : S ∈ Omits F h := mem_filter.mpr ⟨hd hs,(mem_filter.mp hs).2⟩
  have hr := (crooked_degree hf hm hh ho).trans (contact_linear _ _)
  exact ⟨S,ho,strict_impossible hn hy he (strict_eleven (by omega) hf hst)
    (by have := split_card (crooked F) h;omega)⟩

end Erdos272.Duel

namespace Erdos272
open Finset
variable {F : Family} {n : ℕ}

theorem upper_384728 (hn : 384728 ≤ n) (hf : IsArithInterSet n F) :
    #F ≤ erdos_272.answer n := by
  by_contra! hst
  have h := all_short_omitters (by omega) hf (strict_meets (by omega) hf hst)
    (fun _ hh ↦ Duel.short_counterpart hn hf hst hh)
  linarith only [h,strict_eleven (by omega) hf hst,hn,Nat.mul_le_mul_left n hn]

theorem exact_384728 (hn : 384728 ≤ n) : maxArithInterCard n = erdos_272.answer n :=
  le_antisymm ((max_le_iff _ _).mpr (fun _ hf ↦ upper_384728 hn hf))
    (lower_bound n (by omega))

end Erdos272
