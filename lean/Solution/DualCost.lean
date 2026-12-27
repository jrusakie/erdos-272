import Solution.DualPrice

namespace Erdos272.Cross
open Finset Intervals Lanes Scale Balance Claims Erdos272.Star
open scoped Classical
variable {F : Family} {h n x y g t d z a b : ℕ} {S T : Row}
variable {P Q : ℕ → Prop} {f : ℕ → ℕ}

namespace Dual
variable (c : Dual n h x y F)
include c

theorem quota_excess : (n-1)/4 < #(secondary F h) := by
  rcases (rail F h 1).eq_empty_or_nonempty with h0|⟨S,hs⟩
  · rw [secondary,h0,sdiff_empty]
    exact lt_of_le_of_lt (by omega : (n-1)/4 ≤ 1+(n-1)/4) c.count
  exact c.odd_left (by decide : ¬2 ∣ 1) (by omega) (mem_filter.mp hs).1 (mem_filter.mp hs).2

lemma plus_cut (hx : h < x) :
    ∃ z, Cut (longRows F h) (reserved (Omits F h)) h z := by
  obtain ⟨_,_,he,T,ht,hb⟩ := c.aligned_band
  have hh := (mem_filter.mp ht).1
  exact right_cut c.legal c.meet (c.ordinary_right hx) hh (c.aligned_right hx hb he hh)

theorem speed (hx : h < x) (hP : Test (longRows F h) h P)
    (hQ : Test (longRows F h) h Q) (hcst : Controls n h a b f) (hpos : 0 < 2*a+b)
    (ht : T ∈ secondary F h) :
    (2*a+b)*((n-1)/4) + a*(n-1-#T).choose 2 + b*#(held n h F P Q) <
      (2*a+b)*#(secondary F h)+a*(exceptionCount (h-1) (n-h)+(n-h+1-2*#T)^2/4) +
        ∑ d ∈ segment n, f d := by
  obtain ⟨z,hz⟩ := c.plus_cut hx
  obtain ⟨ht,hg,hn⟩ := secondary_mem.mp ht
  have hu := separated_bill c.legal c.meet c.board (c.ordinary_right hx) hz hP hQ hcst ht (separable hg hn)
  have he := Nat.mul_lt_mul_of_pos_left c.pressure hpos
  rw [mul_add,mul_add (2*a+b) (_+_)] at he
  omega

lemma quickest (hx : h < x) :
    ∃ T ∈ secondary F h, 3 ≤ #T ∧ ∀ S ∈ secondary F h, #T ≤ #S := by
  obtain ⟨T,ht,hmin⟩ := exists_min_image (secondary F h) card (card_pos.mp
    ((Nat.zero_le _).trans_lt c.quota_excess))
  exact ⟨T,ht,c.no_triangle hx (secondary_mem.mp ht).1,hmin⟩

lemma offstep (hd : d ∈ steps F h (y-x)) (he : x%d ≠ h%d) : Test (longRows F h) h (skip d) := by
  obtain ⟨hd,⟨S,hs⟩⟩ := mem_filter.mp hd
  obtain ⟨hx,_,h2,_⟩ := c.touch hs
  obtain ⟨hs',z,hS⟩ := mem_filter.mp hs
  have hb : Band d S := (congrArg (Band d) hS).mpr (run_band _ _ (mem_Icc.mp hd).1 (by omega))
  refine ⟨fun _ _ h1 h2 h3 ↦ h2 (h3.trans h1),?_⟩
  intro T ht
  obtain ⟨w,hw⟩ := c.meet T (long_sub _ _ ht) S (omit_sub _ _ (mem_filter.mp hs').1)
  obtain ⟨hwT,hwS⟩ := mem_inter.mp hw
  have hn : w%d ≠ h%d := fun h1 ↦ he ((hb.2.1 _ hx _ hwS).trans h1)
  exact ⟨w,hwT,fun h1 ↦ hn (congrArg (·%d) h1),fun h1 ↦ hn (residue_iff.mpr h1)⟩

end Dual
end Erdos272.Cross
