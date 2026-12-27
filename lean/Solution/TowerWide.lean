import Solution.TowerSignal

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

def Top (F : Family) (w : Row → ℚ) (d : ℕ) :=
  ∀ T ∈ F, w T ≠ 0 → #T = 7 → stride T ≤ d

lemma pin_sept (ht : Trace F w) (hm : Top F w d)
    (hs : S ∈ F) (hw : w S ≠ 0) (hh : #S = 7)
    (hx : a ∈ S) (hy : a+6*d ∈ S) : S = runs a d 7 := by
  obtain ⟨b,e,he,hb⟩ := repr_good (ht.seven hs hw hh) (by omega)
  rw [hh] at hb
  have hn := hm S hs hw hh
  rw [hb,stride_runs] at hn
  have h1 := (site_bounds hx).1
  have h2 := (site_bounds hy).2
  rw [hb,(run_ends b e 6).1] at h1
  rw [hb,(run_ends b e 6).2] at h2
  rwa [show a=b by omega,show d=e by omega]

lemma pin_short (ht : Trace F w) (hf : IsArithInterSet n F)
    (hd : 0 < d) (hm : Top F w d) (hs : S ∈ F) (hw : w S ≠ 0)
    (hne : S ≠ runs a d 7) (hx : a ∈ S) (hy : a+6*d ∈ S) : #S ≤ 5 := by
  have hb := ht.ceiling hs hw
  have hn : #S ≠ 7 := fun h ↦ hne (pin_sept ht hm hs hw h hx hy)
  by_contra! h
  obtain ⟨hg,T,hu,hv,he,hsub⟩ := ht.six hf hs hw (by omega)
  rw [pin_sept ht hm hu hv he (hsub hx) (hsub hy)] at hsub
  have hnn : ¬ runs a d 7 ⊆ S := fun hc ↦ hne (Subset.antisymm hsub hc)
  obtain ⟨r,hi,hr⟩ := gaps_in_seven hd hg hx hy hnn
  have h1 : a+1*d ∉ S := fun ht' ↦ hr (by simpa using (hi 1 (by decide)).mp ht')
  have hf' (i : ℕ) (hl : 2 ≤ i) (hh : i ≤ 6) : a+i*d ∈ S := by
    by_contra hn
    have hu : ({a+1*d,a+i*d} : Row) ⊆ runs a d 7 \ S :=
      insert_subset (mem_sdiff.mpr ⟨at_seven a d 1 (by decide),h1⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨at_seven _ _ _ hh,hn⟩))
    have hh' : a+1*d ≠ a+i*d := by have := Nat.mul_lt_mul_of_pos_right (show 1 < i by omega) hd;omega
    have h2 := card_le_card hu
    rw [card_pair hh',card_sdiff_of_subset hsub,run_card _ hd] at h2
    omega
  have h2 := (hi 2 (by decide)).mp (hf' 2 (by decide) (by decide))
  have h3 := (hi 3 (by decide)).mp (hf' 3 (by decide) (by decide))
  exact hr (by simpa only [show 3*d-2*d=d by omega] using Nat.dvd_sub h3 h2)

end Tower
end Erdos272.Diagram
