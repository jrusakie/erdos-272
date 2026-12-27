import Solution.TowerFilter

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma trim_link (ht : Trace F w) (hf : IsArithInterSet n F)
    (hd : 0 < d) (hs : runs a d 7 ∈ F) (hw : w (runs a d 7) ≠ 0)
    (hx : x ∈ runs a d 7) (hy : x+5*d ∈ runs a d 7)
    (hfar : ∀ T ∈ F, x ∈ T → x+5*d ∈ T → first T ≤ a ∧ a+6*d ≤ last T) :
    ∃ b k, runs b (5*d) k ∈ F ∧ x ∈ runs b (5*d) k := by
  obtain ⟨T,hu,hn,hv,hp⟩ :=
    sample_next ht (by omega : 0 < 5*d) hs hw (sample_outer hd hx hy)
  obtain ⟨h1,h2⟩ := sample_ends hp
  have hc : 2 ≤ #T := (card_pair (show x ≠ x+5*d by omega)).symm.le.trans
    (card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2)))
  obtain ⟨b,e,he,hr⟩ := repr_good (ht.ap hf hu hv hc) hc
  rw [hr] at hp
  rcases sample_cases (by omega : 0 < 5*d) he hp with hh|hh
  · rw [← hh] at hr
    exact ⟨_,_,hr ▸ hu,hr ▸ h1⟩
  have h3 := hfar T hu h1 h2
  have h4 := ht.ceiling hu hv
  obtain ⟨k,hk⟩ : ∃ k, #T = k+1 := ⟨#T-1,by omega⟩
  rw [hk] at hr
  rw [hr,(run_ends b e k).1,(run_ends b e k).2] at h3
  have h5 := Nat.mul_le_mul_left e (show k ≤ 6 by omega)
  have ht' : k = 6 := by
    by_contra hn
    have := Nat.mul_le_mul_left e (show k ≤ 5 by omega)
    omega
  exact (hn (by rw [hr,show b=a by omega,show d=e by omega,ht'])).elim

lemma cannot_touch (ht : Trace F w) (hf : IsArithInterSet n F) (hm : Meets F)
    (hd : 0 < d)
    (hs : runs a d 7 ∈ F) (hw : w (runs a d 7) ≠ 0)
    (hu : runs (a+6*d) d 7 ∈ F) (hv : w (runs (a+6*d) d 7) ≠ 0) : False := by
  have hi : a ∈ runs a d 7 := by simpa using at_seven a d 0 (by decide)
  obtain ⟨b,k,hb,hk⟩ := trim_link ht hf hd hs hw hi (at_seven a d 5 (by decide))
    (fun T hT ha _ ↦ by
      obtain ⟨z,hz⟩ := hm _ hT _ hu
      exact ⟨(site_bounds ha).1,(tail_lower (mem_inter.mp hz).2).trans
        (site_bounds (mem_inter.mp hz).1).2⟩)
  have h1 : a+7*d ∈ runs (a+6*d) d 7 := by
    rw [show a+7*d=a+6*d+1*d by omega]
    exact at_seven _ _ _ (by decide)
  have h2 : a+7*d+5*d ∈ runs (a+6*d) d 7 := by
    rw [show a+7*d+5*d=a+6*d+6*d by omega]
    exact at_seven _ _ _ (by decide)
  obtain ⟨c,j,hc,hj⟩ := trim_link ht hf hd hu hv h1 h2
    (fun T hT _ ha ↦ by
      obtain ⟨z,hz⟩ := hm _ hT _ hs
      have hh := (site_bounds (mem_inter.mp hz).2).2
      rw [(run_ends a d 6).2] at hh
      have := (site_bounds ha).2
      have := (site_bounds (mem_inter.mp hz).1).1
      omega)
  obtain ⟨z,hz⟩ := hm _ hb _ hc
  have he := (congr_site hk).trans ((congr_site (mem_inter.mp hz).1).symm.trans
    ((congr_site (mem_inter.mp hz).2).trans (congr_site hj).symm))
  have hr : (a+5*d) % (5*d) = (a+7*d) % (5*d) := by simpa using he
  have := apart hr (by omega)
  omega

end Tower
end Erdos272.Diagram
