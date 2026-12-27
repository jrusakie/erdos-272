import Solution.TowerOuter

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma unique_long (ht : Trace F w) (hf : IsArithInterSet n F) (hm : Meets F)
    (hd : 0 < d) (hb : Top F w d)
    (hs : runs a d 7 ∈ F) (hw : w (runs a d 7) ≠ 0)
    (hu : runs b d 7 ∈ F) (hv : w (runs b d 7) ≠ 0) : a = b := by
  obtain ⟨p,hp⟩ := pivot hm
  have ha := near_pivot hp hs
  have hc := near_pivot hp hu
  have hr := connect hm (big_link ht hf hd hb hs hw) (big_link ht hf hd hb hu hv)
  rcases lt_trichotomy a b with hl|h|hl
  · have := apart hr hl
    have hh : b = a+6*d := by omega
    subst b
    exact (cannot_touch ht hf hm hd hs hw hu hv).elim
  · exact h
  have := apart hr.symm hl
  have hh : a = b+6*d := by omega
  subst a
  exact (cannot_touch ht hf hm hd hu hv hs hw).elim

def delta (x d : ℕ) (S : Row) : ℚ :=
  probes x d S - inc {x,x+6*d,x+12*d,x+18*d} S

lemma delta_sum (ht : Trace F w) (hd : 0 < d) (x : ℕ) :
    ∑ S ∈ F, w S * delta x d S = 0 := by
  simp_rw [delta,mul_sub,sum_sub_distrib]
  rw [probe_zero ht x hd,← weight,ht.short _ (.inr (.inr ⟨_,_,_,_,by omega,by omega,by omega,rfl⟩))]
  norm_num

lemma delta_ends (hp : delta x d S ≠ 0) : x ∈ S ∧ x+6*d ∈ S := by
  by_contra h
  have hz : probes x d S = 0 := Classical.byContradiction fun he ↦ h (probe_ends he)
  have hn : ¬ ({x,x+6*d,x+12*d,x+18*d} : Row) ⊆ S := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact fun hh ↦ h ⟨hh.1,hh.2.1⟩
  simp [delta,hz,inc,hn] at hp

lemma at_long (hd : 0 < d) : delta a d (runs a d 7) = -1 := by
  have hn : ¬ ({a,a+6*d,a+12*d,a+18*d} : Row) ⊆ runs a d 7 := by
    intro he
    have h := (site_bounds (he (show a+18*d ∈ ({a,a+6*d,a+12*d,a+18*d} : Row)
        by simp))).2
    rw [(run_ends a d 6).2] at h
    omega
  simp [delta,full_probe,inc,hn]

end Tower
end Erdos272.Diagram
