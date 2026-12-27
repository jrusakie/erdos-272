import Solution.TowerWide

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma probe_small {e : ℕ} (he : 0 < e) (hk : k ≤ 5) (hd : 0 < d)
    (hp : probes a d (runs b e k) ≠ 0) : e = 6*d := by
  obtain ⟨hx,hy⟩ := probe_ends hp
  have hh (t : ℕ) (ht : t ≤ 6) : a+t*d ∈ runs b e k ↔ e ∣ t*d := by
    have := Nat.mul_le_mul_right d ht
    simpa only [Nat.add_sub_cancel_left] using
      segment_iff (x:=a+t*d) he hx hy (by omega) (by omega)
  have hc := (hh 6 (by decide)).mp hy
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
  have hv := mem_range.mp hj
  have hm := Nat.mul_le_mul_left e (show j ≤ 4 by omega)
  have hu := tail_lower hx
  obtain ⟨u,h⟩ := hc
  have hl : u ≤ 4 := le_of_not_gt fun h' ↦ by
    have := Nat.mul_lt_mul_of_pos_left h' he
    omega
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  have h4 := hh 4 (by decide)
  have he2 : e ∣ 2*d → probes a d (runs b e k) = 0 := by
    intro ht
    have hn : ¬ e ∣ 3*d := by
      intro hk'
      have hn : e ∣ d := by simpa [show 3*d-2*d=d by omega] using Nat.dvd_sub hk' ht
      have := Nat.le_of_dvd hd hn
      omega
    have hl : e ∣ 4*d := by simpa [show 2*d+2*d=4*d by omega] using dvd_add ht ht
    simp [probes,inc,insert_subset_iff,singleton_subset_iff,hx,hy,h2,h3,h4,ht,hn,hl]
  have he3 : e ∣ 3*d → probes a d (runs b e k) = 0 := by
    intro ht
    have hn : ¬ e ∣ 2*d := fun h' ↦ hp (he2 h')
    simp [probes,inc,insert_subset_iff,singleton_subset_iff,hx,hy,h2,h3,ht,hn]
  interval_cases u
  · omega
  · omega
  · exact (hp (he3 ⟨1,by omega⟩)).elim
  · exact (hp (he2 ⟨1,by omega⟩)).elim
  · exact (hp (he3 ⟨2,by omega⟩)).elim

lemma big_link (ht : Trace F w) (hf : IsArithInterSet n F)
    (hd : 0 < d) (hm : Top F w d)
    (hs : runs a d 7 ∈ F) (hw : w (runs a d 7) ≠ 0) :
    ∃ b k, runs b (6*d) k ∈ F ∧ a ∈ runs b (6*d) k := by
  obtain ⟨T,hu,hn,hv,hp⟩ := probe_next ht hd hs hw
  obtain ⟨hx,hy⟩ := probe_ends hp
  have hl := pin_short ht hf hd hm hu hv hn hx hy
  have hT : 2 ≤ #T := (card_pair (show a ≠ a+6*d by omega)).symm.le.trans
    (card_le_card (insert_subset hx (singleton_subset_iff.mpr hy)))
  obtain ⟨b,e,he,hr⟩ := repr_good (ht.ap hf hu hv hT) hT
  rw [hr] at hp
  have he' := probe_small he hl hd hp
  rw [he'] at hr
  exact ⟨b,#T,hr ▸ hu,hr ▸ hx⟩

end Tower
end Erdos272.Diagram
