import Solution.TowerUnique

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma other_row (ht : Trace F w) (hf : IsArithInterSet n F)
    (hd : 0 < d) (hb : Top F w d)
    (hs : S ∈ F) (hw : w S ≠ 0) (hn : S ≠ runs x d 7)
    (hp : delta x d S ≠ 0) :
    ∃ b, S = runs b (6*d) #S := by
  obtain ⟨hx,hy⟩ := delta_ends hp
  have hl := pin_short ht hf hd hb hs hw hn hx hy
  have hc : 2 ≤ #S := (card_pair (show x ≠ x+6*d by omega)).symm.le.trans
    (card_le_card (insert_subset hx (singleton_subset_iff.mpr hy)))
  obtain ⟨b,e,he,hr⟩ := repr_good (ht.ap hf hs hw hc) hc
  by_cases hu : probes x d S = 0
  · have hh : ({x,x+6*d,x+12*d,x+18*d} : Row) ⊆ S := by
      by_contra hn
      simp [delta,hu,inc,hn] at hp
    have hz : x+18*d ∈ S := hh (by simp)
    rw [hr] at hx hy hz
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hz
    have h1 := Nat.mul_le_mul_left e (show j ≤ 4 by have := mem_range.mp hj;omega)
    have h2 := tail_lower hx
    have h3 := (segment_iff he hx hy (Nat.le_add_right _ _) le_rfl).mp hy
    rw [Nat.add_sub_cancel_left] at h3
    obtain ⟨i,hi⟩ := h3
    have h4 : i ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul_left e (show 2 ≤ i by omega)
      omega
    interval_cases i
    · omega
    exact ⟨b,by rwa [show 6*d=e by omega]⟩
  rw [hr] at hu
  exact ⟨b,by rwa [← probe_small he hl hd hu]⟩

lemma at_index (hd : 0 < d) (a i k : ℕ) :
    a+d*i ∈ runs a d k ↔ i < k := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)) ▸ mem_range.mp hj
  exact run_mem _ _

lemma pitch_probe (hd : 0 < d) (hx : x ∈ runs b (6*d) k) (hy : x+6*d ∈ runs b (6*d) k) :
    probes x d (runs b (6*d) k) = 1 := by
  have hl : 0 < 6*d := by omega
  have hh (t : ℕ) (ht : 0 < t) (ht' : t < 6*d) : x+t ∉ runs b (6*d) k := by
    intro he
    have hu := (segment_iff hl hx hy (show x ≤ x+t by omega) (by omega)).mp he
    rw [Nat.add_sub_cancel_left] at hu
    exact ht'.not_ge (Nat.le_of_dvd ht hu)
  simp [probes,inc,insert_subset_iff,singleton_subset_iff,hx,hy,
    hh (3*d) (by omega) (by omega),hh (2*d) (by omega) (by omega)]

end Tower
end Erdos272.Diagram
