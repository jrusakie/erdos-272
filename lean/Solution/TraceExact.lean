import Solution.ManyTraces

namespace Erdos272.Diagram
open Finset Check Intervals
open scoped Classical
variable {F G : Family} {S T P Q U : Row} {n a d e : ℕ}

lemma gaps_in_seven (hd : 0 < d)
    (hs : Good S) (hx : a ∈ S) (hy : a+6*d ∈ S) (hn : ¬ runs a d 7 ⊆ S) :
    ∃ e, (∀ i ≤ 6, a+i*d ∈ S ↔ e ∣ i*d) ∧ ¬ e ∣ d := by
  have hc : 2 ≤ #S := by
    have hu : ({a,a+6*d} : Row) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    rw [← card_pair (show a ≠ a+6*d by omega)]
    exact card_le_card hu
  obtain ⟨b,e,he,hr⟩ := run_set hc hs
  have hm (i : ℕ) (hi : i ≤ 6) : a+i*d ∈ S ↔ e ∣ i*d := by
    have := Nat.mul_le_mul_right d hi
    have h := segment_iff (x:=a+i*d) he (hr.le hx) (hr.le hy) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact (show a+i*d ∈ S ↔ a+i*d ∈ runs b e #S by rw [← hr]).trans h
  refine ⟨e,hm,?_⟩
  intro h
  apply hn
  intro x hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rw [mul_comm d]
  exact (hm _ (Nat.le_of_lt_succ (mem_range.mp hi))).mpr (dvd_mul_of_dvd_right h i)

lemma sparse_index (hd : 0 < d) (hu : S ⊆ runs a d 7)
    (hs : Good S) (hn : ¬ runs a d 7 ⊆ S) :
    (three (a,a+3*d) ⊆ S → S ⊆ three (a,a+3*d)) ∧
    (four (a,a+2*d) ⊆ S → S ⊆ four (a,a+2*d)) := by
  simp only [three,four,show 2*(a+3*d)-a=a+6*d by omega,show 2*(a+2*d)-a=a+4*d by omega,
    show 3*(a+2*d)-2*a=a+6*d by omega,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨hx,hz,hy⟩ j hj
    obtain ⟨e,hg,he⟩ := gaps_in_seven hd hs hx hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu hj)
    have hv := (hg _ (Nat.le_of_lt_succ (mem_range.mp hi))).mp (by rwa [mul_comm i])
    have h3 := (hg 3 (by decide)).mp hz
    have h6 := (hg 6 (by decide)).mp hy
    have h := mem_range.mp hi
    rw [mul_comm d]
    simp only [mem_insert,mem_singleton]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · exact (he (by simpa using hv)).elim
    · exact (he (by simpa [show 3*d-2*d=d by omega] using Nat.dvd_sub h3 hv)).elim
    · exact .inr (.inl rfl)
    · exact (he (by simpa [show 4*d-3*d=d by omega] using Nat.dvd_sub hv h3)).elim
    · exact (he (by simpa [show 6*d-5*d=d by omega] using Nat.dvd_sub h6 hv)).elim
    · exact .inr (.inr rfl)
  · rintro ⟨hx,hz,hw,hy⟩ j hj
    obtain ⟨e,hg,he⟩ := gaps_in_seven hd hs hx hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu hj)
    have hv := (hg _ (Nat.le_of_lt_succ (mem_range.mp hi))).mp (by rwa [mul_comm i])
    have h2 := (hg 2 (by decide)).mp hz
    have h4 := (hg 4 (by decide)).mp hw
    have h := mem_range.mp hi
    rw [mul_comm d]
    simp only [mem_insert,mem_singleton]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · exact (he (by simpa using hv)).elim
    · exact .inr (.inl rfl)
    · exact (he (by simpa [show 3*d-2*d=d by omega] using Nat.dvd_sub hv h2)).elim
    · exact .inr (.inr (.inl rfl))
    · exact (he (by simpa [show 5*d-4*d=d by omega] using Nat.dvd_sub hv h4)).elim
    · exact .inr (.inr (.inr rfl))

end Erdos272.Diagram
