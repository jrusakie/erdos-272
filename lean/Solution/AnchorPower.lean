import Solution.AnchorSlots

namespace Erdos272.Forks
open Finset Scale Gaps
open scoped Classical

variable {F H : Family} {h d v t x y z n a e : ℕ} {S T : Row}

structure Third (d v t : ℕ) : Prop where
  pitch : 0 < v
  units : 0 < t
  span : 3*d = v*t
  reduced : ¬ 3 ∣ t
  exact : ∀ ⦃e⦄, e ∣ 3*d → ¬ e ∣ d → v ∣ e

lemma thirds (hd : 0 < d) : ∃ v t, Third d v t := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have prime : Nat.Prime 3 := by decide
    have reduce : ∀ e, e ∣ 3*d → ¬ e ∣ d → 3 ∣ e := by
      rintro e ⟨k,hk⟩ hn
      rcases (prime.dvd_mul.mp (show 3 ∣ e*k from hk ▸ dvd_mul_right _ _)) with h|h
      · exact h
      · obtain ⟨j,rfl⟩ := h
        rw [mul_left_comm e] at hk
        exact (hn ⟨j,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk⟩).elim
    by_cases h : 3 ∣ d
    · obtain ⟨k,hk⟩ := h
      obtain ⟨v,t,ht⟩ := ih k (by omega) (by omega)
      refine ⟨3*v,t,Nat.mul_pos (by decide) ht.pitch,ht.units,?_,ht.reduced,?_⟩
      · rw [mul_assoc,← ht.span,← hk]
      · intro e he hn
        obtain ⟨j,rfl⟩ := reduce e he hn
        rw [hk] at he hn
        exact Nat.mul_dvd_mul_left _ (ht.exact
          ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp he)
          (fun h ↦ hn (Nat.mul_dvd_mul_left _ h)))
    exact ⟨3,d,by decide,hd,rfl,h,fun {e} ↦ reduce e⟩

lemma Third.off (hv : Third d v t) : ¬ v ∣ d := by
  rintro ⟨k,hk⟩
  have hh := hv.span
  rw [hk,mul_left_comm] at hh
  exact hv.reduced ⟨k,(Nat.eq_of_mul_eq_mul_left hv.pitch hh).symm⟩

structure Anchors (n h x y v t : ℕ) : Prop where
  pitch : 0 < v
  units : 0 < t
  reduced : ¬ 3 ∣ t
  span : y = x + v*t
  edge : 1 ≤ x ∧ x < h ∧ h < y ∧ y ≤ n
  off : x % v ≠ h % v
  chain : ∀ ⦃e⦄, e ∣ y-x → ¬ e ∣ h-x → v ∣ e

lemma anchors_of (hd : 0 < d) (hb : 2*d < h) (hr : h+2*d ≤ n) (hv : Third d v t) :
    Anchors n h (h-2*d) (h+d) v t ∧ Anchors n h (h-d) (h+2*d) v t ∧
    (h-2*d)%v ≠ (h-d)%v := by
  have h1 := hv.span
  have hn := hv.off
  have ho : ¬ v ∣ 2*d := by
    intro ht
    have hh := Nat.dvd_sub (show v ∣ 3*d from ⟨_,h1⟩) ht
    exact hn ((show 3*d-2*d=d by omega) ▸ hh)
  have he : ∀ {i j : ℕ}, i < j → ¬ v ∣ j-i → i%v ≠ j%v :=
    fun hij h he ↦ h ((Nat.modEq_iff_dvd' hij.le).mp he)
  refine ⟨⟨hv.pitch,hv.units,hv.reduced,by omega,by omega,
    he (by omega) (by rwa [show h-(h-2*d)=2*d by omega]),?_⟩,
    ⟨hv.pitch,hv.units,hv.reduced,by omega,by omega,
    he (by omega) (by rwa [show h-(h-d)=d by omega]),?_⟩,
    he (by omega) (by rwa [show h-d-(h-2*d)=d by omega])⟩
  · intro e hl hh
    rw [show h+d-(h-2*d)=3*d by omega] at hl
    rw [show h-(h-2*d)=2*d by omega] at hh
    exact hv.exact hl (fun hd ↦ hh (dvd_mul_of_dvd_right hd _))
  · intro e hl hh
    rw [show h+2*d-(h-d)=3*d by omega] at hl
    rw [show h-(h-d)=d by omega] at hh
    exact hv.exact hl hh

lemma Anchors.split (ha : Anchors n h x y v t) (hx : x ∈ S) (hy : y ∈ S)
    (hh : h ∉ S) (hg : Good S) :
    ∃ a m, 0 < m ∧ S = Check.runs a (v*m) #S := by
  obtain ⟨_,hl,hr,_⟩ := ha.edge
  have h2 : 2 ≤ #S := by
    have hs : ({x,y} : Row) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    simpa [(hl.trans hr).ne] using card_le_card hs
  obtain ⟨a,e,he,heq⟩ := Check.run_set h2 hg
  have hu : S ⊆ Check.runs a e #S := heq.le
  have hdiv := (Check.segment_iff he (hu hx) (hu hy) (hl.trans hr).le le_rfl).mp (hu hy)
  have hnot : ¬ e ∣ h-x := fun hd ↦ hh (heq.ge
    ((Check.segment_iff he (hu hx) (hu hy) hl.le hr.le).mpr hd))
  obtain ⟨m,rfl⟩ := ha.chain hdiv hnot
  exact ⟨a,m,Nat.pos_of_mul_pos_left he,heq⟩

lemma Anchors.inside (ha : Anchors n h x y v t) (hx : x ∈ S) (hy : y ∈ S)
    (hh : h ∉ S) (hg : Good S) (hu : S ⊆ Icc 1 n) : S ⊆ column n v x := by
  obtain ⟨a,m,_,he⟩ := ha.split hx hy hh hg
  have hr : ∀ z ∈ S, z%v=a%v := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show z ∈ Check.runs a (v*m) #S from he.le hz)
    rw [mul_assoc,Nat.add_mul_mod_self_left]
  exact fun z hz ↦ mem_filter.mpr ⟨hu hz,(hr _ hz).trans (hr _ hx).symm⟩

end Erdos272.Forks

