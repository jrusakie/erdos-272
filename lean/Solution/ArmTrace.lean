import Solution.RailClose
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star Construction
open scoped Classical

variable {F H K : Family} {h v t x y z n b u w d : ℕ} {S T : Row}

lemma window_eq (h d : ℕ) : grid h d 2 2 = allFive h d := by
  ext z
  simp [grid,range_add_one,allFive,mul_comm d 2]
  tauto

lemma left_eq (h d : ℕ) : grid h d 2 0 = ({h-2*d,h-d,h} : Row) := by
  ext z
  simp [grid,range_add_one,mul_comm d 2]

lemma right_eq (h d : ℕ) : grid h d 0 2 = ({h,h+d,h+2*d} : Row) := by
  ext z
  simp [grid,range_add_one,mul_comm d 2]
  tauto

lemma middle_eq (h d : ℕ) : grid h d 1 1 = ({h-d,h,h+d} : Row) := by
  ext z
  simp [grid,range_add_one]
  tauto

structure Arms (F : Family) (h d : ℕ) : Prop where
  both : grid h d 2 2 ∈ F
  left : grid h d 2 0 ∈ F
  right : grid h d 0 2 ∈ F

structure Threat (F : Family) (h d : ℕ) : Prop extends Arms F h d where
  mid : grid h d 1 1 ∈ F
  more : grid h (2*d) 1 1 ∈ F ∨ Arms F h (2*d)

lemma Arms.bounds (hf : IsArithInterSet n F) (ha : Arms F h d) :
    2*d < h ∧ h+2*d ≤ n := by
  have he := board_sub hf _ ha.both
  rw [window_eq] at he
  have := (mem_Icc.mp (he (show h-2*d ∈ allFive h d by simp [allFive]))).1
  have := (mem_Icc.mp (he (show h+2*d ∈ allFive h d by simp [allFive]))).2
  omega

lemma triplet (hm : Meets F) (hs : S ∈ Omits F h) (ht : T ∈ F)
    (hu : ∀ i ∈ T, i=x ∨ i=h ∨ i=y) : x ∈ S ∨ y ∈ S := by
  obtain ⟨z,hz⟩ := hm S (omit_sub _ _ hs) T ht
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  rcases hu _ hz' with rfl|rfl|rfl
  · exact Or.inl hz
  · exact ((mem_filter.mp hs).2 hz).elim
  · exact Or.inr hz

lemma run_hole (hg : Good S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : x < h) (hr : h < y) (hn : h ∉ S) :
    ∃ e, (∀ a ∈ S, ∀ b ∈ S, a ≤ b → e ∣ b-a) ∧ ¬ e ∣ h-x := by
  have h2 : 2 ≤ #S := by
    have hu : ({x,y} : Row) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    simpa [(hl.trans hr).ne] using card_le_card hu
  obtain ⟨a,e,he,hS⟩ := Check.run_set h2 hg
  have hu : S ⊆ Check.runs a e #S := hS.le
  exact ⟨e,fun _ ha _ hb hab ↦ (Check.segment_iff he (hu ha) (hu hb) hab le_rfl).mp (hu hb),
    fun hd ↦ hn (hS.ge ((Check.segment_iff he (hu hx) (hu hy) hl.le hr.le).mpr hd))⟩

lemma trace_shape (hg : Good T) (hd : 0 < d) (hh : 2*d < h)
    (hn : h ∉ T) (hl : h-2*d ∈ T ∨ h-d ∈ T) (hr : h+d ∈ T ∨ h+2*d ∈ T) :
    ¬ (h-2*d ∈ T ∧ h-d ∈ T) ∧ ¬ (h+d ∈ T ∧ h+2*d ∈ T) := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨y,hy,hy'⟩ : ∃ y ∈ T, h < y :=
      hr.elim (fun h ↦ ⟨_,h,by omega⟩) (fun h ↦ ⟨_,h,by omega⟩)
    obtain ⟨e,he,hne⟩ := run_hole hg hb hy (by omega) hy' hn
    have h1 := he _ ha _ hb (by omega)
    rw [show h-d-(h-2*d)=d by omega] at h1
    rw [show h-(h-d)=d by omega] at hne
    exact hne h1
  · rintro ⟨ha,hb⟩
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ T, x < h :=
      hl.elim (fun h ↦ ⟨_,h,by omega⟩) (fun h ↦ ⟨_,h,by omega⟩)
    obtain ⟨e,he,hne⟩ := run_hole hg hx ha hx' (by omega) hn
    have h1 := he _ ha _ hb (by omega)
    rw [show h+2*d-(h+d)=d by omega] at h1
    have h2 := Nat.dvd_sub (he _ hx _ ha (by omega)) h1
    exact hne ((show h+d-x-d=h-x by omega) ▸ h2)

lemma Arms.trace (hf : IsArithInterSet n F) (hm : Meets F) (ha : Arms F h d)
    (hd : 0 < d) (hs : S ∈ Omits F h) :
    (h-2*d ∈ S ∨ h-d ∈ S) ∧ (h+d ∈ S ∨ h+2*d ∈ S) ∧
    ¬ (h-2*d ∈ S ∧ h-d ∈ S) ∧ ¬ (h+d ∈ S ∧ h+2*d ∈ S) := by
  have hl : h-2*d ∈ S ∨ h-d ∈ S := triplet hm hs ha.left (by
    simp only [left_eq,mem_insert,mem_singleton];tauto)
  have hr : h+d ∈ S ∨ h+2*d ∈ S := triplet hm hs ha.right (by
    simp only [right_eq,mem_insert,mem_singleton];tauto)
  have he := ha.both
  rw [window_eq] at he
  have hn := (mem_filter.mp hs).2
  have hne : S ≠ allFive h d := fun eq ↦ hn (eq.symm ▸ (by simp [allFive] : h ∈ allFive h d))
  have hg : Good (S ∩ allFive h d) := hf.2 (omit_sub _ _ hs) he hne
  refine ⟨hl,hr,?_⟩
  have ht := trace_shape hg hd (ha.bounds hf).1 (fun h ↦ hn (mem_inter.mp h).1)
    (by simpa [allFive] using hl) (by simpa [allFive] using hr)
  simpa [allFive] using ht

end Erdos272.Forks

