import Solution.Overlap

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
variable {S T P Q : Row} {a b d e : ℕ}

noncomputable def sept (S : Row) : Family :=
  (S.powersetCard 7).filter Good

lemma mem_sept : P ∈ sept S ↔ P ⊆ S ∧ #P = 7 ∧ Good P := by
  simp only [sept,mem_filter,mem_powersetCard,and_assoc]

lemma sept_mono (h : S ⊆ T) : sept S ⊆ sept T := by
  intro P hp
  obtain ⟨hp,hq⟩ := mem_sept.mp hp
  exact mem_sept.mpr ⟨hp.trans h,hq⟩

def prefix6 (S : Row) := S.filter fun x ↦ ∃ y ∈ S, x < y

lemma prefix_run (a : ℕ) (hd : 0 < d) : prefix6 (runs a d 7) = runs a d 6 := by
  ext x
  rw [prefix6,mem_filter]
  constructor
  · rintro ⟨hx,y,hy,hyx⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hij : i<j := lt_of_not_ge (fun h ↦ by have := Nat.mul_le_mul_left d h;omega)
    exact at_run _ _ (hij.trans_le (Nat.le_of_lt_succ (mem_range.mp hj)))
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have ht := mem_range.mp hi
    exact ⟨at_run _ _ (by omega),_,at_run _ _ (show 6 < 7 by decide),
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ht hd) a⟩

lemma prefix_present (h : #S ≤ 8) (hp : runs a d 6 ⊆ S) (hq : runs b d 6 ⊆ S)
    (hd : 0 < d) (hab : a < b) : runs a d 6 ∈ (sept S).image prefix6 := by
  have he : runs a d 7 ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    rcases (show i < 6 ∨ i = 6 by omega) with ht|rfl
    · exact hp (at_run _ _ ht)
    exact further h hp hq hd hab
  exact mem_image.mpr ⟨_,mem_sept.mpr ⟨he,run_card _ hd _,run_good _ hd (by decide)⟩,
    prefix_run _ hd⟩

lemma as_window (hp : P ∈ windows S) :
    ∃ a d, 0 < d ∧ P = runs a d 6 ∧ runs a d 6 ⊆ S := by
  obtain ⟨hp,hp6,hg⟩ := mem_windows.mp hp
  obtain ⟨a,d,hd,he⟩ := run_set (by omega) hg
  rw [hp6] at he
  exact ⟨a,d,hd,he,he ▸ hp⟩

theorem excess (h : #S ≤ 8) : #(windows S) ≤ #(sept S) + 1 := by
  let V := (sept S).image prefix6
  have h1 : #(windows S \ V) ≤ 1 := by
    apply card_le_one.mpr
    intro P hp Q hq
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    obtain ⟨a,d,hd,rfl,hu⟩ := as_window hp
    obtain ⟨b,e,he,rfl,hv⟩ := as_window hq
    have heq := overlap h hu hv hd he
    subst e
    rcases lt_trichotomy a b with hab|rfl|hab
    · exact (hp' (prefix_present h hu hv hd hab)).elim
    · rfl
    exact (hq' (prefix_present h hv hu hd hab)).elim
  have he := card_sdiff_add_card_inter (windows S) V
  have hv : #(windows S ∩ V) ≤ #(sept S) := (card_le_card inter_subset_right).trans card_image_le
  omega

end Erdos272.Diagram
