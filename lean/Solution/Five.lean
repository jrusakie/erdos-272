import Solution.Kernel

/- Inclusion and exclusion for five-term progressions, as in Bie's
   incidence argument. We will need only the two outer pair terms. -/
namespace Erdos272.Diagram
open Finset Construction

def middle (h d : ℕ) : Row := {h-d,h,h+d}
def spread (h d : ℕ) : Row := {h-2*d,h,h+2*d}
def west (h d : ℕ) : Row := {h-2*d,h}
def east (h d : ℕ) : Row := {h,h+2*d}

variable {h d : ℕ} {S T : Row}

lemma short_span (hd : 0 < d) (hh : 2*d ≤ h) (hs : FirstFour S)
    (hu : S ⊆ allFive h d) (ha : h-2*d ∈ S) (he : h+2*d ∈ S) : S ⊆ spread h d := by
  rcases hs with hs|⟨a,b,c,hab,h1,rfl⟩|⟨a,b,c,e,hab,h1,h2,rfl⟩
  · have eq := eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.mpr he)) (by simp [show h-2*d ≠ h+2*d by omega]; omega)
    rw [← eq]
    simp [spread,subset_iff]
  · have hm := hu (mem_insert_self _ _)
    have hn := hu (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    simp only [allFive,mem_insert,mem_singleton] at hm hn ha he
    rw [show a=h-2*d by omega,show b=h by omega,show c=h+2*d by omega]
    exact Subset.refl _
  · have hm := hu (mem_insert_self _ _)
    have hk := hu (mem_insert_of_mem (mem_insert_self _ _))
    have hn := hu (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    simp only [allFive,mem_insert,mem_singleton] at hm hn ha he hk
    omega

lemma trim_inc (A T : Row) (x : ℕ) :
    inc T (A.erase x) = if x ∈ T then 0 else inc T A := by
  have he : T ⊆ A.erase x ↔ x ∉ T ∧ T ⊆ A := by
    refine ⟨fun h ↦ ⟨fun hm ↦ (mem_erase.mp (h hm)).1 rfl,h.trans (erase_subset _ _)⟩,?_⟩
    intro ht z hz
    exact mem_erase.mpr ⟨fun he ↦ ht.1 (he ▸ hz),ht.2 hz⟩
  by_cases hx : x ∈ T <;> simp [inc,he,hx]

lemma corners (A T : Row) (x y : ℕ) :
    inc T A - inc T (A.erase x) - inc T (A.erase y) + inc T ((A.erase x).erase y) =
      if x ∈ T ∧ y ∈ T then inc T A else 0 := by
  rw [trim_inc,trim_inc,trim_inc,trim_inc]
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx,hy]

def Exchange (f : Row → ℚ) : Prop :=
  ∀ h d, 0 < d → 2*d ≤ h →
    f (allFive h d) = f (lo h d) + f (hi h d) - f (middle h d) +
      f (spread h d) - f (west h d) - f (east h d) + f {h}

lemma column_exchange (hs : FirstFour S) : Exchange (inc S) := by
  intro h d hd hh
  have ha := corners (allFive h d) S (h+2*d) (h-2*d)
  have hb := corners (spread h d) S (h+2*d) (h-2*d)
  have he : inc S (allFive h d) - inc S ((allFive h d).erase (h+2*d)) -
      inc S ((allFive h d).erase (h-2*d)) + inc S (((allFive h d).erase (h+2*d)).erase (h-2*d)) =
      inc S (spread h d) - inc S ((spread h d).erase (h+2*d)) -
      inc S ((spread h d).erase (h-2*d)) + inc S (((spread h d).erase (h+2*d)).erase (h-2*d)) := by
    rw [ha,hb]
    split_ifs with hx
    · have hsub : S ⊆ allFive h d ↔ S ⊆ spread h d :=
        ⟨fun h' ↦ short_span hd hh hs h' hx.2 hx.1,fun h' ↦ h'.trans
          (by simp [spread,allFive,subset_iff])⟩
      simp only [inc,hsub]
    · rfl
  have ha1 : (allFive h d).erase (h+2*d) = lo h d := by
    ext x; simp only [allFive,lo,mem_erase,mem_insert,mem_singleton]; omega
  have ha2 : (allFive h d).erase (h-2*d) = hi h d := by
    ext x; simp only [allFive,hi,mem_erase,mem_insert,mem_singleton]; omega
  have ha3 : (lo h d).erase (h-2*d) = middle h d := by
    ext x; simp only [lo,middle,mem_erase,mem_insert,mem_singleton]; omega
  have hb1 : (spread h d).erase (h+2*d) = west h d := by
    ext x; simp only [spread,west,mem_erase,mem_insert,mem_singleton]; omega
  have hb2 : (spread h d).erase (h-2*d) = east h d := by
    ext x; simp only [spread,east,mem_erase,mem_insert,mem_singleton]; omega
  have hb3 : (west h d).erase (h-2*d) = {h} := by
    ext x; simp only [west,mem_erase,mem_insert,mem_singleton]; omega
  rw [ha1,ha2,ha3,hb1,hb2,hb3] at he
  linarith only [he]

end Erdos272.Diagram
