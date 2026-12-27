import Solution.RunEnergy

namespace Erdos272.Intervals
open Finset
open scoped Classical

def first (S : Row) := if h : S.Nonempty then S.min' h else 0
def last (S : Row) := if h : S.Nonempty then S.max' h else 0

def encloses (A B : Row) : Prop :=
  Ordinary A ∧ Ordinary B ∧ first A < first B ∧ last B < last A

noncomputable def drop (F : Family) := F.filter fun S ↦ ∃ T ∈ F, encloses S T

def ends (S : Row) := (first S,last S)

variable {S T : Row} {F : Family} {w f : Row → ℚ}

lemma first_mem (hn : S.Nonempty) : first S ∈ S := by
  rw [first,dite_eq_left hn]
  exact min'_mem _ _

lemma last_mem (hn : S.Nonempty) : last S ∈ S := by
  rw [last,dite_eq_left hn]
  exact max'_mem _ _

lemma site_bounds {i : ℕ} (hm : i ∈ S) : first S ≤ i ∧ i ≤ last S := by
  have hn : S.Nonempty := ⟨i,hm⟩
  rw [first,last,dite_eq_left hn,dite_eq_left hn]
  exact ⟨min'_le _ _ hm,le_max' _ _ hm⟩

lemma ordinary_pos (ho : Ordinary S) : S.Nonempty := by
  obtain ⟨_,_,h,_⟩ := bounds ho
  exact ⟨_,h⟩

lemma regular (ho : Ordinary S) : S = Icc (first S) (last S) := by
  obtain ⟨a,b,ha,hb,hs⟩ := bounds ho
  have hn := ordinary_pos ho
  have hf := first_mem hn
  have hl := last_mem hn
  have hx := (site_bounds ha).1
  have hy := (site_bounds hb).2
  have hm (x : ℕ) : x ∈ S ↔ a ≤ x ∧ x ≤ b := by rw [hs,mem_Icc]
  rw [hm] at hf hl
  rw [show first S = a by omega,show last S = b by omega]
  exact hs

lemma equal_of_ends (hs : Ordinary S) (ht : Ordinary T) (he : ends S=ends T) : S=T := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  exact (regular hs).trans (by rw [hl,hr]; exact (regular ht).symm)

lemma partner (hz : (∑ T ∈ F, w T * f T)=0) (hs : S ∈ F) (hw : w S ≠ 0)
    (hn : f S ≠ 0) : ∃ T ∈ F, w T ≠ 0 ∧ T ≠ S ∧ f T ≠ 0 := by
  by_contra! h
  have he : ∀ T ∈ F, T ≠ S → w T * f T = 0 := by
    intro T ht hne
    by_cases hw' : w T = 0
    · simp [hw']
    · rw [h T ht hw' hne,mul_zero]
  rw [sum_eq_single_of_mem S hs he] at hz
  exact (mul_ne_zero hw hn) hz

lemma support_encloses (hf : Meets F)
    (ho : ∀ S ∈ F, w S ≠ 0 → Ordinary S)
    (hz : ∀ x, (∑ S ∈ F, w S * point x S) = 0)
    (hw : ∃ S ∈ F, w S ≠ 0) :
    ∃ U ∈ F, ∃ T ∈ F, encloses U T := by
  let A := F.filter fun S ↦ w S ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨S,hs,hh⟩ := hw
    exact ⟨S,mem_filter.mpr ⟨hs,hh⟩⟩
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image A first hA
  let B := A.filter fun S ↦ first S = first Z
  have hB : B.Nonempty := ⟨Z,mem_filter.mpr ⟨hZ,rfl⟩⟩
  obtain ⟨S,hS,hend⟩ := exists_min_image B last hB
  obtain ⟨hs,hstart⟩ := mem_filter.mp hS
  obtain ⟨hsf,hwS⟩ := mem_filter.mp hs
  have hos := ho S hsf hwS
  have hspos := meets_pos hf hsf
  have hn : point (first S) S ≠ 0 := by simp [point,first_mem hspos]
  obtain ⟨U,hu,hwu,hus,hnu⟩ := partner (hz (first S)) hsf hwS hn
  have hou := ho U hu hwu
  have hua : U ∈ A := mem_filter.mpr ⟨hu,hwu⟩
  have hstart' : first U = first S := by
    have hm : first S ∈ U := by simpa [point] using hnu
    exact le_antisymm (site_bounds hm).1 (hstart.symm ▸ hmin U hua)
  have he : last S < last U := by
    have hh := hend U (mem_filter.mpr ⟨hua,hstart'.trans hstart⟩)
    exact lt_of_le_of_ne hh (fun e ↦ hus (equal_of_ends hou hos (Prod.ext hstart' e.symm)))
  let f' := fun T ↦ point (last S) T - point (last S+1) T
  have hz' : (∑ T ∈ F, w T * f' T)=0 := by
    simp only [f',mul_sub,sum_sub_distrib,hz,sub_self]
  have hn' : f' S ≠ 0 := by
    have hh : last S + 1 ∉ S := fun h ↦ (Nat.lt_succ_self _).not_ge (site_bounds h).2
    simp [f',point,last_mem hspos,hh]
  obtain ⟨T,ht,hwt,hts,hnt⟩ := partner hz' hsf hwS hn'
  have hot := ho T ht hwt
  have heta : last T = last S := by
    obtain ⟨i,hi⟩ := hf T ht S hsf
    have h1 := (site_bounds (mem_inter.mp hi).1).1
    have h2 := (site_bounds (mem_inter.mp hi).2).2
    change point (last S) T - point (last S+1) T ≠ 0 at hnt
    have hmem (x : ℕ) : x ∈ T ↔ x ∈ Icc (first T) (last T) :=
      Iff.of_eq (congrArg (fun V : Row ↦ x ∈ V) (regular hot))
    simp only [point,hmem,mem_Icc] at hnt
    split_ifs at hnt <;> first | exact (hnt (sub_self _)).elim | omega
  have htt := hmin T (mem_filter.mpr ⟨ht,hwt⟩)
  have hf' : first U < first T := by
    have hne : first T ≠ first S := fun h ↦ hts (equal_of_ends hot hos (Prod.ext h heta))
    omega
  exact ⟨U,hu,T,ht,hou,hot,hf',heta.trans_lt he⟩

end Erdos272.Intervals
