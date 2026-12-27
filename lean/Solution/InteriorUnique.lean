import Solution.InteriorEdges

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

def Shared (F : Family) (p : Cord) (R : Row) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, S ≠ T ∧ R = S ∩ T ∧ Filled p R

def Unique (F : Family) : Prop :=
  ∀ p R Q, Shared F p R → Shared F p Q →
    ∀ z ∈ R, p.1 < z → z < p.2 → z ∈ Q

def Coupled (F : Family) (p : Cord) (S : Row) : Prop :=
  ∃ T ∈ F, S ≠ T ∧ Filled p (S ∩ T)

lemma Coupled.filled (h : Coupled F p S) : Filled p S := by
  obtain ⟨_,_,_,hf⟩ := h
  exact hf.mono inter_subset_left

lemma common (hc : Unique F) (hs : S ∈ F) (ht : T ∈ F)
    (hu : Coupled F p S) (hv : Coupled F p T) : Filled p (S ∩ T) := by
  obtain ⟨hx,hy,_⟩ := hu.filled
  obtain ⟨hx',hy',_⟩ := hv.filled
  obtain ⟨A,ha,hne,he⟩ := hu
  obtain ⟨B,hb,hne',he'⟩ := hv
  obtain ⟨z,hz,hl,hr⟩ := he.2.2
  have hm := hc p (S ∩ A) (T ∩ B) ⟨S,hs,A,ha,hne,rfl,he⟩ ⟨T,ht,B,hb,hne',rfl,he'⟩ z hz hl hr
  exact ⟨mem_inter.mpr ⟨hx,hx'⟩,mem_inter.mpr ⟨hy,hy'⟩,z,
    mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp hm).1⟩,hl,hr⟩

noncomputable def flag (F : Family) (p : Cord) (S : Row) : ℚ := if Coupled F p S then 1 else 0
noncomputable def slip (F : Family) (p : Cord) (S : Row) : ℚ :=
  if Filled p S ∧ ¬ Coupled F p S then 1 else 0

lemma entry (hc : Unique F) (hs : S ∈ F) (ht : T ∈ F) (p : Cord) :
    (if Filled p (S ∩ T) then (1:ℚ) else 0) = flag F p S * flag F p T +
      (if S = T then slip F p S else 0) := by
  by_cases he : S=T
  · subst T
    by_cases h : Coupled F p S
    · simp [flag,slip,h,h.filled]
    simp [flag,slip,h]
  rw [ite_eq_right he,add_zero]
  by_cases h : Filled p (S ∩ T)
  · have h1 : Coupled F p S := ⟨T,ht,he,h⟩
    have h2 : Coupled F p T := ⟨S,hs,Ne.symm he,by rwa [inter_comm]⟩
    simp [flag,h1,h2,h]
  rw [ite_eq_right h]
  by_cases he' : Coupled F p S
  · have hn : ¬Coupled F p T := fun hu ↦ h (common hc hs ht he' hu)
    simp [flag,hn]
  simp [flag,he']

noncomputable def total (F : Family) (w : Row → ℚ) (p : Cord) : ℚ :=
  ∑ S ∈ F, w S * flag F p S

noncomputable def charge (F : Family) (w : Row → ℚ) (p : Cord) : ℚ :=
  total F w p ^ 2 + ∑ S ∈ F, w S ^ 2 * slip F p S

lemma column (hc : Unique F) (w : Row → ℚ) (p : Cord) :
    (∑ S ∈ F, ∑ T ∈ F, w S * w T * if Filled p (S ∩ T) then (1:ℚ) else 0) = charge F w p := by
  rw [charge,sq,total,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro S hs
  have he : w S ^ 2 * slip F p S =
      ∑ T ∈ F, w S * w T * (if S = T then slip F p S else 0) := by
    rw [sum_eq_single_of_mem S hs,ite_eq_left rfl,sq]
    intro T _ h
    rw [ite_eq_right (Ne.symm h),mul_zero]
  rw [he,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  rw [entry hc hs ht]
  ring

end Interior
end Erdos272.Diagram
