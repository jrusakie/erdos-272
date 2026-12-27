import Solution.Arms

namespace Erdos272.Diagram
open Finset Construction Intervals
open scoped Classical

def Across (F : Family) (p : ℕ) : Prop :=
  ∀ S ∈ F, ∃ x ∈ S, ∃ y ∈ S, x ≤ p ∧ p ≤ y

variable {F : Family} {w : Row → ℚ} {n p : ℕ}

lemma pivot (hm : Meets F) : ∃ p, Across F p := by
  rcases F.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [Across,h]⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image F last h
  refine ⟨last A,?_⟩
  intro B hb
  obtain ⟨x,hx⟩ := hm B hb A ha
  obtain ⟨hxb,hxa⟩ := mem_inter.mp hx
  exact ⟨x,hxb,last B,last_mem (meets_pos hm hb),(site_bounds hxa).2,hmin B hb⟩

lemma across_pair (hp : Across F p) {x y : ℕ} (hxy : x < y) (ha : ({x,y} : Row) ∈ F) :
    x ≤ p ∧ p ≤ y := by
  obtain ⟨a,hax,b,hby,hl,hr⟩ := hp _ ha
  simp only [mem_insert,mem_singleton] at hax hby
  omega

def Active (F : Family) (w : Row → ℚ) (h : ℕ) : Prop :=
  ∃ d, 0 < d ∧ 2*d ≤ h ∧ allFive h d ∈ F ∧ w (allFive h d) ≠ 0

lemma active_site (hf : F ⊆ (Icc 1 n).powerset) {h : ℕ} (ha : Active F w h) :
    h ∈ Icc 1 n := by
  obtain ⟨d,_,_,hm,_⟩ := ha
  exact mem_powerset.mp (hf hm) (by simp [allFive])

lemma steeper (hf : F ⊆ (Icc 1 n).powerset) (hp : Across F p)
    (ht : Restricted F w) (hr : Relation F w) {h : ℕ}
    (ha : Active F w h) (hne : h ≠ p) :
    ∃ k, Active F w k ∧ Nat.dist h p < Nat.dist k p := by
  obtain ⟨d,hd,hh,hm,hw⟩ := ha
  have hu := mem_powerset.mp (hf hm)
  let x := if h < p then h-2*d else h
  let y := if h < p then h else h+2*d
  have hxy : x < y := by unfold x y; split_ifs <;> omega
  have hout : ({x,y} : Row) ∉ F := by
    intro hmem
    have hh' := across_pair hp hxy hmem
    unfold x y at hh'
    split_ifs at hh' <;> omega
  obtain ⟨f,htest,hsel⟩ := selector hr (Icc 1 n)
    (show FirstFour {x,y} from .inl card_le_two)
  have hn := (arm_eval hd hh hu hxy hsel htest.2).mpr
    (by unfold x y; split_ifs <;> omega)
  obtain ⟨A,hA,hneq,hw',hf'⟩ := test_isolate hm hw htest hn
  rcases ht A hA hw' with h4|⟨k,e,he,hk,rfl⟩
  · have ne : A ≠ {x,y} := fun eq ↦ hout (eq ▸ hA)
    rw [hsel A (mem_powerset.mp (hf hA)) h4,ite_eq_right ne] at hf'
    exact (hf' rfl).elim
  · have hb := (arm_eval he hk (mem_powerset.mp (hf hA)) hxy hsel htest.2).mp hf'
    have hdiff : ¬ (k=h ∧ e=d) := by
      rintro ⟨rfl,rfl⟩
      exact hneq rfl
    refine ⟨k,⟨e,he,hk,hA,hw'⟩,?_⟩
    unfold Nat.dist
    unfold x y at hb
    split_ifs at hb <;> omega

theorem active_pivot (hf : F ⊆ (Icc 1 n).powerset) (hp : Across F p)
    (ht : Restricted F w) (hr : Relation F w) {h : ℕ}
    (ha : Active F w h) : h = p := by
  let D := (Icc 1 n).filter (Active F w)
  have hd : ∀ k, Active F w k → k ∈ D := fun _ h ↦ mem_filter.mpr ⟨active_site hf h,h⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image D (fun x ↦ Nat.dist x p) ⟨h,hd _ ha⟩
  by_contra hn
  have hb := hmax h (hd _ ha)
  have hne : k ≠ p := by unfold Nat.dist at hb; omega
  obtain ⟨j,hj,hlt⟩ := steeper hf hp ht hr (mem_filter.mp hk).2 hne
  exact hlt.not_ge (hmax _ (hd _ hj))

lemma upper_pitch (hf : F ⊆ (Icc 1 n).powerset) {d : ℕ} (hh : 2*d ≤ p)
    (hm : allFive p d ∈ F) : d ≤ (n-1)/4 := by
  have hsub := mem_powerset.mp (hf hm)
  have h1 := mem_Icc.mp (hsub (show p-2*d ∈ allFive p d by simp [allFive]))
  have h2 := mem_Icc.mp (hsub (show p+2*d ∈ allFive p d by simp [allFive]))
  omega

theorem separate (hf : F ⊆ (Icc 1 n).powerset) (hp : Across F p)
    (ht : Restricted F w) (hr : Relation F w)
    (hw : ∀ d ∈ Icc 1 ((n-1)/4), allFive p d ∈ F → w (allFive p d) = 0) :
    ∀ A ∈ F, w A = 0 := by
  have hs : ∀ A ∈ F, w A ≠ 0 → FirstFour A := by
    intro A ha hn
    rcases ht A ha hn with h4|⟨h,d,hd,hh,rfl⟩
    · exact h4
    have he := active_pivot hf hp ht hr (h:=h) ⟨d,hd,hh,ha,hn⟩
    subst h
    exact (hn (hw d (mem_Icc.mpr ⟨hd,upper_pitch hf hh ha⟩) ha)).elim
  intro A ha
  by_contra hn
  have h4 := hs A ha hn
  obtain ⟨f,htest,hsel⟩ := selector hr (Icc 1 n) h4
  have hpos : f A ≠ 0 := by rw [hsel _ (mem_powerset.mp (hf ha)) h4,ite_eq_left rfl]; norm_num
  obtain ⟨B,hb,hne,hw',hf'⟩ := test_isolate ha hn htest hpos
  rw [hsel _ (mem_powerset.mp (hf hb)) (hs B hb hw'),ite_eq_right hne] at hf'
  exact hf' rfl

end Erdos272.Diagram
