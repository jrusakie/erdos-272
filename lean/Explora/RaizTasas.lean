import Explora.RaizTodos

/- lem:rates (`Tasas`), lem:five:tariff and lem:six:root (`Raices`), of D. O'Keefe,
   proved without hypotheses. The thresholds of lem:six:root moreover hold on every board. -/
namespace Erdos272.Plano
open Finset
open scoped Classical

variable {S : Row} {h k : ℕ} {T : Primas}

namespace Raiz

lemma table5 : (⟨5,3,4,n5⟩ : Rule).T = T5 := by simp [Rule.T,n5,conv,T5]
lemma table5x : (⟨6,4,4,n5x⟩ : Rule).T = T5 ++ X5 := by simp [Rule.T,n5x,n5,conv,T5,X5]
lemma table6 : (⟨6,4,6,n6⟩ : Rule).T = T6 := by simp [Rule.T,n6,n7,conv,T6,T7]
lemma table7 : (⟨7,4,8,n7⟩ : Rule).T = T7 := by simp [Rule.T,n7,conv,T7]
lemma table7p : (⟨7,5,8,n7p⟩ : Rule).T = T7p := by simp [Rule.T,n7p,n7,conv,T7p,T7]
lemma table8 : (⟨8,5,10,n8⟩ : Rule).T = T8 := by simp [Rule.T,n8,conv,T8]
lemma table9 : (⟨9,6,12,n9⟩ : Rule).T = T9 := by simp [Rule.T,n9,conv,T9]
lemma rate5 : (⟨5,3,4,n5⟩ : Rule).T = R5 := by simp [Rule.T,n5,conv,R5]
lemma rate6 : (⟨6,3,3,r6⟩ : Rule).T = R6 := by simp [Rule.T,r6,conv,R6]
lemma rate7 : (⟨7,4,4,r7⟩ : Rule).T = R7 := by simp [Rule.T,r7,conv,R7]
lemma rate8 : (⟨8,5,5,r8⟩ : Rule).T = R8 := by simp [Rule.T,r8,conv,R8]
lemma rate9 : (⟨9,6,6,r9⟩ : Rule).T = R9 := by simp [Rule.T,r9,conv,R9]

/-- A crooked row of size `≥ k` pays `c`, and pays `t` if removing one site is not enough. -/
lemma pays_row {r : Rule} (hm : r ∈ rules) (hT : r.T = T) (hC : Clean T) (hh : h ∈ S)
    (hk : r.k ≤ #S) (hg : ¬ Good S) :
    r.c ≤ rootWeight T h S ∧ (¬ Near (rel S h) → r.t ≤ rootWeight T h S) := by
  subst hT
  have h1 := pays_all hm _ (rel S h) le_rfl (zero_mem_rel hh) fun hl ↦ hg (good_of_line hh hl)
  obtain ⟨h2,h3⟩ := h1.2 (by rwa [card_rel])
  have h4 := weight_le_root hC hh
  exact ⟨by omega,fun hn ↦ by have := h3 hn; omega⟩

end Raiz
open Raiz

/-- **lem:rates.** Cost of every crooked row through the root, for every `n`. -/
theorem tasas : Tasas where
  cinco := fun _ _ hh hk hg ↦
    (pays_row (r:=⟨5,3,4,n5⟩) (by simp [rules]) rate5 (by unfold Clean R5; decide) hh hk hg).1
  seis := fun _ _ hh hk hg ↦
    (pays_row (r:=⟨6,3,3,r6⟩) (by simp [rules]) rate6 (by unfold Clean R6; decide) hh hk hg).1
  siete := fun _ _ hh hk hg ↦
    (pays_row (r:=⟨7,4,4,r7⟩) (by simp [rules]) rate7 (by unfold Clean R7; decide) hh hk hg).1
  ocho := fun _ _ hh hk hg ↦
    (pays_row (r:=⟨8,5,5,r8⟩) (by simp [rules]) rate8 (by unfold Clean R8; decide) hh hk hg).1
  nueve := fun _ _ hh hk hg ↦
    (pays_row (r:=⟨9,6,6,r9⟩) (by simp [rules]) rate9 (by unfold Clean R9; decide) hh hk hg).1

/-! ### lem:five:tariff and lem:six:root without restriction on the board -/

/-- lem:six:root for every `n`. -/
def RaizTodo (k : ℕ) (T : Primas) : Prop := ∀ (S : Row) (h : ℕ), h ∈ S → k ≤ #S →
  (k-3)*min 2 (far S) ≤ rootWeight T h S

/-- The strong form of lem:six:root for every `n`. -/
def FuerteTodo (k : ℕ) (T : Primas) : Prop := ∀ (S : Row) (h : ℕ), h ∈ S → k ≤ #S → ¬ Good S →
  2+(k-4)*min 2 (far S) ≤ rootWeight T h S

lemma far_pos (hh : h ∈ S) (hg : ¬ Good S) : 1 ≤ far S := by
  by_contra h1
  exact hg ((far_zero ⟨h,hh⟩).mp (by omega))

lemma todo_of {r : Rule} (hm : r ∈ rules) (hT : r.T = T) (hC : Clean T) (hc : r.k-3 ≤ r.c)
    (ht : (r.k-3)*2 ≤ r.t) : RaizTodo r.k T := by
  intro S h hh hk
  by_cases hg : Good S
  · rw [(far_zero ⟨h,hh⟩).mpr hg]
    simp
  obtain ⟨h1,h2⟩ := pays_row hm hT hC hh hk hg
  by_cases hf : far S ≤ 1
  · rw [show min 2 (far S) = 1 by have := far_pos hh hg; omega]
    omega
  · rw [show min 2 (far S) = 2 by omega]
    exact ht.trans (h2 fun hn ↦ hf (near_far hh hn))

lemma fuerte_of {r : Rule} (hm : r ∈ rules) (hT : r.T = T) (hC : Clean T)
    (hc : 2+(r.k-4) ≤ r.c) (ht : 2+(r.k-4)*2 ≤ r.t) : FuerteTodo r.k T := by
  intro S h hh hk hg
  obtain ⟨h1,h2⟩ := pays_row hm hT hC hh hk hg
  by_cases hf : far S ≤ 1
  · rw [show min 2 (far S) = 1 by have := far_pos hh hg; omega]
    omega
  · rw [show min 2 (far S) = 2 by omega]
    exact ht.trans (h2 fun hn ↦ hf (near_far hh hn))

theorem raiz_cinco_todo : RaizTodo 5 T5 :=
  todo_of (r:=⟨5,3,4,n5⟩) (by simp [rules]) table5 (by unfold Clean T5; decide) (by decide)
    (by decide)
theorem raiz_seis : RaizTodo 6 T6 :=
  todo_of (r:=⟨6,4,6,n6⟩) (by simp [rules]) table6 (by unfold Clean T6 T7; decide) (by decide)
    (by decide)
theorem raiz_siete : RaizTodo 7 T7 :=
  todo_of (r:=⟨7,4,8,n7⟩) (by simp [rules]) table7 (by unfold Clean T7; decide) (by decide)
    (by decide)
theorem raiz_ocho : RaizTodo 8 T8 :=
  todo_of (r:=⟨8,5,10,n8⟩) (by simp [rules]) table8 (by unfold Clean T8; decide) (by decide)
    (by decide)
theorem raiz_nueve : RaizTodo 9 T9 :=
  todo_of (r:=⟨9,6,12,n9⟩) (by simp [rules]) table9 (by unfold Clean T9; decide) (by decide)
    (by decide)
theorem raiz_seis_fuerte : FuerteTodo 6 T6 :=
  fuerte_of (r:=⟨6,4,6,n6⟩) (by simp [rules]) table6 (by unfold Clean T6 T7; decide) (by decide)
    (by decide)
theorem raiz_siete_fuerte : FuerteTodo 7 T7p :=
  fuerte_of (r:=⟨7,5,8,n7p⟩) (by simp [rules]) table7p (by unfold Clean T7p T7; decide) (by decide)
    (by decide)
/-- lem:five:tariff: `2 + min 2 far`, which is the strong form with `k = 5`. -/
theorem raiz_cinco : FuerteTodo 5 T5 :=
  fuerte_of (r:=⟨5,3,4,n5⟩) (by simp [rules]) table5 (by unfold Clean T5; decide) (by decide)
    (by decide)

lemma premium_append (T U : Primas) (h : ℕ) (p : ℕ × ℕ) :
    premium (T++U) h p = premium T h p+premium U h p := by
  unfold premium
  rw [List.map_append,List.sum_append]

lemma rootWeight_append (T U : Primas) (h : ℕ) (S : Row) :
    rootWeight T h S ≤ rootWeight (T++U) h S := by
  refine sum_le_sum fun p _ ↦ ?_
  rw [premium_append]
  omega

/-- The optional unit of lem:five:tariff. -/
theorem cinco_opcional (S : Row) (h : ℕ) (hh : h ∈ S) (hk : 5 ≤ #S) (hg : ¬ Good S) :
    3 ≤ rootWeight (T5 ++ X5) h S ∧
    ((#S = 5 → ∀ A ⊆ S, h ∈ A → #A = 4 → ¬ Good A) → 4 ≤ rootWeight (T5 ++ X5) h S) := by
  obtain ⟨h1,h2⟩ := pays_row (r:=⟨5,3,4,n5⟩) (T:=T5) (by simp [rules]) table5
    (by unfold Clean T5; decide) hh hk hg
  have h3 := rootWeight_append T5 X5 h S
  refine ⟨h1.trans h3,fun hA ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hk with h4|h4
  · refine (h2 fun hn ↦ ?_).trans h3
    obtain ⟨s,hs,hne,h5⟩ := near_site hh hn
    exact hA h4.symm (S.erase s) (erase_subset _ _) (mem_erase.mpr ⟨hne.symm,hh⟩)
      (by rw [card_erase_of_mem hs]; omega) h5
  · exact (pays_row (r:=⟨6,4,4,n5x⟩) (T:=T5 ++ X5) (by simp [rules]) table5x
      (by unfold Clean T5 X5; decide) hh h4 hg).1

/-- **lem:five:tariff and lem:six:root**, with the type of `PlanoEnunciados`. -/
theorem raices : Raices where
  cinco := fun S h hh hk hg ↦ by simpa using raiz_cinco S h hh hk hg
  cinco_mas := cinco_opcional
  seis := fun S _ h hh hk ↦ raiz_seis S h hh hk
  siete := fun S _ h hh hk ↦ raiz_siete S h hh hk
  ocho := fun S _ h hh hk ↦ raiz_ocho S h hh hk
  nueve := fun S _ h hh hk ↦ raiz_nueve S h hh hk
  seis_fuerte := fun S _ h hh hk hg ↦ raiz_seis_fuerte S h hh hk hg
  siete_fuerte := fun S _ h hh hk hg ↦ raiz_siete_fuerte S h hh hk hg

end Erdos272.Plano

#print axioms Erdos272.Plano.tasas
#print axioms Erdos272.Plano.raices
#print axioms Erdos272.Plano.raiz_nueve
#print axioms Erdos272.Plano.raiz_siete_fuerte
