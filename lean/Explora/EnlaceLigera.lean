import Explora.PlanoVeinte
import Explora.PlanoCert
import Explora.EnlaceP21c0
import Explora.EnlaceP21c1
import Explora.EnlaceP21c2
import Explora.EnlaceP21c3
import Explora.EnlaceP21c4
import Explora.EnlaceP21c5
import Explora.EnlaceP21c6
import Explora.EnlaceP21c7
import Explora.EnlaceP21c8
import Explora.EnlaceP21c9
import Explora.EnlaceP21c10
import Explora.EnlaceP22c0
import Explora.EnlaceP22c1
import Explora.EnlaceP22c2
import Explora.EnlaceP22c3
import Explora.EnlaceP22c4
import Explora.EnlaceP22c5
import Explora.EnlaceP22c6
import Explora.EnlaceP22c7
import Explora.EnlaceP22c8
import Explora.EnlaceP22c9
import Explora.EnlaceP22c10

/- eq:twenties:light (O'Keefe, twenties/links.tex): the field `Plano.Veinte.ligera`, for 21 and 22, from
   the 22 records `price21` and `price22`. Each record bounds the prices of a family of words; here
   this is transferred to families of rows and, by reflection, to the sites of the upper half. -/
namespace Erdos272.Plano
open Finset Erdos272.Star Erdos272.Check
open scoped Classical

variable {n h T : ℕ} {F : Family} {S : Row}

/-- What each row is excused with respect to the price fifteen. -/
noncomputable def rebaja (h : ℕ) (S : Row) : ℕ :=
  10 * (if #S = 3 ∧ h ∈ S then 1 else 0) + if #S ≤ 5 ∧ h ∉ S then 15 - price S else 0

/-- A row pays fifteen between its price in the record and its allowance. -/
lemma quince_le {c : ℕ} (hs : S ⊆ Icc 1 n) :
    15 ≤ Cert.Peso.precio n c (word S) + rebaja (c+1) S := by
  have h1 := price_le_privadas hs
  unfold Cert.Peso.precio rebaja
  rw [Cert.tam_word hs]
  by_cases hc : c+1 ∈ S
  · rw [ite_eq_left ((word_bit hs c).mpr hc)]
    by_cases h3 : #S = 3
    · rw [ite_eq_left h3,ite_eq_left ⟨h3,hc⟩]
      omega
    · rw [ite_eq_right h3]
      omega
  · rw [ite_eq_right fun h ↦ hc ((word_bit hs c).mp h)]
    by_cases h5 : #S ≤ 5
    · rw [ite_eq_left h5,ite_eq_left (⟨h5,hc⟩ : #S ≤ 5 ∧ c+1 ∉ S)]
      omega
    · rw [ite_eq_right h5]
      omega

/-- From a record to the family, when the prescribed site is that of the record. -/
lemma registro_familia {c : ℕ}
    (hr : ∀ {M : Finset ℕ}, Cert.Legal n M → (∀ A ∈ M, 3 ≤ Cert.tam n A) →
      ∑ A ∈ M, Cert.Peso.precio n c A ≤ T)
    (hf : IsArithInterSet n F) (h3 : ∀ S ∈ F, 3 ≤ #S) :
    15*#F ≤ T + ∑ S ∈ F, rebaja (c+1) S := by
  have hb := board_sub hf
  have h1 := hr (Cert.legal_palabras hf) fun A hA ↦ by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    rw [Cert.tam_word (hb S hS)]
    exact h3 S hS
  rw [Cert.palabras,sum_image fun S hS U hU he ↦ word_inj (hb S hS) (hb U hU) he] at h1
  have h2 := sum_le_sum fun S hS ↦ quince_le (c:=c) (hb S hS)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h2
  omega

lemma rebaja_flip (hs : S ⊆ Icc 1 n) (hh : h ∈ Icc 1 n) :
    rebaja (mirror n h) (flipRow n S) = rebaja h S := by
  unfold rebaja
  simp only [Cert.flip_card hs,Reflection.mem hs hh,price_flip hs]

/-- Reflection takes the site `h` to its mirror image and changes nothing else. -/
lemma por_reflexion (hh : h ∈ Icc 1 n)
    (hr : ∀ {G : Family}, IsArithInterSet n G → (∀ S ∈ G, 3 ≤ #S) →
      15*#G ≤ T + ∑ S ∈ G, rebaja (mirror n h) S)
    (hf : IsArithInterSet n F) (h3 : ∀ S ∈ F, 3 ≤ #S) :
    15*#F ≤ T + ∑ S ∈ F, rebaja h S := by
  have hb := board_sub hf
  have h1 := hr (Reflection.legal hf) fun S hS ↦ by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [Cert.flip_card (hb U hU)]
    exact h3 U hU
  rw [Reflection.card hf.1,flipFamily,sum_image fun S hS U hU he ↦
    (Reflection.invol (hb S hS)).symm.trans
      ((congrArg (flipRow n) he).trans (Reflection.invol (hb U hU)))] at h1
  rwa [sum_congr rfl fun S hS ↦ rebaja_flip (hb S hS) hh] at h1

/-- The eleven records for `n = 21` and, by reflection, all sites. -/
lemma ligera_21 (hf : IsArithInterSet 21 F) (h3 : ∀ S ∈ F, 3 ≤ #S) (hh : h ∈ Icc 1 21) :
    15*#F ≤ 2774 + ∑ S ∈ F, rebaja h S := by
  have key : ∀ h, 1 ≤ h → h ≤ 11 → ∀ {G : Family}, IsArithInterSet 21 G → (∀ S ∈ G, 3 ≤ #S) →
      15*#G ≤ 2774 + ∑ S ∈ G, rebaja h S := by
    intro h h1 h2 G hG h3
    interval_cases h
    · exact registro_familia Cert.Peso.P21c0.cota hG h3
    · exact registro_familia Cert.Peso.P21c1.cota hG h3
    · exact registro_familia Cert.Peso.P21c2.cota hG h3
    · exact registro_familia Cert.Peso.P21c3.cota hG h3
    · exact registro_familia Cert.Peso.P21c4.cota hG h3
    · exact registro_familia Cert.Peso.P21c5.cota hG h3
    · exact registro_familia Cert.Peso.P21c6.cota hG h3
    · exact registro_familia Cert.Peso.P21c7.cota hG h3
    · exact registro_familia Cert.Peso.P21c8.cota hG h3
    · exact registro_familia Cert.Peso.P21c9.cota hG h3
    · exact registro_familia Cert.Peso.P21c10.cota hG h3
  have h1 := mem_Icc.mp hh
  by_cases hc : h ≤ 11
  · exact key h h1.1 hc hf h3
  · exact por_reflexion hh (key (mirror 21 h) (by unfold mirror; omega) (by unfold mirror; omega)) hf h3

/-- The eleven records for `n = 22` and, by reflection, all sites. -/
lemma ligera_22 (hf : IsArithInterSet 22 F) (h3 : ∀ S ∈ F, 3 ≤ #S) (hh : h ∈ Icc 1 22) :
    15*#F ≤ 3149 + ∑ S ∈ F, rebaja h S := by
  have key : ∀ h, 1 ≤ h → h ≤ 11 → ∀ {G : Family}, IsArithInterSet 22 G → (∀ S ∈ G, 3 ≤ #S) →
      15*#G ≤ 3149 + ∑ S ∈ G, rebaja h S := by
    intro h h1 h2 G hG h3
    interval_cases h
    · exact registro_familia Cert.Peso.P22c0.cota hG h3
    · exact registro_familia Cert.Peso.P22c1.cota hG h3
    · exact registro_familia Cert.Peso.P22c2.cota hG h3
    · exact registro_familia Cert.Peso.P22c3.cota hG h3
    · exact registro_familia Cert.Peso.P22c4.cota hG h3
    · exact registro_familia Cert.Peso.P22c5.cota hG h3
    · exact registro_familia Cert.Peso.P22c6.cota hG h3
    · exact registro_familia Cert.Peso.P22c7.cota hG h3
    · exact registro_familia Cert.Peso.P22c8.cota hG h3
    · exact registro_familia Cert.Peso.P22c9.cota hG h3
    · exact registro_familia Cert.Peso.P22c10.cota hG h3
  have h1 := mem_Icc.mp hh
  by_cases hc : h ≤ 11
  · exact key h h1.1 hc hf h3
  · exact por_reflexion hh (key (mirror 22 h) (by unfold mirror; omega) (by unfold mirror; omega)) hf h3

lemma suma_rebaja : ∑ S ∈ F, rebaja h S =
    10*#((ofSize F 3).filter fun S ↦ h ∈ S) + ∑ S ∈ F with #S ≤ 5 ∧ h ∉ S, (15 - price S) := by
  unfold rebaja
  rw [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,ofSize,filter_filter]

/-- **eq:twenties:light**, the field `Plano.Veinte.ligera`, without hypotheses. -/
theorem ligera : ∀ n F h D, (n = 21 ∧ D = 2774) ∨ (n = 22 ∧ D = 3149) → IsArithInterSet n F →
    (∀ S ∈ F, 3 ≤ #S) → h ∈ Icc 1 n →
    15*#F ≤ D + 10*#((ofSize F 3).filter fun S ↦ h ∈ S) +
      ∑ S ∈ F with #S ≤ 5 ∧ h ∉ S, (15 - price S) := by
  rintro n F h D (⟨rfl,rfl⟩|⟨rfl,rfl⟩) hf h3 hh
  · have := ligera_21 hf h3 hh
    rw [suma_rebaja] at this
    omega
  · have := ligera_22 hf h3 hh
    rw [suma_rebaja] at this
    omega

/-- The type is exactly that of the field. -/
example (V : Veinte) : V.ligera = ligera := rfl

end Erdos272.Plano

#print axioms Erdos272.Plano.ligera
