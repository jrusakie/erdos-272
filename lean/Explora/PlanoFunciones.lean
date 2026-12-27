import Explora.PlanoEnunciados

/- Interface for the lemmas of the article whose result is a computable function rather than a short
   formula (§8, §§17.7–17.9, §20.4, §22.4, §22.5). The function is a parameter: a proof of the lemma
   defines it and shows that it is a bound; an application needs only these lines and its values.
   Two families coexist in all of them. `A` is the one being counted (rows of size `≥ k`) and `F` the
   original one, which supplies the omitters and the thresholds `r`, `s`. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {n k c d : ℕ} {F A : Family} {S T : Row}

/-- Interval rows of the family; their number is `P`. -/
noncomputable def units (A : Family) : Family := A.filter Ordinary
/-- Genuine rows that are not intervals; their number is `G - P`. -/
noncomputable def coarse (A : Family) : Family := A.filter fun S ↦ Good S ∧ ¬ Ordinary S
/-- `W = Σ min(2,δ)`. Genuine rows contribute nothing. -/
noncomputable def clipped (A : Family) : ℕ := ∑ S ∈ A, min 2 (far S)

/-- `c` lies within the span of every row. It need not belong to the rows. -/
def Spans (A : Family) (c : ℕ) : Prop := ∀ S ∈ A, first S ≤ c ∧ c ≤ last S

/-- Intervals through `c`, of length at least `k`, contained in some interval row of `A`. -/
noncomputable def covered (n c k : ℕ) (A : Family) : Family :=
  (Icc 1 n).powerset.filter fun S ↦ Ordinary S ∧ c ∈ S ∧ k ≤ #S ∧ ∃ T ∈ A, Ordinary T ∧ S ⊆ T

/-- Vacancies `H` under the staircase, counting the short intervals as well. -/
noncomputable def vacancies (n c : ℕ) (A : Family) : ℕ := #(covered n c 1 A) - #(units A)

lemma exists_spans (hm : Meets A) (hne : A.Nonempty) : ∃ c, Spans A c := by
  obtain ⟨S,hS,hmax⟩ := exists_max_image A first hne
  refine ⟨first S,fun T hT ↦ ⟨hmax T hT,?_⟩⟩
  obtain ⟨z,hz⟩ := hm S hS T hT
  exact (site_bounds (mem_inter.mp hz).1).1.trans (site_bounds (mem_inter.mp hz).2).2

/-- Every interval row with the point `c` in its span is among the covered ones. -/
lemma units_covered (hf : ∀ S ∈ A, S ⊆ Icc 1 n) (hk : ∀ S ∈ A, k ≤ #S) (hc : Spans A c) :
    units A ⊆ covered n c k A := by
  intro S hS
  obtain ⟨h1,h2⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨mem_powerset.mpr (hf S h1),h2,?_,hk S h1,S,h1,h2,Subset.refl _⟩
  obtain ⟨a,b,hab,rfl⟩ := h2
  have h3 := hc _ h1
  have h4 := mem_Icc.mp (first_mem (nonempty_Icc.mpr hab))
  have h5 := mem_Icc.mp (last_mem (nonempty_Icc.mpr hab))
  exact mem_Icc.mpr ⟨by omega,by omega⟩

/-- Statement of prop:labels:bound. `J n m p g k s` bounds the crooked rows of size `≥ k` at one
    deletion from a progression. The short omitters belong to `F`; the counts refer to `A`. -/
def Etiquetas (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n m p g k s : ℕ) (F A : Family),
  4 ≤ m → 5 ≤ k → m ≤ k → IsArithInterSet n F → A ⊆ F → (∀ S ∈ A, m ≤ #S) →
  Common n F s = ∅ → p ≤ #(units A) → g ≤ #(coarse A) →
  #(A.filter fun S ↦ k ≤ #S ∧ far S = 1) ≤ J n m p g k s

/-- Excess of the prices over the rows' own triples: price `q` at one deletion from a progression and
    `p` on the other crooked rows. Only the positive differences count. -/
noncomputable def debit (A : Family) (p q : ℕ) : ℕ :=
  ∑ S ∈ crooked A, ((if far S = 1 then q else p) - price S)

/-- Excess bounded by enumeration, for every family with rows of size `≥ k`. -/
def Debitos (E : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n k p q : ℕ) (A : Family), 4 ≤ k → q ≤ p →
  p ≤ k.choose 3 → IsArithInterSet n A → (∀ S ∈ A, k ≤ #S) → debit A p q ≤ E n k p q

/-- Statement of lem:six:pitch in additive form, without subtractions. `U d n k u` bounds the excess
    paid by the rows of pitch `d` at price `u`. The excess `debit A p q` is that of the family itself:
    in this way the bounds depending on a common site or pair are also valid. The term
    `u 1 · #(…)` is the saving from covered intervals that are not rows. -/
def PrecioPasos (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n k p q c : ℕ) (u : ℕ → ℕ) (A : Family), 4 ≤ k → q ≤ p → IsArithInterSet n A →
  (∀ S ∈ A, k ≤ #S) → Spans A c →
  p*#A + ∑ d ∈ Icc 1 ((n-1)/(k-1)), u d*#(Stock.lines A d) + u 1*#(covered n c k A \ A) ≤
    badCount n + debit A p q + (p-q)*#(A.filter fun S ↦ far S = 1) +
      ∑ d ∈ Icc 1 ((n-1)/(k-1)), (U d n k (u d) + p*#(Stock.lines A d))

/-- Range in which lem:six:root is stated, inherited by the next two statements. -/
def EnRaiz (n k : ℕ) : Prop := k = 5 ∨ (6 ≤ k ∧ k ≤ 8 ∧ n ≤ 200) ∨ (k = 9 ∧ n ≤ 240)

/-- Statement of lem:six:holes. `H n k p w` is a lower bound for the vacancies. -/
def Vacantes (H : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n k p w c : ℕ) (A : Family), EnRaiz n k →
  IsArithInterSet n A → (∀ S ∈ A, k ≤ #S) → Spans A c → 0 < p → p ≤ #(units A) →
  0 < w → w ≤ clipped A →
  H n k p w ≤ vacancies n c A ∧ #(units A) + (H n k p w - k.choose 2) ≤ #(covered n c k A)

/-- Statement of lem:five:marks, with the vacancies between `a` and `b`. The first bound also holds
    for `k = 8, 9`; the second only up to 7. -/
def Marcas (w v : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n k p a b c : ℕ) (A : Family),
  20 ≤ n → n ≤ 200 → 5 ≤ k → k ≤ 9 → IsArithInterSet n A → (∀ S ∈ A, k ≤ #S) → Spans A c →
  p ≤ #(units A) → (n+1)^2 < 8*p → a ≤ vacancies n c A → vacancies n c A ≤ b →
  clipped A ≤ w n k p a b ∧ (k ≤ 7 → (k-4)*clipped A + 2*#(crooked A) ≤ v n k p a b)

/-- Statement of lem:five:native. `b` and `u` bound the `r` and `s` of the original family. -/
def Nativo (Γ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n k b u p w e d c : ℕ) (F A : Family), 5 ≤ k → k ≤ b → b ≤ u → 2*b ≤ n → 2 ≤ d →
  IsArithInterSet n F → A ⊆ F → (∀ S ∈ A, k ≤ #S) → #(Common n F b) ≤ 1 → Common n F u = ∅ →
  Spans A c → p ≤ #(units A) → w ≤ clipped A → p+e ≤ #(covered n c k A) →
  #(Stock.lines A d) ≤ Γ n k b u p w e d

/-- Statement of large:pivot: a bound for `C + G - P`. -/
def Pivote (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n p g g' t : ℕ) (F : Family),
  28 ≤ n → n ≤ 375 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) → n < p → p ≤ #(units F) →
  g ≤ #(coarse F) → #(coarse F) ≤ g' → (∀ x ∈ Icc 1 n, #(Through (crooked F) x) ≤ t) →
  #F ≤ #(units F) + Q n p g g' t

/-- Statement of large:near: number and total deletion cost of the nearby crooked rows. -/
def Cercanas (N C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (n m p u H : ℕ) (A : Family),
  2*u+2 ≤ m → IsArithInterSet n A → (∀ S ∈ A, m ≤ #S) → p ≤ #(units A) →
  #((crooked A).filter fun S ↦ far S ≤ u ∧ #S ≤ H) ≤ N n m p u H ∧
  ∑ S ∈ (crooked A).filter fun S ↦ far S ≤ u ∧ #S ≤ H, far S ≤ C n m p u H

lemma unit_good (h : Ordinary S) : Good S := by
  obtain ⟨a,b,hab,rfl⟩ := h
  have he : Icc a b = Check.runs a 1 (b-a+1) := by
    ext z
    simp only [mem_Icc,Check.runs,mem_image,mem_range,one_mul]
    exact ⟨fun h ↦ ⟨z-a,by omega,by omega⟩,fun ⟨j,h1,h2⟩ ↦ by omega⟩
  rw [he]
  exact Diagram.run_good a (by decide) (Nat.succ_pos _)

/-- Splitting into intervals, other progressions and crooked rows. -/
lemma three_kinds (A : Family) : #A = #(units A) + #(coarse A) + #(crooked A) := by
  have h1 : #(A.filter Good) + #(crooked A) = #A := card_filter_add_card_filter_not (s:=A) Good
  have h2 := card_filter_add_card_filter_not (s:=A.filter Good) Ordinary
  have h3 : (A.filter Good).filter Ordinary = units A := by
    ext S
    simp only [units,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,unit_good h.2⟩,h.2⟩⟩
  have h4 : (A.filter Good).filter (fun S ↦ ¬ Ordinary S) = coarse A := by
    ext S
    simp only [coarse,mem_filter,and_assoc]
  rw [h3,h4] at h2
  omega

end Erdos272.Plano
