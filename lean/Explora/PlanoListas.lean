import Explora.PlanoTestigos
import Explora.PlanoFunciones

/- The two list engines used at several places of the proof (D. O'Keefe, §20.6 and §21).
   A block `[e ; a, b]_l` is a list of rows that avoid `e` sites, meet two disjoint lists
   of `a` and `b` sites and have at least `l` sites. The bound at weight one is proved
   here, and the form in which the cases are presented to the engines is fixed. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {n m e a b l t u : ℕ} {F K : Family} {E L M S : Row}

/-! ### Blocks -/

/-- Block `[e ; a, b]_l`. The lists need not be padded: the inequalities suffice. -/
def Bloque (n e a b l : ℕ) (K : Family) : Prop := ∃ E ⊆ Icc 1 n, ∃ L ⊆ Icc 1 n, ∃ M ⊆ Icc 1 n,
  e ≤ #E ∧ #L ≤ a ∧ #M ≤ b ∧ Disjoint L E ∧ Disjoint M E ∧ Disjoint L M ∧
  ∀ S ∈ K, Disjoint S E ∧ (S ∩ L).Nonempty ∧ (S ∩ M).Nonempty ∧ l ≤ #S

lemma contact_left (h : m ≤ n) (k : ℕ) : contact m k ≤ contact n k := by
  induction k generalizing m n with
  | zero => simp [contact]
  | succ k ih =>
    by_cases hm : 2 ≤ m
    · rw [contact_step hm,contact_step (hm.trans h)]
      exact Nat.add_le_add (by omega) (ih (by omega))
    · unfold contact
      rw [show m-1 = 0 by omega,show Nat.choose 0 2 = 0 from rfl,Nat.zero_sub]
      exact Nat.zero_le _

/-- Bound for a block at weight one: the first contact with each list is fixed. -/
theorem Bloque.crooked (hB : Bloque n e a b l K) (hK : IsArithInterSet n K)
    (hn : ∀ S ∈ K, ¬ Good S) : #K ≤ ∑ i ∈ range a, contact (n-e-i) b := by
  obtain ⟨E,hE,L,hL,M,hM,h1,h2,h3,h4,h5,h6,h7⟩ := hB
  have key : ∀ A ⊆ L, #(K.filter fun S ↦ (S ∩ A).Nonempty) ≤ ∑ i ∈ range #A, contact (n-e-i) b := by
    intro A hA
    induction A using Finset.induction_on with
    | empty => simp
    | @insert y A hy ih =>
      have hA' : A ⊆ L := (subset_insert y A).trans hA
      have hyL : y ∈ L := hA (mem_insert_self y A)
      have hyE : y ∉ E := disjoint_left.mp h4 hyL
      have hd : Disjoint E A := (disjoint_of_subset_left hA' h4).symm
      have h8 := crooked_contact hK hn y (hL hyL) (E ∪ A) (union_subset hE (hA'.trans hL)) M hM
        (by simp only [mem_union,not_or]; exact ⟨hyE,hy⟩) (disjoint_left.mp h6 hyL)
        (disjoint_union_right.mpr ⟨h5,(disjoint_of_subset_left hA' h6).symm⟩) b h3
      rw [← card_eq_sum_ones,card_union_of_disjoint hd] at h8
      have h9 := h8.trans (contact_left (show n-(#E+#A) ≤ n-e-#A by omega) b)
      have hs : (K.filter fun S ↦ (S ∩ insert y A).Nonempty) ⊆
          (K.filter fun S ↦ (S ∩ A).Nonempty) ∪
            K.filter fun S ↦ y ∈ S ∧ Disjoint S (E ∪ A) ∧ (S ∩ M).Nonempty := by
        intro S hS
        obtain ⟨hS,z,h0⟩ := mem_filter.mp hS
        obtain ⟨hz,hz'⟩ := mem_inter.mp h0
        by_cases hc : (S ∩ A).Nonempty
        · exact mem_union_left _ (mem_filter.mpr ⟨hS,hc⟩)
        · have hd' : Disjoint S A := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hc)
          refine mem_union_right _ (mem_filter.mpr ⟨hS,?_,
            disjoint_union_right.mpr ⟨(h7 S hS).1,hd'⟩,(h7 S hS).2.2.1⟩)
          rcases mem_insert.mp hz' with h|h
          · exact h ▸ hz
          · exact absurd h (disjoint_left.mp hd' hz)
      rw [card_insert_of_notMem hy,sum_range_succ]
      exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (ih hA') h9))
  have h8 := key L (Subset.refl L)
  rw [filter_true_of_mem fun S hS ↦ (h7 S hS).2.1] at h8
  exact h8.trans (sum_le_sum_of_subset (range_subset_range.mpr h2))

lemma contact_closed (h : b+1 ≤ m) : contact m b + b.choose 2 = b*(m-2) := by
  induction b generalizing m with
  | zero => simp [contact]
  | succ b ih =>
    have h1 := ih (m:=m-1) (by omega)
    rw [contact_step (by omega),Nat.choose_succ_succ' b 1,Nat.choose_one_right,
      show 1+1 = 2 from rfl]
    by_cases hm : m = 2
    · obtain rfl : b = 0 := by omega
      subst hm
      rfl
    obtain ⟨r,rfl⟩ : ∃ r, m = r+3 := ⟨m-3,by omega⟩
    rw [show r+3-1-2 = r by omega] at h1
    rw [show r+3-2 = r+1 by omega,show (b+1)*(r+1) = b*r + b + r + 1 by ring]
    omega

/-- Closed form, `ab(n-e-2) - aC(b,2) - bC(a,2)`, without subtractions. It is eq:basic-block at weight one. -/
theorem block_closed (h : a+b ≤ m) :
    ∑ i ∈ range a, contact (m-i) b + (a*b.choose 2 + b*a.choose 2) = a*b*(m-2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := ih (by omega)
    have h2 := contact_closed (b:=b) (m:=m-a) (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' a 1,Nat.choose_one_right,show 1+1 = 2 from rfl]
    obtain ⟨r,rfl⟩ : ∃ r, m = a+r+1 := ⟨m-a-1,by omega⟩
    rcases r with _|r
    · obtain rfl : b = 0 := by omega
      simp [contact]
    · rw [show a+(r+1)+1-a-2 = r by omega] at h2
      rw [show a+(r+1)+1-2 = a+r by omega] at h1 ⊢
      have e1 : (a+1)*b.choose 2 = a*b.choose 2 + b.choose 2 := by ring
      have e2 : b*(a+a.choose 2) = b*a + b*a.choose 2 := by ring
      have e3 : (a+1)*b*(a+r) = a*b*(a+r) + (b*a + b*r) := by ring
      rw [e1,e2,e3]
      omega

example : ∑ i ∈ range 3, contact (24-1-i) 4 = 3*4*21-3*6-4*3 := by decide

/-! ### Engine for short lists (§§21.2, 21.3 and 21.5) -/

/-- A case. Every row smaller than `s` contains the root `h`, which has an omitter of size `s`; the
    rows of size `≥ k` are counted; the smaller ones are set aside (at most `Q`, of which at most `A0`
    are genuine); every site has an omitter of size `≤ u`; `bloques` are the
    blocks `[e ; a, b]_l` that follow the first list. -/
structure Caso where
  (n s k Q A0 u : ℕ)
  bloques : List (ℕ × ℕ × ℕ × ℕ)

/-- What has to be supplied in order to use the engine. `F` is the family from which the witnesses come and
    `H` the one being counted (`F` without a triple, for example). The letters A, D, F, N, S, T of §21 and
    L, M, T, Y of §19.6 fit as they stand; in B the rows set aside need not contain `h`, but then `A0 = Q`. -/
structure Caso.Realiza (c : Caso) (F H : Family) (h : ℕ) : Prop where
  legal : IsArithInterSet c.n F
  sub : H ⊆ F
  sitio : h ∈ Icc 1 c.n
  cuatro : 4 ≤ c.k ∧ c.k ≤ c.u ∧ c.s ≤ c.u
  comun : ∀ S ∈ F, #S < c.s → h ∈ S
  omite : ∃ W ∈ F, #W = c.s ∧ h ∉ W
  par : #(Common c.n F c.k) ≤ 1
  testigos : Common c.n F c.u = ∅
  apartadas : #(H.filter fun S ↦ #S < c.k) ≤ c.Q
  genuinas : #(H.filter fun S ↦ #S < c.k ∧ Good S) ≤ c.A0
  raiz : c.A0 = c.Q ∨ ∀ S ∈ H, #S < c.k → h ∈ S
  reparto : ∃ K : ℕ → Family, (∀ S ∈ H, c.k ≤ #S → h ∉ S → ∃ i < c.bloques.length, S ∈ K i) ∧
    ∀ i (hi : i < c.bloques.length), Bloque c.n (c.bloques[i]).1 (c.bloques[i]).2.1
      (c.bloques[i]).2.2.1 (c.bloques[i]).2.2.2 (K i)

/-- Engine for lists: `X c` bounds the number of rows of any family that realizes the
    case. The letters U, V, K, and D with prescribed completions, carry more data and give better bounds;
    they are variants of this same statement. -/
def Listas (X : Caso → ℕ) : Prop := ∀ (c : Caso) (F H : Family) (h : ℕ), c.Realiza F H h → #H ≤ X c

/-! ### Prefix engine (§20.6 up to eq:six:iterate) -/

/-- Iteration of §20.6. `A` consists of the rows of size `≥ k` and `F` keeps the short ones as
    witnesses. `w L` bounds `W(A)` when there are at least `L` intervals, and each `(p,q,E)` in `D` is a
    price with its excess already bounded on `A`. If `V` holds, `A` has fewer than `T` rows. -/
def Prefijo (V : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → List (ℕ × ℕ × ℕ) → Prop) : Prop :=
  ∀ (n k T b u : ℕ) (w : ℕ → ℕ) (D : List (ℕ × ℕ × ℕ)) (F A : Family), V n k T b u w D →
  37 ≤ n → n ≤ 79 → 5 ≤ k → u ≤ 15 → IsArithInterSet n F → A ⊆ F → (∀ S ∈ A, k ≤ #S) →
  #(Common n F b) ≤ 1 → Common n F u = ∅ → (∀ L ≤ #(units A), clipped A ≤ w L) →
  (∀ d ∈ D, d.2.1 ≤ d.1 ∧ debit A d.1 d.2.1 ≤ d.2.2) → #A < T

end Erdos272.Plano
