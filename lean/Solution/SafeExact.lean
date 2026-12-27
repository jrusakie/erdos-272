import Solution.QuadraticPrice
namespace Erdos272.Balance
open Finset Erdos272.Star
variable {a b d i j l u v : ℕ}

lemma mem_copairs : (i,j) ∈ copairs a b ↔
    0 < i ∧ i ≤ a ∧ 0 < j ∧ j ≤ b ∧ i.Coprime j := by
  simp only [copairs,mem_mixed,mem_product,segment,mem_Icc]
  exact ⟨fun h ↦ ⟨h.2.1,h.1.1.2,h.2.2.1,h.1.2.2,h.2.2.2⟩,
    fun ⟨hi,h1,hj,h2,hg⟩ ↦ ⟨⟨⟨hi,h1⟩,⟨hj,h2⟩⟩,hi,hj,hg⟩⟩

lemma safe_eq (hu : u < j) : #(safe u j) + #(copairs u j) =
    #(outer j) + #(copairs u u) + (if u=0 then 0 else 1) := by
  let A := if u=0 then (∅ : Finset Pair) else {(u,u+1)}
  have ah (x y : ℕ) : (x,y) ∈ A ↔ 0 < u ∧ x=u ∧ y=u+1 := by
    unfold A
    split <;> simp <;> omega
  have ha : #A = if u=0 then 0 else 1 := by unfold A;split <;> simp
  have hs : copairs u j = copairs u u ∪ A ∪ (outer j \ safe u j) := by
    ext ⟨x,y⟩
    rw [mem_copairs,mem_union,mem_union,mem_copairs,ah,mem_sdiff,safe,mem_filter,mem_outer,mem_wing]
    dsimp only
    have hne : y = x+1 → x.Coprime y := fun e ↦ by rw [e];exact Nat.coprime_self_add_right.mpr (by simp)
    grind
  have h1 : Disjoint (copairs u u) A := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    rw [mem_copairs] at h1
    rw [ah] at h2
    omega
  have h2 : Disjoint (copairs u u ∪ A) (outer j \ safe u j) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    rw [mem_sdiff,safe,mem_filter] at h2
    apply h2.2
    refine ⟨h2.1,?_⟩
    rw [mem_union,mem_copairs,ah] at h1
    omega
  rw [hs,card_union_of_disjoint h2,card_union_of_disjoint h1,ha]
  have := card_sdiff_add_card_eq_card (show safe u j ⊆ outer j from filter_subset _ _)
  omega

def column (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | y+1 => column x y + if x.gcd (y+1) = 1 then 1 else 0

def cop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x+1, y => cop x y + column (x+1) y

lemma segment_succ (x : ℕ) : segment (x+1) = insert (x+1) (segment x) := by
  ext i
  simp only [segment,mem_insert,mem_Icc]
  omega

lemma column_size (x y : ℕ) :
    column x y = ∑ z ∈ segment y, if x.Coprime z then 1 else 0 := by
  induction y with
  | zero => simp [column,segment]
  | succ y ih =>
    rw [column,segment_succ,sum_insert (by simp [segment]),ih,add_comm]

lemma cop_size (i j : ℕ) : cop i j = #(copairs i j) := by
  have he : copairs i j = (segment i ×ˢ segment j).filter fun p ↦ p.1.Coprime p.2 := by
    ext ⟨x,y⟩
    simp only [mem_copairs,mem_filter,mem_product,segment,mem_Icc]
    tauto
  rw [he,← Nat.cast_id (#(_ : Finset Pair)),← sum_boole]
  rw [Finset.sum_product]
  clear he
  induction i with
  | zero => simp [cop,segment]
  | succ i ih =>
    rw [cop,segment_succ,sum_insert (by simp [segment]),ih,column_size,add_comm]

end Erdos272.Balance
