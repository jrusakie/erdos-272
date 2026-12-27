import Solution.Saved
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F : Family} {n a b h t x y i j E e : ℕ} {S : Row}

def aligned (h e : ℕ) (S : Row) := S.filter fun x ↦ x%e = h%e
noncomputable def exclusions (F : Family) (h e : ℕ) :=
  (reserved (Omits F h)).filter (blocked h e)

lemma aligned_upper (a b h : ℕ) (he : 0 < e) :
    e*#(aligned h e (Icc a b)) ≤ b+1-a+2*e := by
  have hh : #(aligned h e (Icc a b)) ≤ #(Icc (a/e) (b/e)) := by
    refine card_le_card_of_injOn (fun i ↦ i/e) ?_ ?_
    · intro i hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hi).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hr⟩
    · intro i hi j hj hij
      have h := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      rw [← Nat.mod_add_div i e,← Nat.mod_add_div j e,h,show i/e=j/e from hij]
  rw [Nat.card_Icc] at hh
  apply (Nat.mul_le_mul_left e hh).trans
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  have := Nat.mod_add_div a e
  have := Nat.mod_lt a he
  have := Nat.mul_div_le b e
  omega

lemma aligned_lower (hh : h ∈ Icc 1 n) (he : 0 < e) :
    n ≤ e*#(aligned h e (outside n h)) + 2*e := by
  let r := (h-1)%e
  have h1 := (mem_Icc.mp hh).1
  have hr : r < e := Nat.mod_lt _ he
  have heq : (r+1)%e=h%e := by
    have hu : r+1+e*((h-1)/e)=h := by
      have hj : r+e*((h-1)/e)=h-1 := Nat.mod_add_div _ _
      omega
    exact (Nat.add_mul_mod_self_left (r+1) e ((h-1)/e)).symm.trans (congrArg (· % e) hu)
  have hc : #(range (n/e)) ≤ #(aligned h e (Icc 1 n)) := by
    refine card_le_card_of_injOn (fun i ↦ r+1+e*i) ?_ ?_
    · intro i hi
      have hu := (Nat.mul_le_mul_left e (show i+1 ≤ n/e from mem_range.mp hi)).trans
        (Nat.mul_div_le n e)
      rw [mul_add,mul_one] at hu
      have hi' : r+1+e*i ∈ Icc 1 n := mem_Icc.mpr (by omega)
      exact mem_filter.mpr ⟨hi',by rw [Nat.add_mul_mod_self_left,heq]⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel hij)
  have hsub : aligned h e (Icc 1 n) ⊆ insert h (aligned h e (outside n h)) := by
    intro x hx
    by_cases hz : x=h
    · exact mem_insert.mpr (Or.inl hz)
    obtain ⟨h0,h1⟩ := mem_filter.mp hx
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hz,h0⟩,h1⟩)
  have hu := (hc.trans (card_le_card hsub)).trans (card_insert_le _ _)
  rw [card_range] at hu
  have hm := Nat.mul_le_mul_left e hu
  rw [mul_add,mul_one] at hm
  have := Nat.mod_add_div n e
  have := Nat.mod_lt n he
  omega

lemma disjoint_off (ho : Off F h e) (hm : Meets F) (hs : S ∈ F) :
    ∃ x ∈ S, x % e ≠ h % e := by
  obtain ⟨T,ht,z,hz,hne⟩ := ho
  obtain ⟨x,hx⟩ := hm S hs T (mem_filter.mp ht).1
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  exact ⟨x,h1,fun he ↦ hne ((same_line (mem_filter.mp ht).2 hz h2).trans he)⟩

lemma blocked_real (ho : Off F h e) (hm : Meets F) (hp : (x,y) ∈ actual n h F) :
    ¬ blocked h e (x,y) := by
  rintro ⟨h1,h2⟩
  obtain ⟨i,hi,hu⟩ := disjoint_off ho hm (mem_filter.mp hp).2
  change i ∈ ({h,x,y} : Row) at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact hu rfl
  · exact hu h1
  · exact hu h2

lemma column_blocked (ho : Off F h e) (hm : Meets F) (n : ℕ) :
    (#(aligned h e (outside n h))).choose 2 ≤ #(barred n h e F) + #(exclusions F h e) := by
  rw [← edges_exact]
  have hu : edges (aligned h e (outside n h)) ⊆ barred n h e F ∪ exclusions F h e := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp hp
    obtain ⟨hx',h1⟩ := mem_filter.mp hx
    obtain ⟨hy',h2⟩ := mem_filter.mp hy
    have hb : blocked h e (x,y) := ⟨h1,h2⟩
    by_cases hq : (x,y) ∈ reserved (Omits F h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,hb⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edges.mpr ⟨hx',hy',hxy⟩,?_⟩,hb⟩)
    intro ha
    exact blocked_real ho hm ((mem_union.mp ha).resolve_right hq) hb
  exact (card_le_card hu).trans (card_union_le _ _)

end Erdos272.Scale
