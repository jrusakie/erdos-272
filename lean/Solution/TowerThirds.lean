import Solution.TowerCut

namespace Erdos272.Diagram
open Finset Check
open scoped Classical
namespace Tower
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {w : Row → ℚ}

lemma inject_thirds (S : Row) (a b : ℕ) :
    Set.InjOn (thirds a b) ↑(quad S) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  have hh := (quad_mem.mp hxy).2.2.1
  have hj := (quad_mem.mp huv).2.2.1
  simp only [thirds] at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega

lemma raw_thirds (S : Row) (a b : ℕ) :
    #(quad S) ≤ (#(left S a)).choose 2 + (#(mid S a b)).choose 2 +
      (#(high S b)).choose 2 := by
  have h : (quad S).image (thirds a b) ⊆
      (edges (left S a) ∪ edges (mid S a b)) ∪ edges (high S b) := by
    intro e he
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy,hxy,hc,hd⟩ := quad_mem.mp hp
    simp only [thirds,mem_union]
    split_ifs with h1 h2
    · exact .inl (.inl (mem_edges.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,mem_filter.mpr ⟨hy,h1⟩,hxy⟩))
    · exact .inl (.inr (mem_edges.mpr ⟨mem_filter.mpr ⟨hy,by omega,by omega⟩,
        mem_filter.mpr ⟨hc,by omega,h2⟩,by omega⟩))
    exact .inr (mem_edges.mpr ⟨mem_filter.mpr ⟨hc,by omega⟩,mem_filter.mpr ⟨hd,by omega⟩,by omega⟩)
  have he := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rwa [card_image_of_injOn (inject_thirds S a b),edge_exact,edge_exact,edge_exact] at he

lemma quad_bound (hs : S.Nonempty) : #(quad S) ≤ quadCap #S := by
  have h := card_pos.mpr hs
  obtain ⟨a,_,ha⟩ := cut S (#S/3) (by omega)
  obtain ⟨b,_,hb⟩ := cut S (#S/3+(#S+1)/3) (by omega)
  have hab : a ≤ b ∨ #(left S a) = #(left S b) := by
    by_cases h : a ≤ b
    · exact .inl h
    have hu : left S b ⊆ left S a := fun _ hx ↦
      mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 (by omega)⟩
    exact .inr (by have := card_le_card hu; omega)
  obtain ⟨u,hu,hu'⟩ : ∃ u, u ≤ b ∧ #(left S u) = #S/3 := by
    rcases hab with he|he
    · exact ⟨a,he,ha⟩
    exact ⟨b,le_rfl,he.symm.trans ha⟩
  have ht := tri_part S hu
  have h1 := raw_thirds S u b
  rw [hu',show #(mid S u b)=(#S+1)/3 by omega,show #(high S b)=(#S+2)/3 by omega] at h1
  exact h1

end Tower
end Erdos272.Diagram
