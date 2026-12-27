import Solution.Consecutive

/- Incidence bound for two classes of consecutive pairs whose residue
   lines are disjoint. It uses no assumption on a longest progression.
   Compare the repeated-label and large-core arguments in O'Keefe
   (Minimum size at least four from order 1000) and Bie. -/
namespace Erdos272.Gaps
open Finset
open scoped Classical

variable {F G : Family} {n x y d z : ℕ} {S T E : Row}

def column (n d x : ℕ) := (Icc 1 n).filter fun z ↦ z % d = x % d
noncomputable def group (F : Family) (d x : ℕ) := F.filter fun S ↦ Next S x d
noncomputable def skip (F : Family) (E : Row) := F.filter fun S ↦ Disjoint S E

lemma group_sub (F : Family) (d x : ℕ) : group F d x ⊆ F := filter_subset _ _

lemma group_next (F : Family) (d x : ℕ) : ∀ S ∈ group F d x, Next S x d :=
  fun _ hs ↦ (mem_filter.mp hs).2

lemma column_size (n d x : ℕ) : #(column n d x) ≤ n/d+1 := by
  rw [← card_range (n/d+1)]
  refine card_le_card_of_injOn (fun z ↦ z/d) ?_ ?_
  · intro z hz
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hz).1).2))
  · intro z hz w hw he
    have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    rw [← Nat.mod_add_div z d,← Nat.mod_add_div w d,h,show z/d=w/d from he]

lemma residue (h : Star.path x d S z) : z % d = x % d := by
  rcases h with ⟨k,hk,_⟩|⟨k,hk,_⟩
  · rw [← hk,Nat.add_mul_mod_self_left]
  · rw [← hk,Nat.add_mul_mod_self_left]

lemma shared (hf : IsArithInterSet n F) (hd : 0 < d)
    (hs : S ∈ group F d x) (ht : T ∈ group F d x)
    (hz : z ∈ S) (hz' : z ∈ T) (hn : z % d ≠ x % d) : S=T := by
  by_contra he
  have hg := hf.2 (mem_filter.mp hs).1 (mem_filter.mp ht).1 he
  have h := inter_axis hd hg (mem_filter.mp hs).2 (mem_filter.mp ht).2
    (mem_inter.mpr ⟨hz,hz'⟩)
  exact hn (residue (mem_filter.mp h).2)

lemma skipped (hf : IsArithInterSet n F) (hd : 0 < d)
    (hne : x % d ≠ y % d) :
    #(group F d x) ≤ #(skip (group F d x) (column n d y)) + #(column n d y) := by
  let G := group F d x
  let L := column n d y
  let H := G.filter fun S ↦ ¬Disjoint S L
  have he : ∀ S ∈ H, ∃ z, z ∈ S ∧ z ∈ L := by
    intro S hs
    exact not_disjoint_iff.mp (mem_filter.mp hs).2
  choose! f hp using he
  have hh : #H ≤ #L := by
    apply card_le_card_of_injOn f (fun S hs ↦ (hp _ hs).2)
    intro S hs T ht e
    have hn := (mem_filter.mp (hp _ hs).2).2
    exact shared hf hd (mem_filter.mp hs).1 (mem_filter.mp ht).1
      (hp _ hs).1 (e.symm ▸ (hp _ ht).1) (fun h ↦ hne (h.symm.trans hn))
  have hu : #(skip G L) + #H = #G :=
    card_filter_add_card_filter_not (s:=G) (fun S ↦ Disjoint S L)
  exact hu.ge.trans (Nat.add_le_add_left hh _)

/-- Every pair in the product has a distinct meeting site, since both
    members avoid the other pencil's residue class. -/
lemma cross (hf : IsArithInterSet n F) (hm : Meets F) (hd : 0 < d) :
    #(skip (group F d x) (column n d y)) *
    #(skip (group F d y) (column n d x)) ≤ n := by
  let A := skip (group F d x) (column n d y)
  let B := skip (group F d y) (column n d x)
  have he : ∀ p ∈ A ×ˢ B, ∃ z, z ∈ p.1 ∧ z ∈ p.2 ∧ z ∈ Icc 1 n ∧
      z % d ≠ x % d ∧ z % d ≠ y % d := by
    rintro ⟨S,T⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hs,hsy⟩ := mem_filter.mp ha
    obtain ⟨ht,htx⟩ := mem_filter.mp hb
    have hs' := group_sub F d x hs
    obtain ⟨z,hz⟩ := hm S hs' T (group_sub F d y ht)
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    have hu := board_sub hf S hs' hz
    exact ⟨z,hz,hz',hu,fun e ↦ disjoint_left.mp htx hz' (mem_filter.mpr ⟨hu,e⟩),
      fun e ↦ disjoint_left.mp hsy hz (mem_filter.mpr ⟨hu,e⟩)⟩
  choose! f hp using he
  have hu : #(A ×ˢ B) ≤ #(Icc 1 n) := by
    apply card_le_card_of_injOn f (fun p h ↦ (hp p h).2.2.1)
    intro p h q k e
    obtain ⟨hp1,hp2⟩ := mem_product.mp h
    obtain ⟨hq1,hq2⟩ := mem_product.mp k
    obtain ⟨hz,hz',_,hx,hy⟩ := hp p h
    obtain ⟨hw,hw',_⟩ := hp q k
    rw [← e] at hw hw'
    exact Prod.ext (shared hf hd (mem_filter.mp hp1).1 (mem_filter.mp hq1).1 hz hw hx)
      (shared hf hd (mem_filter.mp hp2).1 (mem_filter.mp hq2).1 hz' hw' hy)
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel,A,B] using hu

theorem product (hf : IsArithInterSet n F) (hm : Meets F) (hd : 0 < d)
    (hne : x % d ≠ y % d) :
    (#(group F d x) - #(column n d y)) * (#(group F d y) - #(column n d x)) ≤ n :=
  le_trans (Nat.mul_le_mul (Nat.sub_le_iff_le_add.mpr (skipped hf hd hne))
    (Nat.sub_le_iff_le_add.mpr (skipped hf hd hne.symm))) (cross hf hm hd)

end Erdos272.Gaps
