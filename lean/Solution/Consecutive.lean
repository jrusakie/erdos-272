import Solution.Contact

namespace Erdos272
open Finset
open scoped Classical

/-- Two consecutive sites of a row, not necessarily consecutive on the board. -/
def Next (S : Row) (x d : ℕ) :=
  x ∈ S ∧ x+d ∈ S ∧ ∀ z ∈ S, x < z → x+d ≤ z

noncomputable def axis (S : Row) (x d : ℕ) := S.filter (Star.path x d S)
noncomputable def loose (S : Row) (x d : ℕ) := S \ axis S x d

variable {F : Family} {n s c x d z : ℕ} {S T E : Row}

lemma axis_sub (S : Row) (x d : ℕ) : axis S x d ⊆ S := filter_subset _ _

lemma axis_path (hz : z ∈ axis S x d) :
    Star.path x d (axis S x d) z := by
  rcases (mem_filter.mp hz).2 with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · left
    refine ⟨k,hk,?_⟩
    intro i hi
    have hu := Nat.mul_le_mul_left d hi
    exact mem_filter.mpr ⟨h i hi,Or.inl ⟨i,by omega,fun j hj ↦ h j (hj.trans hi)⟩⟩
  · right
    refine ⟨k,hk,?_⟩
    intro i hi
    exact mem_filter.mpr ⟨h i hi,Or.inr ⟨i,rfl,fun j hj ↦ h j (hj.trans hi)⟩⟩

lemma axis_good (hd : 0 < d) (hs : S ⊆ Icc 1 n) (hx : x ∈ S) (hy : x+d ∈ S) :
    Good (axis S x d) := by
  have ha : x ∈ axis S x d := mem_filter.mpr ⟨hx,Or.inr
    ⟨0,by simp,fun j hj ↦ by rw [Nat.eq_zero_of_le_zero hj]; simpa⟩⟩
  have hb : x+d ∈ axis S x d := mem_filter.mpr ⟨hy,Or.inr
    ⟨1,by simp,by intro j hj;interval_cases j <;> simpa⟩⟩
  obtain ⟨l,r,hl,_,_,he⟩ := Star.paths_grid ((axis_sub _ _ _).trans hs) ha hb
    (by omega) hd (fun _ hz ↦ axis_path hz)
  exact he.symm ▸ Wu.grid_good hd hl

lemma inter_axis (hd : 0 < d) (hg : Good (S ∩ T)) (hs : Next S x d)
    (ht : Next T x d) : S ∩ T ⊆ axis S x d := by
  obtain ⟨u,ho,hp⟩ := Wu.ap_order hd hg (mem_inter.mpr ⟨hs.1,ht.1⟩)
    (mem_inter.mpr ⟨hs.2.1,ht.2.1⟩)
  have hu := Nat.pos_of_dvd_of_pos ho.1.1 hd
  have hx := ho.1.2 1 hu
  rw [mul_one] at hx
  have hl := Wu.pitch_pos hd ho.1.1
  have le := hs.2.2 _ (mem_inter.mp hx).1 (by omega)
  have he : d/u=d := le_antisymm (Nat.div_le_self _ _) (by omega)
  rw [he] at hp
  exact fun z hz ↦ mem_filter.mpr ⟨(mem_inter.mp hz).1,Wu.path_mono (hp z hz) inter_subset_left⟩

lemma loose_away (hd : 0 < d) (hf : IsArithInterSet n F)
    (he : ∀ S ∈ F, Next S x d) (hs : S ∈ F) (ht : T ∈ F) (hne : S ≠ T) :
    Disjoint (loose S x d) T := by
  apply disjoint_left.mpr
  intro y hy ht'
  obtain ⟨hs',hn⟩ := mem_sdiff.mp hy
  exact hn (inter_axis hd (hf.2 hs ht hne) (he S hs) (he T ht) (mem_inter.mpr ⟨hs',ht'⟩))

lemma loose_count (hd : 0 < d) (hf : IsArithInterSet n F) (he : ∀ S ∈ F, Next S x d)
    (hE : ∀ S ∈ F, S ⊆ E) (hl : ∀ S ∈ F, s ≤ #S)
    (hc : ∀ S ∈ F, c ≤ #(loose S x d)) :
    (#F - 1)*c ≤ #E-s := by
  rcases F.eq_empty_or_nonempty with h|⟨T,ht⟩
  · simp [h]
  let L := fun S ↦ loose S x d
  have hs : (F.erase T).biUnion L ⊆ E \ T := by
    intro y hy
    obtain ⟨S,hS,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hn,hS⟩ := mem_erase.mp hS
    exact mem_sdiff.mpr ⟨hE _ hS (mem_sdiff.mp hy).1,
      fun h ↦ disjoint_left.mp (loose_away hd hf he hS ht hn) hy h⟩
  have hp : (F.erase T : Set Row).PairwiseDisjoint L := by
    intro R hr S hS hne
    exact (loose_away hd hf he (mem_erase.mp hr).2 (mem_erase.mp hS).2 hne).mono_right
      sdiff_subset
  have hu := card_le_card hs
  rw [card_biUnion hp,card_sdiff_of_subset (hE _ ht)] at hu
  have hx : ∑ _ ∈ F.erase T, c ≤ ∑ S ∈ F.erase T, #(L S) :=
    sum_le_sum (fun S hS ↦ hc S (mem_erase.mp hS).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem ht] at hx
  exact hx.trans (hu.trans (Nat.sub_le_sub_left (hl T ht) _))

end Erdos272
