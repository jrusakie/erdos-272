import Solution.VacantBudget
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

lemma force (hd : 0 < d) (hg : Good (S ∩ T)) (hs : Next S x d)
    (hx : x ∈ T) (hy : x+d ∈ T) : S ∩ T ⊆ axis S x d := by
  obtain ⟨u,ho,hp⟩ := Wu.ap_order hd hg (mem_inter.mpr ⟨hs.1,hx⟩)
    (mem_inter.mpr ⟨hs.2.1,hy⟩)
  have hu := Nat.pos_of_dvd_of_pos ho.1.1 hd
  have hx' := ho.1.2 1 hu
  rw [mul_one] at hx'
  have hl := Wu.pitch_pos hd ho.1.1
  have le := hs.2.2 _ (mem_inter.mp hx').1 (by omega)
  have he : d/u=d := le_antisymm (Nat.div_le_self _ _) (by omega)
  rw [he] at hp
  exact fun z hz ↦ mem_filter.mpr ⟨(mem_inter.mp hz).1,Wu.path_mono (hp z hz) inter_subset_left⟩

lemma off (hd : 0 < d) (ha : Next S x d) (hz : z ∈ loose S x d) :
    z < x ∨ x+d < z := by
  obtain ⟨hzm,hp⟩ := mem_sdiff.mp hz
  have h1 : z ≠ x := by
    rintro rfl
    exact hp (mem_filter.mpr ⟨hzm,Scale.path_self hzm d⟩)
  have h2 : z ≠ x+d := by
    rintro rfl
    have hc : Nat.dist x (x+d) = d := by unfold Nat.dist;omega
    have hpath := Scale.path_one ha.1 hzm
    rw [hc] at hpath
    exact hp (mem_filter.mpr ⟨hzm,hpath⟩)
  rcases lt_or_gt_of_ne h1 with h|h
  · exact .inl h
  · exact .inr (lt_of_le_of_ne (ha.2.2 z hzm h) h2.symm)

noncomputable def markers (S : Row) (d : ℕ) :=
  (starts S d).biUnion fun x ↦ (loose S x d).image (Prod.mk x)

lemma marker_iff : (x,z) ∈ markers S d ↔ Next S x d ∧ z ∈ loose S x d := by
  constructor
  · intro hm
    obtain ⟨a,ha,hm⟩ := mem_biUnion.mp hm
    obtain ⟨b,hb,he⟩ := mem_image.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(mem_filter.mp ha).2,hb⟩
  · rintro ⟨hn,hz⟩
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hn.1,hn⟩,mem_image_of_mem _ hz⟩

lemma marker_count (hd : 0 < d) (hs : S ⊆ Icc 1 n) (hn : ¬Good S) (q : ℕ) :
    Integral.toll q S * #(starts S d) ≤ #(markers S d) := by
  have he (x : ℕ) (hx : x ∈ starts S d) :
      Integral.toll q S ≤ #((loose S x d).image (Prod.mk x)) := by
    have h := (mem_filter.mp hx).2
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    exact Integral.toll_min _ hn (axis_sub _ _ _) (axis_good hd hs h.1 h.2.1)
  have hh := sum_le_sum he
  rw [sum_const,smul_eq_mul,mul_comm] at hh
  apply hh.trans_eq
  symm
  apply card_biUnion
  refine pairwiseDisjoint_iff.mpr ?_
  rintro a _ b _ ⟨p,hp⟩
  obtain ⟨h1,h2⟩ := mem_inter.mp hp
  obtain ⟨u,_,rfl⟩ := mem_image.mp h1
  obtain ⟨v,_,he⟩ := mem_image.mp h2
  exact (Prod.mk.inj he).1.symm

lemma marker_private (hd : 0 < d) (hf : IsArithInterSet n A) :
    (A : Set Row).PairwiseDisjoint (fun S ↦ markers S d) := by
  refine pairwiseDisjoint_iff.mpr ?_
  rintro S hs T ht ⟨⟨x,z⟩,hp⟩
  obtain ⟨h1,h2⟩ := mem_inter.mp hp
  obtain ⟨hx,hz⟩ := marker_iff.mp h1
  obtain ⟨htx,htz⟩ := marker_iff.mp h2
  by_contra hn
  exact (mem_sdiff.mp hz).2 (force hd (hf.2 hs ht hn) hx htx.1 htx.2.1
    (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp htz).1⟩))

end Erdos272.Vacant

