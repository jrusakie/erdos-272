import Solution.VacantMark
namespace Erdos272.Vacant
open Finset Stock Intervals Erdos272.Star Gaps Core Wu Scale
open scoped Classical
variable {F A B I : Family} {n a b x y d g z k i j l r m t u h c q D : ℕ} {S T P Q U : Row}

lemma no_cover (hd : 0 < d) (hf : IsArithInterSet n F)
    (hs : S ∈ F) (hn : ¬Good S) (ht : T ∈ F) (ho : Ordinary T)
    (ha : Next S x d) (hz : z ∈ loose S x d)
    (hx : x ∈ T) (hy : x+d ∈ T) : z ∉ T := by
  have he : S ≠ T := by
    rintro rfl
    obtain ⟨i,j,h,rfl⟩ := ho
    exact hn (Lanes.good_interval h)
  intro hzt
  exact (mem_sdiff.mp hz).2
    (force hd (hf.2 hs ht he) ha hx hy (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzt⟩))

lemma mark_paid (hd : 0 < d) (hf : IsArithInterSet n F)
    (ha : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S) (hi : I ⊆ F) (ho : ∀ S ∈ I, Ordinary S) :
    A.biUnion (fun S ↦ markers S d) ⊆ emptySpans n I ∪
      (emptySpans n I).image (fun p ↦ (p.2-d,p.1)) := by
  rintro ⟨x,z⟩ hp
  obtain ⟨S,hs,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hx,hz⟩ := marker_iff.mp hp
  have hb := board_sub hf _ (ha hs)
  rcases off hd hx hz with h|h
  · apply mem_union_right
    refine mem_image.mpr ⟨(z,x+d),mem_sdiff.mpr ⟨mem_edges.mpr
      ⟨hb (mem_sdiff.mp hz).1,hb hx.2.1,by omega⟩,?_⟩,by simp⟩
    intro ht
    obtain ⟨T,ht,hp⟩ := mem_biUnion.mp ht
    obtain ⟨hz',hy,_⟩ := mem_edges.mp hp
    exact no_cover hd hf (ha hs) (hn _ hs) (hi ht) (ho _ ht) hx hz (regular_on (ho _ ht) hz' hy h.le (by omega)) hy hz'
  · apply mem_union_left
    refine mem_sdiff.mpr ⟨mem_edges.mpr ⟨hb hx.1,hb (mem_sdiff.mp hz).1,by omega⟩,?_⟩
    intro ht
    obtain ⟨T,ht,hp⟩ := mem_biUnion.mp ht
    obtain ⟨hx',hz',_⟩ := mem_edges.mp hp
    exact no_cover hd hf (ha hs) (hn _ hs) (hi ht) (ho _ ht) hx hz hx' (regular_on (ho _ ht) hx' hz' (by omega) h.le) hz'

lemma each_pitch (hd : 0 < d) (hf : IsArithInterSet n F)
    (ha : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S) (hi : I ⊆ F) (ho : ∀ S ∈ I, Ordinary S)
    (q : ℕ) :
    (∑ S ∈ A, Integral.toll q S * #(starts S d)) ≤ 2*#(emptySpans n I) := by
  have he := card_le_card (mark_paid hd hf ha hn hi ho)
  rw [card_biUnion (marker_private hd (legal_sub hf ha))] at he
  apply (sum_le_sum (s:=A) fun S hs ↦ marker_count hd (board_sub hf S (ha hs)) (hn _ hs) q).trans
  rw [two_mul]
  exact he.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem cost (hf : IsArithInterSet n F) (ha : A ⊆ F) (hn : ∀ S ∈ A, ¬ Good S)
    (hi : I ⊆ F) (ho : ∀ S ∈ I, Ordinary S) (hl : ∀ S ∈ A, m ≤ #S) (q D : ℕ) :
    Integral.paid q A * ((D+1)*m-(n+D)) ≤ D*(D+1)*#(emptySpans n I) := by
  have he (S : Row) (hs : S ∈ A) :
      Integral.toll q S * ((D+1)*m-(n+D)) ≤ Integral.toll q S * weight S D := by
    have := weight_bound (board_sub hf S (ha hs)) D
    have := Nat.mul_le_mul_left (D+1) (hl S hs)
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Integral.paid,sum_mul]
  apply (sum_le_sum he).trans
  have hh (S : Row) : Integral.toll q S * weight S D =
      ∑ i ∈ range D, (D-i)*(Integral.toll q S * #(starts S (i+1))) := by
    rw [weight,mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  simp_rw [hh]
  rw [sum_comm]
  apply le_trans (b:=∑ i ∈ range D, (D-i)*(2*#(emptySpans n I)))
  · apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (each_pitch (by omega) hf ha hn hi ho q)
  rw [← sum_mul,← triangle_sum]
  exact le_of_eq (by ring)

end Erdos272.Vacant

