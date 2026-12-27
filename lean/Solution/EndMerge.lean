import Solution.EndDot
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


variable {u v : Row → Space U}

def merged (h : ℕ) (u v : Row → Space U) (S : Row) : Space U :=
  if h ∈ S then u S else v S

lemma joined (hu : LinearIndepOn ℚ u ↑(Through F h))
    (hv : LinearIndepOn ℚ v ↑(Omits F h))
    (ho : ∀ S ∈ Through F h, ∀ T ∈ Omits F h, ∑ i, u S i * v T i = 0) :
    LinearIndepOn ℚ (merged h u v) ↑F := by
  apply linearIndepOn_finset_iff.mpr
  intro w hz S hs
  rw [← sum_filter_add_sum_filter_not F (fun T ↦ h ∈ T)] at hz
  change (∑ T ∈ Through F h, w T • merged h u v T) +
    (∑ T ∈ Omits F h, w T • merged h u v T) = 0 at hz
  have he (T : Row) (ht : T ∈ Through F h) :
      w T • merged h u v T = w T • u T := by rw [merged,ite_eq_left (mem_filter.mp ht).2]
  have he' (T : Row) (ht : T ∈ Omits F h) :
      w T • merged h u v T = w T • v T := by rw [merged,ite_eq_right (mem_filter.mp ht).2]
  rw [sum_congr rfl he,sum_congr rfl he'] at hz
  obtain ⟨hl,hr⟩ := zero_blocks ho hz
  by_cases hh : h ∈ S
  · exact linearIndepOn_finset_iff.mp hu w hl S (mem_filter.mpr ⟨hs,hh⟩)
  · exact linearIndepOn_finset_iff.mp hv w hr S (mem_filter.mpr ⟨hs,hh⟩)

lemma stamp_bound (hf : LinearIndepOn ℚ u ↑F) : #F ≤ 1 + #U + (#U).choose 2 := by
  have hl : LinearIndependent ℚ (fun x : ↥F ↦ u x.val) := hf
  have hb := hl.fintype_card_le_finrank
  simp only [Space,Atoms,Module.finrank_pi,Fintype.card_sum,Fintype.card_option,
    Fintype.card_coe] at hb
  have := Scale.edges_exact U
  omega

lemma uniform (hf : IsArithInterSet n F) (hm : Meets F)
    (hx : Base (Through F h) h) (hy : Base (Omits F h) b)
    (hh : h ∈ Icc 1 n) (hl : h < b) : #F ≤ 1+n.choose 2 := by
  have hv : ∀ T ∈ Omits F h, ∀ i ∈ T, h < i :=
    fun _ ht _ hi ↦ hl.trans_le (hy.low ht hi)
  have he : ∀ T ∈ Omits F h, ∃ f, Fixed T f ∧ ∀ S ∈ Through F h, Fits f (S ∩ T) :=
    fun _ ht ↦ interpolate hf hm (through_sub _ _) (fun _ hs ↦ hx.mem hs)
      (omit_sub _ _ ht) (hv _ ht)
  choose! c hc hw using he
  have hu : visible (Through F h) h (outside n h) :=
    fun _ hs _ hi hlt ↦ mem_erase.mpr ⟨hlt.ne',board_sub hf _ (through_sub _ _ hs) hi⟩
  have hu' : visible (Omits F h) b (outside n h) :=
    fun _ hs _ hi _ ↦ omit_outside hf hs hi
  have hs := independent (c:=unitCost) (legal_sub hf (through_sub _ _)) hx hu
    (fun _ _ _ _ ↦ rfl) (by decide : (1:ℚ) ≠ 0)
  have ht := independent (legal_sub hf (omit_sub _ _)) hy hu' hc
    (by decide : (-1:ℚ) ≠ 0)
  have hcard := stamp_bound (joined hs ht (fun S hS T hT ↦
    stamp_dot (omit_outside hf hT) (hw T hT S hS)))
  rw [outside_card hh] at hcard
  have hn := (mem_Icc.mp hh).1.trans (mem_Icc.mp hh).2
  have hv := Nat.choose_succ_succ (n-1) 1
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hn,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at hv
  omega

end Erdos272.EndTransfer
