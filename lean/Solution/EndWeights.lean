import Solution.EndTransfer
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


def Live (H : Family) (T : Row) (e : Cord) : Prop :=
  Tail T e ∧ ∀ S ∈ H, e ∈ edges (S ∩ T) → 3 ≤ #(S ∩ T)

lemma corner (hf : IsArithInterSet n F) (hH : H ⊆ F) (hh : Centered H h)
    (ht : T ∈ F) (hl : ∀ i ∈ T, h < i) (hu : U ∈ Traces H T) :
    ∃ e ∈ edges U, Live H T e ∧ ∀ R ∈ Traces H T, e ∈ edges R → U ⊆ R := by
  obtain ⟨hu,h3⟩ := mem_filter.mp hu
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
  have hn : S ≠ T := by rintro rfl;exact lt_irrefl _ (hl _ (hh _ hs))
  obtain ⟨x,d,hd,hP,hx,he,z,hz,hz'⟩ := ending (hf.2 (hH hs) ht hn) h3
  have hy : x+d ∈ S ∩ T := he.symm ▸ last_mem ⟨_,hx⟩
  have hi (V : Row) (hV : V ∈ H) (hR : (x,x+d) ∈ edges (V ∩ T)) :
      S ∩ T ⊆ V ∩ T := by
    by_cases hv : S=V
    · rw [hv]
    obtain ⟨hx',hy',_⟩ := mem_edges.mp hR
    have hv' := hull (hf.2 (hH hs) (hH hV) hv) (mem_inter.mpr ⟨hh _ hs,hh _ hV⟩)
      (fun _ hi ↦ hl _ (mem_inter.mp hi).2) hd hP
      (mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hx').1⟩)
      (mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_inter.mp hy').1⟩) he hx
    exact fun _ hi ↦ mem_inter.mpr ⟨(mem_inter.mp (hv' hi)).2,(mem_inter.mp hi).2⟩
  refine ⟨(x,x+d),mem_edges.mpr ⟨hx,hy,by omega⟩,
    ⟨⟨z,(mem_inter.mp hz).2,hz'⟩,fun R hr he ↦ h3.trans (card_le_card (hi R hr he))⟩,?_⟩
  intro R hr hR
  obtain ⟨V,hV,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
  exact hi _ hV hR

def Fits (f : Cord → ℚ) (U : Row) : Prop :=
  (∑ e ∈ edges U, f e) = (#U : ℚ)-1

lemma solve {L : Cord → Prop} (hc : ∀ U ∈ A, ∃ e ∈ edges U, L e ∧ ∀ R ∈ A, e ∈ edges R → U ⊆ R) :
    ∃ f : Cord → ℚ, (∀ e, ¬L e → f e=1) ∧ ∀ U ∈ A, Fits f U := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases eq_empty_or_nonempty A with rfl|ha
    · exact ⟨fun _ ↦ 1,fun _ _ ↦ rfl,by simp⟩
    obtain ⟨U,hu,hmax⟩ := exists_max_image A card ha
    obtain ⟨e,he,ht,hc'⟩ := hc U hu
    have hs := erase_subset U A
    have he' (R : Row) (hr : R ∈ A.erase U) : e ∉ edges R := by
      intro hi
      have hh := eq_of_subset_of_card_le (hc' R (hs hr) hi) (hmax R (hs hr))
      exact (mem_erase.mp hr).1 hh.symm
    obtain ⟨f,hf,hfit⟩ := ih (A.erase U) (erase_ssubset hu) (by
      intro R hr
      obtain ⟨a,ha,hb,hc⟩ := hc R (hs hr)
      exact ⟨a,ha,hb,fun S hS ↦ hc S (hs hS)⟩)
    let t := (#U : ℚ)-1-∑ b ∈ edges U, f b
    refine ⟨fun b ↦ f b + if e=b then t else 0,?_,?_⟩
    · intro b hb
      simp [hf b hb,show e≠b from fun h ↦ hb (h ▸ ht)]
    intro R hr
    rw [Fits,sum_add_distrib,sum_ite_eq]
    by_cases h : R=U
    · subst R
      rw [ite_eq_left he]
      unfold t
      ring
    have hm := mem_erase.mpr ⟨h,hr⟩
    rw [ite_eq_right (he' R hm),add_zero]
    exact hfit R hm

theorem interpolate (hf : IsArithInterSet n F) (hm : Meets F)
    (hH : H ⊆ F) (hh : Centered H h) (ht : T ∈ F) (hl : ∀ i ∈ T, h < i) :
    ∃ f, Fixed T f ∧ ∀ S ∈ H, Fits f (S ∩ T) := by
  obtain ⟨f,hf,hfit⟩ := solve (A:=Traces H T) (L:=Live H T) (fun _ hu ↦ corner hf hH hh ht hl hu)
  refine ⟨f,fun e hn ↦ hf e (fun h ↦ hn h.1),?_⟩
  intro S hs
  by_cases h3 : 3 ≤ #(S ∩ T)
  · exact hfit _ (mem_filter.mpr ⟨mem_image.mpr ⟨S,hs,rfl⟩,h3⟩)
  have he (e : Cord) (he : e ∈ edges (S ∩ T)) : f e = 1 :=
    hf _ (fun h ↦ h3 (h.2 S hs he))
  have hpos := card_pos.mpr (hm S (hH hs) T ht)
  rw [Fits,sum_congr rfl he,sum_const,Scale.edges_exact,nsmul_eq_mul,mul_one]
  rcases (show #(S ∩ T)=1 ∨ #(S ∩ T)=2 by omega) with ht|ht <;> rw [ht] <;> norm_num

end Erdos272.EndTransfer

