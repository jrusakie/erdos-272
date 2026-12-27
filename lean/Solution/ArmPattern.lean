import Solution.ArmTrace
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes Erdos272.Star
open scoped Classical

variable {F H K : Family} {h v t x y z n b u w d : ℕ} {S T : Row}

def heads (F : Family) (h d : ℕ) := (Omits F h).filter fun S ↦ h-2*d ∈ S
def tails (F : Family) (h d : ℕ) := (Omits F h).filter fun S ↦ h+2*d ∈ S
def inner (F : Family) (h d : ℕ) := (Omits F h).filter fun S ↦ h-d ∈ S ∧ h+d ∈ S

lemma Threat.center (ha : Threat F h d) (hm : Meets F) (hs : S ∈ Omits F h) :
    h-d ∈ S ∨ h+d ∈ S := triplet hm hs ha.mid (by simp [middle_eq])

lemma Threat.inc (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hs : S ∈ heads F h d) :
    h-2*d ∈ S ∧ h+d ∈ S ∧ h-d ∉ S ∧ h+2*d ∉ S := by
  obtain ⟨hs,hx⟩ := mem_filter.mp hs
  have := ha.toArms.trace hf hm hd hs
  have := ha.center hm hs
  tauto

lemma Threat.dec (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hs : S ∈ tails F h d) :
    h-d ∈ S ∧ h+2*d ∈ S ∧ h-2*d ∉ S ∧ h+d ∉ S := by
  obtain ⟨hs,hx⟩ := mem_filter.mp hs
  have := ha.toArms.trace hf hm hd hs
  have := ha.center hm hs
  tauto

lemma Threat.partition (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) :
    #(Omits F h) ≤ #(heads F h d) + #(tails F h d) + #(inner F h d) := by
  have hu : Omits F h ⊆ heads F h d ∪ tails F h d ∪ inner F h d := by
    intro S hS
    have := ha.toArms.trace hf hm hd hS
    simp only [mem_union,heads,tails,inner,mem_filter]
    tauto
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma Threat.larger (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hs : S ∈ inner F h d) : Arms F h (2*d) := by
  refine ha.more.resolve_left ?_
  intro hM
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  have h3 : h-2*d ∈ S ∨ h+2*d ∈ S := triplet hm hs hM (by simp [middle_eq])
  have := ha.toArms.trace hf hm hd hs
  tauto

lemma Threat.far (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hs : S ∈ inner F h d) : h+2*(2*d) ∈ S := by
  have hb := ha.larger hf hm hd hs
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  have h3 := ha.toArms.trace hf hm hd hs
  have h4 := hb.trace hf hm (by omega) hs
  tauto

lemma Threat.unique (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) : #(inner F h d) ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  by_contra hn
  have hg : Good (S ∩ T) := hf.2 (omit_sub _ _ (mem_filter.mp hs).1)
    (omit_sub _ _ (mem_filter.mp ht).1) hn
  have hx : h-d ∈ S ∩ T := mem_inter.mpr ⟨(mem_filter.mp hs).2.1,(mem_filter.mp ht).2.1⟩
  have hy : h+d ∈ S ∩ T := mem_inter.mpr ⟨(mem_filter.mp hs).2.2,(mem_filter.mp ht).2.2⟩
  have hz : h+2*(2*d) ∈ S ∩ T := mem_inter.mpr ⟨ha.far hf hm hd hs,ha.far hf hm hd ht⟩
  have hnh : h ∉ S ∩ T := fun h ↦ (mem_filter.mp (mem_filter.mp hs).1).2 (mem_inter.mp h).1
  have := (ha.toArms.bounds hf).1
  obtain ⟨e,he,hne⟩ := run_hole hg hx hy (by omega) (by omega) hnh
  have hh := Nat.dvd_sub (he _ hy _ hz (by omega)) (he _ hx _ hy (by omega))
  exact hne ((show h+2*(2*d)-(h+d)-(h+d-(h-d))=h-(h-d) by omega) ▸ hh)

lemma Threat.extra_left (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hb : Arms F h (2*d)) (hs : S ∈ heads F h d) :
    h-2*(2*d) ∉ S := by
  have h1 := (ha.inc hf hm hd hs).1
  have h2 := hb.trace hf hm (by omega) (mem_filter.mp hs).1
  exact fun h ↦ h2.2.2.1 ⟨h,h1⟩

lemma Threat.extra_right (ha : Threat F h d) (hf : IsArithInterSet n F)
    (hm : Meets F) (hd : 0 < d) (hb : Arms F h (2*d)) (hs : S ∈ tails F h d) :
    h+2*(2*d) ∉ S := by
  have h1 := (ha.dec hf hm hd hs).2.1
  have h2 := hb.trace hf hm (by omega) (mem_filter.mp hs).1
  exact fun h ↦ h2.2.2.2 ⟨h1,h⟩

end Erdos272.Forks

