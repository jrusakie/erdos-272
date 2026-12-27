import Solution.RailCross
namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes
open scoped Classical

variable {F H K : Family} {h v t x y n b u w : ℕ}

lemma System.single (hp : System n h x y u w v t b F H K) (hf : IsArithInterSet n F)
    (hm : Meets F) (ho : n < #(Omits F h) + #(leaves n h F))
    (hH : ∀ S ∈ H, ¬ S ⊆ column n v x) (hne : H.Nonempty) (hK : #K = 1) : False := by
  have hc := hp.cover
  have hn := (mem_Icc.mp hp.a.ends.board).1.trans (mem_Icc.mp hp.a.ends.board).2
  by_cases h2 : 2 ≤ #H
  · have hb := hp.a.leaf hf hm h2
    have hu : H.filter Good = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S h
      obtain ⟨hs,hg⟩ := mem_filter.mp h
      exact hH S hs (hp.a.pure hf hs hg)
    rw [hu,card_empty] at hb
    omega
  have := hp.a.leaf_size hm hne
  omega

theorem System.impossible (hp : System n h x y u w v t b F H K)
    (hf : IsArithInterSet n F) (hm : Meets F) (hst : erdos_272.answer n < #F)
    (hne : (Omits F h).Nonempty) : False := by
  rcases H.eq_empty_or_nonempty with h0|hneH
  · exact hp.swap.only hf hm hst hne (card_eq_zero.mpr h0)
  rcases K.eq_empty_or_nonempty with h0|hneK
  · exact hp.only hf hm hst hne (card_eq_zero.mpr h0)
  have hH : ∀ S ∈ H, ¬ S ⊆ column n v x :=
    fun _ hs hr ↦ hp.with_pure hf hm hst hs hr hneK
  have hK : ∀ T ∈ K, ¬ T ⊆ column n v u :=
    fun _ ht hr ↦ hp.swap.with_pure hf hm hst ht hr hneH
  have ho := root_omitters hp.a.ends.board hf hm hne hst
  have h2 : 2 ≤ #H := by
    have := card_pos.mpr hneH
    by_contra! h
    exact hp.swap.single hf hm ho hK hneK (by omega)
  have h2' : 2 ≤ #K := by
    have := card_pos.mpr hneK
    by_contra! h
    exact hp.single hf hm ho hH hneH (by omega)
  have hl : leaves n h F = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz ↦
    disjoint_left.mp hp.apart (hp.a.repeated hf hm h2 hz) (hp.c.repeated hf hm h2' hz)
  rw [hl,card_empty] at ho
  have := hp.cover
  have := hp.balance hf hm hH hK
  have := hp.extra
  omega

end Erdos272.Forks

