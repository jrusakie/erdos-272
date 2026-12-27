import Solution.SupportFree

namespace Erdos272.Cross.RailSet
open Finset Intervals Lanes Wu
open scoped Classical
variable {F H : Family} {h n x g t d z : ℕ} {S T : Row} {f : Row → ℕ}
variable (a : RailSet n h x g d t F H)
include a

lemma two (hd : d=2) (hf : Picks n h x g F f) :
    #(collisions n h x g F H f) ≤ t+1 := by
  let G := collisions n h x g F H f
  have he : ∀ S ∈ G, ∃ k u, k ≤ t ∧ ¬2 ∣ k ∧ t=u*k ∧ Principal x g S (u*2) ∧
      Star.path x (g/u) S (f S) := by
    intro S hs
    obtain ⟨hs,hu,T,ht,hn,hz⟩ := a.free hf hs
    exact hu.twice (legal_sub a.c.legal (omit_sub _ _)) a.gap (by rw [a.span,hd]) (a.grid ht)
      (a.avoids ht) hs hn hz
  choose! k u hk hodd hmul hp hpath using he
  let D := range ((t+1)/2) ×ˢ range 2
  have hh : #G ≤ #D := by
    refine card_le_card_of_injOn (fun S ↦ (k S/2,side x (f S))) ?_ ?_
    · intro S hs
      have := hk _ hs
      have := hodd _ hs
      change (k S/2,side x (f S)) ∈ D
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;unfold side;split <;> decide)⟩
    · intro S hs T ht hst
      obtain ⟨h1,h2⟩ := Prod.mk.inj hst
      have heq : k S = k T := by
        have := hodd _ hs
        have := hodd _ ht
        omega
      have heq' : u S=u T := Nat.eq_of_mul_eq_mul_right (show 0 < k T by
        have := hodd _ ht;omega) (by rw [← hmul _ ht,← heq,← hmul _ hs])
      obtain ⟨hs',hS,_⟩ := a.free hf hs
      obtain ⟨ht',hT,_⟩ := a.free hf ht
      have hnS : f S ≠ x := by have := hS.1;omega
      have hnT : f T ≠ x := by have := hT.1;omega
      obtain ⟨r,hr,hno⟩ := hS.2.2.2
      obtain ⟨v,hv,hno'⟩ := hT.2.2.2
      have hr' := hr.unique (hp S hs)
      have hv' := hv.unique (hp T ht)
      rw [hr',heq'] at hno
      rw [hv'] at hno'
      by_contra hn
      rcases common_run (heq' ▸ hpath S hs : Star.path x (g/u T) S (f S)) (hpath T ht)
          hnS hnT h2 with hz|hz
      · exact hno ⟨u T*2,dvd_refl _,le_rfl,T,ht',hn,hz,(hp T ht).1⟩
      exact hno' ⟨u T*2,dvd_refl _,le_rfl,S,hs',Ne.symm hn,hz,heq' ▸ (hp S hs).1⟩
  rw [show #D=(t+1)/2*2 by simp [D]] at hh
  exact hh.trans (by omega)

lemma more :
    (n-1)/4 < #(goodRows F h \ H) + #(fringe H x g (leaves n h F)) := by
  have := a.pressure
  have := a.c.avoid
  omega

lemma parity_two (hd : d=2) :
    (n-1)/4 < #(goodRows F h \ H) + min (t+1) ((n-1)/2-(t+1)) := by
  obtain ⟨f,hf⟩ := a.select
  have := a.spare hf
  have := a.two hd hf
  have := a.pressure
  have := a.more
  have hu := a.shorter
  rw [hd] at hu
  omega

lemma other : (goodRows F h \ H).Nonempty := by
  apply card_pos.mp
  by_cases hh : 2 ∣ d
  · by_cases he : d=2
    · have := a.parity_two he
      omega
    have := a.positive
    have h1 := Nat.div_le_div_left (show 4 ≤ d by omega) (by omega) (a:=n-1)
    have := a.more
    have := a.shorter
    omega
  exact (Nat.zero_le _).trans_lt (a.odd hh)

end Erdos272.Cross.RailSet
