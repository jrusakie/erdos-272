import Solution.InteriorBarrier

namespace Erdos272.Diagram
open Finset Check Erdos272.Intervals
open scoped Classical
namespace Interior
open Stock Core
variable {F H G : Family} {S T U P Q : Row} {n a b x y z d k i j l m t : ℕ} {p : Cord} {c e r s u v : ℕ} {w : Row → ℚ}

lemma System.offset (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (hu : U ∈ F)
    (lt : Line T e) (lu : Line U e)
    (ht4 : #T=4) (hu4 : #U=4) (hoff : first U=first T+e) : False := by
  obtain ⟨S,hs,d,hd,hde,ls,hsub⟩ := h.shorter hp ht lt
    (fun V hv lv ↦ ht4.symm ▸ h.four hp hv lv)
  obtain ⟨A,ha,c,hc,hce,la,hasub⟩ := h.shorter hp hu lu
    (fun V hv lv ↦ hu4.symm ▸ h.four hp hv lv)
  have he := hp.1
  have ht0 := index_mem lt (show 0 < #T by omega)
  have ht1 := index_mem lt (show 1 < #T by omega)
  have ht2 := index_mem lt (show 2 < #T by omega)
  have ht3 := index_mem lt (show 3 < #T by omega)
  have hu0 := index_mem lu (show 0 < #U by omega)
  have hu1 := index_mem lu (show 1 < #U by omega)
  have hu2 := index_mem lu (show 2 < #U by omega)
  have hu3 := index_mem lu (show 3 < #U by omega)
  rw [show first U + e*0 = first T+e*1 by omega] at hu0
  rw [show first U + e*1 = first T+e*2 by omega] at hu1
  rw [show first U + e*2 = first T+e*3 by omega] at hu2
  have heq := h.unique_finer hs ht ha ls lt la hd hde hc hce ht1 ht3 (by omega)
    (hsub ht1) (hsub ht3) (hasub hu0) (hasub hu2)
  subst A
  exact h.barrier hs ht hu ls lt lu hd hde (hsub ht0) (hsub ht2) (hasub hu3)
    ht0 ht2 (by omega) hu1 hu3 (by omega)

lemma line_unique (l : Line S e) (lt : Line T e) (hf : first S=first T)
    (hl : last S=last T) (he : 0 < e) : S=T := by
  have hn := l.1
  have hn' := lt.1
  rw [at_last l,at_last lt,hf] at hl
  have hh := Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel hl)
  ext z
  rw [at_first l,at_first lt,hf,show #S=#T by omega]

lemma line_final (l : Line T e) (hl : #T ≤ 4) :
    (#T=3 ∧ last T=first T+2*e) ∨ (#T=4 ∧ last T=first T+3*e) := by
  have hm := l.1
  rw [at_last l]
  rcases (show #T=3 ∨ #T=4 by omega) with hv|hv <;> rw [hv] <;> simp <;> omega

lemma System.pair_left (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (lt : Line T e)
    (hmin : ∀ U ∈ F, Line U e → first T ≤ first U) :
    (∃ S ∈ F, Line S e ∧ first S=first T ∧ #S=3) ∧
    (∃ S ∈ F, Line S e ∧ first S=first T ∧ #S=4) := by
  have he := hp.1
  have hm := lt.1
  have hl := line_final lt (h.four hp ht lt)
  have hi := advance lt he (first_mem (card_pos.mp (by omega))) (by omega)
  obtain ⟨U,hu,hne,hq⟩ := h.partner he ht hi
  have lu := with_pitch h hu he hq
  have heq := le_antisymm (site_bounds hq.1).1 (hmin U hu lu)
  have hlu := line_final lu (h.four hp hu lu)
  have hu' : last U ≠ last T := fun hv ↦ hne (line_unique lu lt heq hv he)
  rcases (show #T=3 ∧ #U=4 ∨ #U=3 ∧ #T=4 by omega) with h1|h1
  · exact ⟨⟨T,ht,lt,rfl,h1.1⟩,⟨U,hu,lu,heq,h1.2⟩⟩
  exact ⟨⟨U,hu,lu,heq,h1.1⟩,⟨T,ht,lt,rfl,h1.2⟩⟩

lemma System.pair_right (h : System n F w) (hp : Peak F e) (ht : T ∈ F) (lt : Line T e)
    (hmax : ∀ U ∈ F, Line U e → last U ≤ last T) :
    (∃ S ∈ F, Line S e ∧ last S=last T ∧ #S=3) ∧
    (∃ S ∈ F, Line S e ∧ last S=last T ∧ #S=4) := by
  have he := hp.1
  have hm := lt.1
  have hl := line_final lt (h.four hp ht lt)
  obtain ⟨hb,hi⟩ := reverse_gap lt he (last_mem (card_pos.mp (by omega))) (by omega)
  obtain ⟨U,hu,hne,hq⟩ := h.partner he ht hi
  have lu := with_pitch h hu he hq
  have hu1 : last T ∈ U := by simpa [Nat.sub_add_cancel hb] using hq.2.1
  have heq := le_antisymm (hmax U hu lu) (site_bounds hu1).2
  have hlu := line_final lu (h.four hp hu lu)
  have hu' : first U ≠ first T := fun hv ↦ hne (line_unique lu lt hv heq he)
  rcases (show #T=3 ∧ #U=4 ∨ #U=3 ∧ #T=4 by omega) with h1|h1
  · exact ⟨⟨T,ht,lt,rfl,h1.1⟩,⟨U,hu,lu,heq,h1.2⟩⟩
  exact ⟨⟨U,hu,lu,heq,h1.1⟩,⟨T,ht,lt,rfl,h1.2⟩⟩

end Interior
end Erdos272.Diagram
