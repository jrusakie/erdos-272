import Solution.EndPrivate
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}


lemma long_private (hf : IsArithInterSet n G) (hb : Base G a)
    (hs : S ∈ G) (hg : Good S) (hl : 4 ≤ #S) (hm : ∀ T ∈ G, #T ≤ #S) :
    ∃ x ∈ S, ∃ y ∈ S, a < x ∧ x < y ∧ ¬Tail S (x,y) ∧
      ∀ T ∈ G, x ∈ T → y ∈ T → T=S := by
  obtain ⟨d,hd,h⟩ := line_exists (by omega) hg
  have ha := (hb _ hs).2
  have hx : a+d ∈ S := (at_first h _).mpr ⟨1,by omega,by simp [ha]⟩
  have hy : last S ∈ S := last_mem ⟨_,hx⟩
  have he := at_last h
  have ht := Nat.mul_le_mul_left d (show 3 ≤ #S-1 by omega)
  have hn : Next S a d :=
    ⟨hb.mem hs,hx,fun _ hz hza ↦ le_of_not_gt fun hup ↦
      in_gap h (hb.mem hs) hza hup hz⟩
  refine ⟨a+d,hx,last S,hy,by omega,by omega,
    pair_clear hn (fun _ hz ↦ hb.low hs hz) (by omega),?_⟩
  intro T hT h1 h2
  by_contra hne
  have h0 := mem_inter.mpr ⟨hb.mem hs,hb.mem hT⟩
  have h1' := mem_inter.mpr ⟨hx,h1⟩
  have h2' := mem_inter.mpr ⟨hy,h2⟩
  obtain ⟨k,hk,hP⟩ := line_exists (three_points h0 h1' h2' (by omega) (by omega))
    (hf.2 hs hT (Ne.symm hne))
  have hk' : k ∣ d := by
    have := (Nat.modEq_iff_dvd' (show a ≤ a+d by omega)).mp (same_residue hP h0 h1')
    simpa using this
  apply Ne.symm hne
  apply eq_of_subset_of_card_le _ (hm T hT)
  intro z hz
  have hu := site_bounds hz
  have := site_bounds h0
  have := site_bounds h2'
  have hv : Nat.ModEq d z a := same_residue h hz (hb.mem hs)
  exact (mem_inter.mp (interval hP hk (by omega) (by omega)
    ((show z%k=a%k from hv.of_dvd hk').trans
    (same_residue hP h0 (first_mem ⟨_,h0⟩))))).2

lemma tiny_site (hb : Base G a) (hp : G.Nonempty)
    (hg : ∀ S ∈ G, Good S) (hl : ∀ S ∈ G, #S ≤ 3) :
    ∃ S ∈ G, ∃ x ∈ S, a < x ∧ ∀ T ∈ G, x ∈ T → T=S := by
  obtain ⟨S,hs,hmax⟩ := exists_max_image G last hp
  obtain ⟨d,hd,h⟩ := line_exists (hb _ hs).1 (hg _ hs)
  have he : last S = a+d*2 := by
    rw [at_last h,(hb _ hs).2,show #S-1=2 by have := (hb _ hs).1;have := hl _ hs;omega]
  refine ⟨S,hs,last S,last_mem ⟨_,hb.mem hs⟩,by omega,?_⟩
  intro T ht hx
  have hv : last T = last S := le_antisymm (hmax _ ht) (site_bounds hx).2
  obtain ⟨k,hk,hT⟩ := line_exists (hb _ ht).1 (hg _ ht)
  have hE : last T = a+k*2 := by
    rw [at_last hT,(hb _ ht).2,show #T-1=2 by have := (hb _ ht).1;have := hl _ ht;omega]
  have h3 := hl _ ht
  have h4 := hl _ hs
  have := (hb _ ht).1
  have := (hb _ hs).1
  ext i
  rw [at_first hT,at_first h,(hb _ ht).2,(hb _ hs).2,show k=d by omega,show #T=#S by omega]

lemma choose_private (hf : IsArithInterSet n G) (hb : Base G a) (hp : G.Nonempty) :
    (∃ S ∈ G, ∃ x ∈ S, a < x ∧ ∀ T ∈ G, x ∈ T → T=S) ∨
    (∃ S ∈ G, ∃ x ∈ S, ∃ y ∈ S, a < x ∧ x < y ∧ ¬Tail S (x,y) ∧
      ∀ T ∈ G, x ∈ T → y ∈ T → T=S) := by
  by_cases hg : ∀ S ∈ G, Good S
  swap
  · push Not at hg
    obtain ⟨S,hs,hn⟩ := hg
    exact .inr ⟨S,hs,lawful_pair hf hb hs (fun ⟨l,h1,h2⟩ ↦ hn l h1 h2)⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image G card hp
  rcases le_or_gt 4 (#S) with h|h
  · exact .inr ⟨S,hs,long_private hf hb hs (hg _ hs) h hmax⟩
  exact .inl (tiny_site hb hp hg (fun T ht ↦ (hmax T ht).trans (by omega)))

end Erdos272.EndTransfer
