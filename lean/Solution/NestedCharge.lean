import Solution.Nested
namespace Erdos272.Nested
open Finset Stock Intervals Erdos272.Star Gaps Core
open scoped Classical
variable {F A B I : Family} {f : Row → Row} {n a b x y d g z k i j l r m t u h c p q D E V : ℕ}
    {S T P Q U J K : Row}

lemma at_site (c : Pack A n d j l f) (b : Buffer A n E V J K)
    (hu : d*(j+1) ≤ V) (z : ℕ) :
    #(A.filter (fun S ↦ z ∈ f S)) ≤ 2*E := by
  let G := fun a ↦ A.filter fun S ↦ Block (f S) d j a
  have he (a : ℕ) : #(G a) ≤ E :=
    clique_price c b hu (filter_subset _ _) ⟨a,fun S h ↦ (mem_filter.mp h).2⟩
  have hs : A.filter (fun S ↦ z ∈ f S) ⊆ G z ∪ G (z-d*(j+1)) := by
    intro S h
    obtain ⟨hS,hz⟩ := mem_filter.mp h
    exact mem_union.mpr ((c.two_blocks hS hz).imp
      (fun h ↦ mem_filter.mpr ⟨hS,h⟩) (fun h ↦ mem_filter.mpr ⟨hS,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (he _) (he _)).trans (by omega)))

def bonus (n E V j d : ℕ) := if d ≤ V/(j+1) then 2*(n-E) else 0
def rebate (n E V j l : ℕ) := 2*(n-E)*min (n/(l-1)) (V/(j+1))

lemma budget (c : Pack A n d j l f) (b : Buffer A n E V J K) :
    #A + bonus n E V j d ≤ cap n d j l := by
  by_cases hu : d ≤ V/(j+1) ∧ E ≤ n
  swap
  · have hb : bonus n E V j d = 0 := by unfold bonus;split <;> omega
    rw [hb,add_zero]
    exact c.budget
  obtain ⟨p,hp⟩ := c.pivot
  let B := A.filter fun S ↦ p ∉ f S
  have hs : B ⊆ A := filter_subset _ _
  have hl : Light B n d j f := by
    intro G hG h
    by_contra! hlarge
    obtain ⟨S,hS,he⟩ := mem_biUnion.mp (hp G (hG.trans hs) h hlarge)
    exact (mem_filter.mp (hG hS)).2 he
  have he : #(A.filter (fun S ↦ p ∈ f S)) + #B = #A :=
    card_filter_add_card_filter_not (s:=A) _
  have ha := at_site c b ((Nat.le_div_iff_mul_le (by omega)).mp hu.1) p
  have hb := (c.sub hs).light_bound hl
  rw [bonus,ite_eq_left hu.1,cap]
  omega

lemma sum_bonus (n E V j D : ℕ) :
    2*(n-E)*min D (V/(j+1)) ≤ ∑ d ∈ segment D, bonus n E V j d := by
  let u := min D (V/(j+1))
  have hs : segment u ⊆ segment D := Icc_subset_Icc le_rfl (min_le_left _ _)
  have he : ∑ d ∈ segment u, bonus n E V j d = u*(2*(n-E)) := by
    have hh (d : ℕ) (hd : d ∈ segment u) : bonus n E V j d = 2*(n-E) :=
      ite_eq_left ((mem_Icc.mp hd).2.trans (min_le_right _ _))
    rw [sum_congr rfl hh,sum_const,smul_eq_mul,segment_card]
  rw [mul_comm,← he]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.zero_le _)

theorem improved (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, l+j ≤ #S)
    (h : ∀ S ∈ F, Almost S j) (hw : 2*j+2 ≤ l) (h3 : 3 ≤ l) (b : Buffer F n E V J K) :
    #F + rebate n E V j l ≤ Core.total n j l := by
  choose! f ht hc using fun S (hs : S ∈ F) ↦ (h _ hs).best
  have long (S : Row) (hs : S ∈ F) : l ≤ #(f S) := by
    have hu := hc S hs
    rw [card_sdiff_of_subset (ht _ hs).sub] at hu
    have := hl _ hs
    omega
  let G := fun d ↦ F.filter fun S ↦ Line (f S) d
  have hs : F ⊆ (segment (n/(l-1))).biUnion G := by
    intro S hS
    obtain ⟨d,hd,hp⟩ := line_exists (h3.trans (long S hS)) (ht S hS).good
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,
      order_limit hd hp ((ht _ hS).sub.trans (board_sub hf _ hS)) (long _ hS) h3⟩,
      mem_filter.mpr ⟨hS,hp⟩⟩
  rw [← sum_cap]
  have hv := sum_bonus n E V j (n/(l-1))
  apply (Nat.add_le_add ((card_le_card hs).trans card_biUnion_le) hv).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hu : G d ⊆ F := filter_subset _ _
  have c : Pack (G d) n d j l f :=
    ⟨legal_sub hf hu,meets_sub hm hu,fun _ hs ↦ hn _ (hu hs),(mem_Icc.mp hd).1,hw,
      fun _ hs ↦ ht _ (hu hs),fun _ hs ↦ (mem_filter.mp hs).2,fun _ hs ↦ hc _ (hu hs),
      fun _ hs ↦ long _ (hu hs)⟩
  exact budget c (b.sub hu)

end Erdos272.Nested

