import Solution.CorePrice
import Solution.FlowRate

namespace Erdos272.Core
open Finset Stock Intervals Erdos272.Star Gaps
open scoped Classical

variable {F A B : Family} {f : Row → Row} {n a b x y d e z k p i j l : ℕ} {S T P Q U : Row}

def total (n j l : ℕ) :=
  n/(l-1)*(2*n+4*(j+1)^2+j*(n/(l-j-1))) + 4*(j+1)*harmonic n (n/(l-1))

lemma sum_cap (n j l : ℕ) :
    ∑ d ∈ segment (n/(l-1)), cap n d j l = total n j l := by
  have he (d : ℕ) : cap n d j l =
      2*n+4*(j+1)^2+j*(n/(l-j-1)) + 4*(j+1)*(n/d) := by
    unfold cap
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_const,smul_eq_mul,segment_card,← mul_sum,Flow.harmonic_eq,total]

lemma order_limit (hd : 0 < d) (hp : Line P d) (hs : P ⊆ Icc 1 n)
    (hl : l ≤ #P) (hw : 3 ≤ l) : d ≤ n/(l-1) := by
  have he : P.Nonempty := card_pos.mp (by omega)
  have hu : P ⊆ column n d (first P) :=
    fun z hz ↦ mem_filter.mpr ⟨hs hz,same_residue hp hz (first_mem he)⟩
  have h := (card_le_card hu).trans (column_size n d (first P))
  rw [Nat.le_div_iff_mul_le (by omega : 0 < l-1),mul_comm]
  exact (Nat.le_div_iff_mul_le hd).mp (by omega)

theorem almost_bound (hf : IsArithInterSet n F) (hm : Meets F)
    (hn : ∀ S ∈ F, ¬ Good S) (hl : ∀ S ∈ F, l+j ≤ #S)
    (h : ∀ S ∈ F, Almost S j) (hw : 2*j+2 ≤ l) (h3 : 3 ≤ l) :
    #F ≤ total n j l := by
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
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro d hd
  have hu : G d ⊆ F := filter_subset _ _
  have c : Pack (G d) n d j l f :=
    ⟨legal_sub hf hu,meets_sub hm hu,fun _ hs ↦ hn _ (hu hs),(mem_Icc.mp hd).1,hw,
      fun _ hs ↦ ht _ (hu hs),fun _ hs ↦ (mem_filter.mp hs).2,fun _ hs ↦ hc _ (hu hs),
      fun _ hs ↦ long _ (hu hs)⟩
  exact c.budget

end Erdos272.Core
