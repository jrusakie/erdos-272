import Solution.EndBoth
import Solution.Nearest
namespace Erdos272.EndTransfer
open Finset Diagram Intervals Stock Core Erdos272.Star
open scoped Classical
variable {F H G J A : Family} {n a b h x y z d k l : ℕ} {S T U R P Q : Row} {e : Cord}
  {w : Row → ℚ} {f : Cord → ℚ} {c : Row → Cord → ℚ}
open Scale
variable {i j r t p g : ℕ}


def Quiet (S : Row) (b : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x ≠ b → y ≠ b → ¬Tail S (x,y) → witnessed b S x y

structure Start (S : Row) (b a d : ℕ) : Prop where
  low : ∀ x ∈ S, a ≤ x
  pos : 0 < d
  next : Next S a d
  root : b ∈ S
  quiet : Quiet S b

lemma start_exists (hs : 2 ≤ #S) (hb : b ∈ S) (h : Quiet S b) :
    ∃ a d, Start S b a d := by
  let a := first S
  have ha : a ∈ S := first_mem ⟨_,hb⟩
  have hp : (S.erase a).Nonempty := card_pos.mp
    (by rw [card_erase_of_mem ha];omega)
  let d := first (S.erase a)-a
  obtain ⟨hne,hx⟩ := mem_erase.mp (first_mem hp)
  have he : a+d = first (S.erase a) := Nat.add_sub_of_le (site_bounds hx).1
  refine ⟨a,d,fun _ hi ↦ (site_bounds hi).1,by omega,⟨ha,he.symm ▸ hx,?_⟩,hb,h⟩
  intro z hz hzg
  exact he.le.trans (site_bounds (mem_erase.mpr ⟨hzg.ne',hz⟩)).1

lemma first_path (hd : 0 < d) (hs : Next S a d) (hl : ∀ z ∈ S, a ≤ z)
    (hg : Good P) (hu : P ⊆ S) (ha : a ∈ P) (hx : a+d ∈ P) (hy : y ∈ P) :
    path a d S y := by
  obtain ⟨t,ht⟩ := good_paths hg hu ha
  have he : t = Nat.dist a (a+d) := by
    refine nearest (by omega) ?_ (ht _ hx)
    intro z hz hn
    have := hl z hz
    have := hs.2.2 z hz (by omega)
    unfold Nat.dist
    omega
  rw [show t=d by unfold Nat.dist at he;omega] at ht
  exact ht y hy

lemma beginning (hs : Next S a d) : path a d S (a+d) :=
  .inr ⟨1,by simp,by
    intro j hj
    interval_cases j
    · simpa using hs.1
    · simpa using hs.2.1⟩

namespace Start
variable (c₀ : Start S b a d)
include c₀

lemma left_hit (ha : a < b) (hy : y ∈ S) (hl : a < y) (hne : y ≠ b) :
    witnessed b S a y := by
  refine c₀.quiet a c₀.next.1 y hy hl ha.ne hne ?_
  rintro ⟨z,hz,hz',_⟩
  exact hz'.not_ge (c₀.low z hz)

lemma stem (ha : a < b) : ∃ k, 0 < k ∧ b=a+d*k ∧ ∀ j ≤ k, a+d*j ∈ S := by
  have hd := c₀.pos
  have hp : path a d S b := by
    by_cases h : a+d=b
    · rw [← h]
      exact beginning c₀.next
    obtain ⟨P,hu,hg,hb,ha,hx⟩ := c₀.left_hit ha c₀.next.2.1 (by omega) h
    exact first_path hd c₀.next c₀.low hg hu ha hx hb
  rcases hp with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · omega
  exact ⟨k,by by_contra! h0;rw [show k=0 by omega,mul_zero] at hk;omega,hk.symm,h⟩

lemma on_grid (ha : a < b) : b%d = a%d := by
  obtain ⟨k,_,he,_⟩ := c₀.stem ha
  rw [he,Nat.add_mul_mod_self_left]

end Start
end Erdos272.EndTransfer
