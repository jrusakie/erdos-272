import Solution.FreeFrame

namespace Erdos272.Lanes
open Finset Intervals Erdos272.Star Scale
open scoped Classical

variable {F H : Family} {n h x y z d c e : ℕ} {S T : Row} {D : Finset Pair}

lemma shift_exists (h x : ℕ) (hd : 0 < d) (he : h%d≠x%d) :
    ∃ c, 0 < c ∧ c < d ∧ ∀ y, y%d=x%d → (y+c)%d=h%d := by
  have hh := Nat.mod_lt h hd
  have hx := Nat.mod_lt x hd
  let c := (h%d+d)-x%d
  have ht : c<2*d ∧ c≠d ∧ 0<c := by unfold c;omega
  refine ⟨c%d,?_,Nat.mod_lt _ hd,?_⟩
  · have hu := Nat.mod_add_div c d
    by_contra! h
    rcases lt_trichotomy (c/d) 1 with h1|h1|h1
    · rw [Nat.lt_one_iff.mp h1,mul_zero] at hu
      omega
    · rw [h1,mul_one] at hu
      omega
    · have h2 := Nat.mul_le_mul_left d (show 2 ≤ c/d by omega)
      omega
  · intro y hy
    rw [Nat.add_mod,hy,Nat.mod_mod,Nat.add_mod_mod,
      show x%d+c=h%d+d by unfold c;omega,Nat.add_mod_right,Nat.mod_mod]

def move (h d c x : ℕ) := if x < h then x+c-d else x+c

lemma move_lt (hl : d < x) (hxy : x < y) : move h d c x < move h d c y := by
  unfold move
  split_ifs <;> omega

lemma move_inj (ha : d < x) (hb : d < y) (he : move h d c x = move h d c y) : x=y := by
  rcases lt_trichotomy x y with h1|h1|h1
  · exact (he.not_lt (move_lt ha h1)).elim
  · exact h1
  · exact (he.symm.not_lt (move_lt hb h1)).elim

lemma good_move (hc : 0 < c) (hd : c < d) (hl : d < x) (hr : x+d ≤ n)
    (he : (x+c)%d=h%d) : move h d c x ∈ outside n h ∧ move h d c x%d=h%d := by
  unfold move
  split
  · have h1 := Nat.add_mod_right (x+c-d) d
    rw [Nat.sub_add_cancel (by omega : d ≤ x+c)] at h1
    exact ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,h1.symm.trans he⟩
  · exact ⟨mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩,he⟩

lemma stride (he : x%d=y%d) (hl : x < y) : x+d ≤ y := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd' hl.le |>.mp he
  have : d ≤ y-x := Nat.le_of_dvd (by omega) ⟨k,hk⟩
  omega

lemma wide (ht : 2 ≤ #T) : first T < last T := by
  by_contra! hn
  have hu : T ⊆ {first T} := fun x hx ↦ mem_singleton.mpr (by have := site_bounds hx;omega)
  have := card_le_card hu
  rw [card_singleton] at this
  omega

lemma gap_shell (hm : Meets H) (h2 : ∀ S ∈ H, 2 ≤ #S)
    (hs : S ∈ shells H d) : first S + d < last S-d := by
  obtain ⟨hu,hb,T,ht,hc,h1,h2'⟩ := mem_filter.mp hs
  have hi := into hm hu ht hb hc h1.le h2'.le
  have h3 := stride (hb.2.1 _ (first_mem hb.1) _ (hi (first_mem hc.1))) h1
  have h4 := stride (hb.2.1 _ (hi (last_mem hc.1)) _ (last_mem hb.1)) h2'
  have := wide (h2 _ ht)
  omega

def pay (h d c : ℕ) (S : Row) :=
  (move h d c (first S+d),move h d c (last S-d))

lemma pay_inj (hm : Meets H) (h2 : ∀ S ∈ H, 2 ≤ #S) (hu : ∀ S ∈ H, S ⊆ Icc 1 n)
    (h d c : ℕ) : Set.InjOn (pay h d c) (↑(shells H d) : Set Row) := by
  intro S hs T ht he
  have hS := shell_in hs
  have hT := shell_in ht
  have hs1 := (mem_Icc.mp (hu S hS.1 (first_mem hS.2.1))).1
  have ht1 := (mem_Icc.mp (hu T hT.1 (first_mem hT.2.1))).1
  have hl := gap_shell hm h2 hs
  have hr := gap_shell hm h2 ht
  obtain ⟨h1,h2'⟩ := Prod.mk.inj he
  have he1 := move_inj (by omega) (by omega) h1
  have he2 := move_inj (by omega) (by omega) h2'
  exact Subset.antisymm (into hm hT.1 hS.1 hT.2 hS.2 (by omega) (by omega))
    (into hm hS.1 hT.1 hS.2 hT.2 (by omega) (by omega))

end Erdos272.Lanes
