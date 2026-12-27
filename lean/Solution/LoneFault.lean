import Solution.SingleFault

namespace Erdos272.Scale
open Finset Intervals Erdos272.Star
open scoped Classical
variable {H : Family} {n h x y z d i : ℕ} {S : Row} {D : Finset Pair}

structure Lone (h x y d : ℕ) (S : Row) : Prop where
  large : 4 ≤ #S
  hx : x ∈ S
  hy : y ∈ S
  nx : x ≠ h
  ny : y ≠ h
  ne : x ≠ y
  value : Nat.dist h x = d
  nearest : ∀ z ∈ S, z ≠ h → d ≤ Nat.dist h z
  fail : ¬ path h d S y
  other : ∀ z ∈ S, z ≠ h → z ≠ x → z ≠ y → path h d S z ∧ witnessed h S z y

theorem lone_of_small (hc : protectedCut H D h) (hs : S ∈ H) (hb : S ⊆ Icc 1 n)
    (hh : h ∈ S) (hg : ¬ Good S) (hl : 4 ≤ #S) (hn : #(faults S h D) ≤ 1) :
    ∃ x y d, arc x y ∈ faults S h D ∧ Lone h x y d S := by
  have h0 := (mem_Icc.mp (hb hh)).1
  have hpos : (S.erase h).Nonempty := card_pos.mp (by rw [card_erase_of_mem hh];omega)
  obtain ⟨x,hx,hmin⟩ := exists_min_image (S.erase h) (Nat.dist h) hpos
  obtain ⟨hx0,hx'⟩ := mem_erase.mp hx
  have hm : ∀ w ∈ S, w ≠ h → Nat.dist h x ≤ Nat.dist h w :=
    fun w hw he ↦ hmin w (mem_erase.mpr ⟨he,hw⟩)
  obtain ⟨y,hy,hy0,hxy,hp⟩ := obstruction hb hh hx' hx0 hg
  have hw : ¬ witnessed h S x y := by
    rintro ⟨A,ha,hA,hhA,hxA,hyA⟩
    obtain ⟨d,hpaths⟩ := good_paths hA ha hhA
    exact hp ((nearest hx0 hm (hpaths _ hxA)) ▸ hpaths _ hyA)
  have he := arc_exclusive hc hs h0 hn hx' hy hx0 hy0 hxy hw
  refine ⟨x,y,_,he,hl,hx',hy,hx0,hy0,hxy,rfl,hm,hp,?_⟩
  intro z hz hz0 hzx hzy
  constructor
  · have hq : witnessed h S x z := by
      by_contra ht
      have hu := arc_exclusive hc hs h0 hn hx' hz hx0 hz0 hzx.symm ht
      have := arc_inj (card_le_one.mp hn _ he _ hu)
      omega
    obtain ⟨A,ha,hA,hhA,hxA,hzA⟩ := hq
    obtain ⟨d,hpaths⟩ := good_paths hA ha hhA
    rw [← nearest hx0 hm (hpaths _ hxA)]
    exact hpaths _ hzA
  · by_contra ht
    have hu := arc_exclusive hc hs h0 hn hz hy hz0 hy0 hzy ht
    have := arc_inj (card_le_one.mp hn _ he _ hu)
    omega

namespace Lone
variable (a : Lone h x y d S)
include a

lemma pos : 0 < d := a.value ▸ Nat.dist_pos_of_ne a.nx.symm

lemma further (hz : z ∈ S) (hn : z ≠ h) (hx : z ≠ x) (hy : z ≠ y) :
    ∃ r, d < r ∧ r ∣ Nat.dist h z ∧ path h r S y := by
  obtain ⟨A,ha,hA,hhA,hzA,hyA⟩ := (a.other z hz hn hx hy).2
  obtain ⟨r,hp⟩ := good_paths hA ha hhA
  obtain ⟨hr,v,hv,he⟩ := path_step (hp _ hzA) hn
  have hv0 : v ≠ h := by intro e;rw [e,Nat.dist_self] at he;omega
  have hd := (a.nearest v hv hv0).trans_eq he
  exact ⟨r,lt_of_le_of_ne hd (fun h ↦ a.fail (h.symm ▸ hp _ hyA)),path_divides (hp _ hzA),hp _ hyA⟩

lemma sole_nearest (hz : z ∈ S) (hy : z ≠ y) (hd : Nat.dist h z = d) : z=x := by
  have hp := a.pos
  have hn : z ≠ h := by intro e;rw [e,Nat.dist_self] at hd;omega
  by_contra hx
  obtain ⟨r,hr,hz',_⟩ := a.further hz hn hx hy
  exact hr.not_ge ((Nat.le_of_dvd (hd.symm ▸ hp) hz').trans_eq hd)

lemma normal (hz : z ∈ S) (hn : z ≠ h) (hy : z ≠ y) (hh : h ∈ S) :
    path h d S z := by
  by_cases hx : z=x
  · subst z
    rw [← a.value]
    exact path_one hh a.hx
  exact (a.other z hz hn hx hy).1

lemma side (hz : z ∈ S) (hn : z ≠ h) (hy : z ≠ y) :
    (x < h ∧ z < h) ∨ (h < x ∧ h < z) := by
  by_cases hx : z=x
  · omega
  have hd := a.pos
  have hu (w : ℕ) (hw : w ∈ S) (he : Nat.dist h w = d) : w=x :=
    a.sole_nearest hw (fun e ↦ a.fail (by rw [← he,e];exact path_one (by
      rcases (a.other z hz hn hx hy).1 with ⟨k,_,ht⟩|⟨k,_,ht⟩ <;> simpa using ht 0 (Nat.zero_le _)) a.hy)) he
  rcases (a.other z hz hn hx hy).1 with ⟨k,hk,hp⟩|⟨k,hk,hp⟩
  · have hb : 1 ≤ k := by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
    have ht := hp 1 hb
    have hl := Nat.mul_le_mul_left d hb
    rw [mul_one] at ht hl
    have := hu _ ht (by unfold Nat.dist; omega)
    omega
  · have hb : 1 ≤ k := by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
    have ht := hp 1 hb
    rw [mul_one] at ht
    have := hu _ ht (by unfold Nat.dist; omega)
    omega

end Lone
end Erdos272.Scale
