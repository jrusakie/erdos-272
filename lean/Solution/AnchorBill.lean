import Solution.AnchorPower

namespace Erdos272.Forks
open Finset Scale Gaps Intervals Lanes
open scoped Classical

variable {F H : Family} {h d v t x y z n a e s : ℕ} {S T : Row}

lemma full_blocks (hh : h ∈ Icc 1 n) (he : 0 < e) :
    n/e ≤ #(aligned h e (outside n h)) + 1 := by
  let r := (h-1)%e
  have h1 := (mem_Icc.mp hh).1
  have hr : r < e := Nat.mod_lt _ he
  have heq : (r+1)%e=h%e := by
    have hu : r+1+e*((h-1)/e)=h := by
      have hj : r+e*((h-1)/e)=h-1 := Nat.mod_add_div _ _
      omega
    exact (Nat.add_mul_mod_self_left (r+1) e ((h-1)/e)).symm.trans (congrArg (· % e) hu)
  have hc : #(range (n/e)) ≤ #(aligned h e (Icc 1 n)) := by
    refine card_le_card_of_injOn (fun i ↦ r+1+e*i) ?_ ?_
    · intro i hi
      have hu := (Nat.mul_le_mul_left e (show i+1 ≤ n/e from mem_range.mp hi)).trans
        (Nat.mul_div_le n e)
      rw [mul_add,mul_one] at hu
      have hi' : r+1+e*i ∈ Icc 1 n := mem_Icc.mpr (by omega)
      exact mem_filter.mpr ⟨hi',by rw [Nat.add_mul_mod_self_left,heq]⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel hij)
  have hsub : aligned h e (Icc 1 n) ⊆ insert h (aligned h e (outside n h)) := by
    intro x hx
    by_cases hz : x=h
    · exact mem_insert.mpr (Or.inl hz)
    obtain ⟨h0,h1⟩ := mem_filter.mp hx
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hz,h0⟩,h1⟩)
  have hu := (hc.trans (card_le_card hsub)).trans (card_insert_le _ _)
  rw [card_range] at hu
  exact hu

structure Rail (n h x y v t : ℕ) (F H : Family) : Prop where
  ends : Anchors n h x y v t
  sub : H ⊆ Omits F h
  left : ∀ S ∈ H, x ∈ S
  right : ∀ S ∈ H, y ∈ S

def railSize (n h v : ℕ) := #(aligned h v (outside n h))

lemma Anchors.board (ha : Anchors n h x y v t) : h ∈ Icc 1 n := by
  obtain ⟨hl,hu,hr,hb⟩ := ha.edge
  exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma Anchors.column (ha : Anchors n h x y v t) :
    #(Gaps.column n v x) ≤ railSize n h v + 2 :=
  (column_size _ _ _).trans (Nat.add_le_add_right (full_blocks ha.board ha.pitch) 1)

lemma Rail.board (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hs : S ∈ H) : S ⊆ Icc 1 n := board_sub hf _ (omit_sub _ _ (hr.sub hs))

lemma Rail.nroot (hr : Rail n h x y v t F H) (hs : S ∈ H) : h ∉ S :=
  (mem_filter.mp (hr.sub hs)).2

lemma Rail.pure (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hs : S ∈ H) (hg : Good S) : S ⊆ column n v x :=
  hr.ends.inside (hr.left _ hs) (hr.right _ hs) (hr.nroot hs) hg (hr.board hf hs)

lemma Rail.joint (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hs : S ∈ H) (ht : T ∈ H) (hne : S ≠ T) : S ∩ T ⊆ column n v x :=
  hr.ends.inside (mem_inter.mpr ⟨hr.left _ hs,hr.left _ ht⟩)
    (mem_inter.mpr ⟨hr.right _ hs,hr.right _ ht⟩) (fun h ↦ hr.nroot hs (mem_inter.mp h).1)
    (hf.2 (omit_sub _ _ (hr.sub hs)) (omit_sub _ _ (hr.sub ht)) hne)
    (inter_subset_left.trans (hr.board hf hs))

lemma Rail.own (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hs : S ∈ H) (ht : T ∈ H) (hz : z ∉ column n v x) (h1 : z ∈ S) (h2 : z ∈ T) : S=T :=
  by_contra (fun he ↦ hz (hr.joint hf hs ht he (mem_inter.mpr ⟨h1,h2⟩)))

lemma Rail.price (hr : Rail n h x y v t F H) (hf : IsArithInterSet n F)
    (hne : (H.filter Good).Nonempty) (hsize : ∀ S ∈ H, Good S → s+2 ≤ #S) :
    #(H.filter Good) ≤ (railSize n h v).choose 2 + 3 ∧
    #(H.filter Good) + s ≤ (railSize n h v).choose 2 + 4 := by
  let l := (x-1)/v
  let r := (n-y)/v
  have ha := hr.ends
  have ht := ha.units
  have hv := ha.pitch
  have hsub : H.filter Good ⊆ (occupied l r t s).image (scan x v t) := by
    intro S hS
    obtain ⟨hS,hg⟩ := mem_filter.mp hS
    have hx := hr.left _ hS
    have hy := hr.right _ hS
    obtain ⟨a,m,hm,he⟩ := ha.split hx hy (hr.nroot hS) hg
    exact slot_of_run hv hm ht ha.span (hsize _ hS hg) (hr.board hf hS) hx hy he
  have hk : l+r+t ≤ n/v := by
    have := ha.span
    have := ha.edge
    have hl : v*l ≤ x-1 := Nat.mul_div_le _ _
    have hr' : v*r ≤ n-y := Nat.mul_div_le _ _
    apply (Nat.le_div_iff_mul_le hv).mpr
    rw [mul_comm,mul_add,mul_add]
    omega
  have h1 := (card_le_card hsub).trans card_image_le
  have hle : s ≤ l+r+t-1 := by
    obtain ⟨⟨k,i,j⟩,hp⟩ := card_pos.mp ((card_pos.mpr hne).trans_le h1)
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨_,hi,hj⟩ := seat_mem.mp hp
    change s+2 ≤ i+j+t/(k+1)+1 at hu
    have := Nat.div_le_self l (k+1)
    have := Nat.div_le_self r (k+1)
    have := Nat.div_le_self t (k+1)
    omega
  have h2 := quota_cost l r ht ha.reduced hle
  have h3 := full_blocks ha.board hv
  have h4 := Nat.choose_le_choose 2 (show l+r+t-1 ≤ railSize n h v by unfold railSize;omega)
  omega

lemma displaced_loss (hf : IsArithInterSet n F) (hm : Meets F)
    (hr : Rail n h x y v t F H) (hs : S ∈ H) (hc : S ⊆ column n v x) :
    #(longRows F h) + (railSize n h v).choose 2 ≤ (n-1).choose 2 + (n-1)/4 := by
  let D := edges (aligned h v (outside n h))
  have hs' : Across (longRows F h) h v := by
    intro R hR
    obtain ⟨z,hz⟩ := hm R (long_sub _ _ hR) S (omit_sub _ _ (hr.sub hs))
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    exact ⟨z,hz,fun he ↦ hr.ends.off ((mem_filter.mp (hc hz')).2.symm.trans he)⟩
  have he : ∀ p ∈ D, p ∈ edges (outside n h) ∧ blocked h v p := by
    rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj,hij⟩ := mem_edges.mp hp
    exact ⟨mem_edges.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1,hij⟩,
      (mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  have h1 := displaced_cost hr.ends.board hf hs' (D:=D) (fun _ hp ↦ (he _ hp).2)
  have h2 := exterior hr.ends.board hf (D:=D) (fun _ hp ↦ (he _ hp).1)
  have h3 : #D = (railSize n h v).choose 2 := edges_exact _
  omega

end Erdos272.Forks

