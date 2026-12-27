import Solution.AnchorSum

namespace Erdos272.Forks
open Finset
open scoped Classical
variable {l r s t m k i j x v n y a : ℕ} {S : Row}

abbrev Slot := ℕ × ℕ × ℕ

def offers (l r i : ℕ) :=
  ({i} : Finset ℕ) ×ˢ (range (l/(i+1)+1) ×ˢ range (r/(i+1)+1))

def seats (l r t : ℕ) := (range t).biUnion (offers l r)

def scan (x v t : ℕ) (p : Slot) :=
  let step := v*(p.1+1)
  Check.runs (x-step*p.2.1) step (p.2.1+p.2.2+t/(p.1+1)+1)

def occupied (l r t s : ℕ) :=
  (seats l r t).filter fun p ↦ s+2 ≤ p.2.1+p.2.2+t/(p.1+1)+1

lemma seat_mem : (k,i,j) ∈ seats l r t ↔ k < t ∧ i ≤ l/(k+1) ∧ j ≤ r/(k+1) := by
  simp [seats,offers]

lemma seats_bound (l r t : ℕ) : #(seats l r t) ≤ quota l r t := by
  apply card_biUnion_le.trans
  simp [quota,offers,card_product]

def chain (l i : ℕ) : Slot := (0,min i l,i-l)

lemma chain_count (l w : ℕ) : #((range w).image (chain l)) = w := by
  rw [card_image_iff.mpr _,card_range]
  intro i _ j _ he
  simp only [chain,Prod.mk.injEq] at he
  omega

lemma quota_cost (l r : ℕ) (ht : 0 < t) (h3 : ¬ 3 ∣ t) (hs : s ≤ l+r+t-1) :
    #(occupied l r t s) ≤ (l+r+t-1).choose 2 + 3 ∧
    #(occupied l r t s) + s ≤ (l+r+t-1).choose 2 + 4 := by
  let V := (range (s+1-t)).image (chain l)
  have he : V ⊆ seats l r t \ occupied l r t s := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hi
    refine mem_sdiff.mpr ⟨seat_mem.mpr ?_,?_⟩
    · simp only [Nat.zero_add,Nat.div_one]
      omega
    · intro hu
      have hh := (mem_filter.mp hu).2
      simp only [chain,Nat.zero_add,Nat.div_one] at hh
      omega
  have hh : occupied l r t s ⊆ seats l r t := filter_subset _ _
  have hb := card_le_card he
  rw [card_sdiff_of_subset hh,show #V=s+1-t from chain_count _ _] at hb
  have := card_le_card hh
  have := seats_bound l r t
  have := quota_bound l r ht h3
  omega

lemma units (hv : 0 < v) (hm : 0 < m) (hi : v*m*i ≤ k) :
    i ≤ k/v/m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  apply (Nat.le_div_iff_mul_le hv).mpr
  rw [mul_comm _ v,mul_comm i]
  simpa only [mul_assoc] using hi

lemma slot_of_run (hv : 0 < v) (hm : 0 < m) (ht : 0 < t)
    (hxy : y=x+v*t) (hs : s+2 ≤ #S) (hu : S ⊆ Icc 1 n)
    (hx : x ∈ S) (hy : y ∈ S) (he : S = Check.runs a (v*m) #S) :
    S ∈ (occupied ((x-1)/v) ((n-y)/v) t s).image (scan x v t) := by
  have ha : a ∈ S := by
    rw [he]
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
  have hz : a+v*m*(#S-1) ∈ S := by
    apply (show Check.runs a (v*m) #S ⊆ S from he.ge)
    exact mem_image.mpr ⟨#S-1,mem_range.mpr (by omega),rfl⟩
  have he' : S ⊆ Check.runs a (v*m) #S := he.le
  obtain ⟨i,hi,hx'⟩ := mem_image.mp (he' hx)
  obtain ⟨j,hj,hy'⟩ := mem_image.mp (he' hy)
  have h1 := (mem_Icc.mp (hu ha)).1
  have h2 := (mem_Icc.mp (hu hz)).2
  have h3 := mem_range.mp hj
  have h4 : 0 < v*t := Nat.mul_pos hv ht
  have h5 : i < j := lt_of_not_ge (fun h ↦ by
    have := Nat.mul_le_mul_left (v*m) h
    omega)
  have ht' : m*(j-i)=t := Nat.eq_of_mul_eq_mul_left hv (by
    rw [← mul_assoc,Nat.mul_sub];omega)
  have hmt : m ≤ t := Nat.le_of_dvd ht ⟨_,ht'.symm⟩
  have heq : t/m=j-i := by rw [← ht',Nat.mul_div_cancel_left _ hm]
  let b := #S-1-j
  have hleft := units hv hm (show v*m*i ≤ x-1 by omega)
  have hright := units hv hm (show v*m*b ≤ n-y by
    unfold b
    rw [Nat.mul_sub]
    omega)
  have hlen : i+b+t/m+1=#S := by unfold b;omega
  refine mem_image.mpr ⟨(m-1,i,b),mem_filter.mpr ⟨seat_mem.mpr ?_,?_⟩,?_⟩
  · rw [Nat.sub_add_cancel hm]
    exact ⟨by omega,hleft,hright⟩
  · simp only [Nat.sub_add_cancel hm]
    omega
  · simp only [scan,Nat.sub_add_cancel hm,hlen,show x-v*m*i=a by omega]
    exact he.symm

end Erdos272.Forks

