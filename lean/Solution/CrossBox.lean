import Solution.CrossRuns

namespace Erdos272.Cross
open Finset Scale Gaps Intervals Lanes Erdos272.Star Claims Forks
open scoped Classical
variable {F H : Family} {h n d x y m e D : ℕ} {S T : Row}

def box (n x y d : ℕ) := range ((x-1)/d+1) ×ˢ range ((n-y)/d+1)
def extend (x y d : ℕ) (p : Pair) :=
  Check.runs (x-d*p.1) d (p.1+p.2+(y-x)/d+1)

def cap (N D d : ℕ) := ((N-D)/d+2)^2/4

lemma Dual.boxSize (c : Dual n h x y F) (hd : 0 < d) :
    #(box n x y d) ≤ cap (n-1) (y-x) d := by
  have he := c.ends
  have hl := c.order
  have hu := term (x-1) (n-y) hd
  rw [show (x-1+(n-y))=n-1-(y-x) by omega] at hu
  rw [box,card_product,card_range,card_range,cap]
  omega

lemma Dual.in_box (c : Dual n h x y F) (hd : 0 < d) (hs : S ∈ rows F h d) :
    S ∈ (box n x y d).image (extend x y d) := by
  obtain ⟨hx,hy,h2,hu⟩ := c.touch hs
  obtain ⟨a,ha⟩ := (mem_filter.mp hs).2
  have he : S ⊆ Check.runs a d #S := ha.le
  have h1 := (mem_Icc.mp (hu (ha.ge (mem_image.mpr
    ⟨0,mem_range.mpr (by omega),by simp⟩) : a ∈ S))).1
  have hz : a+d*(#S-1) ∈ S :=
    ha.ge (mem_image.mpr ⟨#S-1,mem_range.mpr (by omega),rfl⟩)
  have h3 := (mem_Icc.mp (hu hz)).2
  obtain ⟨i,hi,hx'⟩ := mem_image.mp (he hx)
  obtain ⟨j,hj,hy'⟩ := mem_image.mp (he hy)
  have hj' := mem_range.mp hj
  let r := #S-1-j
  have h4 : i ≤ j := le_of_not_gt (fun hl ↦ by
    have := c.order
    have := Nat.mul_le_mul_left d hl.le
    omega)
  have heq : (y-x)/d = j-i := by
    rw [show y-x=d*(j-i) by rw [Nat.mul_sub];omega,Nat.mul_div_cancel_left _ hd]
  refine mem_image.mpr ⟨(i,r),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
  · change i < (x-1)/d + 1
    exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];omega))
  · change r < (n-y)/d + 1
    exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm];unfold r;rw [Nat.mul_sub];omega))
  · change Check.runs (x-d*i) d (i+r+(y-x)/d+1) = S
    rw [show i+r+(y-x)/d+1=#S by unfold r;omega,show x-d*i=a by omega]
    exact ha.symm

lemma Dual.shortest (c : Dual n h x y F) :
    ({x,y} : Row) ∈ (box n x y (y-x)).image (extend x y (y-x)) := by
  have hl := c.order
  refine mem_image.mpr ⟨(0,0),by simp [box],?_⟩
  change Check.runs (x-(y-x)*0) (y-x) (0+0+(y-x)/(y-x)+1) = _
  rw [Nat.div_self (by omega),Nat.mul_zero,Nat.sub_zero]
  change Check.runs x (y-x) 2 = _
  rw [Check.runs,show range 2 = ({0,1} : Row) by decide,image_insert,image_singleton]
  simp [Nat.add_sub_of_le hl.le]

lemma Dual.per_step (c : Dual n h x y F) (hd : 0 < d) :
    #(rows F h d) ≤ cap (n-1) (y-x) d :=
  (card_le_card (fun _ hs ↦ c.in_box hd hs)).trans (card_image_le.trans (c.boxSize hd))

end Erdos272.Cross
