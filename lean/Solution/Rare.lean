import Solution.SingleFault
namespace Erdos272.Scale
open Finset Intervals Erdos272.Star Stock
open scoped Classical
variable {F H : Family} {n a b h x y z u d i j c e : ℕ} {S T : Row} {p : Pair} {D : Finset Pair}

def bucket (n h d : ℕ) :=
  (({h-d,h+d} : Row) ×ˢ aligned h d (Icc 1 n)).image fun p ↦ arc p.1 p.2

lemma bucket_cover (hh : h ∈ Icc 1 n) (hx : x ∈ outside n h) (hy : y ∈ outside n h)
    (hd : Nat.dist h x ∣ Nat.dist h y) :
    arc x y ∈ (range n).biUnion (fun i ↦ bucket n h (i+1)) := by
  let d := Nat.dist h x
  have hx0 := (mem_erase.mp hx).1
  have hx1 := mem_Icc.mp (outside_sub n h hx)
  have hh1 := mem_Icc.mp hh
  have h1 : 0 < d := by unfold d Nat.dist; omega
  have h2 : d ≤ n := by unfold d Nat.dist; omega
  have h3 : x ∈ ({h-d,h+d} : Row) := by
    simp only [mem_insert,mem_singleton,d,Nat.dist]
    omega
  have h4 : y ∈ aligned h d (Icc 1 n) := mem_filter.mpr ⟨outside_sub n h hy,residue_iff.mpr hd⟩
  refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel h1]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h3,h4⟩,rfl⟩

lemma bucket_size (n h : ℕ) (hd : 0 < d) : #(bucket n h d) ≤ 2*(n/d+2) := by
  have hu := aligned_upper 1 n h hd
  have h1 : #(aligned h d (Icc 1 n))-2 ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.mul_sub]
    omega
  have h2 : #({h-d,h+d} : Row) ≤ 2 := (card_insert_le _ _).trans (by simp)
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul h2 (by omega)

theorem rare_count (hh : h ∈ Icc 1 n) : #(rare n h) ≤ 4*allowance n := by
  have hs : rare n h ⊆ (range n).biUnion (fun i ↦ bucket n h (i+1)) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨he,hc⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hxy⟩ := mem_edges.mp he
    rw [← arc_eq hxy.le]
    rcases hc with h1|h1
    · exact bucket_cover hh hx hy h1
    · rw [arc_comm]
      exact bucket_cover hh hy hx h1
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s:=range n) (fun i _ ↦ bucket_size n h (Nat.succ_pos i))).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,allowance,Gaps.harmonic]
  simp only [Nat.succ_eq_add_one]
  omega

lemma length_three_dist (hl : Line S d) (hc : #S=3) (hh : h ∈ S) (hx : x ∈ S) (hne : x ≠ h) :
    Nat.dist h x = d ∨ Nat.dist h x = 2*d := by
  obtain ⟨_,a,he⟩ := hl
  obtain ⟨i,hi,hi'⟩ := (he _).mp hh
  obtain ⟨j,hj,hj'⟩ := (he _).mp hx
  rw [hc] at hi hj
  unfold Nat.dist
  interval_cases i <;> interval_cases j <;> simp only [mul_zero,mul_one,mul_two] at hi' hj' <;> omega

lemma triple_rare (hp : (x,y) ∈ actual n h F) (hg : Good ({h,x,y} : Row)) :
    (x,y) ∈ rare n h := by
  have hc := (actual_row hp).2
  obtain ⟨d,_,hl⟩ := line_exists hc.ge hg
  have he := (mem_filter.mp hp).1
  obtain ⟨hx,hy,_⟩ := mem_edges.mp he
  have h1 := length_three_dist hl hc (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self x {y})) (mem_erase.mp hx).1
  have h2 := length_three_dist hl hc (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) (mem_erase.mp hy).1
  refine mem_filter.mpr ⟨he,?_⟩
  change Nat.dist h x ∣ Nat.dist h y ∨ Nat.dist h y ∣ Nat.dist h x
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1,h2]

lemma shadow_rare (hf : IsArithInterSet n F) (hs : S ∈ longRows F h) (hl : 4 ≤ #S)
    (hp : p ∈ edges S) (ht : p ∈ actual n h F) : p ∈ rare n h := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy,_⟩ := mem_edges.mp hp
  have hh := long_center _ _ _ hs
  obtain ⟨ht',he⟩ := actual_row ht
  have hne : ({h,x,y} : Row) ≠ S := by intro he';rw [he'] at he;omega
  have hg := hf.2 (long_sub _ _ ht') (long_sub _ _ hs) hne
  have hsub : ({h,x,y} : Row) ⊆ S := insert_subset hh (insert_subset hx (singleton_subset_iff.mpr hy))
  change Good (({h,x,y} : Row) ∩ S) at hg
  rw [inter_eq_left.mpr hsub] at hg
  exact triple_rare ht hg

end Erdos272.Scale
