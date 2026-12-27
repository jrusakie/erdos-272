import Explora.ReservaEnunciado

/- Parts of the proof of lem:three:reserved (D. O'Keefe, three/links.tex): rows in progression through
   the root viewed as pairs of arms, and gaps left by the reserved deficient pairs. -/
namespace Erdos272.Reserva
open Finset Intervals Erdos272.Star Erdos272.Plano
open scoped Classical

variable {n h c k m d x y i j u : ℕ} {F G : Family} {S T : Row} {p : ℕ × ℕ}

/-! ### Rows of pitch `d` through the root -/

/-- Arms, in steps, of a row through `h`. -/
def arms (h d : ℕ) (T : Row) : ℕ × ℕ := ((h-first T)/d,(last T-h)/d)

lemma line_arms (hd : 0 < d) (hT : Stock.Line T d) (hh : h ∈ T) :
    first T + d*(arms h d T).1 = h ∧ last T = h+d*(arms h d T).2 ∧
      #T = (arms h d T).1+(arms h d T).2+1 ∧
      ∀ z, z ∈ T ↔ (∃ i ≤ (arms h d T).1, z+d*i = h) ∨ ∃ i ≤ (arms h d T).2, h+d*i = z := by
  obtain ⟨h3,a,ha⟩ := hT
  obtain ⟨l,hl,he⟩ := (ha _).mp hh
  have h0 : a ∈ T := (ha a).mpr ⟨0,by omega,by simp⟩
  have hf : first T = a := by
    obtain ⟨t,_,ht⟩ := (ha _).mp (first_mem ⟨a,h0⟩)
    have := (site_bounds h0).1
    omega
  obtain ⟨r,hr⟩ : ∃ r, l+r+1 = #T := ⟨#T-1-l,by omega⟩
  have hla : last T = h+d*r := by
    rw [Stock.line_last h3 ha,← he,Nat.add_assoc,← Nat.mul_add]
    congr 2; omega
  have h1 : (arms h d T).1 = l := by
    change (h-first T)/d = l
    rw [hf,← he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
  have h2 : (arms h d T).2 = r := by
    change (last T-h)/d = r
    rw [hla,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
  rw [h1,h2]
  refine ⟨by omega,hla,hr.symm,fun z ↦ ?_⟩
  rw [ha z]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases le_total j l with hu|hu
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
      exact Or.inl ⟨t,by omega,by rw [Nat.mul_add] at he; omega⟩
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
      exact Or.inr ⟨t,by omega,by rw [Nat.mul_add]; omega⟩
  · rintro (⟨i,hi,hz⟩|⟨i,hi,hz⟩)
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
      exact ⟨t,by omega,by rw [Nat.mul_add] at he; omega⟩
    · exact ⟨l+i,by omega,by rw [Nat.mul_add]; omega⟩

lemma arms_inj (hd : 0 < d) (hS : Stock.Line S d) (hT : Stock.Line T d) (h1 : h ∈ S) (h2 : h ∈ T)
    (he : arms h d S = arms h d T) : S = T := by
  ext z
  rw [(line_arms hd hS h1).2.2.2 z,(line_arms hd hT h2).2.2.2 z,he]

lemma mem_rooted : S ∈ rooted F h k ↔ S ∈ F ∧ h ∈ S ∧ k ≤ #S := mem_filter

lemma mem_lines : S ∈ Stock.lines G d ↔ S ∈ G ∧ Stock.Line S d := mem_filter

lemma arms_le (hT : T ∈ Stock.lines (rooted F h k) d) :
    (arms h d T).1 ≤ armL F h k d ∧ (arms h d T).2 ≤ armR F h k d :=
  ⟨le_sup (f:=fun S ↦ (h-first S)/d) hT,le_sup (f:=fun S ↦ (last S-h)/d) hT⟩

lemma reach_left (h0 : 0 < i) (hi : i ≤ armL F h k d) :
    ∃ T ∈ Stock.lines (rooted F h k) d, i ≤ (arms h d T).1 := (Finset.le_sup_iff h0).mp hi

lemma reach_right (h0 : 0 < j) (hj : j ≤ armR F h k d) :
    ∃ T ∈ Stock.lines (rooted F h k) d, j ≤ (arms h d T).2 := (Finset.le_sup_iff h0).mp hj

lemma lines_mono (hm : k ≤ m) : Stock.lines (rooted F h m) d ⊆ Stock.lines (rooted F h k) d :=
  filter_subset_filter _ fun _ hS ↦
    let ⟨h1,h2,h3⟩ := mem_rooted.mp hS
    mem_rooted.mpr ⟨h1,h2,hm.trans h3⟩

lemma line_good (hd : 0 < d) (hT : Stock.Line T d) : Good T := by
  obtain ⟨h3,a,ha⟩ := hT
  have he : T = Check.runs a d #T := by
    ext z
    simp only [ha,Check.runs,mem_image,mem_range]
  rw [he]
  exact Diagram.run_good a hd (by omega)

/-! ### A deficient pair fits in no row in progression through the root -/

lemma fault_alone (hf : IsArithInterSet n F) (hS : S ∈ F) (hT : T ∈ F) (hh : h ∈ S) (hh' : h ∈ T)
    (hg : Good T) (hp : (x,y) ∈ Scale.faults S h ∅) (hx : x ∈ T) (hy : y ∈ T) : False := by
  obtain ⟨he,_,hn⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,_⟩ := mem_edges.mp he
  by_cases hne : S = T
  · subst hne
    exact hn ⟨S,Subset.refl _,hg,hh,hx,hy⟩
  · exact hn ⟨S ∩ T,inter_subset_left,hf.2 hS hT hne,mem_inter.mpr ⟨hh,hh'⟩,mem_inter.mpr ⟨h1,hx⟩,
      mem_inter.mpr ⟨h2,hy⟩⟩

lemma good_three {a b e : ℕ} (hab : a < b) (he : a+e = 2*b) : Good ({a,b,e} : Row) := by
  have hr : ({a,b,e} : Row) = Check.runs a (b-a) 3 := by
    ext z
    simp only [Check.runs,mem_insert,mem_singleton,mem_image,mem_range]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨1,by omega,by omega⟩
      · exact ⟨2,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      interval_cases j <;> omega
  rw [hr]
  exact Diagram.run_good a (by omega) (by decide)

lemma fault_data (hp : (x,y) ∈ Scale.faults S h ∅) :
    x ∈ S ∧ y ∈ S ∧ x < y ∧ x ≠ h ∧ y ≠ h ∧ ¬ witnessed h S x y := by
  obtain ⟨he,⟨h1,h2,_⟩,hn⟩ := mem_filter.mp hp
  obtain ⟨h3,h4,h5⟩ := mem_edges.mp he
  exact ⟨h3,h4,h5,h1,h2,hn⟩

lemma fault_level (hh : h ∈ S) (hp : (x,y) ∈ Scale.faults S h ∅) : ¬ Level h (x,y) := by
  obtain ⟨hx,hy,hxy,hx0,hy0,hn⟩ := fault_data hp
  intro hl
  have key : ∀ A : Row, A = {h,x,y} → Good A → False := by
    rintro A rfl hg
    refine hn ⟨_,?_,hg,by simp,by simp,by simp⟩
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hh,hx,hy⟩
  rcases hl with hl|hl|hl
  · change h+y = 2*x at hl
    exact key {h,x,y} rfl (good_three (by omega) hl)
  · change x+y = 2*h at hl
    exact key {x,h,y} (by ext z; simp only [mem_insert,mem_singleton]; tauto) (good_three (by omega) hl)
  · change h+x = 2*y at hl
    exact key {x,y,h} (by ext z; simp only [mem_insert,mem_singleton]; tauto)
      (good_three (by omega) (by omega))

/-- A deficient pair with both sites in the grid of pitch `d` and between the arms `armL`, `armR` separates
    the root, extends to the right beyond every row that reaches the left arm, and leaves a gap. -/
lemma fault_gap (hf : IsArithInterSet n F) (hd : 0 < d) (hhc : h ≤ c) (hc : Spans F c)
    (hS : S ∈ F) (hh : h ∈ S) (hp : (x,y) ∈ Scale.faults S h ∅)
    (hdx : d ∣ Nat.dist h x) (hdy : d ∣ Nat.dist h y)
    (hw : Within h d (armL F h k d) (armR F h k d) (x,y)) :
    ∃ i j, x+d*i = h ∧ h+d*j = y ∧ i ≤ armL F h k d ∧ j ≤ armR F h k d ∧ steps (c-h) d ≤ j ∧
      4 ≤ 1+i+j ∧ ∀ T ∈ Stock.lines (rooted F h k) d, arms h d T ≠ (i,j) := by
  obtain ⟨hx,hy,hxy,hx0,hy0,hn⟩ := fault_data hp
  have hl := fault_level hh hp
  obtain ⟨hw1,hw2⟩ := hw
  change h ≤ x+d*armL F h k d at hw1
  change y ≤ h+d*armR F h k d at hw2
  have noL : ∀ T ∈ Stock.lines (rooted F h k) d, x ∈ T → y ∈ T → False := by
    intro T hT h1 h2
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    obtain ⟨h5,h6,_⟩ := mem_rooted.mp h3
    exact fault_alone hf hS h5 hh h6 (line_good hd h4) hp h1 h2
  obtain ⟨a,ha⟩ := hdx
  obtain ⟨b,hb⟩ := hdy
  have memL : ∀ T ∈ Stock.lines (rooted F h k) d, ∀ z t, z+d*t = h → t ≤ (arms h d T).1 → z ∈ T := by
    intro T hT z t hz ht
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    exact ((line_arms hd h4 (mem_rooted.mp h3).2.1).2.2.2 z).mpr (Or.inl ⟨t,ht,hz⟩)
  have memR : ∀ T ∈ Stock.lines (rooted F h k) d, ∀ z t, h+d*t = z → t ≤ (arms h d T).2 → z ∈ T := by
    intro T hT z t hz ht
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    exact ((line_arms hd h4 (mem_rooted.mp h3).2.1).2.2.2 z).mpr (Or.inr ⟨t,ht,hz⟩)
  have pos : ∀ t w : ℕ, 0 < w → w = d*t → 0 < t := by
    intro t w h1 h2
    rcases Nat.eq_zero_or_pos t with rfl|h3
    · omega
    · exact h3
  unfold Nat.dist at ha hb
  by_cases hyh : y < h
  · -- both on the left
    have hxa : x+d*a = h := by omega
    have hyb : y+d*b = h := by omega
    have hla : a ≤ armL F h k d := Nat.le_of_mul_le_mul_left (by omega : d*a ≤ d*_) hd
    have hba : b ≤ a := Nat.le_of_mul_le_mul_left (by omega : d*b ≤ d*a) hd
    obtain ⟨T,hT,hr⟩ := reach_left (pos a (h-x) (by omega) (by omega)) hla
    exact (noL T hT (memL T hT x a hxa hr) (memL T hT y b hyb (hba.trans hr))).elim
  by_cases hxh : h < x
  · have hxa : h+d*a = x := by omega
    have hyb : h+d*b = y := by omega
    have hlb : b ≤ armR F h k d := Nat.le_of_mul_le_mul_left (by omega : d*b ≤ d*_) hd
    have hab : a ≤ b := Nat.le_of_mul_le_mul_left (by omega : d*a ≤ d*b) hd
    obtain ⟨T,hT,hr⟩ := reach_right (pos b (y-h) (by omega) (by omega)) hlb
    exact (noL T hT (memR T hT x a hxa (hab.trans hr)) (memR T hT y b hyb hr)).elim
  have hxa : x+d*a = h := by omega
  have hyb : h+d*b = y := by omega
  have hla : a ≤ armL F h k d := Nat.le_of_mul_le_mul_left (by omega : d*a ≤ d*_) hd
  have hlb : b ≤ armR F h k d := Nat.le_of_mul_le_mul_left (by omega : d*b ≤ d*_) hd
  have ha0 := pos a (h-x) (by omega) (by omega)
  have hb0 := pos b (y-h) (by omega) (by omega)
  refine ⟨a,b,hxa,hyb,hla,hlb,?_,?_,?_⟩
  · obtain ⟨T,hT,hr⟩ := reach_left ha0 hla
    obtain ⟨h3,h4⟩ := mem_lines.mp hT
    obtain ⟨h5,h6,_⟩ := mem_rooted.mp h3
    have hlt : (arms h d T).2 < b := by
      by_contra! hu
      exact noL T hT (memL T hT x a hxa hr) (memR T hT y b hyb hu)
    have h7 := (hc T h5).2
    rw [(line_arms hd h4 h6).2.1] at h7
    unfold steps
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,Nat.mul_comm b d]
    have := Nat.mul_le_mul_left d hlt.le
    omega
  · by_contra! hu
    apply hl
    have h1 : a = 1 := by omega
    have h2 : b = 1 := by omega
    subst h1; subst h2
    right; left
    change x+y = 2*h
    omega
  · intro T hT he
    refine noL T hT (memL T hT x a hxa ?_) (memR T hT y b hyb ?_) <;> rw [he]

end Erdos272.Reserva
