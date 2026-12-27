import Explora.PlanoOcupa
import Explora.PlanoVeinte
import Explora.PlanoTestigos

/- Statements shared by several parts of the proof, with their tables. They are `def … : Prop` or fields
   of a structure, not theorems: whoever uses them receives them as hypotheses, and they are proved
   separately or remain premises. The statements and the tables are due to D. O'Keefe (the article); their
   formulation in Lean is ours. What is proved in this module are the linking consequences. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star
open scoped Classical

variable {F G C P K : Family} {n m b u h x y k p U t : ℕ} {S T A : Row}

/-! ### Budget of triples: `D₃(n) = C(n,3) - ⌊(n-1)²/4⌋` -/

lemma steps_sum (N j : ℕ) (h : 2*j ≤ N) : ∑ i ∈ range j, (N+1-2*(i+1)) = j*(N-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih (by omega)]
    obtain ⟨r,rfl⟩ : ∃ r, N = 2*(j+1)+r := ⟨N-2*(j+1),by omega⟩
    rw [show 2*(j+1)+r-j = j+2+r by omega,show 2*(j+1)+r+1-2*(j+1) = r+1 by omega,
      show 2*(j+1)+r-(j+1) = j+1+r by omega]
    ring

lemma half_square (N : ℕ) : N/2*(N-N/2) = N^2/4 := by
  rcases Nat.even_or_odd N with ⟨k,hk⟩|⟨k,hk⟩
  · subst hk
    rw [show (k+k)/2 = k by omega,show k+k-k = k by omega,show (k+k)^2 = k*k*4 by ring]
    exact (Nat.mul_div_cancel _ (by decide)).symm
  · subst hk
    rw [show (2*k+1)/2 = k by omega,show 2*k+1-k = k+1 by omega,
      show (2*k+1)^2 = 1+4*(k*(k+1)) by ring]
    omega

lemma run_size (a : ℕ) {d : ℕ} (hd : 0 < d) : #(Check.runs a d 3) = 3 := by
  unfold Check.runs
  rw [card_image_of_injective _ (fun i j h ↦ Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)),
    card_range]

/-- The crooked triples of the board number at most `D₃(n)` (in fact, exactly). -/
theorem bad_le (n : ℕ) : #(badTriples n) ≤ badCount n := by
  let I := (range ((n-1)/2)).sigma fun i ↦ range (n-2*(i+1))
  let f : (_ : ℕ) × ℕ → Row := fun p ↦ Check.runs (p.2+1) (p.1+1) 3
  let Q := ((Icc 1 n).powersetCard 3).filter Good
  have hmem : ∀ (a d j : ℕ), j < 3 → a+d*j ∈ Check.runs a d 3 :=
    fun a d j hj ↦ mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
  have h1 : ∀ p ∈ I, f p ∈ Q := by
    rintro ⟨i,a⟩ hp
    obtain ⟨hi,ha⟩ := mem_sigma.mp hp
    simp only [mem_range] at hi ha
    change Check.runs (a+1) (i+1) 3 ∈ Q
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,run_size (a+1) (Nat.succ_pos i)⟩,
      Diagram.run_good _ (Nat.succ_pos i) (by decide)⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hj := mem_range.mp hj
    rw [mem_Icc]
    interval_cases j <;> omega
  have h2 : Set.InjOn f I := by
    rintro ⟨i,a⟩ _ ⟨j,c⟩ _ he
    change Check.runs (a+1) (i+1) 3 = Check.runs (c+1) (j+1) 3 at he
    have e1 : a = c := by
      obtain ⟨r,_,h⟩ := mem_image.mp (he ▸ hmem (a+1) (i+1) 0 (by decide))
      obtain ⟨s,_,h'⟩ := mem_image.mp (he.symm ▸ hmem (c+1) (j+1) 0 (by decide))
      rw [Nat.mul_zero] at h h'
      omega
    subst e1
    have e2 : ∀ d e : ℕ, Check.runs (a+1) (d+1) 3 = Check.runs (a+1) (e+1) 3 → e ≤ d := by
      intro d e h
      obtain ⟨r,_,h⟩ := mem_image.mp (h ▸ hmem (a+1) (d+1) 1 (by decide))
      rcases r with _|r
      · omega
      · have : e+1 ≤ (e+1)*(r+1) := Nat.le_mul_of_pos_right (e+1) (Nat.succ_pos r)
        omega
    have e3 : i = j := le_antisymm (e2 j i he.symm) (e2 i j he)
    subst e3
    rfl
  have h3 : #I = (n-1)^2/4 := by
    rw [card_sigma]
    simp only [card_range]
    rcases n with _|N
    · rfl
    · rw [Nat.add_sub_cancel,steps_sum N _ (by omega),half_square]
  have h4 := card_le_card_of_injOn f h1 h2
  have h5 : #Q + #(badTriples n) = n.choose 3 := by
    have := card_filter_add_card_filter_not (s:=(Icc 1 n).powersetCard 3) Good
    rw [card_powersetCard,Nat.card_Icc,Nat.add_sub_cancel] at this
    exact this
  unfold badCount
  omega

/-! ### Deletions preserving sites, and the bounds on up to 39 sites -/

/-- `δ_A(S)`: the least number of sites to delete from `S` to leave a progression that keeps `A`. -/
noncomputable def farKeep (S A : Row) : ℕ := sInf {j | ∃ P ⊆ S, A ⊆ P ∧ Good P ∧ #(S \ P) ≤ j}

/-- By how much the union of the intervals through `x<y` overhangs `[x,y]` (the `v` of lem:support). -/
noncomputable def overhang (P : Family) (x y : ℕ) : ℕ := #(P.biUnion id) - (y-x+1)

/-- lem:support with `q = 1`. The collection of intervals cannot be empty. -/
def SoporteUno : Prop := ∀ (n x y : ℕ) (C P : Family), x < y → IsArithInterSet n (C ∪ P) →
  (∀ S ∈ C ∪ P, x ∈ S ∧ y ∈ S) → (∀ S ∈ C, ¬ Good S) → (∀ S ∈ P, Ordinary S) → P.Nonempty →
  #C + 2 + overhang P x y ≤ #((C ∪ P).biUnion id)

/-- lem:local39, the four bounds with `q = 2`. Genuine rows contribute zero. -/
structure Local39 : Prop where
  par : ∀ n x y C, n ≤ 39 → x ≠ y → IsArithInterSet n C → C.Nonempty →
    (∀ S ∈ C, x ∈ S ∧ y ∈ S) → ∑ S ∈ C, min 2 (farKeep S {x,y}) + 1 ≤ #(C.biUnion id)
  tramo : ∀ n A C, n ≤ 39 → IsArithInterSet n C → C.Nonempty → 3 ≤ #A → Good A →
    (∀ S ∈ C, A ⊆ S) → ∑ S ∈ C, min 2 (farKeep S A) + #A ≤ #(C.biUnion id)
  sitios : ∀ n A C, n ≤ 39 → IsArithInterSet n C → 3 ≤ #A → (∀ S ∈ C, A ⊆ S) →
    ∑ S ∈ C, min 2 (far S) ≤ max 2 (#(C.biUnion id) - #A)
  soporte : ∀ n x y C P, n ≤ 39 → x < y → IsArithInterSet n (C ∪ P) →
    (∀ S ∈ C ∪ P, x ∈ S ∧ y ∈ S) → (∀ S ∈ P, Ordinary S) → P.Nonempty →
    ∑ S ∈ C, min 2 (farKeep S {x,y}) + 2 + overhang P x y ≤ #((C ∪ P).biUnion id)

/-! ### Premiums on the deficient pairs at a root -/

/-- Table of premiums. `(a,b,v)` gives `v` to each pair `{h+da, h+db}` with `d` a nonzero integer. It is
    a list, not a set: repeated entries add up. -/
abbrev Primas := List (ℤ × ℤ × ℕ)

/-- The pair `p` is a signed multiple of `{a,b}` as seen from the root. -/
def Multiple (h : ℕ) (a b : ℤ) (p : ℕ × ℕ) : Prop := ∃ d : ℤ, d ≠ 0 ∧
  (((p.1 : ℤ) = h+d*a ∧ (p.2 : ℤ) = h+d*b) ∨ ((p.1 : ℤ) = h+d*b ∧ (p.2 : ℤ) = h+d*a))

noncomputable def premium (T : Primas) (h : ℕ) (p : ℕ × ℕ) : ℕ :=
  (T.map fun e ↦ if Multiple h e.1 e.2.1 p then e.2.2 else 0).sum

/-- Weight of a row at the root `h`: one unit per deficient pair, plus the premiums. -/
noncomputable def rootWeight (T : Primas) (h : ℕ) (S : Row) : ℕ :=
  ∑ p ∈ Scale.faults S h ∅, (1 + premium T h p)

/-- Maximum excess over the number of pairs: `Γ_k(n)` and `E_k`. -/
def excess (T : Primas) (n : ℕ) : ℕ := (T.map fun e ↦ e.2.2*((n-1)/e.2.1.toNat)).sum

/-- Tables of lem:five:tariff and lem:six:root. -/
def T5 : Primas := [(-2,3,1),(-1,4,1),(1,4,1),(1,6,2),(3,4,1)]
def T7 : Primas := [(-2,3,1),(-1,4,3),(-1,9,1),(1,6,4),(3,8,1),(3,10,2),(4,9,1),(7,12,1)]
def T6 : Primas := T7 ++ [(-2,3,1),(2,9,1)]
def T7p : Primas := T7 ++ [(-2,5,1),(5,8,1),(7,12,1)]
def T8 : Primas := [(-2,3,1),(-2,5,1),(-1,4,2),(-1,6,1),(1,6,2),(1,14,1),(2,9,1),(3,8,2),
  (3,10,2),(4,15,1),(5,8,1),(5,12,2)]
def T9 : Primas := [(-3,4,2),(-2,5,3),(-1,4,1),(-1,6,2),(1,6,2),(1,8,3),(1,9,1),(1,12,2),
  (3,10,4),(4,9,1),(5,12,2),(7,18,1),(9,14,1)]
/-- Optional unit of lem:five:tariff. -/
def X5 : Primas := [(-2,3,1),(1,6,1),(3,8,1),(3,10,1),(7,12,1)]

/-- Tables of lem:rates. They are different: they guarantee only `d_k`, but for every `n`. -/
def R5 : Primas := [(-2,3,1),(-1,4,1),(1,4,1),(1,6,2),(3,4,1)]
def R6 : Primas := [(-2,3,1),(-1,4,1),(1,6,2)]
def R7 : Primas := [(-1,4,1),(-2,5,1),(1,6,2),(1,8,1),(1,10,1),(1,12,1)]
def R8 : Primas := [(-1,4,2),(-2,5,1),(-2,3,1),(1,6,3),(1,8,2),(1,9,1),(1,10,2),(1,12,2)]
def R9 : Primas := [(-3,4,2),(-2,7,2),(1,6,4),(1,8,2),(1,9,1),(1,10,3),(1,12,3),(1,14,1),(1,18,1)]

/-- Every crooked row of size `≥ k` weighs at least `d` at each root. -/
def Tasa (k d : ℕ) (T : Primas) : Prop :=
  ∀ (S : Row) (h : ℕ), h ∈ S → k ≤ #S → ¬ Good S → d ≤ rootWeight T h S

/-- lem:rates, for every `n`. -/
structure Tasas : Prop where
  cinco : Tasa 5 3 R5
  seis : Tasa 6 3 R6
  siete : Tasa 7 4 R7
  ocho : Tasa 8 5 R8
  nueve : Tasa 9 6 R9

/-- lem:six:root, with its restriction on the board. It also holds for genuine rows (`far = 0`). -/
def Raiz (N k : ℕ) (T : Primas) : Prop := ∀ S ⊆ Icc 1 N, ∀ h ∈ S, k ≤ #S →
  (k-3)*min 2 (far S) ≤ rootWeight T h S
def RaizFuerte (N k : ℕ) (T : Primas) : Prop := ∀ S ⊆ Icc 1 N, ∀ h ∈ S, k ≤ #S → ¬ Good S →
  2+(k-4)*min 2 (far S) ≤ rootWeight T h S

structure Raices : Prop where
  /-- lem:five:tariff, for every `n`. -/
  cinco : ∀ (S : Row) (h : ℕ), h ∈ S → 5 ≤ #S → ¬ Good S → 2+min 2 (far S) ≤ rootWeight T5 h S
  /-- The optional charge: four, except for size exactly five with four sites in progression through
      the root, where it is three. -/
  cinco_mas : ∀ (S : Row) (h : ℕ), h ∈ S → 5 ≤ #S → ¬ Good S →
    3 ≤ rootWeight (T5 ++ X5) h S ∧
    ((#S = 5 → ∀ A ⊆ S, h ∈ A → #A = 4 → ¬ Good A) → 4 ≤ rootWeight (T5 ++ X5) h S)
  seis : Raiz 200 6 T6
  siete : Raiz 200 7 T7
  ocho : Raiz 200 8 T8
  nueve : Raiz 240 9 T9
  seis_fuerte : RaizFuerte 200 6 T6
  siete_fuerte : RaizFuerte 200 7 T7p

/-- lem:double, count: `Z` consists of the exterior pairs that may still be deficient. -/
def Doble : Prop := ∀ (n h : ℕ) (C : Family) (Z : Finset (ℕ × ℕ)), h ∈ Icc 1 n →
  IsArithInterSet n C → Centered C h → (∀ S ∈ C, 4 ≤ #S ∧ ¬ Good S) →
  (∀ S ∈ C, Scale.faults S h ∅ ⊆ Z) →
  2*#C ≤ #Z + (h-1)/4 + (n-h)/4 + 2*(min (h-1) (n-h)/2)

/-- lem:enclosure, first part. `A` consists of intervals present in the family and `D` of pairs to the
    right of the root whose open gap contains one of them. Each crooked row through `h` with a deficient
    pair in `D` either has two deficient pairs outside `D`, or is assigned an absent interval with endpoints
    in `D`, distinct rows receiving distinct intervals. -/
def Encierro : Prop := ∀ (n h : ℕ) (F C A : Family) (D : Finset (ℕ × ℕ)), IsArithInterSet n F →
  Meets F → C ⊆ F → A ⊆ F → (∀ S ∈ C, h ∈ S ∧ ¬ Good S) → (∀ S ∈ A, Ordinary S) →
  (∀ p ∈ D, h < p.1 ∧ p.1 < p.2 ∧ ∃ S ∈ A, S ⊆ Ioo p.1 p.2) →
  ∃ E ⊆ C, ∃ f : Row → ℕ × ℕ, Set.InjOn f E ∧
    (∀ S ∈ E, f S ∈ Scale.faults S h ∅ ∩ D ∧ Icc (f S).1 (f S).2 ∉ F) ∧
    ∀ S ∈ C \ E, (Scale.faults S h ∅ ∩ D).Nonempty → 2 ≤ #(Scale.faults S h ∅ \ D)

/-! ### Tariff of intrinsic triples -/

/-- Rows of prop:four:tariff; the last one holds for every size `≥ 31`. -/
def tarifaFila : ℕ → List ℕ
  | 0 | 1 | 2 | 3 => []
  | 4 => [2,4]
  | 5 => [4,7,10]
  | 6 => [6,11,14,20]
  | 7 => [11,14,21,26,35]
  | 8 => [14,24,31,32,44]
  | 9 => [19,30,44,48,52]
  | 10 => [22,44,50,64,64]
  | 11 => [31,46,72,87,90]
  | 12 => [34,70,78,108,120]
  | 13 => [45,72,114,114,157]
  | 14 => [50,96,120,154,177]
  | 15 => [57,106,160,172,219]
  | 16 => [64,128,170,228,230]
  | 17 => [79,132,212,238,292]
  | 18 => [84,174,216,302,316]
  | 19 => [101,174,278,306,399]
  | 20 => [108,212,282,392,408]
  | 21 => [119,224,348,398,515]
  | 22 => [128,258,358,490,524]
  | 23 => [149,262,420,500,555]
  | 24 => [156,316,426,594,620]
  | 25 => [175,322,510,598,737]
  | 26 => [186,366,514,716,737]
  | 27 => [203,382,596,714,737]
  | 28 => [214,432,606,749,749]
  | 29 => [241,434,700,810,810]
  | 30 => [248,510,698,755,755]
  | _ => [175,322,510,598,737]

/-- `t(a,j)`, with `0` where the table says nothing. It is not monotone in `a`. -/
def tarifa (a j : ℕ) : ℕ := (tarifaFila a).getD (j-1) 0

/-- prop:four:tariff. -/
def Tarifa : Prop := ∀ (S : Row) (j : ℕ), ¬ Good S → 1 ≤ j → j ≤ far S → tarifa #S j ≤ price S

/-! ### Long omitters -/

/-- lem:bridge, column `B(n)`. -/
def bridgeB (n : ℕ) : ℕ :=
  if n ≤ 24 then 9 else if n ≤ 30 then 10 else if n ≤ 60 then 14 else if n ≤ 70 then 15
  else if n ≤ 129 then 16 else if n ≤ 140 then 17 else if n ≤ 151 then 18 else if n ≤ 249 then 28
  else 30

/-- lem:bridge, column `B(n)-N`. -/
def bridgeN (n : ℕ) : ℕ :=
  if n ≤ 24 then 9 else if n ≤ 30 then 10 else if n ≤ 54 then 14 else if n ≤ 64 then 15
  else if n ≤ 74 then 16 else if n ≤ 79 then 17 else if n ≤ 151 then 18 else if n ≤ 249 then 28
  else 30

def Puentes : Prop := ∀ n, 21 ≤ n → n ≤ 299 → Puente n (bridgeB n) 0 ∧ Puente n (bridgeN n) (n-1)

/-- lem:star at order `n`: minimum size four is not required. -/
def Estrella (n t : ℕ) : Prop := ∀ (F : Family) (h : ℕ), IsArithInterSet n F → h ∈ Icc 1 n →
  (Omits F h).Nonempty → (∀ S ∈ Omits F h, t ≤ #S) → #F ≤ erdos_272.answer n

/-- Ranges of lem:star: `(last n, threshold)`. It is not monotone. -/
def starTable : List (ℕ × ℕ) := [(32,21),(33,20),(38,21),(40,22),(41,23),(44,22),(47,23),(48,21),
  (50,24),(51,21),(52,19),(54,18),(60,19),(66,20),(72,21),(79,22),(85,23),(93,24),(102,25),
  (108,26),(115,27),(123,28),(130,29),(138,30),(144,31),(152,32),(160,33),(168,34),(176,35),
  (184,36),(192,37),(200,38),(208,39),(216,40),(225,41),(234,42),(239,43)]

def starMin (n : ℕ) : ℕ :=
  if n ≤ 31 then (2*n+2)/3
  else if n ≤ 239 then ((starTable.find? fun e ↦ n ≤ e.1).map Prod.snd).getD 0
  else (7*(n-1)+49)/50

def Estrellas : Prop := ∀ n, 21 ≤ n → n ≤ 299 → Estrella n (starMin n)

lemma Strict.omits (h : Strict n F) (hn : 1 ≤ n) (hx : x ∈ Icc 1 n) : (Omits F x).Nonempty := by
  obtain ⟨S,hS,_⟩ := h.omitter hn hx
  exact ⟨S,hS⟩

/-- If every strict family with only long omitters of some site is impossible, `s` is smaller. -/
lemma Strict.ss_small (hs : Strict n F) (hn : 1 ≤ n)
    (hu : ∀ x ∈ Icc 1 n, (∀ S ∈ Omits F x, t ≤ #S) → #F ≤ erdos_272.answer n) : ss n F < t := by
  by_contra! hc
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · exact hs.lt.not_ge (hu 1 (mem_Icc.mpr ⟨le_refl 1,hn⟩) fun _ _ ↦ Nat.zero_le _)
  obtain ⟨x,hx,h1⟩ := hs.site hn (show t-1 < ss n F by omega)
  refine hs.lt.not_ge (hu x hx fun S hS ↦ ?_)
  obtain ⟨h2,h3⟩ := mem_filter.mp hS
  by_contra! h4
  exact h3 (h1 S h2 (by omega))

theorem Puente.ss_lt (hp : Puente n t 0) (hs : Strict n F) (hn : 1 ≤ n)
    (h4 : ∀ S ∈ F, 4 ≤ #S) : ss n F < t :=
  hs.ss_small hn fun x hx h ↦ hp F x hs.legal h4 hx (hs.omits hn hx) h

theorem Estrella.ss_lt (hp : Estrella n t) (hs : Strict n F) (hn : 1 ≤ n) : ss n F < t :=
  hs.ss_small hn fun x hx h ↦ hp F x hs.legal hx (hs.omits hn hx) h

/-- Cut-off for three:broad: if the triples share two sites, the column `B(n)-N` of the bridge is
    applied to the family without its triples, of which there are at most `n-2`. -/
theorem Puente.ancho_lt (hp : Puente n t (n-1)) (hs : Strict n F) (hn : 1 ≤ n)
    (h3 : ∀ S ∈ F, 3 ≤ #S) (h2 : 2 ≤ #(Common n F 3)) : ss n F < t := by
  refine hs.ss_small hn fun x hx h ↦ ?_
  let H := F.filter fun S ↦ #S ≠ 3
  have hH : H ⊆ F := filter_subset _ _
  have hl := legal_sub hs.legal hH
  have h4 : ∀ S ∈ H, 4 ≤ #S := by
    intro S hS
    obtain ⟨h5,h6⟩ := mem_filter.mp hS
    have := h3 S h5
    omega
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp h2
  obtain ⟨hy1,hy2⟩ := mem_common.mp hy
  obtain ⟨hz1,hz2⟩ := mem_common.mp hz
  have ht : #(ofSize F 3) ≤ n-2 := triples_pair hs.legal hne hy1 hz1 fun S hS ↦ by
    obtain ⟨h5,h6⟩ := mem_ofSize.mp hS
    exact ⟨hy2 S h5 h6.le,hz2 S h5 h6.le⟩
  have hc : #(ofSize F 3) + #H = #F :=
    card_filter_add_card_filter_not (s:=F) (fun S : Row ↦ #S = 3)
  have h2n : 2 ≤ n := by
    have := card_le_card (show Common n F 3 ⊆ Icc 1 n from filter_subset _ _)
    rw [Nat.card_Icc] at this
    omega
  rcases (Omits H x).eq_empty_or_nonempty with h0|h0
  · have := centered_long hx hl (fun S hS ↦ by
      by_contra hu
      exact notMem_empty S (h0 ▸ mem_filter.mpr ⟨hS,hu⟩)) (fun S hS ↦ (by decide : 3 ≤ 4).trans (h4 S hS))
    omega
  · have := hp H x hl h4 hx h0 fun S hS ↦ by
      obtain ⟨h5,h6⟩ := mem_filter.mp hS
      exact h S (mem_filter.mpr ⟨hH h5,h6⟩)
    omega

/-! ### Occupancy certificates -/

/-- **Output form of an occupancy certificate**: in every legal family, the sum of
    `max (price, f_w)` is at most `T`. This is the strongest inequality given by `occupancy`, and it yields
    the applications with unpriced rows, which still pay their triples. -/
def Tope (n : ℕ) (w pr : Row → ℕ) (T : ℕ) : Prop := ∀ F : Family, IsArithInterSet n F →
  ∑ S ∈ F, max (pr S) (load w S) ≤ T

/-- Constant price `p` on a class of rows and zero outside it. -/
noncomputable def flat (p : ℕ) (R : Row → Prop) (S : Row) : ℕ := if R S then p else 0

/-- Progressions of the board with four or more sites. -/
noncomputable def longHulls (n : ℕ) : Family :=
  (Icc 1 n).powerset.filter fun H ↦ 4 ≤ #H ∧ Good H

/-- What a certificate with weights one and constant price checks: the gain of the cheap rows
    of the class `R` is at most `U` plus the load of the hulls that they occupy themselves. -/
def Ocupado (n p U : ℕ) (R : Row → Prop) : Prop := ∀ K : Family, IsArithInterSet n K →
  (∀ S ∈ K, R S ∧ price S < p) →
  ∑ S ∈ K, (p-price S) ≤ U + ∑ H ∈ (longHulls n).filter (Active K), hullLoad n (fun _ ↦ 1) H

/-- From the certificate to families. -/
theorem Ocupado.tope {R : Row → Prop} (ho : Ocupado n p U R) :
    Tope n (fun _ ↦ 1) (flat p R) (badCount n + U) := by
  intro F hf
  let K := F.filter fun S ↦ R S ∧ price S < p
  have hK : K ⊆ F := filter_subset _ _
  have h1 := ho K (legal_sub hf hK) (fun S hS ↦ (mem_filter.mp hS).2)
  have h2 := occupancy hf (fun _ ↦ 1) (longHulls n)
  have h3 : ∑ H ∈ (longHulls n).filter (Active K), hullLoad n (fun _ ↦ 1) H ≤
      ∑ H ∈ (longHulls n).filter (Active F), hullLoad n (fun _ ↦ 1) H := by
    apply sum_le_sum_of_subset
    intro H hH
    obtain ⟨h4,S,hS,h5⟩ := mem_filter.mp hH
    exact mem_filter.mpr ⟨h4,S,hK hS,h5⟩
  have h4 : ∑ S ∈ F, max (flat p R S) (load (fun _ ↦ 1) S) =
      ∑ S ∈ F, price S + ∑ S ∈ K, (p-price S) := by
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [load_one]
    unfold flat
    by_cases h5 : R S
    · by_cases h6 : price S < p
      · rw [ite_eq_left h5,ite_eq_left ⟨h5,h6⟩]; omega
      · rw [ite_eq_left h5,ite_eq_right (fun h ↦ h6 h.2)]; omega
    · rw [ite_eq_right h5,ite_eq_right (fun h ↦ h5 h.1)]; omega
  have h5 := bad_le n
  simp only [load_one,sum_const,smul_eq_mul,Nat.mul_one] at h2
  omega

/-- Application: price `p` on `G`; the other rows pay their intrinsic triples. -/
theorem Tope.use {R : Row → Prop} {T : ℕ} (ht : Tope n (fun _ ↦ 1) (flat p R) T)
    (hf : IsArithInterSet n F) (hG : G ⊆ F) (hR : ∀ S ∈ G, R S) :
    p*#G + ∑ S ∈ F \ G, price S ≤ T := by
  have h1 := ht F hf
  rw [← sum_sdiff hG] at h1
  have h2 : ∑ S ∈ F \ G, price S ≤ ∑ S ∈ F \ G, max (flat p R S) (load (fun _ ↦ 1) S) :=
    sum_le_sum fun S _ ↦ by rw [load_one]; exact Nat.le_max_right _ _
  have h3 : p*#G ≤ ∑ S ∈ G, max (flat p R S) (load (fun _ ↦ 1) S) := by
    rw [Nat.mul_comm,← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun S hS ↦ ?_
    unfold flat
    rw [ite_eq_left (hR S hS)]
    exact Nat.le_max_left _ _
  omega

/-- lem:five:six with lem:five:occupancy, in the form in which it is used. The certificate `rowsN`, with
    price `p` and excess `U`, says that every legal family satisfies `Σ max (p·[six or more], f(S)) ≤ D₃ + U`:
    * the short rows have no price, but they pay their intrinsic triples from the same budget; without
      this, `r ≥ 6` cannot be excluded (`Largas.rr_le`);
    * it holds on every board `n ≤ N` with the triples of `n`, not those of `N`, because neither the rows nor
      their hulls use sites larger than `n`. O'Keefe does this with the certificate at 49 (six.tex,
      lem:six:gain6); applied here as well, four of the eleven certificates suffice. -/
def Largas (N p U : ℕ) : Prop := ∀ n ≤ N,
  Tope n (fun _ ↦ 1) (flat p fun S ↦ 6 ≤ #S) (badCount n + U)

/-- What is used of lem:five:six for 28 to 38: `rows28` at 28, `rows35` at 29–35, `rows37` at 36 and 37, and
    `rows38` at 38. Those at 35 and 38 are proved in `PlanoCert`. -/
structure TablaSeis : Prop where
  t28 : Largas 28 14 1381
  t35 : Largas 35 15 2273
  t37 : Largas 37 15 2151
  t38 : Largas 38 15 2517

/-- lem:five:palette: rows of size between `a` and `b` through a fixed pair, inside `U`. All five
    columns, `(4,5,3)`, `(4,6,12)`, `(5,5,0)`, `(5,6,6)` and `(6,6,0)`, are proved in `PlanoPaletas`. -/
def Paleta (a b e : ℕ) : Prop := ∀ (n : ℕ) (U : Row) (x y : ℕ) (C : Family), x ≠ y →
  IsArithInterSet n C → (∀ S ∈ C, S ⊆ U ∧ x ∈ S ∧ y ∈ S ∧ a ≤ #S ∧ #S ≤ b) → #C ≤ #U + e

/-! ### Statements specific to §17 and §20 -/

structure Cinco : Prop where
  /-- lem:five:six. -/
  seis : TablaSeis
  /-- lem:five:six, column 49: only rows of seven or more sites and at most one deletion from a progression. -/
  seis49 : Tope 49 (fun _ ↦ 1) (flat 21 fun S ↦ 7 ≤ #S ∧ far S ≤ 1) (badCount 49 + 5213)
  /-- lem:five:nminus. -/
  nminus : ∀ n x y C, x ≠ y → IsArithInterSet n C → C.Nonempty →
    (∀ S ∈ C, x ∈ S ∧ y ∈ S ∧ 5 ≤ #S ∧ ¬ Good S) → #C + 3 ≤ #(C.biUnion id)
  /-- lem:five:105: at least 105 quintuples, no two of them sharing a four-term progression, have a
    common site. -/
  simples : ∀ n C, n ≤ 36 → IsArithInterSet n C → (∀ S ∈ C, #S = 5) →
    (∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ⊆ S ∩ T, #A = 4 → ¬ Good A) → 105 ≤ #C →
    ∃ x, ∀ S ∈ C, x ∈ S

structure Seis : Prop where
  /-- lem:six:gain6. -/
  par6 : ∀ n F x y, 37 ≤ n → n ≤ 49 → IsArithInterSet n F → (∀ S ∈ F, 4 ≤ #S) →
    x ∈ Icc 1 n → y ∈ Icc 1 n → x ≠ y → (∀ S ∈ F, #S ≤ 6 → x ∈ S ∧ y ∈ S) →
    #F ≤ erdos_272.answer n
  /-- prop:six:prefix (1). -/
  prefijo : ∀ n F, 50 ≤ n → n ≤ 79 → Strict n F → (∀ S ∈ F, 4 ≤ #S) →
    (n ≤ 65 → rr n F < 8) ∧ rr n F < 9 ∧ (n ≤ 72 → ∃ S ∈ F, #S < 8)
  /-- prop:six:prefix (2). -/
  prefijo_corto : ∀ n F, 50 ≤ n → n ≤ 79 → Strict n F → (∀ S ∈ F, 4 ≤ #S) →
    ((∃ S ∈ F, #S = 4) → rr n F < 7) ∧
    ((∀ S ∈ F, 5 ≤ #S) → (∃ S ∈ F, #S = 5) → 7 ≤ rr n F → rr n F = 7 ∧ ss n F = 7)
  /-- lem:six:upper. -/
  tope : ∀ n F, 50 ≤ n → n ≤ 79 → Strict n F → (∀ S ∈ F, 6 ≤ #S) →
    (∃ S ∈ F, #S = 6) ∧ rr n F ≤ 7
  /-- lem:six:sevens. -/
  sietes : ∀ n F, 50 ≤ n → n ≤ 79 → Strict n F → (∀ S ∈ F, 6 ≤ #S) → (∃ S ∈ F, #S = 6) →
    ¬ (rr n F = 7 ∧ ss n F = 7)

/-- A certificate closes an order when `p·(B+1)` exceeds its budget. -/
theorem Strict.closed {T : ℕ} (hs : Strict n F) (ht : p*#F ≤ T)
    (hu : T < p*(erdos_272.answer n + 1)) : False := by
  rw [hs.size] at ht
  omega

/-- A certificate by itself closes the case "all rows have six or more sites". -/
theorem Largas.closed {N U : ℕ} (hL : Largas N p U) (hn : n ≤ N) (hs : Strict n F)
    (hm : badCount n + U < p*(erdos_272.answer n + 1)) (h6 : ∀ S ∈ F, 6 ≤ #S) : False :=
  hs.closed ((Nat.le_add_right _ _).trans ((hL n hn).use hs.legal (Subset.refl F) h6)) hm

/-- A crooked row of four or more sites has at least two intrinsic triples. -/
lemma two_le_price (hb : S ⊆ Icc 1 n) (h4 : 4 ≤ #S) (hn : ¬ Good S) : 2 ≤ price S := by
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨x,_,y,_,_,_,_,hA⟩ := intrinsic_at hb hh (by omega) hn
  obtain ⟨z,h1,h2⟩ := exists_mem_notMem_of_card_lt_card (show #({h,x,y} : Row) < #S by
    rw [(mem_intrinsic.mp hA).1.2]; omega)
  obtain ⟨u,_,v,_,_,_,_,hB⟩ := intrinsic_at hb h1 (by omega) hn
  exact one_lt_card.mpr ⟨_,hA,_,hB,fun e ↦ h2 (e ▸ mem_insert_self _ _)⟩

/-- four.tex, §21.1: the rows of five or fewer sites do not share a pair. If they did, there would be at
    most `n+3` of them, at most `6+10` of these genuine, and each crooked one pays two triples. -/
theorem Largas.rr_le {N r U : ℕ} (hL : Largas N (r+2) U) (hP : Paleta 4 5 3) (hn : n ≤ N) (h8 : 8 ≤ n)
    (hm : badCount n + U + r*(n+3) + 32 < (r+2)*(erdos_272.answer n + 1))
    (hs : Strict n F) (h4 : ∀ S ∈ F, 4 ≤ #S) : rr n F ≤ 5 := by
  by_contra! h
  obtain ⟨x,_,y,_,hne,hu⟩ := hs.pair (by omega) h
  let G := F.filter fun S ↦ 6 ≤ #S
  let K := F \ G
  have hG : G ⊆ F := filter_subset _ _
  have hK : K ⊆ F := sdiff_subset
  have hsize : ∀ S ∈ K, 4 ≤ #S ∧ #S ≤ 5 := fun S hS ↦ by
    obtain ⟨h5,h6⟩ := mem_sdiff.mp hS
    refine ⟨h4 S h5,?_⟩
    by_contra! h7
    exact h6 (mem_filter.mpr ⟨h5,h7⟩)
  have hxy : ∀ S ∈ K, x ∈ S ∧ y ∈ S := fun S hS ↦ hu S (hK hS) (hsize S hS).2
  have hboard := board_sub hs.legal
  have hk : #K ≤ n+3 := by
    have := hP n (Icc 1 n) x y K hne (legal_sub hs.legal hK) fun S hS ↦
      ⟨hboard S (hK hS),(hxy S hS).1,(hxy S hS).2,(hsize S hS).1,(hsize S hS).2⟩
    rwa [Nat.card_Icc,Nat.add_sub_cancel] at this
  have hap : ∀ j, 3 ≤ j → #(K.filter fun S ↦ Good S ∧ #S = j) ≤ j.choose 2 := fun j hj ↦
    ap_through hj hne (fun S hS ↦ (mem_filter.mp hS).2.2) (fun S hS ↦ (mem_filter.mp hS).2.1)
      (fun S hS ↦ (hxy S (mem_filter.mp hS).1).1) (fun S hS ↦ (hxy S (mem_filter.mp hS).1).2)
  have hg : #(K.filter Good) ≤ 16 := by
    have hsub : K.filter Good ⊆ (K.filter fun S ↦ Good S ∧ #S = 4) ∪
        K.filter fun S ↦ Good S ∧ #S = 5 := by
      intro S hS
      obtain ⟨h5,h6⟩ := mem_filter.mp hS
      have := hsize S h5
      rcases (show #S = 4 ∨ #S = 5 by omega) with h7|h7
      · exact mem_union_left _ (mem_filter.mpr ⟨h5,h6,h7⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h5,h6,h7⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hap 4 (by decide)) (hap 5 (by decide))))
  have hc : 2*#(crooked K) ≤ ∑ S ∈ K, price S := by
    rw [Nat.mul_comm,← smul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun S hS ↦ ?_).trans (sum_le_sum_of_subset (crooked_sub K))
    obtain ⟨h5,h6⟩ := mem_filter.mp hS
    exact two_le_price (hboard S (hK h5)) (hsize S h5).1 h6
  have h5 := (hL n hn).use hs.legal hG (fun S hS ↦ (mem_filter.mp hS).2)
  have h6 : #(K.filter Good) + #(crooked K) = #K := card_filter_add_card_filter_not (s:=K) Good
  have h7 : #K + #G = #F := card_sdiff_add_card_eq_card hG
  have h8 := hs.size
  have h9 := Nat.mul_le_mul_left r hk
  rw [← h8,← h7] at hm
  have h10 : (r+2)*(#K+#G) = r*#K + 2*#K + (r+2)*#G := by ring
  change _ + ∑ S ∈ K, price S ≤ _ at h5
  omega

/-- For 28 to 37, `r ≤ 5` from the three certificates needed. -/
theorem TablaSeis.rr_le (hT : TablaSeis) (hP : Paleta 4 5 3) (h1 : 28 ≤ n) (h2 : n ≤ 37)
    (hs : Strict n F) (h4 : ∀ S ∈ F, 4 ≤ #S) : rr n F ≤ 5 := by
  by_cases h28 : n ≤ 28
  · exact hT.t28.rr_le (r:=12) hP h28 (by omega) (by interval_cases n; decide) hs h4
  by_cases h35 : n ≤ 35
  · exact hT.t35.rr_le (r:=13) hP h35 (by omega) (by interval_cases n <;> decide) hs h4
  · exact hT.t37.rr_le (r:=13) hP h2 (by omega) (by interval_cases n <;> decide) hs h4

/-- lem:six:gain6 in the form in which it is used: `r ≤ 6` for 37 to 49. -/
theorem Seis.rr_le (c : Seis) (h1 : 37 ≤ n) (h2 : n ≤ 49) (hs : Strict n F)
    (h4 : ∀ S ∈ F, 4 ≤ #S) : rr n F ≤ 6 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,hne,hu⟩ := hs.pair (by omega) h
  exact hs.lt.not_ge (c.par6 n F x y h1 h2 hs.legal h4 hx hy hne hu)

end Erdos272.Plano
