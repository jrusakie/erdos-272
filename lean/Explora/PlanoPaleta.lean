import Explora.PlanoEnunciados

/- lem:five:palette (five/palette.tex, D. O'Keefe): rows of size between `a` and `b` through a fixed pair.

   Each row with a private site pays with that site. In the others, every site lies in the intersection with
   another row, which is a progression through the pair with at most `b-1` terms. Taking the pair to `0` and
   `D`, these rows are unions of a few progressions with integer coordinates, and their shape is in a finite
   list. The list is split into classes without two compatible shapes; each class, except `e` of them, has a
   common coordinate, which pays with a site not used by the private ones.

   The proof is done once for all `(a,b)`; for each column it only remains to check a table
   (`Paso`). The classes are those of `check/five/palette.py`. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star

/-! ### The finite check -/

/-- Progression of `m` terms with the pair at positions `p < q`, taken to `0` and `D`. -/
def recta (D : ℤ) (m p q : ℕ) : Finset ℤ := (range m).image fun t : ℕ ↦ D*((t:ℤ)-p)/((q:ℤ)-p)

/-- `T` gives each shape a color; `R` contains the progressions through the pair with fewer than `b` terms. -/
def Paso (a b : ℕ) (D : ℤ) (R : List (Finset ℤ)) (T : List (Finset ℤ × ℤ)) (E : Finset ℤ) : Prop :=
  (0 < D ∧ 3 ≤ b ∧ ∀ j ∈ range b, 0 < j → (j:ℤ) ∣ D) ∧
  (∀ m ∈ range b, ∀ q ∈ range m, ∀ p ∈ range q, recta D m p q ∈ R) ∧
  (∃ P ∈ T, P.1 = {0,D}) ∧
  (∀ P ∈ T, ∀ H ∈ R, b < #(P.1 ∪ H) ∨ ∃ Q ∈ T, Q.1 = P.1 ∪ H) ∧
  (∀ P ∈ T, a ≤ #P.1 → P.2 ∈ P.1 ∨ P.2 ∈ E) ∧
  ∀ P ∈ T, ∀ Q ∈ T, a ≤ #P.1 → a ≤ #Q.1 → P.2 = Q.2 → P.1 = Q.1 ∨ P.1 ∩ Q.1 ∉ R

instance (a b : ℕ) (D : ℤ) (R : List (Finset ℤ)) (T : List (Finset ℤ × ℤ)) (E : Finset ℤ) :
    Decidable (Paso a b D R T E) := by
  unfold Paso
  infer_instance

/-! ### Coordinates -/

/-- The site `z` has coordinate `c`. -/
def Pos (D : ℤ) (x y z : ℕ) (c : ℤ) : Prop := D*((z:ℤ)-x) = c*((y:ℤ)-x)

/-- `A` is the shape of `W`: the coordinates of its sites, all of them integers. -/
def Forma (D : ℤ) (x y : ℕ) (W : Row) (A : Finset ℤ) : Prop :=
  (∀ c ∈ A, ∃ z ∈ W, Pos D x y z c) ∧ ∀ z ∈ W, ∃ c ∈ A, Pos D x y z c

variable {a b x y : ℕ} {D : ℤ} {R : List (Finset ℤ)} {T : List (Finset ℤ × ℤ)} {E : Finset ℤ}
  {C : Family} {S S' W : Row} {A : Finset ℤ}

lemma Pos.coord (h : x < y) {z : ℕ} {c c' : ℤ} (h1 : Pos D x y z c) (h2 : Pos D x y z c') : c = c' :=
  mul_right_cancel₀ (show (y:ℤ)-x ≠ 0 by omega) (h1.symm.trans h2)

lemma Pos.sitio (hD : 0 < D) {z z' : ℕ} {c : ℤ} (h1 : Pos D x y z c) (h2 : Pos D x y z' c) : z = z' := by
  have := mul_left_cancel₀ hD.ne' (h1.trans h2.symm)
  omega

/-- An injective relation between two finite sets. -/
lemma card_rel {α β : Type*} {s : Finset α} {t : Finset β} (r : α → β → Prop) (h : ∀ i ∈ s, ∃ j ∈ t, r i j)
    (hi : ∀ i i' j, r i j → r i' j → i = i') : #s ≤ #t := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i,his⟩ := hs
    have : Nonempty β := ⟨(h i his).choose⟩
    choose! f hf hr using h
    exact card_le_card_of_injOn f hf fun i hi' i' hi'' he ↦ hi i i' (f i) (hr i hi') (he ▸ hr i' hi'')
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact Nat.zero_le _

lemma Forma.inj (hD : 0 < D) (h1 : Forma D x y S A) (h2 : Forma D x y S' A) : S = S' := by
  ext z
  constructor
  · intro hz
    obtain ⟨c,hc,e⟩ := h1.2 z hz
    obtain ⟨z',hz',e'⟩ := h2.1 c hc
    exact e.sitio hD e' ▸ hz'
  · intro hz
    obtain ⟨c,hc,e⟩ := h2.2 z hz
    obtain ⟨z',hz',e'⟩ := h1.1 c hc
    exact e.sitio hD e' ▸ hz'

/-- A progression through the pair with fewer than `b` terms has a `recta` as its shape. -/
lemma forma_recta (hxy : x < y) (hd : ∀ j ∈ range b, 0 < j → (j:ℤ) ∣ D) (hg : Good W) (hx : x ∈ W)
    (hy : y ∈ W) (hc : #W < b) :
    ∃ m ∈ range b, ∃ q ∈ range m, ∃ p ∈ range q, Forma D x y W (recta D m p q) := by
  obtain ⟨a,d,m,p,q,ha,hp,hq,hpq,hqm,hmb⟩ : ∃ a d m p q : ℕ, (∀ z, z ∈ W ↔ ∃ t < m, a+d*t=z) ∧
      a+d*p=x ∧ a+d*q=y ∧ p < q ∧ q < m ∧ m < b := by
    by_cases h3 : 3 ≤ #W
    · obtain ⟨d,_,_,a,ha⟩ := Stock.line_exists h3 hg
      obtain ⟨p,_,ep⟩ := (ha _).mp hx
      obtain ⟨q,hq,eq⟩ := (ha _).mp hy
      refine ⟨a,d,#W,p,q,ha,ep,eq,?_,hq,hc⟩
      by_contra hu
      have := Nat.mul_le_mul_left d (not_lt.mp hu)
      omega
    · have hW : ({x,y} : Row) = W := eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [card_pair hxy.ne]; omega)
      have h2 : #W = 2 := by rw [← hW,card_pair hxy.ne]
      refine ⟨x,y-x,2,0,1,fun z ↦ ?_,by simp,by omega,by omega,by omega,by omega⟩
      rw [← hW,mem_insert,mem_singleton]
      constructor
      · rintro (rfl|rfl)
        · exact ⟨0,by omega,by simp⟩
        · exact ⟨1,by omega,by omega⟩
      · rintro ⟨t,ht,rfl⟩
        rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
        · exact Or.inl (by simp)
        · exact Or.inr (by omega)
  have key : ∀ t : ℕ, Pos D x y (a+d*t) (D*((t:ℤ)-p)/((q:ℤ)-p)) := by
    intro t
    obtain ⟨k,hk⟩ := hd (q-p) (mem_range.mpr (by omega)) (by omega)
    rw [Nat.cast_sub hpq.le] at hk
    have h0 : (q:ℤ)-p ≠ 0 := by omega
    have e : D*((t:ℤ)-p)/((q:ℤ)-p) = k*((t:ℤ)-p) := by
      rw [hk,mul_assoc]
      exact Int.mul_ediv_cancel_left _ h0
    unfold Pos
    rw [e,hk,← hp,← hq]
    push_cast
    ring
  refine ⟨m,mem_range.mpr hmb,q,mem_range.mpr hqm,p,mem_range.mpr hpq,?_,?_⟩
  · intro c hc
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    exact ⟨a+d*t,(ha _).mpr ⟨t,mem_range.mp ht,rfl⟩,key t⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (ha z).mp hz
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr ht),key t⟩

/-- The intersection of two distinct rows of at most `b` sites. -/
lemma Paso.corte (hp : Paso a b D R T E) (hxy : x < y) (hx : x ∈ S ∩ S') (hy : y ∈ S ∩ S')
    (hg : Good (S ∩ S')) (h1 : #S ≤ b) (h2 : #S' ≤ b) (hne : S ≠ S') :
    ∃ H ∈ R, Forma D x y (S ∩ S') H := by
  have hc : #(S ∩ S') < b := by
    by_contra! hu
    exact hne ((eq_of_subset_of_card_le inter_subset_left (h1.trans hu)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (h2.trans hu)))
  obtain ⟨m,hm,q,hq,p,hr,h⟩ := forma_recta hxy hp.1.2.2 hg hx hy hc
  exact ⟨_,hp.2.1 m hm q hq p hr,h⟩

/-- A row without a private site has its shape in the table. -/
lemma Paso.forma (hp : Paso a b D R T E) (hxy : x < y) (hS : S ∈ C)
    (hg : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → Good (S ∩ S')) (hC : ∀ S ∈ C, x ∈ S ∧ y ∈ S ∧ #S ≤ b)
    (hn : ∀ z ∈ S, ∃ S' ∈ C, S' ≠ S ∧ z ∈ S') : ∃ P ∈ T, Forma D x y S P.1 := by
  have key : ∀ W ⊆ S, ∃ P ∈ T, (∀ c ∈ P.1, ∃ z ∈ S, Pos D x y z c) ∧
      ∀ z ∈ W, ∃ c ∈ P.1, Pos D x y z c := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨P,hP,e⟩ := hp.2.2.1
      refine ⟨P,hP,fun c hc ↦ ?_,by simp⟩
      rw [e,mem_insert,mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact ⟨x,(hC S hS).1,by simp [Pos]⟩
      · exact ⟨y,(hC S hS).2.1,rfl⟩
    | insert z W _ ih =>
      intro hW
      have hz := hW (mem_insert_self z W)
      obtain ⟨P,hP,h1,h2⟩ := ih ((subset_insert _ _).trans hW)
      obtain ⟨Q,hQ,hne,hzQ⟩ := hn z hz
      obtain ⟨H,hH,h3,h4⟩ := hp.corte hxy (mem_inter.mpr ⟨(hC S hS).1,(hC Q hQ).1⟩)
        (mem_inter.mpr ⟨(hC S hS).2.1,(hC Q hQ).2.1⟩) (hg S hS Q hQ hne.symm) (hC S hS).2.2
        (hC Q hQ).2.2 hne.symm
      have h5 : ∀ c ∈ P.1 ∪ H, ∃ z ∈ S, Pos D x y z c := by
        intro c hc
        rcases mem_union.mp hc with hc|hc
        · exact h1 c hc
        · obtain ⟨w,hw,e⟩ := h3 c hc
          exact ⟨w,(mem_inter.mp hw).1,e⟩
      have h6 : #(P.1 ∪ H) ≤ #S := card_rel (fun c z ↦ Pos D x y z c) h5
        fun _ _ _ h h' ↦ Pos.coord hxy h h'
      have h7 := (hC S hS).2.2
      obtain h8|⟨P',hP',e⟩ := hp.2.2.2.1 P hP H hH
      · omega
      · refine ⟨P',hP',by rwa [e],fun w hw ↦ ?_⟩
        rw [e]
        rcases mem_insert.mp hw with rfl|hw
        · obtain ⟨c,hc,e⟩ := h4 w (mem_inter.mpr ⟨hz,hzQ⟩)
          exact ⟨c,mem_union_right _ hc,e⟩
        · obtain ⟨c,hc,e⟩ := h2 w hw
          exact ⟨c,mem_union_left _ hc,e⟩
  exact key S (Subset.refl S)

/-! ### The lemma -/

/-- lem:five:palette from a checked table. -/
theorem Paso.paleta (hp : Paso a b D R T E) : Paleta a b #E := by
  classical
  intro n U x y C hne hf hC
  wlog hxy : x < y generalizing x y
  · exact this y x hne.symm (fun S hS ↦ ⟨(hC S hS).1,(hC S hS).2.2.1,(hC S hS).2.1,(hC S hS).2.2.2⟩)
      (by omega)
  have hD := hp.1.1
  have hg : ∀ S ∈ C, ∀ S' ∈ C, S ≠ S' → Good (S ∩ S') := fun S hS S' hS' h ↦ hf.2 hS hS' h
  have hC' : ∀ S ∈ C, x ∈ S ∧ y ∈ S ∧ #S ≤ b := fun S hS ↦
    ⟨(hC S hS).2.1,(hC S hS).2.2.1,(hC S hS).2.2.2.2⟩
  let priv : Row → Prop := fun S ↦ ∃ z ∈ S, ∀ S' ∈ C, S' ≠ S → z ∉ S'
  have h1 : ∀ S ∈ C, ¬ priv S → ∃ P ∈ T, Forma D x y S P.1 := by
    intro S hS hu
    refine hp.forma hxy hS hg hC' fun z hz ↦ ?_
    by_contra! hv
    exact hu ⟨z,hz,hv⟩
  choose! P hP hF using h1
  have hsize : ∀ S ∈ C, ¬ priv S → a ≤ #(P S).1 := fun S hS hu ↦ (hC S hS).2.2.2.1.trans
    (card_rel (fun z c ↦ Pos D x y z c) (hF S hS hu).2 fun _ _ _ h h' ↦ Pos.sitio hD h h')
  have inj : ∀ S ∈ C, ∀ S' ∈ C, ¬ priv S → ¬ priv S' → (P S).2 = (P S').2 → S = S' := by
    intro S hS S' hS' hu hu' he
    by_contra hn
    rcases hp.2.2.2.2.2 _ (hP S hS hu) _ (hP S' hS' hu') (hsize S hS hu) (hsize S' hS' hu') he with
      h|h
    · exact hn ((hF S hS hu).inj hD (h ▸ hF S' hS' hu'))
    · obtain ⟨H,hH,h3,h4⟩ := hp.corte hxy (mem_inter.mpr ⟨(hC' S hS).1,(hC' S' hS').1⟩)
        (mem_inter.mpr ⟨(hC' S hS).2.1,(hC' S' hS').2.1⟩) (hg S hS S' hS' hn) (hC' S hS).2.2
        (hC' S' hS').2.2 hn
      refine h ((?_ : (P S).1 ∩ (P S').1 = H) ▸ hH)
      ext c
      rw [mem_inter]
      constructor
      · rintro ⟨hc,hc'⟩
        obtain ⟨z,hz,e⟩ := (hF S hS hu).1 c hc
        obtain ⟨z',hz',e'⟩ := (hF S' hS' hu').1 c hc'
        obtain rfl := e.sitio hD e'
        obtain ⟨c',hc',e''⟩ := h4 z (mem_inter.mpr ⟨hz,hz'⟩)
        exact e.coord hxy e'' ▸ hc'
      · intro hc
        obtain ⟨z,hz,e⟩ := h3 c hc
        obtain ⟨c1,h5,e1⟩ := (hF S hS hu).2 z (mem_inter.mp hz).1
        obtain ⟨c2,h6,e2⟩ := (hF S' hS' hu').2 z (mem_inter.mp hz).2
        exact ⟨e.coord hxy e1 ▸ h5,e.coord hxy e2 ▸ h6⟩
  let paga : Row → Prop := fun S ↦ priv S ∨ (P S).2 ∈ (P S).1
  have h2 : ∀ S ∈ C, paga S → ∃ z ∈ S, (priv S → ∀ S' ∈ C, S' ≠ S → z ∉ S') ∧
      (¬ priv S → Pos D x y z (P S).2) := by
    intro S hS hu
    by_cases hv : priv S
    · obtain ⟨z,hz,h⟩ := hv
      exact ⟨z,hz,fun _ ↦ h,fun h' ↦ absurd ⟨z,hz,h⟩ h'⟩
    · obtain ⟨z,hz,e⟩ := (hF S hS hv).1 _ (hu.resolve_left hv)
      exact ⟨z,hz,fun h ↦ absurd h hv,fun _ ↦ e⟩
  choose! f f1 f2 f3 using h2
  have c1 : #(C.filter paga) ≤ #U := by
    refine card_le_card_of_injOn f (fun S hS ↦ ?_) fun S hS S' hS' he ↦ ?_
    · obtain ⟨h3,h4⟩ := mem_filter.mp hS
      exact (hC S h3).1 (f1 S h3 h4)
    · obtain ⟨h3,h4⟩ := mem_filter.mp hS
      obtain ⟨h5,h6⟩ := mem_filter.mp hS'
      by_contra hn
      by_cases hu : priv S
      · exact f2 S h3 h4 hu S' h5 (Ne.symm hn) (he ▸ f1 S' h5 h6)
      · by_cases hu' : priv S'
        · exact f2 S' h5 h6 hu' S h3 hn (he ▸ f1 S h3 h4)
        · have e := f3 S h3 h4 hu
          rw [he] at e
          exact hn (inj S h3 S' h5 hu hu' (e.coord hxy (f3 S' h5 h6 hu')))
  have c2 : #(C.filter fun S ↦ ¬ paga S) ≤ #E := by
    refine card_le_card_of_injOn (fun S ↦ (P S).2) (fun S hS ↦ ?_) fun S hS S' hS' he ↦ ?_
    · obtain ⟨h3,h4⟩ := mem_filter.mp hS
      have hu : ¬ priv S := fun h ↦ h4 (Or.inl h)
      exact (hp.2.2.2.2.1 _ (hP S h3 hu) (hsize S h3 hu)).resolve_left fun h ↦ h4 (Or.inr h)
    · obtain ⟨h3,h4⟩ := mem_filter.mp hS
      obtain ⟨h5,h6⟩ := mem_filter.mp hS'
      exact inj S h3 S' h5 (fun h ↦ h4 (Or.inl h)) (fun h ↦ h6 (Or.inl h)) he
  have := card_filter_add_card_filter_not (s:=C) paga
  omega

end Erdos272.Plano
