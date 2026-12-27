import Explora.CertSuma

/-!
Private triples and activated hulls (O'Keefe's activation inequality, building on Yang's idea of
private triples). A triple is written `(i,u,v)`: elements `i`, `i+u`, `i+v` with `0<u<v`.
Its hull is the smallest progression containing it: `i + t·gcd(u,v)` up to `i+v`.
-/
namespace Cert
open Finset

variable {n : ℕ} {M : Finset ℕ}

/-- The word `R` contains the hull of the triple `(i,u,v)`. -/
def Casca (R i u v : ℕ) : Prop := ∀ t, Nat.gcd u v * t ≤ v → R.testBit (i + Nat.gcd u v * t) = true

/-- Triples in `[0,n)` that are not progressions. -/
def ternas (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n ×ˢ range n ×ˢ range n).filter fun t => 0 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 < n ∧ 2*t.2.1 ≠ t.2.2

open Classical in
/-- Private triples of a row: it contains them but not their hull. -/
noncomputable def privadas (n R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ternas n).filter fun t => R.testBit t.1 = true ∧ R.testBit (t.1+t.2.1) = true ∧
    R.testBit (t.1+t.2.2) = true ∧ ¬ Casca R t.1 t.2.1 t.2.2

/-- A progression containing a triple contains its hull. -/
lemma pa_casca {x i u v : ℕ} (h : PA x) (h0 : x.testBit i = true) (h1 : x.testBit (i+u) = true)
    (h2 : x.testBit (i+v) = true) : Casca x i u v := by
  obtain ⟨a,d,m,hd,_,h⟩ := h
  obtain ⟨p,_,ep⟩ := (h _).mp h0
  obtain ⟨q,_,eq⟩ := (h _).mp h1
  obtain ⟨r,hr,er⟩ := (h _).mp h2
  have hpq : d * p ≤ d * q := by omega
  have hpr : d * p ≤ d * r := by omega
  have du : d ∣ u := ⟨q-p, by rw [Nat.mul_sub]; omega⟩
  have dv : d ∣ v := ⟨r-p, by rw [Nat.mul_sub]; omega⟩
  obtain ⟨g,hg⟩ := Nat.dvd_gcd du dv
  intro t ht
  refine (h _).mpr ⟨p+g*t, ?_, ?_⟩
  · have h3 : d * (p+g*t) ≤ d * r := by
      rw [hg] at ht
      calc d * (p+g*t) = d*p + d*g*t := by ring
        _ ≤ d*p + v := by omega
        _ = d*r := by omega
    exact (Nat.le_of_mul_le_mul_left h3 hd).trans_lt hr
  · rw [hg, ep]; ring

lemma Casca.mono {R S i u v : ℕ} (h : Casca (R &&& S) i u v) : Casca R i u v := by
  intro t ht
  have := h t ht
  rw [Nat.testBit_and, Bool.and_eq_true] at this
  exact this.1

/-- Two rows of a legal family containing the same triple contain its hull. -/
lemma casca_comun (hM : Legal n M) {R S i u v : ℕ} (hR : R ∈ M) (hS : S ∈ M) (hne : R ≠ S)
    (r0 : R.testBit i = true) (r1 : R.testBit (i+u) = true) (r2 : R.testBit (i+v) = true)
    (s0 : S.testBit i = true) (s1 : S.testBit (i+u) = true) (s2 : S.testBit (i+v) = true) :
    Casca R i u v :=
  (pa_casca (hM.2 R hR S hS hne) (by rw [Nat.testBit_and, r0, s0]; rfl)
    (by rw [Nat.testBit_and, r1, s1]; rfl) (by rw [Nat.testBit_and, r2, s2]; rfl)).mono

lemma Casca.extremos {R i u v : ℕ} (hv : u < v) (h : Casca R i u v) :
    R.testBit i = true ∧ R.testBit (i+u) = true ∧ R.testBit (i+v) = true := by
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left u v
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right u v
  refine ⟨by simpa using h 0 (by simp), ?_, ?_⟩
  · have := h a (by rw [← ha]; exact hv.le)
    rwa [← ha] at this
  · have := h b (by rw [← hb])
    rwa [← hb] at this

open Classical in
/-- Triples whose hull is activated by some row. -/
noncomputable def activas (n : ℕ) (M : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ternas n).filter fun t => ∃ R ∈ M, Casca R t.1 t.2.1 t.2.2

/-- **Activation inequality**, in the version with sets of triples. -/
theorem activacion (hM : Legal n M) :
    ∑ R ∈ M, #(privadas n R) + #(activas n M) ≤ #(ternas n) := by
  classical
  have h1 : (M : Set ℕ).PairwiseDisjoint (privadas n) := by
    intro R hR S hS hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht hs
    obtain ⟨_,r0,r1,r2,r3⟩ := mem_filter.mp ht
    obtain ⟨_,s0,s1,s2,_⟩ := mem_filter.mp hs
    exact r3 (casca_comun hM hR hS hne r0 r1 r2 s0 s1 s2)
  have h2 : Disjoint (M.biUnion (privadas n)) (activas n M) := by
    rw [Finset.disjoint_left]
    intro t ht hs
    obtain ⟨R,hR,ht⟩ := mem_biUnion.mp ht
    obtain ⟨hT,r0,r1,r2,r3⟩ := mem_filter.mp ht
    obtain ⟨_,S,hS,hc⟩ := mem_filter.mp hs
    obtain ⟨_,_,hv,_⟩ := mem_filter.mp hT
    by_cases hne : R = S
    · exact r3 (hne ▸ hc)
    · obtain ⟨s0,s1,s2⟩ := hc.extremos hv
      exact r3 (casca_comun hM hR hS hne r0 r1 r2 s0 s1 s2)
  rw [← card_biUnion h1, ← card_union_of_disjoint h2]
  refine card_le_card (union_subset ?_ (filter_subset _ _))
  exact biUnion_subset.mpr fun R _ => filter_subset _ _

/-! ### Hulls given by first term, pitch and number of terms -/

inductive Casco where
  | mk (a d m : Nat)

/-- Mask of the progression `a, a+d, …, a+d(m-1)`. -/
noncomputable def mascara (a d m : Nat) : Nat := Nat.shiftLeft (unos d m) a

lemma unos_bit {W : ℕ} (hW : 0 < W) (s i : ℕ) :
    (unos W s).testBit i = true ↔ ∃ j < s, i = W*j := by
  rw [unos_eq hW s (List.length_range)]
  have key : ∀ (L : List ℕ) i, (emp W (fun _ => 1) L).testBit i = true ↔ ∃ j < L.length, i = W*j := by
    intro L
    induction L with
    | nil => intro i; simp
    | cons x L ih =>
      intro i
      have h1 : 1 < 2^W := Nat.one_lt_two_pow (by omega)
      rw [emp_cons, Nat.testBit_two_pow_mul_add _ h1]
      split
      · rename_i h
        constructor
        · intro hi
          have : i = 0 := by
            by_contra hc
            rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hc)] at hi
            exact Bool.noConfusion hi
          exact ⟨0, by simp, by simpa using this⟩
        · rintro ⟨j,_,rfl⟩
          have : j = 0 := by
            by_contra hc
            have := Nat.mul_le_mul_left W (Nat.pos_of_ne_zero hc)
            omega
          subst this; simp
      · rename_i h
        rw [ih]
        constructor
        · rintro ⟨j,hj,he⟩
          exact ⟨j+1, by simpa using hj, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨j,hj,rfl⟩
          have : 0 < j := by
            by_contra hc
            obtain rfl : j = 0 := by omega
            omega
          refine ⟨j-1, by rw [List.length_cons] at hj; omega, ?_⟩
          rw [Nat.mul_sub, Nat.mul_one]
  simpa using key (List.range s) i

lemma mascara_bit {d : ℕ} (hd : 0 < d) (a m i : ℕ) :
    (mascara a d m).testBit i = true ↔ ∃ j < m, i = a + d*j := by
  change ((unos d m) <<< a).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, unos_bit hd]
  constructor
  · rintro ⟨h,j,hj,he⟩; exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,rfl⟩; exact ⟨by omega,j,hj,by omega⟩

lemma mascara_pa {a d m : ℕ} (hd : 0 < d) (hm : 0 < m) : PA (mascara a d m) :=
  ⟨a,d,m,hd,hm,mascara_bit hd a m⟩

/-- Middle positions of the triples whose hull is a progression with `m` terms. -/
def centros (m : ℕ) : Finset ℕ :=
  (range (m-1)).filter fun j => 0 < j ∧ Nat.gcd j (m-1) = 1 ∧ 2*j ≠ m-1

def Casco.ternas : Casco → Finset (ℕ × ℕ × ℕ)
  | .mk a d m => (centros m).image fun j => (a, d*j, d*(m-1))

def Casco.coste : Casco → ℕ | .mk _ _ m => #(centros m)
noncomputable def Casco.masc : Casco → ℕ | .mk a d m => mascara a d m
def Casco.Vale (n : ℕ) : Casco → Prop | .mk a d m => 0 < d ∧ 1 < m ∧ a + d*(m-1) < n

lemma Casco.card_ternas {K : Casco} (h : K.Vale n) : #K.ternas = K.coste := by
  obtain ⟨a,d,m⟩ := K
  refine card_image_iff.mpr ?_
  intro i _ j _ he
  have h1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
  exact Nat.eq_of_mul_eq_mul_left h.1 h1

lemma mem_centros {m j : ℕ} : j ∈ centros m ↔ j < m-1 ∧ 0 < j ∧ Nat.gcd j (m-1) = 1 ∧ 2*j ≠ m-1 := by
  rw [centros, mem_filter, mem_range]

/-- The triple determines its hull. -/
lemma Casco.ternas_disj {K K' : Casco} (h : K.Vale n) (h' : K'.Vale n) (hne : K ≠ K') :
    Disjoint K.ternas K'.ternas := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨a,d,m⟩ := K
  obtain ⟨a',d',m'⟩ := K'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨j',hj',he⟩ := mem_image.mp ht'
  obtain ⟨_,_,g1,_⟩ := mem_centros.mp hj
  obtain ⟨_,_,g2,_⟩ := mem_centros.mp hj'
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1,e2,e3⟩ := he
  have h3 : d' = d := by
    have h4 := congrArg₂ Nat.gcd e2 e3
    rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, g1, g2, mul_one, mul_one] at h4
  subst h3
  have h5 := Nat.eq_of_mul_eq_mul_left h.1 e3
  have h6 := h.2.1
  have h7 := h'.2.1
  exact hne (by rw [e1, show m = m' by omega])

lemma Casco.ternas_activas {K : Casco} (h : K.Vale n) {R : ℕ} (hR : R ∈ M)
    (hK : R &&& K.masc = K.masc) : K.ternas ⊆ activas n M := by
  classical
  obtain ⟨a,d,m⟩ := K
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨h1,h2,h3,h4⟩ := mem_centros.mp hj
  obtain ⟨hd,hm,hn⟩ := h
  have h5 : d*j < d*(m-1) := Nat.mul_lt_mul_of_pos_left h1 hd
  have h6 : 0 < d*j := Nat.mul_pos hd h2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h6,h5,hn,?_⟩,R,hR,?_⟩
  · simp only [mem_product, mem_range]; omega
  · intro hc
    exact h4 (Nat.eq_of_mul_eq_mul_left hd ((by ring : d*(2*j) = 2*(d*j)).trans hc))
  · intro s hs
    dsimp only at hs ⊢
    rw [Nat.gcd_mul_left, h3, mul_one] at hs ⊢
    have h7 : (mascara a d m).testBit (a+d*s) = true := by
      rw [mascara_bit hd]
      have := Nat.le_of_mul_le_mul_left hs hd
      exact ⟨s,by omega,rfl⟩
    have h8 : (R &&& mascara a d m).testBit (a+d*s) = true := by
      rw [show R &&& mascara a d m = mascara a d m from hK]; exact h7
    rw [Nat.testBit_and, Bool.and_eq_true] at h8
    exact h8.1

open Classical in
/-- **Activation with a list of distinct hulls.** -/
theorem activacion_cascos (hM : Legal n M) (L : List Casco) (hL : L.Nodup)
    (hv : ∀ K ∈ L, K.Vale n) :
    ∑ R ∈ M, #(privadas n R) +
      (L.map fun K => K.coste * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum ≤ #(ternas n) := by
  have key : (L.map fun K => K.coste * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum
      ≤ #(activas n M) := by
    have h1 : ∀ L : List Casco, L.Nodup → (∀ K ∈ L, K.Vale n) →
        ∃ T ⊆ activas n M, #T = (L.map fun K => K.coste *
          if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum ∧ ∀ t ∈ T, ∃ K ∈ L, t ∈ K.ternas := by
      intro L
      induction L with
      | nil => intro _ _; exact ⟨∅, empty_subset _, by simp, by simp⟩
      | cons K L ih =>
        intro hn hv
        rw [List.nodup_cons] at hn
        obtain ⟨T,h1,h2,h3⟩ := ih hn.2 fun K hK => hv K (List.mem_cons_of_mem _ hK)
        rw [List.map_cons, List.sum_cons]
        by_cases hK : ∃ R ∈ M, R &&& K.masc = K.masc
        · obtain ⟨R,hR,he⟩ := hK
          have hKv := hv K List.mem_cons_self
          have hd : Disjoint K.ternas T := by
            rw [Finset.disjoint_left]
            intro t ht hT
            obtain ⟨K',hK',ht'⟩ := h3 t hT
            exact Finset.disjoint_left.mp (Casco.ternas_disj hKv (hv K' (List.mem_cons_of_mem _ hK'))
              fun e => hn.1 (e ▸ hK')) ht ht'
          refine ⟨K.ternas ∪ T, union_subset (Casco.ternas_activas hKv hR he) h1, ?_, ?_⟩
          · rw [card_union_of_disjoint hd, h2, Casco.card_ternas hKv, ite_eq_left ⟨R,hR,he⟩, mul_one]
          · intro t ht
            rcases mem_union.mp ht with ht | ht
            · exact ⟨K,List.mem_cons_self,ht⟩
            · obtain ⟨K',hK',ht'⟩ := h3 t ht
              exact ⟨K',List.mem_cons_of_mem _ hK',ht'⟩
        · refine ⟨T,h1,by rw [ite_eq_right hK, mul_zero, zero_add, h2],?_⟩
          intro t ht
          obtain ⟨K',hK',ht'⟩ := h3 t ht
          exact ⟨K',List.mem_cons_of_mem _ hK',ht'⟩
    obtain ⟨T,h2,h3,_⟩ := h1 L hL hv
    rw [← h3]; exact card_le_card h2
  have := activacion hM
  omega

end Cert
