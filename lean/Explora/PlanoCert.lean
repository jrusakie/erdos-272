import Explora.PlanoPaletas
import Explora.CertFilas21
import Explora.CertFilas35
import Explora.CertFilas38

/- What the certificates already checked by the kernel (`rows21`, `rows35` and `rows38` of
   `check/five`, D. O'Keefe) give once they are put in the form `Largas` used by the case tree.

   `Cert.Datos.cotaL` bounds families on `[N]` all of whose rows have six or more sites. Here the
   last part of its assembly is redone with two changes, without checking any new data:
   * one price per word, `max (p, private triples)`: the short rows pay their intrinsic triples
     from the same budget, as required in four.tex, §21.1;
   * the budget of the board `[v]`, `v ≤ N`, on which the family actually lives: neither its rows nor the
     hulls they activate use other triples (`activacion_menor`).
   `montaje_fuerte` and `pivote_fuerte` follow the proofs of `Cert.montajeL` and `Cert.pivote`.

   Result, without hypotheses: no strict family has all its rows of six or more sites for 26–38
   (`filas_seis`), and with rows of four or more sites, `r ≤ 5` for 29–35 (`rr_cinco`). The other two
   certificates of `TablaSeis`, `rows28` and `rows37`, are taken as hypotheses. -/
namespace Erdos272.Plano
open Finset Intervals Erdos272.Star Erdos272.Check
open scoped Classical

variable {n v k h : ℕ} {F : Family} {S A : Row} {M : Finset ℕ} {q : ℕ → ℕ}

/-! ### The budget of the board on which the rows live -/

lemma ternas_menor {a : ℕ} (hA : a < 2^v) {t : ℕ × ℕ × ℕ} (ht : t ∈ Cert.ternas n)
    (hb : a.testBit (t.1+t.2.2) = true) : t ∈ Cert.ternas v := by
  obtain ⟨_,h4,h5,h6,h7⟩ := mem_filter.mp ht
  have h8 : t.1+t.2.2 < v := by
    by_contra hu
    rw [Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hu)))] at hb
    exact absurd hb (by decide)
  refine mem_filter.mpr ⟨?_,h4,h5,h8,h7⟩
  simp only [mem_product,mem_range]
  omega

/-- `Cert.activacion_cascos` with the budget of the board on which the rows live. -/
lemma activacion_menor (hM : Cert.Legal v M) {L : List Cert.Casco} (hL : L.Nodup)
    (hv : ∀ K ∈ L, K.Vale n) :
    ∑ R ∈ M, #(Cert.privadas n R) +
      (L.map fun K ↦ K.coste * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum ≤
        #(Cert.ternas v) := by
  have h1 : ∀ R ∈ M, #(Cert.privadas n R) ≤ #(Cert.privadas v R) := fun R hR ↦ by
    refine card_le_card fun t ht ↦ ?_
    obtain ⟨hT,h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ternas_menor (hM.1 R hR) hT h.2.2.1,h⟩
  have h2 : ∀ L : List Cert.Casco, (∀ K ∈ L, K.Vale n) →
      (L.map fun K ↦ K.coste * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum ≤
        ((L.filter fun K ↦ K.Vale v).map fun K ↦
          K.coste * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum := by
    intro L
    induction L with
    | nil => intro _; exact le_refl _
    | cons K L ih =>
      intro hv
      have h3 := ih fun K hK ↦ hv K (List.mem_cons_of_mem _ hK)
      by_cases hK : K.Vale v
      · rw [List.filter_cons_of_pos (by simpa using hK),List.map_cons,List.sum_cons,List.map_cons,
          List.sum_cons]
        omega
      · rw [List.filter_cons_of_neg (by simpa using hK),List.map_cons,List.sum_cons,ite_eq_right ?_,
          Nat.mul_zero,Nat.zero_add]
        · exact h3
        · rintro ⟨R,hR,he⟩
          obtain ⟨a,d,k⟩ := K
          obtain ⟨hd,hk,_⟩ := hv _ List.mem_cons_self
          refine hK ⟨hd,hk,?_⟩
          by_contra hu
          have h4 : (Cert.mascara a d k).testBit (a+d*(k-1)) = true :=
            (Cert.mascara_bit hd _ _ _).mpr ⟨k-1,by omega,rfl⟩
          have h5 : (R &&& Cert.mascara a d k).testBit (a+d*(k-1)) = true := by
            rw [show R &&& Cert.mascara a d k = Cert.mascara a d k from he]
            exact h4
          rw [Nat.testBit_and,Nat.testBit_lt_two_pow ((hM.1 R hR).trans_le
            (Nat.pow_le_pow_right (by decide) (not_lt.mp hu))),Bool.false_and] at h5
          exact Bool.false_ne_true h5
  have h3 := Cert.activacion_cascos hM (L.filter fun K ↦ K.Vale v) (hL.filter _) fun K hK ↦ by
    simpa using (List.mem_filter.mp hK).2
  exact (Nat.add_le_add (sum_le_sum h1) (h2 L hv)).trans h3

/-! ### The assembly with one price per word -/

/-- `Cert.cobertura` with a price per word rather than per size: it is applied row by row. -/
lemma cobertura_palabra {L : List (ℕ × ℕ)} (hn : n ≤ k) (hL : ∀ x ∈ L, x.1 < 2^n)
    (h : ∀ R ∈ M, q R ≤ #(Cert.privadas n R) ∨
      ∃ g, (R,g) ∈ L ∧ q R ≤ #(Cert.privadas n R) + g) :
    ∑ R ∈ M, q R ≤ ∑ R ∈ M, #(Cert.privadas n R) +
      ∑ i ∈ range L.length, Cert.en Prod.snd L i * Cert.xF k n (Cert.emp k Prod.fst L) M i := by
  have h1 : ∀ R ∈ M, q R ≤ #(Cert.privadas n R) +
      ∑ i ∈ range L.length, Cert.en Prod.snd L i * Cert.xF k n (Cert.emp k Prod.fst L) {R} i := by
    intro R hR
    have := Cert.cobertura (M:={R}) (pr:=fun _ ↦ q R) hn hL (fun T hT ↦ by
      rw [mem_singleton.mp hT]; exact h R hR)
    rwa [sum_singleton,sum_singleton] at this
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  refine Nat.add_le_add_left (le_of_eq ?_) _
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum]
  congr 1
  unfold Cert.xF
  simp only [mem_singleton]
  rw [Finset.sum_ite_eq]

lemma legal_mayor (hv : v ≤ n) (hM : Cert.Legal v M) : Cert.Legal n M :=
  ⟨fun A hA ↦ (hM.1 A hA).trans_le (Nat.pow_le_pow_right (by decide) hv),hM.2⟩

open Cert in
/-- `Cert.montajeL` with a price per word and the triples of the board `[v]`. -/
theorem montaje_fuerte {tope e w0 P m NF NC Λ F0 C Gn Cn Fi SF SI SD : ℕ} {L : List (ℕ × ℕ)}
    {R : List Regla} {LC : List Casco} {LT : List Tramo}
    (hn : n ≤ k) (hk : 0 < k) (hv : v ≤ n) (hV : Legal v M) (h0 : 0 ∉ M)
    (hL : ∀ x ∈ L, x.1 < 2^n) (hLg : ∀ x ∈ L, x.2 ≤ tope) (hd : (L.map Prod.fst).Nodup)
    (hcob : ∀ A ∈ M, q A ≤ #(privadas n A) ∨ ∃ g, (A,g) ∈ L ∧ q A ≤ #(privadas n A) + g)
    (e1 : emp k Prod.fst L = F0) (e2 : emp k Prod.snd L = Gn) (e3 : L.length = NF)
    (c4 : cascosOk n LC = true) (c5 : Nat.beq (cascoV k LC) C = true)
    (c6 : Nat.beq (costeV k LC) Cn = true) (c7 : LC.length = NC)
    (hΛ : 0 < Λ) (c8 : faseOk k (2^n-1) F0 NF Λ LT = true) (c9 : faseTodas w0 LT Λ = true)
    (c10 : Nat.beq (faseV k LT) Fi = true)
    (hR : ∀ r ∈ R, r.Fiel k n F0 C)
    (hSF : (R.map (izqF k)).sum = SF) (hSI : (R.map (izqC k)).sum = SI)
    (hSD : (R.map (derC k)).sum = SD) (hP : (R.map paga).sum = P) (hm : (R.map masa).sum = m)
    (c11 : domina k NF (e * Gn) (SF + Fi) = true) (c12 : domina k NC SD (SI + e * Cn) = true)
    (c13 : m + faseMasa LT + e * (tope + n) < 2^(k-1)) :
    e * ∑ A ∈ M, q A ≤ e * #(ternas v) + P + w0 := by
  have hM := legal_mayor hv hV
  obtain ⟨hv,ho⟩ := cascosOk_fiel c4
  have e4 : emp k Casco.masc LC = C := by rw [← cascoV_eq]; exact Nat.eq_of_beq_eq_true c5
  have e5 : emp k Casco.coste LC = Cn := by rw [← costeV_eq]; exact Nat.eq_of_beq_eq_true c6
  have e6 : faseV k LT = Fi := Nat.eq_of_beq_eq_true c10
  have cob := cobertura_palabra (M:=M) (q:=q) hn hL hcob
  have act := activacion_menor hV (ho.imp fun h he => (he ▸ h).false) hv
  rw [← suma_cascos hn hv, e4, c7] at act
  rw [e1, e3] at cob
  have cert := certificado (e := e) (w0 := w0) (NF := NF) (NC := NC) (g := en Prod.snd L)
    (φ := fases LT) (d := en Casco.coste LC) (R := R) hk hM
    (e1 ▸ tabla_inyectiva hn hL h0 hd)
    (fun j hj => by
      rw [← e4, pal_emp hn fun K hK => (Casco.masc_pa (hv K hK)).2] at hj ⊢
      cases h : LC[j]? with
      | none => rw [h] at hj; exact absurd rfl hj
      | some K => exact (Casco.masc_pa (hv K (List.mem_of_getElem? h))).1)
    hR hSF hSI hSD hP hm
    (fun i _ => by
      have h1 := Nat.mul_le_mul_left e (en_cota (f := Prod.snd) hLg i)
      rw [Nat.mul_add] at c13
      omega)
    (fun i _ => by have := fases_cota LT i; omega)
    (fun j _ => by
      have h1 := Nat.mul_le_mul_left e
        (en_cota (f := Casco.coste) (fun K hK => Casco.coste_lt (hv K hK)) j)
      rw [Nat.mul_add] at c13
      omega)
    (by omega)
    (by rw [← faseV_eq fun t ht => (faseOk_mem c8 t ht).2.1, ← e3, ← vec_en, e2, e6, e3]; exact c11)
    (by rw [← c7, ← vec_en, e5, c7]; exact c12)
    (fase_fiel hM hΛ c8 c9)
  have h1 := Nat.mul_le_mul_left e cob
  have h2 := Nat.mul_le_mul_left e act
  rw [Nat.mul_add] at h1 h2
  omega

/-! ### The intrinsic triples are the private triples -/

lemma sorted_three (hc : #A = 3) : ∃ a b c, a < b ∧ b < c ∧ A = {a,b,c} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  rcases lt_or_gt_of_ne hxy with h1|h1 <;> rcases lt_or_gt_of_ne hxz with h2|h2 <;>
    rcases lt_or_gt_of_ne hyz with h3|h3
  · exact ⟨x,y,z,h1,h3,rfl⟩
  · exact ⟨x,z,y,h2,h3,by ext w; simp only [mem_insert,mem_singleton]; tauto⟩
  · omega
  · exact ⟨z,x,y,h2,h1,by ext w; simp only [mem_insert,mem_singleton]; tauto⟩
  · exact ⟨y,x,z,h1,h2,by ext w; simp only [mem_insert,mem_singleton]; tauto⟩
  · omega
  · exact ⟨y,z,x,h3,h2,by ext w; simp only [mem_insert,mem_singleton]; tauto⟩
  · exact ⟨z,y,x,h3,h1,by ext w; simp only [mem_insert,mem_singleton]; tauto⟩

lemma price_le_privadas (hs : S ⊆ Icc 1 n) : price S ≤ #(Cert.privadas n (word S)) := by
  let f : ℕ × ℕ × ℕ → Row := fun t ↦ {t.1+1,t.1+t.2.1+1,t.1+t.2.2+1}
  have hsub : intrinsic S ⊆ (Cert.privadas n (word S)).image f := by
    intro A hA
    obtain ⟨⟨hAS,hc⟩,hn⟩ := mem_intrinsic.mp hA
    have hbad := intrinsic_bad hA
    obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_three hc
    have ha := hAS (show a ∈ ({a,b,c} : Row) by simp)
    have hb := hAS (show b ∈ ({a,b,c} : Row) by simp)
    have hc := hAS (show c ∈ ({a,b,c} : Row) by simp)
    have h1 := mem_Icc.mp (hs ha)
    have h3 := mem_Icc.mp (hs hc)
    refine mem_image.mpr ⟨(a-1,b-a,c-a),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
    · simp only [mem_product,mem_range]
      omega
    · exact ⟨by change 0 < b-a; omega,by change b-a < c-a; omega,by change a-1+(c-a) < n; omega,
        fun he ↦ hbad (good_three hab (by change 2*(b-a) = c-a at he; omega))⟩
    · exact (word_bit hs _).mpr (by change a-1+1 ∈ S; rwa [show a-1+1 = a by omega])
    · exact (word_bit hs _).mpr (by change a-1+(b-a)+1 ∈ S; rwa [show a-1+(b-a)+1 = b by omega])
    · exact (word_bit hs _).mpr (by change a-1+(c-a)+1 ∈ S; rwa [show a-1+(c-a)+1 = c by omega])
    · intro hcas
      change Cert.Casca (word S) (a-1) (b-a) (c-a) at hcas
      have hg : 0 < Nat.gcd (b-a) (c-a) := Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨u,hu⟩ := Nat.gcd_dvd_left (b-a) (c-a)
      obtain ⟨v,hv⟩ := Nat.gcd_dvd_right (b-a) (c-a)
      have huv : u < v := by
        by_contra hc
        have := Nat.mul_le_mul_left (Nat.gcd (b-a) (c-a)) (not_lt.mp hc)
        omega
      refine hn ((hull_min (P:=Check.runs a (Nat.gcd (b-a) (c-a)) (v+1))
        (Diagram.run_good a hg (Nat.succ_pos _)) ⟨a,by simp⟩ ?_).trans ?_)
      · simp only [insert_subset_iff,singleton_subset_iff,Check.runs,mem_image,mem_range]
        exact ⟨⟨0,by omega,by simp⟩,⟨u,by omega,by omega⟩,⟨v,by omega,by omega⟩⟩
      · intro z hz
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
        have ht := mem_range.mp ht
        have h4 := hcas t (by
          have := Nat.mul_le_mul_left (Nat.gcd (b-a) (c-a)) (show t ≤ v by omega)
          omega)
        have h5 := (word_bit hs _).mp h4
        rwa [show a-1+Nat.gcd (b-a) (c-a)*t+1 = a+Nat.gcd (b-a) (c-a)*t by omega] at h5
    · change ({a-1+1,a-1+(b-a)+1,a-1+(c-a)+1} : Row) = {a,b,c}
      rw [show a-1+1 = a by omega,show a-1+(b-a)+1 = b by omega,show a-1+(c-a)+1 = c by omega]
  exact (card_le_card hsub).trans card_image_le

/-! ### Reflection and pivot -/

lemma flip_intrinsic (hs : S ⊆ Icc 1 n) (hA : A ∈ intrinsic S) :
    flipRow n A ∈ intrinsic (flipRow n S) := by
  obtain ⟨⟨hAS,hc⟩,hn⟩ := mem_intrinsic.mp hA
  have hAb := hAS.trans hs
  have hcard : #(flipRow n A) = 3 := (Cert.flip_card hAb).trans hc
  refine mem_intrinsic.mpr ⟨⟨image_subset_image hAS,hcard⟩,fun hu ↦ hn ?_⟩
  have h1 := Reflection.good (hu.trans (Reflection.sub hs))
    (hull_good (card_pos.mp (show 0 < #(flipRow n A) by omega)))
  have h2 : flipRow n (flipRow n A) ⊆ flipRow n (hull (flipRow n A)) :=
    image_subset_image (sub_hull _)
  have h3 : flipRow n (hull (flipRow n A)) ⊆ flipRow n (flipRow n S) := image_subset_image hu
  rw [Reflection.invol hAb] at h2
  rw [Reflection.invol hs] at h3
  exact (hull_min h1 (card_pos.mp (by omega)) h2).trans h3

lemma price_flip (hs : S ⊆ Icc 1 n) : price (flipRow n S) = price S := by
  have key : ∀ T ⊆ Icc 1 n, price T ≤ price (flipRow n T) := by
    intro T hT
    refine card_le_card_of_injOn (flipRow n) (fun A hA ↦ flip_intrinsic hT hA) ?_
    intro A hA B hB he
    have h1 := Reflection.invol ((mem_intrinsic.mp hA).1.1.trans hT)
    have h2 := Reflection.invol ((mem_intrinsic.mp hB).1.1.trans hT)
    exact h1.symm.trans ((congrArg (flipRow n) he).trans h2)
  have h1 := key _ (Reflection.sub hs)
  rw [Reflection.invol hs] at h1
  exact le_antisymm h1 (key S hs)

/-- `Cert.pivote` preserving any sum invariant under reflection, not only those depending on size. -/
lemma pivote_fuerte (hh : n ≤ 2*h) (hf : IsArithInterSet n F) (hne : ∀ S ∈ F, S.Nonempty)
    {f : Row → ℕ} (hi : ∀ S ⊆ Icc 1 n, f (flipRow n S) = f S) :
    ∃ G : Family, IsArithInterSet n G ∧ ∑ S ∈ G, f S = ∑ S ∈ F, f S ∧
      ∀ S ∈ G, ∃ i ∈ S, i ≤ h := by
  by_cases hc : ∀ S ∈ F, ∃ i ∈ S, i ≤ h
  · exact ⟨F,hf,rfl,hc⟩
  push Not at hc
  obtain ⟨S0,h0,hS0⟩ := hc
  refine ⟨flipFamily n F,Reflection.legal hf,?_,?_⟩
  · rw [flipFamily,sum_image]
    · exact sum_congr rfl fun S hS ↦ hi S (board_sub hf S hS)
    · intro S hS T hT he
      exact (Reflection.invol (board_sub hf S hS)).symm.trans
        ((congrArg (flipRow n) he).trans (Reflection.invol (board_sub hf T hT)))
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    have : ∃ i ∈ T, i ∈ S0 := by
      by_cases he : T = S0
      · obtain ⟨i,hi⟩ := hne T hT
        exact ⟨i,hi,he ▸ hi⟩
      · obtain ⟨i,hi⟩ := good_nonempty (hf.2 hT h0 he)
        exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
    obtain ⟨i,hi,hi0⟩ := this
    have h1 := hS0 i hi0
    exact ⟨mirror n i,mem_image_of_mem _ hi,by unfold mirror; omega⟩

/-! ### From the certificate to the statement `Tope` -/

lemma flat_six (p : ℕ) (S : Row) : flat p (fun S ↦ 6 ≤ #S) S = if 6 ≤ #S then p else 0 := by
  unfold flat
  by_cases h : 6 ≤ #S
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]

/-- **Strong form of `Cert.Datos.cotaL`**, with the same checks: for every legal family, whatever
    the sizes of its rows, `Σ max (p·[six or more], f(S)) ≤ D₃(v) + U`, where `[v]` is any
    board containing the family, `v ≤ N`. -/
theorem datos_fuerte (D : Cert.Datos) {R : List Cert.Regla} {Sh : List Cert.Forma}
    {SF SI SD P m Q h T N p0 : ℕ} (hC : Cert.Completa N p0 Sh) (hp : D.tope ≤ p0) (hnN : D.n ≤ N)
    (h1 : D.okL h Sh = true) (h5 : D.okC = true) (h6 : D.okT = true)
    (hR : ∀ r ∈ R, r.Fiel D.k D.n D.F D.C)
    (hSF : (R.map (Cert.izqF D.k)).sum = SF) (hSI : (R.map (Cert.izqC D.k)).sum = SI)
    (hSD : (R.map (Cert.derC D.k)).sum = SD) (hP : (R.map Cert.paga).sum = P)
    (hm : (R.map Cert.masa).sum = m) (h7 : D.okD SF SI SD P m Q = true) (hh : D.n ≤ 2*h)
    (hv : v ≤ D.n) (hT : #(Cert.ternas v) ≤ T) {F : Family} (hf : IsArithInterSet v F) :
    D.e * ∑ S ∈ F, max (flat D.tope (fun S ↦ 6 ≤ #S) S) (price S) ≤ D.e*T + Q := by
  obtain ⟨n,k,a,m0,R0,tope,e,w0,NF,NC,per,pr,F0,C,Gn,Cn,Fi,LC,LT⟩ := D
  dsimp only at *
  change (Nat.beq (Cert.tablaL k n h tope Sh) F0 && (Nat.beq (Cert.ganaL k n h tope Sh) Gn &&
    Nat.beq (Cert.cuentaL n h tope Sh) NF)) = true at h1
  change (Cert.cascosOk n LC && (Nat.beq (Cert.cascoV k LC) C && (Nat.beq (Cert.costeV k LC) Cn &&
    Nat.beq LC.length NC))) = true at h5
  change (Nat.blt 0 per && (Cert.faseOk k (2^n-1) F0 NF per LT && (Cert.faseTodas w0 LT per &&
    Nat.beq (Cert.faseV k LT) Fi))) = true at h6
  change ((Nat.blt 0 k && (Nat.ble n k && (Nat.blt n a && Nat.blt (Cert.paresL n).length (2^a-1)))) &&
    (Nat.blt (m + Cert.faseMasa LT + e * (tope + n)) (2^(k-1)) && (Nat.ble (P + w0) Q &&
      (Cert.domina k NF (e * Gn) (SF + Fi) && Cert.domina k NC SD (SI + e * Cn))))) = true at h7
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h1 h5 h6 h7
  obtain ⟨a1,a2,a3⟩ := h1
  obtain ⟨c4,c5,c6,c7⟩ := h5
  obtain ⟨d1,d2,d3,d4⟩ := h6
  obtain ⟨⟨hk,b1,_,_⟩,b4,b5,b6,b7⟩ := h7
  let f : Row → ℕ := fun S ↦ max (flat tope (fun S ↦ 6 ≤ #S) S) (price S)
  -- The empty row contributes nothing.
  have hz : ∑ S ∈ F, f S = ∑ S ∈ F.filter Finset.Nonempty, f S := by
    refine (sum_filter_of_ne fun S _ hS ↦ ?_).symm
    by_contra hu
    rw [not_nonempty_iff_eq_empty.mp hu] at hS
    exact hS (by simp [f,flat,price,intrinsic])
  obtain ⟨G,g1,g2,g3⟩ := pivote_fuerte (hv.trans hh) (legal_sub hf (filter_subset Finset.Nonempty F))
    (fun S hS ↦ (mem_filter.mp hS).2) (f:=f) (fun S hS ↦ by
      change max (flat _ _ _) (price (flipRow v S)) = max (flat _ _ _) (price S)
      rw [price_flip hS,flat_six,flat_six,Cert.flip_card hS])
  have hb0 := board_sub g1
  have hb : ∀ S ∈ G, S ⊆ Icc 1 n := fun S hS ↦ (hb0 S hS).trans (Icc_subset_Icc_right hv)
  have hw : ∀ A ∈ Cert.palabras G, 0 < A &&& (2^h-1) := fun A hA ↦ by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    exact Cert.toca (hb S hS) (g3 S hS)
  have hV := Cert.legal_palabras g1
  have hM := legal_mayor hv hV
  let q : ℕ → ℕ := fun A ↦ max (if 6 ≤ Cert.tam n A then tope else 0) #(Cert.privadas n A)
  have key := montaje_fuerte (q:=q) (L:=Cert.filasL n h tope Sh) b1 hk hv hV
    (fun hc ↦ by simpa using hw 0 hc) (Cert.filasL_lt hC)
    (fun x hx ↦ by obtain ⟨_,_,_,_,rfl⟩ := Cert.mem_filasL.mp hx; exact Nat.sub_le _ _)
    (Cert.filasL_nodup hC) (fun A hA ↦ by
      change max _ _ ≤ _ ∨ ∃ g, _ ∧ max _ _ ≤ _
      split_ifs with h6
      · rcases Cert.cobertura_larga hC hp hnN (hM.1 A hA) h6 (hw A hA) with h8|⟨g,h8,h9⟩
        · exact Or.inl (max_le h8 (le_refl _))
        · exact Or.inr ⟨g,h8,max_le h9 (Nat.le_add_right _ _)⟩
      · exact Or.inl (max_le (Nat.zero_le _) (le_refl _)))
    (Cert.tablaL_eq.symm.trans a1) ((Cert.ganaL_eq hk).symm.trans a2)
    (Cert.cuentaL_eq.symm.trans a3)
    c4 (by rw [c5]; exact Nat.beq_refl _) (by rw [c6]; exact Nat.beq_refl _) c7 d1 d2 d3
    (by rw [d4]; exact Nat.beq_refl _) hR hSF hSI hSD hP hm b6 b7 b4
  have h8 : ∑ S ∈ G, f S ≤ ∑ A ∈ Cert.palabras G, q A := by
    rw [Cert.palabras,sum_image fun S hS T hT he ↦ word_inj (hb S hS) (hb T hT) he]
    refine sum_le_sum fun S hS ↦ ?_
    change max (flat _ _ _) (price S) ≤ max _ _
    rw [Cert.tam_word (hb S hS),flat_six]
    exact max_le_max (le_refl _) (price_le_privadas (hb S hS))
  change e * ∑ S ∈ F, f S ≤ _
  rw [hz,← g2]
  have h9 := Nat.mul_le_mul_left e h8
  have h10 := Nat.mul_le_mul_left e hT
  omega

/-! ### The certificates already converted -/

lemma ternas_bad (hn : n ≤ 38) : #(Cert.ternas n) ≤ badCount n :=
  (Cert.ternas_card n).trans_eq ((by decide +kernel : ∀ n ≤ 38, Cert.ternasN n = badCount n) n hn)

/-- `rows35`, for every board of at most 35 sites. -/
theorem largas_35 : Largas 35 15 2273 := by
  intro n hn F hf
  have h : 100000 * ∑ S ∈ F, max (flat 15 (fun S ↦ 6 ≤ #S) S) (price S) ≤
      100000*badCount n + 227399251 :=
    datos_fuerte Cert.Filas35.D Cert.completa38 (by change 15 ≤ 15; omega) (by change 35 ≤ 38; omega)
      Cert.Filas35.k1 Cert.Filas35.k4 Cert.Filas35.k5 Cert.Filas35D.total.fiel Cert.Filas35D.total.f
      Cert.Filas35D.total.i Cert.Filas35D.total.d Cert.Filas35D.total.p Cert.Filas35D.total.m
      Cert.Filas35.k7 (by change 35 ≤ 2*18; omega) hn (ternas_bad (by omega)) hf
  simp only [load_one]
  omega

/-- `rows38`, for every board of at most 38 sites. -/
theorem largas_38 : Largas 38 15 2517 := by
  intro n hn F hf
  have h : 10000000 * ∑ S ∈ F, max (flat 15 (fun S ↦ 6 ≤ #S) S) (price S) ≤
      10000000*badCount n + 25179999513 :=
    datos_fuerte Cert.Filas38.D Cert.completa38 (by change 15 ≤ 15; omega) (by change 38 ≤ 38; omega)
      Cert.Filas38.k1 Cert.Filas38.k4 Cert.Filas38.k5 Cert.Filas38D.total.fiel Cert.Filas38D.total.f
      Cert.Filas38D.total.i Cert.Filas38D.total.d Cert.Filas38D.total.p Cert.Filas38D.total.m
      Cert.Filas38.k7 (by change 38 ≤ 2*19; omega) hn (ternas_bad (by omega)) hf
  simp only [load_one]
  omega

/-- `TablaSeis` from the two certificates taken as hypotheses. -/
theorem tabla_resto (h28 : Largas 28 14 1381) (h37 : Largas 37 15 2151) : TablaSeis :=
  ⟨h28,largas_35,h37,largas_38⟩

/-- **Proved without hypotheses:** for 26 to 38 no strict family has all its rows of six or more
    sites. The certificate at 38 suffices. -/
theorem filas_seis (h1 : 26 ≤ n) (h2 : n ≤ 38) (hs : Strict n F) (h6 : ∀ S ∈ F, 6 ≤ #S) : False :=
  largas_38.closed h2 hs (by interval_cases n <;> decide) h6

/-- **Proved without hypotheses:** for 29 to 35, in a strict family whose rows have four or more sites,
    no pair lies in all rows of five or fewer sites. The certificate at 35 suffices. -/
theorem rr_cinco (h1 : 29 ≤ n) (h2 : n ≤ 35) (hs : Strict n F) (h4 : ∀ S ∈ F, 4 ≤ #S) : rr n F ≤ 5 :=
  largas_35.rr_le (r:=13) paleta_45 h2 (by omega) (by interval_cases n <;> decide) hs h4

/-- lem:five:quartet at `n = 21`, with `Q = 41`: a first step towards `Veinte.reserva`. -/
theorem quartet_21 (hf : IsArithInterSet 21 F) (h4 : ∀ S ∈ F, 4 ≤ #S) :
    3*#F + 2*41 ≤ 3*erdos_272.answer 21 + 2 + 2*#(ofSize F 4) := by
  have h1 := Cert.Filas21.filas21 hf h4
  have h2 : erdos_272.answer 21 = 216 := by decide
  have h3 : #(F.filter fun S ↦ #S = 4) = #(ofSize F 4) := rfl
  omega

end Erdos272.Plano

#print axioms Erdos272.Plano.datos_fuerte
#print axioms Erdos272.Plano.largas_35
#print axioms Erdos272.Plano.largas_38
#print axioms Erdos272.Plano.filas_seis
#print axioms Erdos272.Plano.rr_cinco
#print axioms Erdos272.Plano.quartet_21
