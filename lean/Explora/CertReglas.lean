import Explora.CertPalabra

/-! Meaning of the rules accepted by `legal`, and the inequality each one gives for a legal family. -/
namespace Cert

variable {α : Type*} {k n W F C G s c p : ℕ} {A l : List ℕ}

/-- Word `i` of a table with fields of `k` bits. -/
noncomputable abbrev pal (k n T i : ℕ) : ℕ := palabra k (2^n-1) T i

lemma pal_eq (T i : ℕ) : pal k n T i = (T >>> (k*i)) % 2^n := by
  change (T >>> (k*i)) &&& (2^n-1) = _
  exact Nat.and_two_pow_sub_one_eq_mod _ _

lemma pal_lt (T i : ℕ) : pal k n T i < 2^n := by
  rw [pal_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos n)

lemma emp_map {f : α → ℕ} {g : ℕ → α} (L : List ℕ) : emp W f (L.map g) = emp W (f ∘ g) L := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons, emp_cons, emp_cons, ih]; rfl

lemma emp_cero (m : ℕ) : emp W id (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, emp_cons, ih]; rfl

lemma sitios_succ : sitios (s+1) c p =
    (c + (p &&& 65535)) :: sitios s (c + (p &&& 65535) + 1) (p >>> 16) := rfl

lemma sitios_length : (sitios s c p).length = s := by
  induction s generalizing c p with
  | zero => rfl
  | succ s ih => rw [sitios_succ, List.length_cons, ih]

lemma sitios_cota : ∀ i ∈ sitios s c p, c ≤ i := by
  induction s generalizing c p with
  | zero => intro i hi; exact absurd hi List.not_mem_nil
  | succ s ih =>
    intro i hi
    rw [sitios_succ] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := ih i hi; omega

/-- The indices of a rule are strictly increasing. -/
lemma sitios_orden : (sitios s c p).Pairwise (· < ·) := by
  induction s generalizing c p with
  | zero => exact List.Pairwise.nil
  | succ s ih =>
    rw [sitios_succ, List.pairwise_cons]
    exact ⟨fun i hi => by have := sitios_cota i hi; omega, ih⟩

lemma junta_eq (L : List ℕ) : junta k (2^n-1) W F L = emp W (pal k n F) L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change pal k n F i + (junta k (2^n-1) W F L) <<< W = _
    rw [ih, Nat.shiftLeft_eq, emp_cons]; ring

/-- Fieldwise intersections of `A` with the initial part `l`, padded with zeros. -/
def cruz (A l : List ℕ) : List ℕ :=
  List.zipWith (· &&& ·) A l ++ List.replicate (A.length - l.length) 0

lemma cruz_length (h : l.length ≤ A.length) : (cruz A l).length = A.length := by
  rw [cruz, List.length_append, List.length_zipWith, List.length_replicate]; omega

lemma emp_cruz (hA : ∀ x ∈ A, x < 2^W) (hl : ∀ x ∈ l, x < 2^W) (h : l.length ≤ A.length) :
    emp W id A &&& emp W id l = emp W id (cruz A l) := by
  induction A generalizing l with
  | nil =>
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [cruz]
  | cons a A ih =>
    cases l with
    | nil => simp [cruz, emp_cero]
    | cons b l =>
      have h1 : a < 2^W := hA a List.mem_cons_self
      have h2 : b < 2^W := hl b List.mem_cons_self
      have h3 := ih (l := l) (fun y hy => hA y (List.mem_cons_of_mem _ hy))
        (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by simpa using h)
      have h4 : cruz (a::A) (b::l) = (a &&& b) :: cruz A l := by simp [cruz]
      rw [h4, emp_cons, emp_cons, emp_cons, ← h3]
      simp only [id_eq]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
        Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ h2)]
      split <;> simp

/-- All the blocks of pairs of a list of words. -/
def cruces (A : List ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: l => cruz A l ++ cruces A l

lemma cruces_length (h : l.length ≤ A.length) : (cruces A l).length = A.length * l.length := by
  induction l with
  | nil => simp [cruces]
  | cons x l ih =>
    have h1 : l.length ≤ A.length := by rw [List.length_cons] at h; omega
    rw [cruces, List.length_append, cruz_length h1, ih h1, List.length_cons]; ring

lemma pares_eq (hn : n ≤ W) {I : List ℕ} (hA : ∀ x ∈ A, x < 2^n) (h : I.length ≤ A.length) :
    pares k (2^n-1) W F (emp W id A) (W*A.length) I = emp W id (cruces A (I.map (pal k n F))) := by
  have h2 : 2^n ≤ 2^W := Nat.pow_le_pow_right (by decide) hn
  induction I with
  | nil => rfl
  | cons i I ih =>
    have h1 : I.length ≤ A.length := by rw [List.length_cons] at h; omega
    have h1' : (I.map (pal k n F)).length ≤ A.length := by rwa [List.length_map]
    change (emp W id A &&& junta k (2^n-1) W F I) +
      (pares k (2^n-1) W F (emp W id A) (W*A.length) I) <<< (W*A.length) = _
    rw [ih h1, List.map_cons, cruces, emp_append, cruz_length h1', junta_eq,
      show emp W (pal k n F) I = emp W id (I.map (pal k n F)) by rw [emp_map]; rfl,
      emp_cruz (fun x hx => (hA x hx).trans_le h2) ?_ h1', Nat.shiftLeft_eq]
    · ring
    · intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact (pal_lt _ _).trans_le h2

lemma cruz_mem {i : ℕ} (hi : i < A.length) (hj : i < l.length) :
    A[i] &&& l[i] ∈ cruz A l := by
  refine List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩)
  · rw [List.length_zipWith]; omega
  · rw [List.getElem_zipWith]

lemma cruces_sufijo {v : ℕ} {l' : List ℕ} (h : (v :: l') <:+ l) : ∀ z ∈ cruz A l', z ∈ cruces A l := by
  induction l with
  | nil => exact absurd (List.eq_nil_of_suffix_nil h) (by simp)
  | cons x l ih =>
    intro z hz
    rcases List.suffix_cons_iff.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (ih h z hz)

/-- Each pair of the rule appears in its block. -/
lemma cruces_parejas : A.Pairwise fun x y => x &&& y ∈ cruces A A := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 : j - i - 1 < A.length := by omega
  have h2 : (A[j-i-1] :: A.drop (j-i)) <:+ A := by
    have e := List.drop_eq_getElem_cons h1
    rw [show j-i-1+1 = j-i by omega] at e
    exact e ▸ List.drop_suffix _ _
  have h3 : i < (A.drop (j-i)).length := by rw [List.length_drop]; omega
  have h4 := cruces_sufijo h2 _ (cruz_mem (A := A) hi h3)
  rwa [List.getElem_drop, show A[j-i+i]'(by omega) = A[j] by congr 1; omega] at h4

/-! ### Meaning of a rule -/

/-- What the checker guarantees about a rule. -/
structure Fiel (k n F C s p a b : ℕ) : Prop where
  par : (sitios s 0 p).Pairwise fun i j =>
    pal k n F i &&& pal k n F j = 0 ∨ ¬ PA (pal k n F i &&& pal k n F j)
  izq : ∀ a', a = a'+1 → ∀ i ∈ sitios s 0 p,
    pal k n F i &&& pal k n C a' ≠ 0 ∧ ¬ PA (pal k n F i &&& pal k n C a')
  der : ∀ b', b = b'+1 → (∀ i ∈ sitios s 0 p, pal k n F i &&& pal k n C b' = pal k n C b') ∧
    ∀ a', a = a'+1 → pal k n C a' &&& pal k n C b' = pal k n C b'

def Regla.Fiel (k n F C : ℕ) : Regla → Prop
  | .mk _ s p a b => Cert.Fiel k n F C s p a b

/-- Fields of the block of a rule. -/
noncomputable def bloque (k n F C : ℕ) : Regla → List ℕ
  | .mk _ s p a _ =>
    (match a with
      | 0 => List.replicate s 0
      | a+1 => (sitios s 0 p).map fun i => pal k n F i &&& pal k n C a) ++
    cruces ((sitios s 0 p).map (pal k n F)) ((sitios s 0 p).map (pal k n F))

lemma bloque_length (r : Regla) : (bloque k n F C r).length = campos r := by
  obtain ⟨w,s,p,a,b⟩ := r
  have h1 : ((sitios s 0 p).map (pal k n F)).length = s := by rw [List.length_map, sitios_length]
  change _ = s * (s+1)
  cases a with
  | zero =>
    rw [bloque, List.length_append, cruces_length le_rfl, h1, List.length_replicate]; ring
  | succ a =>
    rw [bloque, List.length_append, cruces_length le_rfl, h1, List.length_map, sitios_length]; ring

lemma bloque_lt (r : Regla) : ∀ x ∈ bloque k n F C r, x < 2^n := by
  have h0 : ∀ A l : List ℕ, (∀ x ∈ l, x < 2^n) → ∀ x ∈ cruz A l, x < 2^n := by
    intro A l hl x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_zipWith]
      exact Nat.and_lt_two_pow _ (hl _ (List.getElem_mem _))
    · rw [(List.mem_replicate.mp hx).2]; exact Nat.two_pow_pos n
  have h1 : ∀ A l : List ℕ, (∀ x ∈ l, x < 2^n) → ∀ x ∈ cruces A l, x < 2^n := by
    intro A l hl
    induction l with
    | nil => intro x hx; exact absurd hx List.not_mem_nil
    | cons y l ih =>
      have hl' := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h0 A l hl' x hx
      · exact ih hl' x hx
  obtain ⟨w,s,p,a,b⟩ := r
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · cases a with
    | zero => rw [(List.mem_replicate.mp hx).2]; exact Nat.two_pow_pos n
    | succ a =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.and_lt_two_pow _ (pal_lt _ _)
  · refine h1 _ _ ?_ x hx
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact pal_lt _ _

lemma unos_por (hW : 0 < W) (K : ℕ) {I : List ℕ} (hs : I.length = s) :
    K * unos W s = emp W (fun _ => K) I := by
  rw [unos_eq hW s hs, emp_mul]
  exact emp_congr fun _ _ => Nat.mul_one K

lemma parejas_eq (hW : 0 < W) (hn : n ≤ W) (r : Regla) :
    parejas k (2^n-1) W F C r = emp W id (bloque k n F C r) := by
  have h2 : 2^n ≤ 2^W := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨w,s,p,a,b⟩ := r
  let I := sitios s 0 p
  let A := I.map (pal k n F)
  have hI : I.length = s := sitios_length
  have hA : A.length = s := by rw [List.length_map, hI]
  have e1 : junta k (2^n-1) W F I = emp W id A := by rw [junta_eq, emp_map]; rfl
  have e2 : pares k (2^n-1) W F (junta k (2^n-1) W F I) (W*s) I = emp W id (cruces A A) := by
    rw [e1, ← hA]
    refine pares_eq hn ?_ (by rw [hA, hI])
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact pal_lt _ _
  have e3 : parejas k (2^n-1) W F C (.mk w s p a b) =
      (match a with
        | 0 => 0
        | a+1 => junta k (2^n-1) W F I &&& (pal k n C a * unos W s)) +
      (pares k (2^n-1) W F (junta k (2^n-1) W F I) (W*s) I) <<< (W*s) := by
    cases a <;> rfl
  rw [e3, e2, Nat.shiftLeft_eq]
  cases a with
  | zero =>
    rw [bloque, emp_append, emp_cero, List.length_replicate]
    change 0 + emp W id (cruces A A) * _ = 0 + _ * emp W id (cruces A A)
    ring
  | succ a =>
    rw [bloque, emp_append, List.length_map, sitios_length, emp_map]
    dsimp only
    rw [junta_eq, unos_por hW _ hI, emp_and (fun i _ => (pal_lt _ _).trans_le h2)
      (fun i _ => (pal_lt _ _).trans_le h2)]
    change emp W _ I + emp W id (cruces A A) * _ = emp W _ I + _ * emp W id (cruces A A)
    rw [mul_comm (emp W id (cruces A A))]
    rfl

/-! ### Trees of rules -/

def hojas {α : Type} : Arbol α → List α
  | .hoja x => [x]
  | .nodo a b => hojas a ++ hojas b

lemma pliega_suma {α : Type} (f : α → ℕ) (t : Arbol α) :
    pliega f Nat.add t = ((hojas t).map f).sum := by
  induction t with
  | hoja x => simp [hojas, pliega]
  | nodo a b ha hb =>
    change pliega f Nat.add a + pliega f Nat.add b = _
    rw [ha, hb, hojas, List.map_append, List.sum_append]

lemma pliega_y {α : Type} (f : α → Bool) (t : Arbol α) :
    pliega f Bool.and t = true ↔ ∀ r ∈ hojas t, f r = true := by
  induction t with
  | hoja x => simp [hojas, pliega]
  | nodo a b ha hb =>
    change (pliega f Bool.and a && pliega f Bool.and b) = true ↔ _
    rw [Bool.and_eq_true, ha, hb, hojas]
    simp only [List.mem_append]
    constructor
    · rintro ⟨h1,h2⟩ r (h|h)
      · exact h1 r h
      · exact h2 r h
    · exact fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩

noncomputable def bloques (k n F C : ℕ) (t : Arbol Regla) : List ℕ := (hojas t).flatMap (bloque k n F C)

lemma bloques_length (t : Arbol Regla) : (bloques k n F C t).length = cuantos t := by
  rw [cuantos, pliega_suma, bloques, List.length_flatMap]
  congr 1
  exact List.map_congr_left fun r _ => bloque_length r

lemma todas_eq (hW : 0 < W) (hn : n ≤ W) (t : Arbol Regla) :
    todas k (2^n-1) W F C t = emp W id (bloques k n F C t) := by
  induction t with
  | hoja r =>
    change parejas k (2^n-1) W F C r = _
    rw [parejas_eq hW hn, bloques, hojas]; simp
  | nodo a b ha hb =>
    change todas k (2^n-1) W F C a + (todas k (2^n-1) W F C b) <<< (W * cuantos a) = _
    have : bloques k n F C (.nodo a b) = bloques k n F C a ++ bloques k n F C b := by
      rw [bloques, hojas, List.flatMap_append]; rfl
    rw [this, emp_append, ha, hb, bloques_length, Nat.shiftLeft_eq, mul_comm (2^_)]

/-- **Soundness of a block of rules.** -/
theorem legal_fiel {t : Arbol Regla} (h4 : 4 ≤ n) (hG : n ≤ 2*G+2) (hW : n + G + 1 ≤ W)
    (h : legal k (2^n-1) W F C G t = true) : ∀ r ∈ hojas t, r.Fiel k n F C := by
  have hW0 : 0 < W := by omega
  have hn : 2^n ≤ 2^(W-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn' : 2^(W-1) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  rw [legal, Bool.and_eq_true, pliega_y, todas_eq hW0 (by omega), ← bloques_length (k := k) (n := n) (F := F) (C := C)] at h
  have ht := torcidos_fiel h4 (by
    intro x hx
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hx
    exact bloque_lt r x hr) hG hW h.2
  intro r hr
  have hr' : ∀ x ∈ bloque k n F C r, x = 0 ∨ ¬ PA x :=
    fun x hx => ht x (List.mem_flatMap.mpr ⟨r,hr,hx⟩)
  have hv := h.1 r hr
  obtain ⟨w,s,p,a,b⟩ := r
  let I := sitios s 0 p
  have hI : I.length = s := sitios_length
  have hjK : ∀ K, junta k (2^n-1) W F I &&& (K * unos W s) =
      emp W (fun i => pal k n F i &&& K) I ∨ ¬ K < 2^W := by
    intro K
    by_cases hK : K < 2^W
    · left
      rw [junta_eq, unos_por hW0 K hI]
      exact emp_and (fun i _ => (pal_lt _ _).trans_le (hn.trans hn')) (fun _ _ => hK)
    · exact Or.inr hK
  have hjC : ∀ K, K < 2^n → junta k (2^n-1) W F I &&& (K * unos W s) =
      emp W (fun i => pal k n F i &&& K) I := by
    intro K hK
    rcases hjK K with h | h
    · exact h
    · exact absurd (hK.trans_le (hn.trans hn')) h
  constructor
  · have h1 := cruces_parejas (A := I.map (pal k n F))
    rw [List.pairwise_map] at h1
    exact h1.imp fun {i j} hij => hr' _ (List.mem_append_right _ hij)
  · rintro a' rfl i hi
    refine ⟨?_, ?_⟩
    · have h1 : positivos (1 <<< (W-1)) (unos W s)
          (junta k (2^n-1) W F I &&& (pal k n C a' * unos W s)) = true := by
        have : ((positivos (1 <<< (W-1)) (unos W s)
          (junta k (2^n-1) W F I &&& (pal k n C a' * unos W s))) && _) = true := hv
        rw [Bool.and_eq_true] at this
        exact this.1
      rw [hjC _ (pal_lt _ _), unos_eq hW0 s hI, Nat.shiftLeft_eq, one_mul] at h1
      exact (positivos_fiel hW0 (fun i _ => (Nat.and_lt_two_pow _ (pal_lt _ _)).trans_le hn) h1 i hi).ne'
    · have h1 := hr' (pal k n F i &&& pal k n C a')
        (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
      rcases h1 with h1 | h1
      · intro hc; exact hc.ne_zero h1
      · exact h1
  · rintro b' rfl
    have h1 : ((junta k (2^n-1) W F I &&& (pal k n C b' * unos W s)) == (pal k n C b' * unos W s)) = true ∧
        ∀ a', a = a'+1 → pal k n C a' &&& pal k n C b' = pal k n C b' := by
      have h2 : (_ && ((Nat.beq (junta k (2^n-1) W F I &&& (pal k n C b' * unos W s)) (pal k n C b' * unos W s)) &&
        (Nat.rec true (fun a _ => Nat.beq (pal k n C a &&& pal k n C b') (pal k n C b')) a : Bool))) = true := hv
      rw [Bool.and_eq_true, Bool.and_eq_true] at h2
      refine ⟨by simpa using Nat.eq_of_beq_eq_true h2.2.1, ?_⟩
      rintro a' rfl
      exact Nat.eq_of_beq_eq_true h2.2.2
    refine ⟨?_, h1.2⟩
    have h2 := eq_of_beq h1.1
    rw [hjC _ (pal_lt _ _), unos_por hW0 _ hI] at h2
    exact emp_inj (fun i _ => (Nat.and_lt_two_pow _ (pal_lt _ _)).trans_le (hn.trans hn'))
      (fun i _ => (pal_lt _ _).trans_le (hn.trans hn')) h2

end Cert
