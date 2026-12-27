import Explora.EnlacePeso
import Explora.CertMontaje

/-! Assembly of the dual certificate with one weight per triple and one price per word. It follows
`Cert.montajeL` and `Plano.montaje_fuerte`; the only new feature is that loads and costs are weighted. -/
namespace Cert.Peso
open Finset

variable {n k : ℕ} {M : Finset ℕ} {q l : ℕ → ℕ}

/-- Covering with an arbitrary load. -/
theorem cobertura {L : List (ℕ × ℕ)} (hn : n ≤ k) (hL : ∀ x ∈ L, x.1 < 2^n)
    (h : ∀ R ∈ M, q R ≤ l R ∨ ∃ g, (R, g) ∈ L ∧ q R ≤ l R + g) :
    ∑ R ∈ M, q R ≤ ∑ R ∈ M, l R +
      ∑ i ∈ range L.length, en Prod.snd L i * xF k n (emp k Prod.fst L) M i := by
  have h1 : ∑ i ∈ range L.length, en Prod.snd L i * xF k n (emp k Prod.fst L) M i =
      (L.map fun x => x.2 * if x.1 ∈ M then 1 else 0).sum := by
    rw [suma_en]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [xF, pal_emp hn hL]
    simp [en, List.getElem?_eq_getElem hi']
  have h2 : ∀ L : List (ℕ × ℕ), (L.map fun x => x.2 * if x.1 ∈ M then 1 else 0).sum =
      ∑ R ∈ M, (L.map fun x => x.2 * if x.1 = R then 1 else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [sum_add_distrib, ← ih, ← mul_sum, Finset.sum_ite_eq]
  rw [h1, h2, ← sum_add_distrib]
  refine sum_le_sum fun R hR => ?_
  rcases h R hR with h3 | ⟨g,hg,h3⟩
  · omega
  · have h4 := List.single_le_sum (l := L.map fun x => x.2 * if x.1 = R then 1 else 0)
      (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨(R,g),hg,rfl⟩)
    simp only [ite_true, mul_one] at h4
    omega

open Classical in
lemma suma_cascos (f : Casco → ℕ) (hn : n ≤ k) {L : List Casco} (hv : ∀ K ∈ L, K.Vale n) :
    ∑ j ∈ range L.length, en f L j * yC k n (emp k Casco.masc L) M j =
      (L.map fun K => f K * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum := by
  rw [suma_en]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [yC, pal_emp hn fun K hK => (Casco.masc_pa (hv K hK)).2]
  simp [en, List.getElem?_eq_getElem hj']

/-- **Weighted assembly.** `v` is the weight of the triple `(i,u,v)`, `q` the price of each word and `L`
the list of pairs (word, gain). -/
theorem montaje {tope β e w0 P m NF NC Λ F C Gn Cn Fi SF SI SD : ℕ} {v : ℕ → ℕ → ℕ → ℕ}
    {L : List (ℕ × ℕ)} {R : List Regla} {LC : List Casco} {LT : List Tramo}
    (hn : n ≤ k) (hk : 0 < k) (hM : Legal n M) (h0 : 0 ∉ M) (hβ : ∀ a b c, v a b c ≤ β)
    -- rows
    (hL : ∀ x ∈ L, x.1 < 2^n) (hLg : ∀ x ∈ L, x.2 ≤ tope) (hd : (L.map Prod.fst).Nodup)
    (hcob : ∀ A ∈ M, q A ≤ carga n (fun t => v t.1 t.2.1 t.2.2) A ∨
      ∃ g, (A, g) ∈ L ∧ q A ≤ carga n (fun t => v t.1 t.2.1 t.2.2) A + g)
    (e1 : emp k Prod.fst L = F) (e2 : emp k Prod.snd L = Gn) (e3 : L.length = NF)
    -- hulls
    (c4 : cascosOk n LC = true) (c5 : cascoV k LC = C) (c6 : pesoV k v LC = Cn) (c7 : LC.length = NC)
    -- phases
    (hΛ : 0 < Λ) (c8 : faseOk k (2^n-1) F NF Λ LT = true) (c9 : faseTodas w0 LT Λ = true)
    (c10 : faseV k LT = Fi)
    -- rules and dual inequality
    (hR : ∀ r ∈ R, r.Fiel k n F C)
    (hSF : (R.map (izqF k)).sum = SF) (hSI : (R.map (izqC k)).sum = SI)
    (hSD : (R.map (derC k)).sum = SD) (hP : (R.map paga).sum = P) (hm : (R.map masa).sum = m)
    (c11 : domina k NF (e * Gn) (SF + Fi) = true) (c12 : domina k NC SD (SI + e * Cn) = true)
    (c13 : m + faseMasa LT + e * (tope + β * n) < 2^(k-1)) :
    e * ∑ A ∈ M, q A ≤ e * ∑ t ∈ ternas n, v t.1 t.2.1 t.2.2 + P + w0 := by
  classical
  obtain ⟨hv,ho⟩ := cascosOk_fiel c4
  have e4 : emp k Casco.masc LC = C := by rw [← cascoV_eq]; exact c5
  have e5 : emp k (pesoK fun t => v t.1 t.2.1 t.2.2) LC = Cn := by rw [← pesoV_eq v hv]; exact c6
  have cob := cobertura (M := M) hn hL hcob
  have act := activacion_cascos hM (fun t => v t.1 t.2.1 t.2.2) (ho.imp fun h he => (he ▸ h).false) hv
  rw [← suma_cascos _ hn hv, e4, c7] at act
  rw [e1, e3] at cob
  have cert := certificado (e := e) (w0 := w0) (NF := NF) (NC := NC) (g := en Prod.snd L)
    (φ := fases LT) (d := en (pesoK fun t => v t.1 t.2.1 t.2.2) LC) (R := R) hk hM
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
      have h1 := Nat.mul_le_mul_left e (en_cota (f := pesoK fun t => v t.1 t.2.1 t.2.2)
        (fun K hK => pesoK_le (fun t => hβ _ _ _) (hv K hK)) j)
      rw [Nat.mul_add] at c13
      omega)
    (by omega)
    (by rw [← faseV_eq fun t ht => (faseOk_mem c8 t ht).2.1, ← e3, ← vec_en, e2, c10, e3]; exact c11)
    (by rw [← c7, ← vec_en, e5, c7]; exact c12)
    (fase_fiel hM hΛ c8 c9)
  have h1 := Nat.mul_le_mul_left e cob
  have h2 := Nat.mul_le_mul_left e act
  rw [Nat.mul_add] at h1 h2
  omega

end Cert.Peso
