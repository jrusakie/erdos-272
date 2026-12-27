import Explora.CertReglas
import Explora.CertDual

/-! From the accepted rules to the bound for a legal family. -/
namespace Cert
open Finset

variable {k n F C : ℕ} {M : Finset ℕ}

/-- Indicator that row `i` of the table is in the family. -/
noncomputable def xF (k n F : ℕ) (M : Finset ℕ) (i : ℕ) : ℕ := if pal k n F i ∈ M then 1 else 0

open Classical in
/-- Indicator that some row of the family contains hull `j` of the table. -/
noncomputable def yC (k n C : ℕ) (M : Finset ℕ) (j : ℕ) : ℕ :=
  if ∃ A ∈ M, A &&& pal k n C j = pal k n C j then 1 else 0

lemma xF_le (i : ℕ) : xF k n F M i ≤ 1 := by unfold xF; split <;> omega
lemma yC_le (i : ℕ) : yC k n C M i ≤ 1 := by unfold yC; split <;> omega
lemma xF_uno {i : ℕ} : xF k n F M i = 1 ↔ pal k n F i ∈ M := by unfold xF; split <;> simp_all
lemma yC_uno {j : ℕ} : yC k n C M j = 1 ↔ ∃ A ∈ M, A &&& pal k n C j = pal k n C j := by
  unfold yC; split <;> simp_all

namespace Regla
def peso : Regla → ℕ | .mk w _ _ _ _ => w
noncomputable def filas : Regla → List ℕ | .mk _ s p _ _ => sitios s 0 p
def cIzq : Regla → List ℕ | .mk _ _ _ 0 _ => [] | .mk _ _ _ (a+1) _ => [a]
def cDer : Regla → List ℕ | .mk _ _ _ _ 0 => [] | .mk _ _ _ _ (b+1) => [b]
def tope : Regla → ℕ | .mk _ _ _ _ 0 => 1 | .mk _ _ _ _ (_+1) => 0
end Regla

lemma suma_le_uno {x : ℕ → ℕ} {L : List ℕ} (hx : ∀ i, x i ≤ 1)
    (h : L.Pairwise fun i j => ¬ (x i = 1 ∧ x j = 1)) : (L.map x).sum ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    have h1 := ih h.2
    have h2 := hx i
    by_cases hi : x i = 1
    · have : (L.map x).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro y hy
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        have := hx j
        have := h.1 j hj
        omega
      omega
    · omega

/-- A legal family satisfies the inequality of each accepted rule. -/
lemma Regla.Fiel.desigualdad (hM : Legal n M)
    (hinj : ∀ i j, i < j → pal k n F i ∈ M → pal k n F i ≠ pal k n F j)
    (hcas : ∀ j, pal k n C j ≠ 0 → PA (pal k n C j)) {r : Regla} (h : r.Fiel k n F C) :
    (r.filas.map (xF k n F M)).sum + (r.cIzq.map (yC k n C M)).sum
      ≤ r.tope + (r.cDer.map (yC k n C M)).sum := by
  obtain ⟨w,s,p,a,b⟩ := r
  obtain ⟨hp,ha,hb⟩ := h
  have h1 : ((sitios s 0 p).map (xF k n F M)).sum ≤ 1 := by
    refine suma_le_uno xF_le ((hp.and sitios_orden).imp ?_)
    rintro i j ⟨hij,ho⟩ ⟨hi,hj⟩
    rw [xF_uno] at hi hj
    have := hM.2 _ hi _ hj (hinj i j ho hi)
    rcases hij with h0 | h0
    · exact this.ne_zero h0
    · exact h0 this
  have hy : ∀ a', a = a'+1 → ∀ b', b = b'+1 → yC k n C M a' ≤ yC k n C M b' := by
    intro a' ea b' eb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (yC_le (k := k) (n := n) (C := C) (M := M) a') with h0 | h0
    · omega
    · obtain ⟨A,hA,hK⟩ := yC_uno.mp h0
      have := (hb b' eb).2 a' ea
      rw [h0, yC_uno.mpr ⟨A,hA,by rw [← this, ← Nat.and_assoc, hK]⟩]
  have hcero : (∃ i ∈ sitios s 0 p, xF k n F M i = 1) → ∀ a', a = a'+1 → yC k n C M a' = 0 := by
    rintro ⟨i,hi,hx⟩ a' ea
    by_contra hne
    obtain ⟨A,hA,hK⟩ := yC_uno.mp (show yC k n C M a' = 1 by
      have := yC_le (k := k) (n := n) (C := C) (M := M) a'; omega)
    obtain ⟨h0,hn⟩ := ha a' ea i hi
    rw [xF_uno] at hx
    have hKpa : PA (pal k n C a') := hcas _ fun hc => h0 (by rw [hc]; simp)
    by_cases he : pal k n F i = A
    · rw [he, hK] at hn
      exact hn hKpa
    · have hJ := hM.2 _ hx _ hA he
      have e : (pal k n F i &&& A) &&& pal k n C a' = pal k n F i &&& pal k n C a' := by
        rw [Nat.and_assoc, hK]
      refine hn (e ▸ pa_and (Nat.and_lt_two_pow _ (hM.1 _ hA)) (pal_lt _ _) hJ hKpa ?_)
      rw [e]; exact h0
  have hsum : ((sitios s 0 p).map (xF k n F M)).sum = 0 ∨ ∃ i ∈ sitios s 0 p, xF k n F M i = 1 := by
    by_cases h0 : ∃ i ∈ sitios s 0 p, xF k n F M i = 1
    · exact Or.inr h0
    · left
      rw [List.sum_eq_zero_iff]
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      have := xF_le (k := k) (n := n) (F := F) (M := M) j
      have : ¬ xF k n F M j = 1 := fun hc => h0 ⟨j,hj,hc⟩
      omega
  have hya := yC_le (k := k) (n := n) (C := C) (M := M)
  rcases hsum with h0 | h0
  · cases a <;> cases b <;>
      simp only [Regla.filas, Regla.cIzq, Regla.cDer, Regla.tope, h0, List.map_nil, List.map_cons,
        List.sum_nil, List.sum_cons]
    · omega
    · omega
    · have := hya ‹ℕ›; omega
    · have := hy _ rfl _ rfl; omega
  · have hz := hcero h0
    obtain ⟨i,hi,hx⟩ := h0
    have hy' : ∀ b', b = b'+1 → yC k n C M b' = 1 := fun b' eb =>
      yC_uno.mpr ⟨_,xF_uno.mp hx,(hb b' eb).1 i hi⟩
    cases a <;> cases b <;>
      simp only [Regla.filas, Regla.cIzq, Regla.cDer, Regla.tope, List.map_nil, List.map_cons,
        List.sum_nil, List.sum_cons]
    · omega
    · have := hy' _ rfl; omega
    · have := hz _ rfl; omega
    · have := hz _ rfl; have := hy' _ rfl; omega

/-! ### The sums computed by the kernel -/

lemma disp_eq (L : List ℕ) : disp k L = (L.map fun i => 2^(k*i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change 1 <<< (k*i) + disp k L = _
    rw [ih, Nat.shiftLeft_eq, one_mul, List.map_cons, List.sum_cons]

lemma izqF_eq (r : Regla) : izqF k r = r.peso * (r.filas.map fun i => 2^(k*i)).sum := by
  obtain ⟨w,s,p,a,b⟩ := r
  change w * disp k (sitios s 0 p) = _
  rw [disp_eq]; rfl

lemma izqC_eq (r : Regla) : izqC k r = r.peso * (r.cIzq.map fun i => 2^(k*i)).sum := by
  obtain ⟨w,s,p,a,b⟩ := r
  cases a with
  | zero => rfl
  | succ a =>
    change w <<< (k*a) = _
    simp [Regla.peso, Regla.cIzq, Nat.shiftLeft_eq]

lemma derC_eq (r : Regla) : derC k r = r.peso * (r.cDer.map fun i => 2^(k*i)).sum := by
  obtain ⟨w,s,p,a,b⟩ := r
  cases b with
  | zero => rfl
  | succ b =>
    change w <<< (k*b) = _
    simp [Regla.peso, Regla.cDer, Nat.shiftLeft_eq]

lemma paga_eq (r : Regla) : paga r = r.peso * r.tope := by
  obtain ⟨w,s,p,a,b⟩ := r
  cases b
  · exact (Nat.mul_one w).symm
  · rfl

lemma masa_eq (r : Regla) : r.peso * r.filas.length ≤ masa r ∧ r.peso * r.cIzq.length ≤ masa r ∧
    r.peso * r.cDer.length ≤ masa r := by
  obtain ⟨w,s,p,a,b⟩ := r
  have h : masa (.mk w s p a b) = w * (s+1) := rfl
  refine ⟨?_,?_,?_⟩
  · change w * (sitios s 0 p).length ≤ _
    rw [h, sitios_length]; exact Nat.mul_le_mul_left _ (by omega)
  · rw [h]; refine Nat.mul_le_mul_left w ?_
    cases a <;> simp [Regla.cIzq]
  · rw [h]; refine Nat.mul_le_mul_left w ?_
    cases b <;> simp [Regla.cDer]

lemma suma_mono {ρ : Type*} {f g : ρ → ℕ} {R : List ρ} (h : ∀ r ∈ R, f r ≤ g r) :
    (R.map f).sum ≤ (R.map g).sum := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h r List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

lemma suma_corta {N K : ℕ} (h : N ≤ K) (f x : ℕ → ℕ) :
    ∑ i ∈ range K, (if i < N then f i else 0) * x i = ∑ i ∈ range N, f i * x i := by
  rw [← sum_subset (range_subset_range.mpr h)]
  · exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
  · intro i _ hi
    rw [ite_eq_right (by simpa using hi), zero_mul]

/-- **Soundness of the certificate.** `g` are the gains of the rows of the table, `d` the costs of
the hulls, `φ` the weights of the phase rule and `e` the common denominator. -/
theorem certificado {e w0 NF NC SF SI SD P m : ℕ} {g φ d : ℕ → ℕ} {R : List Regla}
    (hk : 0 < k) (hM : Legal n M)
    (hinj : ∀ i j, i < j → pal k n F i ∈ M → pal k n F i ≠ pal k n F j)
    (hcas : ∀ j, pal k n C j ≠ 0 → PA (pal k n C j))
    (hR : ∀ r ∈ R, r.Fiel k n F C)
    (hSF : (R.map (izqF k)).sum = SF) (hSI : (R.map (izqC k)).sum = SI)
    (hSD : (R.map (derC k)).sum = SD) (hP : (R.map paga).sum = P) (hm : (R.map masa).sum = m)
    (hg : ∀ i < NF, e * g i < 2^(k-1)) (hφ : ∀ i < NF, m + φ i < 2^(k-1))
    (hd : ∀ j < NC, m + e * d j < 2^(k-1)) (hm' : m < 2^(k-1))
    (hF : domina k NF (e * vec k NF g) (SF + vec k NF φ) = true)
    (hC : domina k NC SD (SI + e * vec k NC d) = true)
    (hfase : ∑ i ∈ range NF, φ i * xF k n F M i ≤ w0) :
    e * ∑ i ∈ range NF, g i * xF k n F M i ≤ P + w0 + e * ∑ j ∈ range NC, d j * yC k n C M j := by
  obtain ⟨M1,h1⟩ := cota_indices R Regla.filas
  obtain ⟨M2,h2⟩ := cota_indices R Regla.cIzq
  obtain ⟨M3,h3⟩ := cota_indices R Regla.cDer
  let K := NF + NC + M1 + M2 + M3
  have g1 : ∀ r ∈ R, ∀ i ∈ r.filas, i < K := fun r hr i hi => by have := h1 r hr i hi; omega
  have g2 : ∀ r ∈ R, ∀ i ∈ r.cIzq, i < K := fun r hr i hi => by have := h2 r hr i hi; omega
  have g3 : ∀ r ∈ R, ∀ i ∈ r.cDer, i < K := fun r hr i hi => by have := h3 r hr i hi; omega
  have hNF : NF ≤ K := by omega
  have hNC : NC ≤ K := by omega
  have c1 : ∀ i, coef Regla.peso Regla.filas R i ≤ m := fun i =>
    (coef_cota i).trans ((suma_mono fun r _ => (masa_eq r).1).trans_eq hm)
  have c2 : ∀ i, coef Regla.peso Regla.cIzq R i ≤ m := fun i =>
    (coef_cota i).trans ((suma_mono fun r _ => (masa_eq r).2.1).trans_eq hm)
  have c3 : ∀ i, coef Regla.peso Regla.cDer R i ≤ m := fun i =>
    (coef_cota i).trans ((suma_mono fun r _ => (masa_eq r).2.2).trans_eq hm)
  have e1 : SF = vec k K (coef Regla.peso Regla.filas R) := by
    rw [← hSF, ← coef_vec g1]; exact congrArg List.sum (List.map_congr_left fun r _ => izqF_eq r)
  have e2 : SI = vec k K (coef Regla.peso Regla.cIzq R) := by
    rw [← hSI, ← coef_vec g2]; exact congrArg List.sum (List.map_congr_left fun r _ => izqC_eq r)
  have e3 : SD = vec k K (coef Regla.peso Regla.cDer R) := by
    rw [← hSD, ← coef_vec g3]; exact congrArg List.sum (List.map_congr_left fun r _ => derC_eq r)
  have hp := Nat.two_pow_pos (k-1)
  -- rows
  rw [vec_mul, vec_corta hNF, vec_corta hNF (f := φ), e1, vec_add] at hF
  have dF := domina_fiel hk hNF (by intro i _; split; exacts [hg i ‹_›, hp])
    (by intro i _
        have := c1 i
        split
        · have := hφ i ‹_›; omega
        · omega) hF
  -- hulls
  rw [vec_mul, vec_corta hNC, e2, e3, vec_add] at hC
  have dC := domina_fiel hk hNC (by intro i _; have := c3 i; omega)
    (by intro i _
        have := c2 i
        split
        · have := hd i ‹_›; omega
        · omega) hC
  let x := xF k n F M
  let y := yC k n C M
  have s1 : e * ∑ i ∈ range NF, g i * x i ≤
      (R.map fun r => r.peso * (r.filas.map x).sum).sum + ∑ i ∈ range NF, φ i * x i := by
    rw [coef_suma g1, ← suma_corta hNF φ x, ← sum_add_distrib, mul_sum]
    have : ∑ i ∈ range NF, e * (g i * x i) = ∑ i ∈ range K, (if i < NF then e * g i else 0) * x i := by
      rw [suma_corta hNF (fun i => e * g i) x]
      exact sum_congr rfl fun i _ => by ring
    rw [this]
    refine sum_le_sum fun i hi => ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (dF i (mem_range.mp hi))
  have s2 : (R.map fun r => r.peso * (r.cDer.map y).sum).sum ≤
      (R.map fun r => r.peso * (r.cIzq.map y).sum).sum + e * ∑ j ∈ range NC, d j * y j := by
    rw [coef_suma g2, coef_suma g3, mul_sum]
    have : ∑ j ∈ range NC, e * (d j * y j) = ∑ i ∈ range K, (if i < NC then e * d i else 0) * y i := by
      rw [suma_corta hNC (fun i => e * d i) y]
      exact sum_congr rfl fun i _ => by ring
    rw [this, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (dC i (mem_range.mp hi))
  have s3 : (R.map fun r => r.peso * (r.filas.map x).sum).sum +
      (R.map fun r => r.peso * (r.cIzq.map y).sum).sum ≤
      P + (R.map fun r => r.peso * (r.cDer.map y).sum).sum := by
    rw [← hP, ← List.sum_map_add, ← List.sum_map_add]
    refine suma_mono fun r hr => ?_
    rw [paga_eq, ← mul_add, ← mul_add]
    exact Nat.mul_le_mul_left _ ((hR r hr).desigualdad hM hinj hcas)
  change e * ∑ i ∈ range NF, g i * x i ≤ P + w0 + e * ∑ j ∈ range NC, d j * y j
  change ∑ i ∈ range NF, φ i * x i ≤ w0 at hfase
  omega

end Cert
