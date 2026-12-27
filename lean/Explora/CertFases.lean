import Explora.CertFase
import Explora.CertBusca

/-! The phase rule and the table of hulls, checked by the kernel. -/
namespace Cert
open Finset

/-- Progression row: position in the table, weight, first term, pitch and number of terms. -/
inductive Tramo where
  | mk (i w a d m : Nat)

namespace Tramo
def pos : Tramo → ℕ | .mk i _ _ _ _ => i
def peso : Tramo → ℕ | .mk _ w _ _ _ => w
def ini : Tramo → ℕ | .mk _ _ a _ _ => a
def paso : Tramo → ℕ | .mk _ _ _ d _ => d
def num : Tramo → ℕ | .mk _ _ _ _ m => m
end Tramo

section
variable (k mm F NF Λ w0 : Nat)

noncomputable def faseV (L : List Tramo) : Nat :=
  List.rec 0 (fun t _ r => Nat.add (Tramo.rec (fun i w _ _ _ => Nat.shiftLeft w (Nat.mul k i)) t) r) L

noncomputable def faseMasa (L : List Tramo) : Nat :=
  List.rec 0 (fun t _ r => Nat.add (Tramo.rec (fun _ w _ _ _ => w) t) r) L

noncomputable def faseOk (L : List Tramo) : Bool :=
  List.rec true (fun t _ r => Bool.and (Tramo.rec (fun i _ a d m =>
    Bool.and (Nat.beq (palabra k mm F i) (mascara a d m)) (Bool.and (Nat.blt i NF)
      (Bool.and (Nat.blt 0 d) (Bool.and (Nat.blt 0 m) (Nat.beq (Nat.mod Λ d) 0))))) t) r) L

noncomputable def fasePeso (j : Nat) (L : List Tramo) : Nat :=
  List.rec 0 (fun t _ r => Nat.add (Tramo.rec (fun _ w a d _ =>
    (Bool.rec 0 w (Nat.beq (Nat.mod j d) (Nat.mod a d)) : Nat)) t) r) L

noncomputable def faseTodas (L : List Tramo) (Λ : Nat) : Bool :=
  Nat.rec true (fun j r => Bool.and (Nat.ble (fasePeso j L) w0) r) Λ
end

variable {k n F NF Λ w0 : ℕ} {M : Finset ℕ}

/-- Phase weight of row `i`. -/
def fases (L : List Tramo) (i : ℕ) : ℕ := coef Tramo.peso (fun t => [t.pos]) L i

lemma faseOk_mem {L : List Tramo} (h : faseOk k (2^n-1) F NF Λ L = true) : ∀ t ∈ L,
    pal k n F t.pos = mascara t.ini t.paso t.num ∧ t.pos < NF ∧ 0 < t.paso ∧ 0 < t.num ∧ t.paso ∣ Λ := by
  induction L with
  | nil => intro t ht; exact absurd ht List.not_mem_nil
  | cons s L ih =>
    obtain ⟨i,w,a,d,m⟩ := s
    change ((Nat.beq (pal k n F i) (mascara a d m) && (Nat.blt i NF && (Nat.blt 0 d && (Nat.blt 0 m &&
      Nat.beq (Λ % d) 0)))) && faseOk k (2^n-1) F NF Λ L) = true at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨h1,h2,h3,h4,h5⟩,h6⟩ := h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨Nat.eq_of_beq_eq_true h1, h2, h3, h4, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h5)⟩
    · exact ih h6 t ht

lemma faseV_eq {L : List Tramo} (h : ∀ t ∈ L, t.pos < NF) : faseV k L = vec k NF (fases L) := by
  rw [show fases L = coef Tramo.peso (fun t => [t.pos]) L from rfl, ← coef_vec (k := k)
    (by simpa using h)]
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨i,w,a,d,m⟩ := s
    change w <<< (k*i) + faseV k L = _
    rw [ih fun t ht => h t (List.mem_cons_of_mem _ ht), List.map_cons, List.sum_cons, Nat.shiftLeft_eq]
    simp [Tramo.peso, Tramo.pos]

lemma fases_cota (L : List Tramo) (i : ℕ) : fases L i ≤ faseMasa L := by
  refine (coef_cota i).trans ?_
  induction L with
  | nil => exact le_rfl
  | cons s L ih =>
    obtain ⟨i,w,a,d,m⟩ := s
    rw [List.map_cons, List.sum_cons]
    change _ ≤ w + faseMasa L
    exact Nat.add_le_add (by simp [Tramo.peso]) ih

lemma fasePeso_eq (j : ℕ) (L : List Tramo) :
    fasePeso j L = (L.map fun t => if j % t.paso = t.ini % t.paso then t.peso else 0).sum := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨i,w,a,d,m⟩ := s
    rw [List.map_cons, List.sum_cons, ← ih]
    change (Bool.rec 0 w (Nat.beq (j % d) (a % d)) : ℕ) + _ = _
    congr 1
    change _ = if j % d = a % d then w else 0
    by_cases h : j % d = a % d
    · rw [ite_eq_left h, h, show Nat.beq (a % d) (a % d) = true from Nat.beq_refl _]
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (Nat.eq_of_beq_eq_true hc)]

lemma faseTodas_mem {L : List Tramo} (h : faseTodas w0 L Λ = true) : ∀ j < Λ, fasePeso j L ≤ w0 := by
  induction Λ with
  | zero => intro j hj; omega
  | succ Λ ih =>
    change (Nat.ble (fasePeso Λ L) w0 && faseTodas w0 L Λ) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.2 j hj
    · exact Nat.le_of_ble_eq_true h.1

/-- **Soundness of the phase rule.** -/
theorem fase_fiel {L : List Tramo} (hM : Legal n M) (hΛ : 0 < Λ)
    (h1 : faseOk k (2^n-1) F NF Λ L = true) (h2 : faseTodas w0 L Λ = true) :
    ∑ i ∈ range NF, fases L i * xF k n F M i ≤ w0 := by
  classical
  have hL := faseOk_mem h1
  have e1 : ∑ i ∈ range NF, fases L i * xF k n F M i =
      (L.map fun t => t.peso * ((([t.pos] : List ℕ)).map (xF k n F M)).sum).sum := by
    rw [coef_suma (w := Tramo.peso) (ix := fun t => [t.pos]) (R := L) (M := NF)
      (by simpa using fun t ht => (hL t ht).2.1)]
    rfl
  let L' := (L.filter fun t => xF k n F M t.pos = 1).map fun t => (t.ini, t.paso)
  obtain ⟨x,hx⟩ := crt_familia L' (by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact (hL t (List.mem_filter.mp ht).1).2.2.1.ne') (by
    intro p hp q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ht,ht1⟩ := List.mem_filter.mp ht
    obtain ⟨hs,hs1⟩ := List.mem_filter.mp hs
    rw [decide_eq_true_eq, xF_uno] at ht1 hs1
    obtain ⟨a1,_,a3,a4,_⟩ := hL t ht
    obtain ⟨b1,_,b3,b4,_⟩ := hL s hs
    have hc : ∃ c, (pal k n F t.pos).testBit c = true ∧ (pal k n F s.pos).testBit c = true := by
      by_cases he : pal k n F t.pos = pal k n F s.pos
      · refine ⟨t.ini, ?_, ?_⟩
        · rw [a1, mascara_bit a3]; exact ⟨0,a4,by simp⟩
        · rw [← he, a1, mascara_bit a3]; exact ⟨0,a4,by simp⟩
      · obtain ⟨c,hc⟩ := Nat.exists_testBit_of_ne_zero (hM.2 _ ht1 _ hs1 he).ne_zero
        rw [Nat.testBit_and, Bool.and_eq_true] at hc
        exact ⟨c,hc⟩
    obtain ⟨c,c1,c2⟩ := hc
    rw [a1, mascara_bit a3] at c1
    rw [b1, mascara_bit b3] at c2
    obtain ⟨u,_,rfl⟩ := c1
    obtain ⟨v,_,hv⟩ := c2
    refine ⟨t.ini + t.paso*u, ?_, ?_⟩
    · change (_ + _) % _ = _ % _
      rw [Nat.add_mul_mod_self_left]
    · change (_ + _) % _ = _ % _
      rw [hv, Nat.add_mul_mod_self_left])
  have h3 := faseTodas_mem h2 (x % Λ) (Nat.mod_lt _ hΛ)
  rw [e1]
  refine le_trans ?_ h3
  rw [fasePeso_eq]
  refine suma_mono fun t ht => ?_
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases h : xF k n F M t.pos = 1
  · have h4 := hx _ (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simpa using h⟩, rfl⟩)
    have h5 : x % Λ % t.paso = t.ini % t.paso := by
      rw [Nat.mod_mod_of_dvd _ (hL t ht).2.2.2.2]; exact h4
    rw [h, mul_one, ite_eq_left h5]
  · have := xF_le (k := k) (n := n) (F := F) (M := M) t.pos
    rw [show xF k n F M t.pos = 0 by omega, mul_zero]
    exact Nat.zero_le _

/-! ### Table of hulls -/

/-- Kernel computation of the cost of a hull with `m` terms. -/
noncomputable def costeN (m : Nat) : Nat :=
  Nat.rec 0 (fun j r => Nat.add r
    (Bool.rec 0 1 (Bool.and (Nat.blt 0 j) (Bool.and (Nat.beq (Nat.gcd j (Nat.pred m)) 1)
      (Bool.not (Nat.beq (Nat.mul 2 j) (Nat.pred m))))) : Nat)) (Nat.pred m)

lemma costeN_eq (m : ℕ) : costeN m = #(centros m) := by
  have key : ∀ N, (Nat.rec 0 (fun j r => Nat.add r
    (Bool.rec 0 1 (Bool.and (Nat.blt 0 j) (Bool.and (Nat.beq (Nat.gcd j (Nat.pred m)) 1)
      (Bool.not (Nat.beq (Nat.mul 2 j) (Nat.pred m))))) : Nat)) N : ℕ) =
      #((range N).filter fun j => 0 < j ∧ Nat.gcd j (m-1) = 1 ∧ 2*j ≠ m-1) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [range_add_one, filter_insert]
      change _ + (Bool.rec 0 1 (Nat.blt 0 N && (Nat.beq (Nat.gcd N (m-1)) 1 && !(Nat.beq (2*N) (m-1)))) : ℕ) = _
      rw [ih]
      have hb : (Nat.blt 0 N && (Nat.beq (Nat.gcd N (m-1)) 1 && !(Nat.beq (2*N) (m-1)))) = true ↔
          0 < N ∧ Nat.gcd N (m-1) = 1 ∧ 2*N ≠ m-1 := by
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true',
          ← Bool.not_eq_true, Nat.beq_eq]
      by_cases h : 0 < N ∧ Nat.gcd N (m-1) = 1 ∧ 2*N ≠ m-1
      · rw [ite_eq_left h, hb.mpr h, card_insert_of_notMem (by simp)]
      · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (hb.mp hc)]
        rfl
  exact key _

/-- List of hulls with strictly increasing masks, all valid. -/
noncomputable def cascosOk (n : Nat) (L : List Casco) : Bool :=
  List.rec true (fun K l r => Bool.and (Casco.rec (fun a d m =>
    Bool.and (Nat.blt 0 d) (Bool.and (Nat.blt 1 m) (Bool.and (Nat.blt (Nat.add a (Nat.mul d (Nat.pred m))) n)
      (List.rec true (fun K' _ _ => Casco.rec (fun a' d' m' => Nat.blt (mascara a d m) (mascara a' d' m')) K') l))))
    K) r) L

noncomputable def cascoV (k : Nat) (L : List Casco) : Nat :=
  List.rec 0 (fun K _ r => Nat.add (Nat.shiftLeft r k) (Casco.rec (fun a d m => mascara a d m) K)) L
noncomputable def costeV (k : Nat) (L : List Casco) : Nat :=
  List.rec 0 (fun K _ r => Nat.add (Nat.shiftLeft r k) (Casco.rec (fun _ _ m => costeN m) K)) L

lemma cascoV_eq (L : List Casco) : cascoV k L = emp k Casco.masc L := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    obtain ⟨a,d,m⟩ := K
    change (cascoV k L) <<< k + mascara a d m = _
    rw [ih, Nat.shiftLeft_eq, emp_cons, mul_comm]; rfl

lemma costeV_eq (L : List Casco) : costeV k L = emp k Casco.coste L := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    obtain ⟨a,d,m⟩ := K
    change (costeV k L) <<< k + costeN m = _
    rw [ih, Nat.shiftLeft_eq, emp_cons, mul_comm, costeN_eq]; rfl

lemma cascosOk_fiel {L : List Casco} (h : cascosOk n L = true) :
    (∀ K ∈ L, K.Vale n) ∧ L.Pairwise fun K K' => K.masc < K'.masc := by
  have aux : ∀ L : List Casco, cascosOk n L = true →
      (∀ K ∈ L, K.Vale n) ∧ L.IsChain fun K K' => K.masc < K'.masc := by
    intro L
    induction L with
    | nil => intro _; exact ⟨fun K hK => absurd hK List.not_mem_nil, List.IsChain.nil⟩
    | cons K L ih =>
      intro h
      obtain ⟨a,d,m⟩ := K
      cases L with
      | nil =>
        change ((Nat.blt 0 d && (Nat.blt 1 m && (Nat.blt (a + d*(m-1)) n && true))) && true) = true at h
        simp only [Bool.and_eq_true, Nat.blt_eq, and_true] at h
        refine ⟨fun K hK => ?_, List.IsChain.singleton _⟩
        rw [List.mem_singleton.mp hK]; exact h
      | cons K' L =>
        obtain ⟨a',d',m'⟩ := K'
        change ((Nat.blt 0 d && (Nat.blt 1 m && (Nat.blt (a + d*(m-1)) n &&
          Nat.blt (mascara a d m) (mascara a' d' m')))) && cascosOk n (Casco.mk a' d' m' :: L)) = true at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨h1,h2⟩ := ih h.2
        refine ⟨fun K hK => ?_, List.IsChain.cons_cons h.1.2.2.2 h2⟩
        rcases List.mem_cons.mp hK with rfl | hK
        · exact ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩
        · exact h1 K hK
  obtain ⟨h1,h2⟩ := aux L h
  have : IsTrans Casco fun K K' => K.masc < K'.masc := ⟨fun _ _ _ => Nat.lt_trans⟩
  exact ⟨h1, List.isChain_iff_pairwise.mp h2⟩

lemma Casco.masc_pa {K : Casco} (h : K.Vale n) : PA K.masc ∧ K.masc < 2^n := by
  obtain ⟨a,d,m⟩ := K
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨mascara_pa h1 (by omega), Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨j,hj,rfl⟩ := (mascara_bit h1 _ _ _).mp hc
  have := Nat.mul_le_mul_left d (show j ≤ m-1 by omega)
  omega

end Cert
