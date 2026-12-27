import Explora.CertMontaje

/-! Activation inequality with one weight per triple (O'Keefe, §12.2, eq:activation, stated for words).
`Cert.activacion` is the case of weight one. Here the weight is an arbitrary function of the triple; for
eq:twenties:light it is five if the triple passes through the prescribed site and one otherwise. -/
namespace Cert.Peso
open Finset

variable {n : ℕ} {M : Finset ℕ}

/-- Weight of the private triples of a row. -/
noncomputable def carga (n : ℕ) (w : ℕ × ℕ × ℕ → ℕ) (R : ℕ) : ℕ := ∑ t ∈ privadas n R, w t

/-- Weight of the triples whose hull is `K`. -/
def pesoK (w : ℕ × ℕ × ℕ → ℕ) (K : Casco) : ℕ := ∑ t ∈ K.ternas, w t

/-- **Weighted activation**, with sets of triples. -/
theorem activacion (hM : Legal n M) (w : ℕ × ℕ × ℕ → ℕ) :
    ∑ R ∈ M, carga n w R + ∑ t ∈ activas n M, w t ≤ ∑ t ∈ ternas n, w t := by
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
  unfold carga
  rw [← sum_biUnion h1, ← sum_union h2]
  refine sum_le_sum_of_subset (union_subset ?_ (filter_subset _ _))
  exact biUnion_subset.mpr fun R _ => filter_subset _ _

open Classical in
/-- **Weighted activation with a list of distinct hulls.** -/
theorem activacion_cascos (hM : Legal n M) (w : ℕ × ℕ × ℕ → ℕ) {L : List Casco} (hL : L.Nodup)
    (hv : ∀ K ∈ L, K.Vale n) :
    ∑ R ∈ M, carga n w R +
      (L.map fun K => pesoK w K * if ∃ R ∈ M, R &&& K.masc = K.masc then 1 else 0).sum ≤
        ∑ t ∈ ternas n, w t := by
  have h1 : ∀ L : List Casco, L.Nodup → (∀ K ∈ L, K.Vale n) →
      ∃ T ⊆ activas n M, ∑ t ∈ T, w t = (L.map fun K => pesoK w K *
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
        · rw [sum_union hd, h2, ite_eq_left ⟨R,hR,he⟩, mul_one]; rfl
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
  rw [← h3]
  exact (Nat.add_le_add_left (sum_le_sum_of_subset h2) _).trans (activacion hM w)

/-! ### The weight of a hull, as computed by the kernel -/

/-- Sum of `f` over the middle positions of a hull with `m` terms. -/
noncomputable def sumaC (f : Nat → Nat) (m : Nat) : Nat → Nat :=
  Nat.rec 0 fun j r => Nat.add r
    (Bool.rec 0 (f j) (Bool.and (Nat.blt 0 j) (Bool.and (Nat.beq (Nat.gcd j (Nat.pred m)) 1)
      (Bool.not (Nat.beq (Nat.mul 2 j) (Nat.pred m))))) : Nat)

lemma sumaC_eq (f : ℕ → ℕ) (m : ℕ) : sumaC f m (Nat.pred m) = ∑ j ∈ centros m, f j := by
  have key : ∀ N, sumaC f m N =
      ∑ j ∈ (range N).filter fun j => 0 < j ∧ Nat.gcd j (m-1) = 1 ∧ 2*j ≠ m-1, f j := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [range_add_one, filter_insert]
      change sumaC f m N + (Bool.rec 0 (f N)
        (Nat.blt 0 N && (Nat.beq (Nat.gcd N (m-1)) 1 && !(Nat.beq (2*N) (m-1)))) : ℕ) = _
      rw [ih]
      have hb : (Nat.blt 0 N && (Nat.beq (Nat.gcd N (m-1)) 1 && !(Nat.beq (2*N) (m-1)))) = true ↔
          0 < N ∧ Nat.gcd N (m-1) = 1 ∧ 2*N ≠ m-1 := by
        rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true',
          ← Bool.not_eq_true, Nat.beq_eq]
      by_cases h : 0 < N ∧ Nat.gcd N (m-1) = 1 ∧ 2*N ≠ m-1
      · rw [ite_eq_left h, hb.mpr h, sum_insert (by simp), Nat.add_comm]
      · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hc => h (hb.mp hc)]
        rfl
  exact key _

/-- Weight of a hull; `v` is the weight of the triple `(i,u,v)`. -/
noncomputable def pesoN (v : Nat → Nat → Nat → Nat) : Casco → Nat :=
  Casco.rec fun a d m => sumaC (fun j => v a (Nat.mul d j) (Nat.mul d (Nat.pred m))) m (Nat.pred m)

lemma pesoN_eq (v : ℕ → ℕ → ℕ → ℕ) {K : Casco} (h : K.Vale n) :
    pesoN v K = pesoK (fun t => v t.1 t.2.1 t.2.2) K := by
  obtain ⟨a,d,m⟩ := K
  change sumaC _ _ _ = ∑ t ∈ (centros m).image fun j => (a, d*j, d*(m-1)), v t.1 t.2.1 t.2.2
  rw [sumaC_eq, sum_image]
  · rfl
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left h.1 (congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he)

/-- Packed table of the weights of a list of hulls. -/
noncomputable def pesoV (k : Nat) (v : Nat → Nat → Nat → Nat) (L : List Casco) : Nat :=
  List.rec 0 (fun K _ r => Nat.add (Nat.shiftLeft r k) (pesoN v K)) L

lemma pesoV_eq {k : ℕ} (v : ℕ → ℕ → ℕ → ℕ) {L : List Casco} (h : ∀ K ∈ L, K.Vale n) :
    pesoV k v L = emp k (pesoK fun t => v t.1 t.2.1 t.2.2) L := by
  induction L with
  | nil => rfl
  | cons K L ih =>
    change (pesoV k v L) <<< k + pesoN v K = _
    rw [ih fun K hK => h K (List.mem_cons_of_mem _ hK), Nat.shiftLeft_eq, emp_cons, mul_comm,
      pesoN_eq v (h K List.mem_cons_self)]

lemma pesoK_le {w : ℕ × ℕ × ℕ → ℕ} {β : ℕ} (hw : ∀ t, w t ≤ β) {K : Casco} (h : K.Vale n) :
    pesoK w K ≤ β * n := by
  refine (sum_le_card_nsmul _ _ β fun t _ => hw t).trans ?_
  rw [Casco.card_ternas h, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (Casco.coste_lt h)

end Cert.Peso
