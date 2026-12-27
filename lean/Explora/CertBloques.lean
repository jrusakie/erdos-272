import Explora.CertDatos
import Explora.CertMeta

/-! Large certificates: each block of rules is checked in its own theorem and summarized by five
numbers (row vector, two hull vectors, payment and mass). -/
namespace Cert
open Finset

/-- What is retained from a block of rules. -/
structure Bloque (k n F C : ℕ) (t : Arbol Regla) (SF SI SD P m : ℕ) : Prop where
  fiel : ∀ r ∈ hojas t, r.Fiel k n F C
  f : ((hojas t).map (izqF k)).sum = SF
  i : ((hojas t).map (izqC k)).sum = SI
  d : ((hojas t).map (derC k)).sum = SD
  p : ((hojas t).map paga).sum = P
  m : ((hojas t).map masa).sum = m

/-- Check of the summary. -/
noncomputable def resumen (k : Nat) (t : Arbol Regla) (SF SI SD P m : Nat) : Bool :=
  Bool.and (Nat.beq (pliega (izqF k) Nat.add t) SF) (Bool.and (Nat.beq (pliega (izqC k) Nat.add t) SI)
    (Bool.and (Nat.beq (pliega (derC k) Nat.add t) SD) (Bool.and (Nat.beq (pliega paga Nat.add t) P)
      (Nat.beq (pliega masa Nat.add t) m))))

variable {k n W G F C SF SI SD P m SF' SI' SD' P' m' : ℕ} {t t' : Arbol Regla}

theorem Bloque.de (h4 : 4 ≤ n) (hG : n ≤ 2*G+2) (hW : n + G + 1 ≤ W)
    (h1 : legal k (2^n-1) W F C G t = true) (h2 : resumen k t SF SI SD P m = true) :
    Bloque k n F C t SF SI SD P m := by
  simp only [resumen, Bool.and_eq_true] at h2
  obtain ⟨e1,e2,e3,e4,e5⟩ := h2
  exact ⟨legal_fiel h4 hG hW h1, (pliega_suma _ _).symm.trans (Nat.eq_of_beq_eq_true e1),
    (pliega_suma _ _).symm.trans (Nat.eq_of_beq_eq_true e2),
    (pliega_suma _ _).symm.trans (Nat.eq_of_beq_eq_true e3),
    (pliega_suma _ _).symm.trans (Nat.eq_of_beq_eq_true e4),
    (pliega_suma _ _).symm.trans (Nat.eq_of_beq_eq_true e5)⟩

theorem Bloque.une (h : Bloque k n F C t SF SI SD P m) (h' : Bloque k n F C t' SF' SI' SD' P' m') :
    Bloque k n F C (.nodo t t') (SF+SF') (SI+SI') (SD+SD') (P+P') (m+m') := by
  have e : hojas (.nodo t t') = hojas t ++ hojas t' := rfl
  constructor
  · intro r hr
    rw [e, List.mem_append] at hr
    exact hr.elim (h.fiel r) (h'.fiel r)
  all_goals rw [e, List.map_append, List.sum_append]
  · rw [h.f, h'.f]
  · rw [h.i, h'.i]
  · rw [h.d, h'.d]
  · rw [h.p, h'.p]
  · rw [h.m, h'.m]

end Cert

/-! Precomputation of the summaries (outside the trusted part: the kernel checks `resumen`). -/
namespace Cert
open Lean Meta Elab Term

partial def reglasDe (env : Environment) (e : Expr) (out : Array (Array Nat)) : Array (Array Nat) :=
  match e with
  | .const c _ => match env.find? c with
    | some (.defnInfo d) => reglasDe env d.value out
    | _ => out
  | _ =>
    if e.isAppOfArity ``Arbol.nodo 3 then reglasDe env e.appArg! (reglasDe env e.appFn!.appArg! out)
    else if e.isAppOfArity ``Arbol.hoja 2 then
      out.push (e.appArg!.getAppArgs.map fun x => match x with | .lit (.natVal v) => v | _ => 0)
    else out

partial def sumaArbol (v : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j == i+1 then v[i]! else sumaArbol v i ((i+j)/2) + sumaArbol v ((i+j)/2) j

/-- `resume! c k b`: summary number `c` (0 rows, 1 left hulls, 2 right hulls, 3 payment, 4 mass). -/
elab "resume! " c:num k:num b:ident : term => do
  let nm ← realizeGlobalConstNoOverloadWithInfo b
  let k := k.getNat
  let rs := reglasDe (← getEnv) (Lean.mkConst nm) #[]
  let vs := rs.map fun r => Id.run do
    let w := r[0]!
    match c.getNat with
    | 0 =>
      let mut p := r[2]!; let mut i := 0; let mut s := 0
      for _ in [0:r[1]!] do
        i := i + p % 65536
        s := s + 1 <<< (k*i)
        i := i + 1; p := p >>> 16
      return w * s
    | 1 => if r[3]! == 0 then 0 else w <<< (k*(r[3]!-1))
    | 2 => if r[4]! == 0 then 0 else w <<< (k*(r[4]!-1))
    | 3 => if r[4]! == 0 then w else 0
    | _ => w * (r[1]!+1)
  return mkRawNatLit (sumaArbol vs 0 vs.size)
end Cert
