import Lean
import Explora.CertNucleo
open Lean Meta Elab Command Term

/-! Reading data from text and measuring kernel time. None of this is trusted:
the kernel checks the resulting term. -/
namespace Cert

def digito (c : UInt8) : Nat :=
  if c ≥ 97 then c.toNat - 87 else c.toNat - 48

/-- Hexadecimal by divide and conquer. -/
partial def hexNat (b : ByteArray) (i j : Nat) : Nat :=
  if j ≤ i + 16 then Id.run do
    let mut v := 0
    for t in [i:j] do v := 16*v + digito (b.get! t)
    return v
  else
    let h := (i+j)/2
    (hexNat b i h <<< (4*(j-h))) + hexNat b h j

/-- Splits a text into hexadecimal numbers separated by blanks or line breaks. -/
def numeros (s : String) : Array Nat := Id.run do
  let b := s.toUTF8
  let mut out := #[]
  let mut i := 0
  let mut ini := 0
  let n := b.size
  while i < n do
    let c := b.get! i
    if c == 32 || c == 10 || c == 59 then
      if ini < i then out := out.push (hexNat b ini i)
      ini := i+1
    i := i+1
  if ini < n then out := out.push (hexNat b ini n)
  return out

partial def arbolDe (α : Expr) (v : Array Expr) (i j : Nat) : Expr :=
  if j ≤ i+1 then mkApp2 (Lean.mkConst ``Arbol.hoja) α v[i]!
  else let h := (i+j)/2
    mkApp3 (Lean.mkConst ``Arbol.nodo) α (arbolDe α v i h) (arbolDe α v h j)

/-- `reglas! "w s p a b ..."`: balanced tree of rules. -/
elab "reglas! " s:str : term => do
  let v := numeros s.getString
  let mut lits : Std.HashMap Nat Expr := {}
  let mut rs : Array Expr := #[]
  for i in [0:v.size/5] do
    let mut e := Lean.mkConst ``Regla.mk
    for t in [0:5] do
      let x := v[5*i+t]!
      let l := lits.getD x (mkRawNatLit x)
      lits := lits.insert x l
      e := mkApp e l
    rs := rs.push e
  return arbolDe (Lean.mkConst ``Regla) rs 0 rs.size

/-- `nat! "..."`: hexadecimal literal; blanks and line breaks are allowed inside. -/
elab "nat! " s:str : term => do
  let b := ByteArray.mk (s.getString.toUTF8.data.filter fun c => c != 32 && c != 10)
  return mkRawNatLit (hexNat b 0 b.size)

/-- Checks `t = true` (or `t = v`) in the kernel by reflexivity and reports the time. -/
def cronometra (rot : String) (ud : Nat) (ty pf : Expr) : TermElabM Unit := do
  let nm ← mkFreshUserName `prueba
  let d := Declaration.thmDecl { name := nm, levelParams := [], type := ty, value := pf }
  let env ← getEnv
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 0 d none with
  | .ok _ => pure ()
  | .error ex => throwError ex.toMessageData (← getOptions)
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  logInfo m!"{rot}: {(t1-t0)/1000} µs; por unidad {(t1-t0)/ud} ns; latidos {h1-h0}"

elab "#nucleo " s:str r:num t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (some (Lean.mkConst ``Bool))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  cronometra s.getString r.getNat (← mkEq e (Lean.mkConst ``Bool.true))
    (mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
end Cert
