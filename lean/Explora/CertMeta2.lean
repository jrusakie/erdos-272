import Explora.CertMeta
import Explora.CertFases
open Lean Meta Elab Term

/-! Reading lists of hulls and of progression rows. Not trusted: the kernel checks the term. -/
namespace Cert

def listaDe (ty ctor : Name) (c : Nat) (s : String) : Expr := Id.run do
  let v := numeros s
  let α := Lean.mkConst ty
  let mut e := mkApp (Lean.mkConst ``List.nil [0]) α
  let m := v.size / c
  for i in [0:m] do
    let mut r := Lean.mkConst ctor
    for t in [0:c] do r := mkApp r (mkRawNatLit v[c*(m-1-i)+t]!)
    e := mkApp3 (Lean.mkConst ``List.cons [0]) α r e
  return e

/-- `cascos! "a d m …"`: list of hulls. -/
elab "cascos! " s:str : term => return listaDe ``Casco ``Casco.mk 3 s.getString
/-- `tramos! "i w a d m …"`: list of progression rows with their phase weight. -/
elab "tramos! " s:str : term => return listaDe ``Tramo ``Tramo.mk 5 s.getString
end Cert
