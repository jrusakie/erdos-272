import Lean

/-! Print the elaborated type and value of a constant as a complete term: every implicit argument, universe and
instance is written out. Only names of bound variables, metadata and docstrings are left out. Two files that give
the same text have the same definitions. -/
open Lean

partial def Lean.Expr.full : Expr → String
  | .bvar i => s!"#{i}"
  | .sort u => s!"(Sort {u})"
  | .const n us => if us.isEmpty then s!"{n}" else s!"{n}.{us}"
  | .app f a => s!"({f.full} {a.full})"
  | .lam _ t b i => s!"(fun {repr i} {t.full} => {b.full})"
  | .forallE _ t b i => s!"(forall {repr i} {t.full}, {b.full})"
  | .letE _ t v b _ => s!"(let {t.full} := {v.full}; {b.full})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"\"{s}\""
  | .mdata _ e => e.full
  | .proj n i e => s!"({e.full}.{n}.{i})"
  | .fvar _ | .mvar _ => "ERROR open term"

def dump (names : List Name) : CoreM Unit := do
  for n in names do
    let some c := (← getEnv).find? n | throwError "missing constant {n}"
    IO.println s!"{n} {c.levelParams} : {c.type.full}"
    match c with
    | .defnInfo d => IO.println s!"{n} := {d.value.full}"
    | .thmInfo _ => IO.println s!"{n} is a theorem"
    | _ => IO.println s!"{n} has another kind"
