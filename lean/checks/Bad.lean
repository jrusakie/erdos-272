-- Negative control: a declaration of type P → Q with the identity as proof, stored without a kernel check.
import Lean
open Lean
set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM <| addDecl <| .thmDecl {
  name := `bad, levelParams := []
  type := .forallE `P (.sort 0) (.forallE `Q (.sort 0) (.forallE `h (.bvar 1) (.bvar 1) .default) .default) .default
  value := .lam `P (.sort 0) (.lam `Q (.sort 0) (.lam `h (.bvar 1) (.bvar 0) .default) .default) .default }
#check bad
