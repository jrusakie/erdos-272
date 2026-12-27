import Explora.CertMeta2
import Explora.CertFormas
open Lean Elab Term

/-! Reading lists of shapes. Not trusted. -/
namespace Cert
/-- `formas! "D c l …"`: list of shapes. -/
elab "formas! " s:str : term => return listaDe ``Forma ``Forma.mk 3 s.getString
end Cert
