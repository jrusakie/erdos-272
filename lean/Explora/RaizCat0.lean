import Explora.RaizDatos
import Explora.RaizReglas

/- Kernel check of branches 0 and 1 of the catalogue of shapes. -/
namespace Erdos272.Plano.Raiz

theorem ok0 : allTree (entry rules catalogue) rama0 = true := by decide +kernel
theorem ok1 : allTree (entry rules catalogue) rama1 = true := by decide +kernel

end Erdos272.Plano.Raiz
