import Explora.RaizDatos
import Explora.RaizReglas

/- Kernel check of branches 2 and 3 of the catalogue of shapes. -/
namespace Erdos272.Plano.Raiz

theorem ok2 : allTree (entry rules catalogue) rama2 = true := by decide +kernel
theorem ok3 : allTree (entry rules catalogue) rama3 = true := by decide +kernel

end Erdos272.Plano.Raiz
