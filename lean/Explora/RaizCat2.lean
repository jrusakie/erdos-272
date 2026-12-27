import Explora.RaizDatos
import Explora.RaizReglas

/- Kernel check of branches 4 and 5 of the catalogue of shapes. -/
namespace Erdos272.Plano.Raiz

theorem ok4 : allTree (entry rules catalogue) rama4 = true := by decide +kernel
theorem ok5 : allTree (entry rules catalogue) rama5 = true := by decide +kernel

end Erdos272.Plano.Raiz
