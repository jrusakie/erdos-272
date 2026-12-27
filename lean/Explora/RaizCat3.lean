import Explora.RaizDatos
import Explora.RaizReglas

/- Kernel check of branches 6 and 7 of the catalogue of shapes. -/
namespace Erdos272.Plano.Raiz

theorem ok6 : allTree (entry rules catalogue) rama6 = true := by decide +kernel
theorem ok7 : allTree (entry rules catalogue) rama7 = true := by decide +kernel

end Erdos272.Plano.Raiz
