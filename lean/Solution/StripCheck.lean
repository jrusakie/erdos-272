import Solution.Strips
namespace Erdos272.Scale

theorem over0 : check 0 7700 strips0 = true := by decide +kernel
theorem over2 : check 2 7700 strips2 = true := by decide +kernel
theorem over3 : check 3 7700 strips3 = true := by decide +kernel

theorem rates_le : total rate 12 ≤ coeff := by decide +kernel
theorem exact_rate {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 12) : rate d * d^2 = M := by
  interval_cases d <;> decide +kernel

theorem coeff_eq : 500*coeff = 823*M := by decide +kernel
theorem M_pos : 0 < M := by decide +kernel
theorem K_pos : 0 < K := by decide +kernel

end Erdos272.Scale
