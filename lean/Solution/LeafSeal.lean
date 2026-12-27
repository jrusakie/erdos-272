import Solution.LeafLarge
import Solution.LeafTen
import Solution.LeafA
import Solution.LeafZ2
import Solution.LeafZ
import Solution.LeafMid20
import Solution.LeafMid40
import Solution.LeafMid60
import Solution.LeafMid100
import Solution.LeafMid150
import Solution.LeafMid200
import Solution.LeafMid250
import Solution.LeafMid300
import Solution.LeafMid360
import Solution.LeafMid420
import Solution.LeafMid500
import Solution.LeafMid580
import Solution.LeafMid660
import Solution.LeafMid740
import Solution.LeafMid820
import Solution.LeafMid900
import Solution.LeafRest420
import Solution.LeafRest500
import Solution.LeafRest580
import Solution.LeafRest660
import Solution.LeafRest740
import Solution.LeafRest820

namespace Erdos272.Cross.Solver
open Finset

theorem finite0 : Clear 0 10 999 :=
  (combine 299
(combine 59
(combine 19
(combine 10
clear0_10_10 clear0_11_19) (combine 39
clear0_20_39 clear0_40_59)) (combine 149
(combine 99
clear0_60_99 clear0_100_149) (combine 199
clear0_150_199 (combine 249
clear0_200_249 clear0_250_299)))) (combine 659
(combine 419
(combine 359
clear0_300_359 clear0_360_419) (combine 499
clear0_420_499 (combine 579
clear0_500_579 clear0_580_659))) (combine 819
(combine 739
clear0_660_739 clear0_740_819) (combine 899
clear0_820_899 (combine 959
clear0_900_959 clear0_960_999)))))

theorem finite2 : Clear 2 10 999 :=
  (combine 299
(combine 59
(combine 19
(combine 10
clear2_10_10 clear2_11_19) (combine 39
clear2_20_39 clear2_40_59)) (combine 149
(combine 99
clear2_60_99 clear2_100_149) (combine 199
clear2_150_199 (combine 249
clear2_200_249 clear2_250_299)))) (combine 659
(combine 419
(combine 359
clear2_300_359 clear2_360_419) (combine 499
clear2_420_499 (combine 579
clear2_500_579 clear2_580_659))) (combine 819
(combine 739
clear2_660_739 clear2_740_819) (combine 899
clear2_820_899 (combine 959
clear2_900_959 clear2_960_999)))))

theorem finite3 : Clear 3 10 999 :=
  (combine 299
(combine 59
(combine 19
(combine 10
clear3_10_10 clear3_11_19) (combine 39
clear3_20_39 clear3_40_59)) (combine 149
(combine 99
clear3_60_99 clear3_100_149) (combine 199
clear3_150_199 (combine 249
clear3_200_249 clear3_250_299)))) (combine 659
(combine 419
(combine 359
clear3_300_359 clear3_360_419) (combine 499
clear3_420_499 (combine 579
clear3_500_579 clear3_580_659))) (combine 819
(combine 739
clear3_660_739 clear3_740_819) (combine 899
clear3_820_899 (combine 959
clear3_900_959 clear3_960_999)))))

theorem finite4 : Clear 4 10 999 :=
  (combine 299
(combine 59
(combine 19
(combine 10
clear4_10_10 clear4_11_19) (combine 39
clear4_20_39 clear4_40_59)) (combine 149
(combine 99
clear4_60_99 clear4_100_149) (combine 199
clear4_150_199 (combine 249
clear4_200_249 clear4_250_299)))) (combine 659
(combine 419
(combine 359
clear4_300_359 clear4_360_419) (combine 499
clear4_420_499 (combine 579
clear4_500_579 clear4_580_659))) (combine 819
(combine 739
clear4_660_739 clear4_740_819) (combine 899
clear4_820_899 (combine 959
clear4_900_959 clear4_960_999)))))

theorem closed {L R D m s Z u : ℕ} (c : Challenge L R D m s Z u) (hn : 10 ≤ L+R) : False := by
  by_cases hh : 1000 ≤ L+R
  · exact thousand c hh
  have hu : L+R ≤ 999 := by omega
  obtain ⟨e,he,h⟩ := mode c
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact finite0 c h hn hu
  · exact finite2 c h hn hu
  · exact finite3 c h hn hu
  · exact finite4 c h hn hu

end Erdos272.Cross.Solver
