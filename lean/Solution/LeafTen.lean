import Solution.LeafPlan
namespace Erdos272.Cross.Solver

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem clear0_10_10 : Clear 0 10 10 :=
  pass_sound 3 (.size
(.side
(.side
(.size
(.side
(.leaf 41644077875358) (.leaf 139460884)) (.leaf 596)) (.size
(.leaf 117440778) (.leaf 448))) (.leaf 320)) (.leaf 576)) (by decide +kernel)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem clear2_10_10 : Clear 2 10 10 :=
  pass_sound 3 (.size
(.side
(.side
(.size
(.side
(.leaf 153092296) (.leaf 35734215721153)) (.side
(.leaf 584) (.leaf 136315208))) (.size
(.side
(.leaf 119537992) (.leaf 26938120863944)) (.leaf 119537928))) (.side
(.size
(.side
(.leaf 328) (.leaf 69206216)) (.leaf 83886344)) (.size
(.leaf 200) (.leaf 200)))) (.side
(.leaf 584) (.leaf 328))) (by decide +kernel)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem clear3_10_10 : Clear 3 10 10 :=
  pass_sound 3 (.size
(.side
(.side
(.leaf 153092431) (.leaf 119537992)) (.side
(.size
(.leaf 328) (.leaf 320)) (.leaf 200))) (.leaf 0)) (by decide +kernel)

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem clear4_10_10 : Clear 4 10 10 :=
  pass_sound 3 (.size
(.side
(.side
(.size
(.side
(.leaf 606) (.leaf 532)) (.leaf 0)) (.size
(.leaf 458) (.leaf 0))) (.leaf 320)) (.leaf 0)) (by decide +kernel)
end Erdos272.Cross.Solver
