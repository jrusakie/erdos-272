import Solution.LeafScaleTree
namespace Erdos272.Cross.Solver

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem large3 : Large 3 :=
  proof (by decide) (.side
(.depth
(.side
(.depth
(.side
(.depth
(.side
(.depth
(.side
(.depth
(.side
(.depth
(.point 50 50) (.point 50 50)) (.point 50 50)) (.point 50 50)) (.depth
(.point 50 50) (.point 50 50))) (.point 50 50)) (.depth
(.side
(.point 50 50) (.point 50 50)) (.point 50 50))) (.side
(.point 50 50) (.point 50 50))) (.depth
(.side
(.depth
(.side
(.depth
(.point 48 52) (.point 46 54)) (.depth
(.point 44 56) (.point 42 58))) (.point 42 58)) (.depth
(.side
(.depth
(.side
(.point 42 58) (.point 40 60)) (.point 38 62)) (.depth
(.side
(.point 38 62) (.point 36 64)) (.point 34 66))) (.side
(.point 36 64) (.point 32 68)))) (.side
(.point 38 62) (.point 30 70)))) (.side
(.depth
(.point 44 56) (.point 36 64)) (.point 20 85))) (.depth
(.side
(.depth
(.side
(.depth
(.side
(.depth
(.side
(.point 34 66) (.point 32 68)) (.point 30 70)) (.depth
(.side
(.depth
(.point 30 70) (.point 30 70)) (.point 28 74)) (.point 26 76))) (.point 24 80)) (.depth
(.side
(.depth
(.side
(.point 24 81) (.point 24 81)) (.point 24 79)) (.depth
(.point 20 88) (.point 20 85))) (.point 20 85))) (.point 18 89)) (.depth
(.side
(.depth
(.point 16 95) (.point 16 90)) (.point 16 95)) (.point 12 93))) (.point 10 94))) (.point 10 99)) (.depth
(.side
(.depth
(.point 14 98) (.point 10 93)) (.point 10 99)) (.point 10 96))) (by decide +kernel)

end Erdos272.Cross.Solver
