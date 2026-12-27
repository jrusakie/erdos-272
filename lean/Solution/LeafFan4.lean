import Solution.LeafScaleTree
namespace Erdos272.Cross.Solver

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem large4 : Large 4 :=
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
(.point 50 50) (.point 50 50)) (.point 50 50)) (.point 50 50)) (.point 50 50)) (.point 50 50)) (.depth
(.side
(.point 50 50) (.point 50 50)) (.point 50 50))) (.side
(.point 50 50) (.point 50 50))) (.depth
(.side
(.depth
(.side
(.point 50 50) (.point 46 54)) (.point 44 56)) (.depth
(.side
(.point 42 58) (.depth
(.point 36 64) (.point 36 64))) (.point 36 64))) (.side
(.point 40 60) (.point 32 68)))) (.side
(.depth
(.point 48 52) (.point 40 60)) (.depth
(.point 28 72) (.point 22 78)))) (.depth
(.side
(.depth
(.side
(.depth
(.side
(.depth
(.point 34 66) (.point 32 68)) (.depth
(.point 30 70) (.point 28 72))) (.point 28 72)) (.depth
(.side
(.point 24 81) (.point 22 83)) (.point 22 81))) (.point 18 89)) (.depth
(.side
(.point 18 92) (.point 16 93)) (.point 14 90))) (.point 12 94))) (.side
(.depth
(.point 20 85) (.point 12 88)) (.point 10 93))) (.depth
(.side
(.depth
(.point 12 98) (.point 10 94)) (.point 10 99)) (.point 10 97))) (by decide +kernel)

end Erdos272.Cross.Solver
