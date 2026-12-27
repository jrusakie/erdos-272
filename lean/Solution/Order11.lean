import Solution.Order11Small
import Solution.FromForest
namespace Erdos272.Check

theorem exact_11 : maxArithInterCard 11 = erdos_272.answer 11 :=
  from_forests (by decide) (by decide) catalog11 seven11 large11 small11 (by decide)

end Erdos272.Check
