import Np420Triple
namespace Mod420.Check.Triples.Numeric
/-- Every normalized triple starts with exactly 72 fourth-point candidates. -/
theorem normalized_root_sizes :
    (members 420 (pool 5 12)).length = 72 ∧
    (members 420 (pool 5 26)).length = 72 ∧
    (members 420 (pool 5 54)).length = 72 ∧
    (members 420 (pool 5 68)).length = 72 ∧
    (members 420 (pool 5 82)).length = 72 ∧
    (members 420 (pool 5 124)).length = 72 ∧
    (members 420 (pool 15 8)).length = 72 ∧
    (members 420 (pool 15 22)).length = 72 ∧
    (members 420 (pool 15 36)).length = 72 ∧
    (members 420 (pool 15 78)).length = 72 := by
  repeat' apply And.intro
  all_goals decide +kernel
#print axioms normalized_root_sizes
end Mod420.Check.Triples.Numeric
