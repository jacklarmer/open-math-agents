import OrbitCheck390

namespace Mod390.OrbitCheck

/-- Canonical representatives from the signed-difference and positive-subset-sum enumerations. -/
def representatives : List (List V) :=
  [[0, 2, 10, 15, 50, 54, 80, 210],
    [0, 2, 10, 15, 50, 80, 210, 366],
    [0, 2, 10, 15, 54, 80, 210, 370],
    [0, 2, 10, 15, 80, 210, 366, 370],
    [0, 2, 10, 15, 90, 160, 366, 370],
    [0, 2, 10, 15, 110, 180, 366, 370],
    [0, 2, 10, 50, 54, 80, 210, 275],
    [0, 2, 10, 50, 54, 250, 270, 275],
    [0, 2, 10, 50, 80, 210, 275, 366],
    [0, 2, 10, 50, 106, 145, 300, 320],
    [0, 2, 10, 50, 106, 275, 300, 320],
    [0, 2, 10, 54, 80, 210, 275, 370],
    [0, 2, 10, 80, 210, 275, 366, 370],
    [0, 2, 12, 26, 32, 92, 192, 377],
    [0, 2, 12, 26, 32, 92, 222, 377],
    [0, 2, 12, 26, 32, 117, 182, 312],
    [0, 2, 12, 26, 32, 182, 312, 377],
    [0, 2, 12, 26, 92, 222, 372, 377],
    [0, 2, 12, 26, 117, 182, 312, 342],
    [0, 2, 12, 26, 117, 182, 312, 372],
    [0, 2, 12, 26, 162, 302, 372, 377],
    [0, 2, 12, 26, 182, 312, 342, 377],
    [0, 2, 12, 26, 182, 312, 372, 377],
    [0, 2, 12, 32, 117, 182, 312, 338],
    [0, 2, 12, 32, 182, 312, 338, 377],
    [0, 2, 12, 52, 117, 208, 242, 312],
    [0, 2, 12, 52, 117, 242, 286, 312],
    [0, 2, 12, 52, 208, 242, 247, 312],
    [0, 2, 12, 52, 242, 247, 286, 312],
    [0, 2, 12, 92, 112, 117, 208, 352],
    [0, 2, 12, 117, 182, 312, 338, 342],
    [0, 2, 12, 117, 182, 312, 338, 372],
    [0, 2, 12, 182, 312, 338, 342, 377],
    [0, 2, 12, 182, 312, 338, 372, 377],
    [0, 2, 15, 50, 54, 80, 140, 210],
    [0, 2, 15, 50, 80, 140, 210, 366],
    [0, 2, 15, 54, 80, 120, 210, 230],
    [0, 2, 15, 80, 120, 210, 230, 366],
    [0, 2, 32, 78, 82, 117, 172, 242]]

theorem count_and_distinct :
    representatives.length = 39 ∧ representatives.Nodup := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

/-- Every listed set generates the group, has pairwise nonunit differences modulo 130,
and has distinct centered subset sums at every anchor. -/
theorem all_representatives : ∀ xs ∈ representatives, GeneratingEight xs.toFinset := by
  have checked : ∀ xs ∈ representatives, properties xs := by decide +kernel
  exact fun xs hx => generatingEight_of_properties (checked xs hx)

end Mod390.OrbitCheck

#print axioms Mod390.OrbitCheck.count_and_distinct
#print axioms Mod390.OrbitCheck.all_representatives
