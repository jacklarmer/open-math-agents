"""Reconstruct the Lean list of the 39 orbit representatives from the public numerical data."""

import json
from pathlib import Path


here = Path(__file__).resolve().parent
records = json.loads((here/'eight-orbits.json').read_bytes())['representatives']
rows = [r['points'] for r in records]
assert len(set(tuple(a) for a in rows)) == 39
values = ',\n    '.join('[' + ', '.join(map(str, a)) + ']' for a in rows)
source = '''import OrbitCheck390

namespace Mod390.OrbitCheck

/-- Canonical representatives from the signed-difference and positive-subset-sum enumerations. -/
def representatives : List (List V) :=
  [''' + values + ''']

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
'''
(here/'OrbitRepresentatives390.lean').write_bytes(source.encode())
