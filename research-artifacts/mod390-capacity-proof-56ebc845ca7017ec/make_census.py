"""Turn the independently audited 458 + 39 eight-point orbits into a Lean example certificate."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
three = json.loads((here/'census-gcd3.json').read_bytes())
other = json.loads((here/'census-other.json').read_bytes())
rows = sorted([r['canonical'] for r in three['orbits']] + [r['points'] for r in other['representatives']])
assert len(rows) == len(set(map(tuple,rows))) == 497
assert all(row[0:2] == [0,2] and any(x % 2 for x in row) for row in rows)
head = ['import Census390','','namespace Mod390.Census','',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 512','']
groups = []
for i in range(0,len(rows),25):
    name = f'group{i//25:02d}'
    groups.append(name)
    group = ',\n   '.join(str(row) for row in rows[i:i+25])
    head.extend([f'def {name} : List (List V) :=',f'  [{group}]','',
                 f'private theorem {name}_checks : ∀ x ∈ {name}, properties x := by decide +kernel',''])
def chain(parts, op):
    value = parts[-1]
    for part in reversed(parts[:-1]):
        value = op(part,value)
    return value
points = chain(groups,lambda a,b: f'({a} ++ {b})')
facts = chain([name+'_checks' for name in groups],lambda a,b: f'(append_checked {a} {b})')
head.extend(['private theorem append_checked {a b : List (List V)}',
             '    (left : ∀ x ∈ a, properties x) (right : ∀ x ∈ b, properties x) :',
             '    ∀ x ∈ a ++ b, properties x :=',
             '  fun x hx => (List.mem_append.mp hx).elim (left x) (right x)','',
             'def representatives : List (List V) :=','  ' + points,'',
             'theorem count_and_distinct : representatives.length = 497 ∧ representatives.Nodup := by',
             '  decide +kernel','',
             '/-- Every listed canonical eight-set satisfies the original registry assumptions',
             'at size eight and violates the proposed conclusion for every projection. -/',
             'theorem all_representatives (xs : List V) (hx : xs ∈ representatives) :',
             '    EightCounterexample xs.toFinset ∧ ¬ Collision xs.toFinset := by',
             '  apply sound',f'  exact {facts} xs hx','',
             'end Mod390.Census','','#print axioms Mod390.Census.all_representatives',
             '#print axioms Mod390.Census.count_and_distinct',''])
(here/'Census497.lean').write_text('\n'.join(head),encoding='utf8',newline='\n')
