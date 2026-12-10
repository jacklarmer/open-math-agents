"""Replay the graph certificates with Lean 4.33.1 and the pinned Formal Conjectures environment."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
FORM = 'FormalConjectures/ErdosProblems/85.lean'
PRIOR = 'OMAReductions/R_Erdos85_erdos_85_R1.lean'
FILES = [FORM, PRIOR, 'EvenPair.lean', 'RemoteDeletion.lean']
PUBLIC = ['Erdos85Pair.no_friendship', 'Erdos85Pair.delete_pair', 'Erdos85Pair.regular_unique_order',
          'Erdos85Pair.separated_pair', 'Erdos85Pair.interpolate_two', 'Erdos85Pair.threshold_two', 'Erdos85Remote.remote_delete',
          'Erdos85Remote.short_walk_obstruction']
ALLOWED = {'propext','Classical.choice','Quot.sound'}


def lean_run(args, cwd, env, statement=False):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, encoding='utf8', errors='replace')
    log = p.stdout+p.stderr
    warnings = [s for s in log.splitlines() if 'warning:' in s]
    if p.returncode or 'error:' in log or (warnings and not
            (statement and all(re.search(r"declaration uses ['`]sorry['`]",s) for s in warnings))):
        raise RuntimeError(log)
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt',type=Path)
    args = parser.parse_args()
    lean = shutil.which('lean')
    if lean is None:
        raise SystemExit('Run with lake env in the pinned Formal Conjectures checkout.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.33.1,' not in version:
        raise SystemExit('Use Lean 4.33.1.')
    paths = [Path(p).resolve() for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    results = {'lean':version,'formalConjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
               'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','sources':{}}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,*paths])))
        for name in FILES:
            data = (HERE/name).read_bytes()
            out = work/name
            out.parent.mkdir(parents=True,exist_ok=True)
            results['sources'][name] = sha256(data).hexdigest()
            if name == PRIOR:
                blob = sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
                assert blob == '450c401612ffa10ce8f11aa3455a24a71425fa6b'
                for helper in ['unique_common','even_selection','realize_induced']:
                    token = ('private lemma '+helper+' ').encode()
                    assert data.count(token) == 1
                    data = data.replace(token,('lemma '+helper+' ').encode())
            out.write_bytes(data)
            lean_run([lean,'-j1','-o',str(out.relative_to(work).with_suffix('.olean')),name],
                     work,env,statement=name==FORM)
            print('Verified '+name,flush=True)
        audit = ['import EvenPair','import RemoteDeletion','',
                 '/-! Axiom audit for the vertex-deletion theorems. -/','',
                 *['#print axioms '+n for n in PUBLIC]]
        (work/'Audit.lean').write_text('\n'.join(audit)+'\n',encoding='utf8')
        log = lean_run([lean,'-j1','Audit.lean'],work,env)
        axioms = {n:[a.strip() for a in values.split(',') if a.strip()] for n,values in
                  re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
        for n in re.findall(r"'([^']+)' does not depend on any axioms",log):
            axioms[n] = []
        assert set(axioms) == set(PUBLIC) and all(set(values) <= ALLOWED for values in axioms.values())
        results['axioms'] = axioms
    if args.receipt:
        args.receipt.write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print('Verified two prerequisites and two graph modules; audited 8 public theorem dependencies.')


if __name__ == '__main__':
    main()
