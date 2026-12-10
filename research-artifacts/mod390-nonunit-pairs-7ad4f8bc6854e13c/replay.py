"""Verify the source manifest and replay the 390 proof with the supplied lake env."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=3)
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    manifest=json.loads((here/'manifest.json').read_bytes())
    for name,expected in manifest['files'].items():
        if sha256((here/name).read_bytes()).hexdigest()!=expected:
            raise ValueError(f'Unexpected source bytes in {name}')
    lean=shutil.which('lean')
    if not lean or not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run with lake env in the pinned Lean and Mathlib environment.')
    print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
    libs=[str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    with TemporaryDirectory(prefix='nonunit390-') as scratch:
        dest=Path(scratch)
        for name in manifest['order']:
            shutil.copyfile(here/(name+'.lean'),dest/(name+'.lean'))
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(dest),*libs]))
        def build(name):
            result=subprocess.run([lean,'-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean'],
                                  env=env,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=result.stdout.decode('utf8',errors='replace')
            if result.returncode or 'sorryAx' in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(name+'\n'+log)
            if name in {'NoPivotResult','SixTripleResult'}:
                reports={decl:{ax.strip() for ax in axioms.split(',')} for decl,axioms in
                         re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
                endpoints=({'Mod390.NoPivot.normalized_collision','Mod390.NoPivot.collision_of_nonunit130_pairs'}
                           if name=='NoPivotResult' else {'Mod390.NoPivot.collision_of_nonunit130_pairs_via_triples'})
                if set(reports)!=endpoints or any(ax-{'propext','Classical.choice','Quot.sound'} for ax in reports.values()):
                    raise RuntimeError(log)
                print(log,flush=True)
            else:
                print(name,flush=True)
        order=manifest['order']
        segments=[name for name in order if name.startswith(('Segment','Tri5_','Tri15_'))]
        sections=[name for name in order if name.startswith('PairSection')]
        for name in order:
            if name in segments or name in sections:
                if name!=next(n for n in order if n in segments or n in sections): continue
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    list(pool.map(build,sections))
                    list(pool.map(build,segments))
            else:
                build(name)


if __name__=='__main__':
    main()
