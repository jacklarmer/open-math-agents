"""Replay the source bundle with the Lean and Mathlib environment provided by lake env."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=3,
                        help='number of independent numerical proof files to compile at once')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here/'manifest.json').read_bytes())
    for name, expected in manifest['files'].items():
        if sha256((here/name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'Unexpected source bytes in {name}')
    lean = shutil.which('lean')
    if not lean or not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run inside the pinned Lean and Mathlib environment, for example with lake env.')
    print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)
    libraries = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix='seven-residues-') as temp:
        root = Path(temp)
        for name in manifest['order']:
            shutil.copyfile(here/(name+'.lean'),root/(name+'.lean'))
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(root),*libraries]))

        def compile_module(name):
            result = subprocess.run([lean,'-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean'],
                                    cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout.decode('utf8',errors='replace')
            if result.returncode or 'sorryAx' in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(name+'\n'+log)
            if name in {'Sharp130','SevenClass390'}:
                endpoints = ({'Mod130.no_seven','Mod130.collision_of_seven','Mod130.maximum_six'}
                             if name=='Sharp130' else {'Mod390.class_le_six','Mod390.capacity_of_seven_in_class'})
                reports = {decl:{ax.strip() for ax in body.split(',')} for decl,body in
                    re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
                if set(reports) != endpoints or any(uses - {'propext','Classical.choice','Quot.sound'} for uses in reports.values()):
                    raise RuntimeError(log)
                print(log,flush=True)
            else:
                print(name,flush=True)

        order = manifest['order']
        segments = [name for name in order if name.startswith('Segment1_')]
        for name in order:
            if name==segments[0]:
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    list(pool.map(compile_module,segments))
            elif name not in segments:
                compile_module(name)


if __name__=='__main__':
    main()
