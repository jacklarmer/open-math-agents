"""Rebuild the modulus-390 proof sources with the Lean and Mathlib provided by lake env."""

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
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    here = Path(__file__).resolve().parent
    manifest = json.loads((here/'manifest.json').read_bytes())
    for name, digest in manifest['files'].items():
        if sha256((here/name).read_bytes()).hexdigest() != digest:
            raise RuntimeError('Source hash mismatch for '+name)
    lean = shutil.which('lean')
    if not lean or not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run lake env python replay.py inside the matching Lean and Mathlib environment.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version '+manifest['leanVersion']+',' not in version or manifest['leanCommit'] not in version:
        raise SystemExit('Lean version mismatch: '+version)
    print(version,flush=True)
    libraries = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix='four-outsiders-390-') as temp:
        root = Path(temp)
        for name in manifest['modules']:
            shutil.copyfile(here/(name+'.lean'),root/(name+'.lean'))
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(root),*libraries]))

        def compile_module(name):
            proc = subprocess.run([lean,'-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean'],
                                  cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = proc.stdout.decode('utf8',errors='replace')
            if proc.returncode or 'sorryAx' in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(name+'\n'+log)
            for endpoint in manifest['endpoints'].get(name,[]):
                report = re.search("'"+re.escape(endpoint)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
                if not report or (report[1] and set(report[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}):
                    raise RuntimeError('Endpoint axiom check for '+endpoint+'\n'+log)
                print(report[0],flush=True)
            print(name,flush=True)

        for step in manifest['steps']:
            if isinstance(step,str):
                compile_module(step)
            else:
                with ThreadPoolExecutor(max_workers=args.jobs) as workers:
                    for _ in workers.map(compile_module,step): pass


if __name__=='__main__':
    main()
