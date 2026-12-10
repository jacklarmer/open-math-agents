"""Reproduce the eight-point census modulo 390 or check its archived representatives."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit-only',action='store_true',help='check all 497 representatives and their affine images')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here/'manifest.json').read_bytes())
    for name, digest in manifest['files'].items():
        if sha256((here/name).read_bytes()).hexdigest()!=digest: raise RuntimeError('Hash mismatch: '+name)
    with tempfile.TemporaryDirectory(prefix='eight-census-390-') as temp:
        root = Path(temp)
        for name in manifest['files']:
            target = root/name
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy(here/name,target)
        native = root/'mod390-four/native'
        eight = native/'eight'
        other = root/'mod390-nopivot'
        def run(argv,cwd):
            p = subprocess.run(argv,cwd=cwd,capture_output=True)
            if p.returncode: raise RuntimeError(p.stdout.decode(errors='replace')+'\n'+p.stderr.decode(errors='replace'))
            print(Path(str(argv[1] if argv[0]==sys.executable else argv[0])).name+' passed',flush=True)
        def check_script(path): run([sys.executable,path.name],path.parent)
        if not args.audit_only:
            cc = shutil.which('clang') or shutil.which('gcc') or shutil.which('cc')
            if not cc: raise SystemExit('A C compiler (Clang or GCC) is needed for the full enumeration.')
            run([cc,'-O3','eight.c','-o','eight.exe'],eight)
            run([cc,'-O3','validate.c','-o','validate.exe'],native)
            run([str(native/'validate.exe')],native)
            check_script(eight/'orbits.py')
            check_script(eight/'full_orbits.py')
            check_script(eight/'gap_census.py')
            check_script(other/'eight_orbits.py')
            for fname in ['sets_sorted.csv','gap_census.json']:
                if (eight/fname).read_bytes().replace(b'\r\n',b'\n')!=(here/'mod390-four/native/eight'/fname).read_bytes().replace(b'\r\n',b'\n'):
                    raise RuntimeError('Regenerated normalized census differs: '+fname)
            ordinary = json.loads((other/'eight-orbits.json').read_bytes())
            if ordinary!=json.loads((here/'mod390-nopivot/eight-orbits.json').read_bytes()): raise RuntimeError('Complement mismatch')
        check_script(eight/'union.py')
        check_script(other/'audit_census.py')
        counts = json.loads((eight/'union-receipt.json').read_bytes())
        audit = json.loads((other/'eight-census-audit.json').read_bytes())
        if [counts['gcdThreePairOrbitCount'],counts['noGcdThreePairOrbitCount'],counts['totalAffineImages'],
            counts['imagesContainingZero'],audit['ordinarySubsetsEvaluated']] != [458,39,18607680,381696,508928]:
            raise RuntimeError('Census totals differ from the reported values')
        print('497 affine orbits; 18,607,680 images; 381,696 images containing zero.')


if __name__=='__main__': main()
