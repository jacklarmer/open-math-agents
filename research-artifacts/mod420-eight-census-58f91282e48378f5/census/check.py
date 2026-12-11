"""Rebuild and audit all eight-point classes at modulus 420. Requires Python and a C compiler."""
import json
import os
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--signed', action='store_true', help='Repeat the independent signed-sum enumeration of the marked gcd-three branch.')
options=args.parse_args()
compiler=os.environ.get('CC') or shutil.which('clang') or shutil.which('gcc') or shutil.which('cc')
if not compiler:
    lean=shutil.which('lean')
    fallback=Path(lean).with_name('clang.exe') if lean else None
    if fallback and fallback.is_file():
        compiler=str(fallback)
    else:
        raise SystemExit('Set CC to a C compiler such as clang or gcc.')
with TemporaryDirectory(prefix='eight-420-') as raw:
    root=Path(raw)
    jobs=root/'census'
    jobs.mkdir()
    comp=root/'nonpivot'
    comp.mkdir()
    for filename in ('Census420.c','classify.py','audit.py'):
        shutil.copy(here/filename,jobs/filename)
    for filename in ('census.py','scan420.py'):
        shutil.copy(here.parent/'nonpivot'/filename,comp/filename)
    exe=jobs/('eight.exe' if os.name=='nt' else 'eight')
    subprocess.run([compiler,'-O3',str(jobs/'Census420.c'),'-o',str(exe)],check=True)
    output=subprocess.check_output([exe])
    rows=sorted(tuple(sorted(map(int,s.split()))) for s in output.splitlines())
    (jobs/'fixed-pair.csv').write_bytes(''.join(','.join(map(str,row))+'\n' for row in rows).encode())
    assert (jobs/'fixed-pair.csv').read_bytes()==(here/'fixed-pair.csv').read_bytes()
    if options.signed:
        signed=jobs/('signed.exe' if os.name=='nt' else 'signed')
        subprocess.run([compiler,'-O3',str(here/'independent'/'signed420.c'),'-o',str(signed)],check=True)
        signed_rows=sorted(tuple(sorted(map(int,s.split()))) for s in subprocess.check_output([signed]).splitlines())
        assert signed_rows==rows
    for source in (comp/'census.py',jobs/'classify.py',jobs/'audit.py'):
        subprocess.run([sys.executable,source],check=True)
    for name in ('census.json','necklace-audit.json'):
        assert json.loads((here/name).read_bytes())==json.loads((jobs/name).read_bytes())
    assert json.loads((comp/'eight-census.json').read_bytes())==json.loads((here.parent/'nonpivot/eight-census.json').read_bytes())
    result=json.loads((jobs/'necklace-audit.json').read_bytes())
    print(f"Reproduced {result['orbitCount']} affine classes and {result['setsContainingZero']} zero-containing sets.")
