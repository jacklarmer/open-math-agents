"""Rebuild and audit all eight-point classes at modulus 462. Requires Python and a C compiler."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
compiler=os.environ.get('CC') or shutil.which('clang') or shutil.which('gcc') or shutil.which('cc')
if not compiler:
    raise SystemExit('Set CC to the path of a C compiler such as clang.')
with TemporaryDirectory(prefix='eight-462-') as raw:
    root=Path(raw)
    jobs=root/'census'
    jobs.mkdir()
    comp=root/'nonpivot'
    comp.mkdir()
    for filename in ('Census462.c','classify.py','audit.py'):
        shutil.copy(here/filename,jobs/filename)
    for filename in ('census.py','scan462.py'):
        shutil.copy(here.parent/'nonpivot'/filename,comp/filename)
    exe=jobs/('eight.exe' if os.name=='nt' else 'eight')
    subprocess.run([compiler,'-O3',str(jobs/'Census462.c'),'-o',str(exe)],check=True)
    output=subprocess.check_output([exe])
    rows=sorted(tuple(sorted(map(int,s.split()))) for s in output.splitlines())
    (jobs/'fixed-pair.csv').write_bytes(''.join(','.join(map(str,row))+'\n' for row in rows).encode())
    assert (jobs/'fixed-pair.csv').read_bytes()==(here/'fixed-pair.csv').read_bytes()
    for source in (comp/'census.py',jobs/'classify.py',jobs/'audit.py'):
        subprocess.run([sys.executable,source],check=True)
    for name in ('census.json','necklace-audit.json'):
        assert json.loads((here/name).read_bytes())==json.loads((jobs/name).read_bytes())
    print('All 3,581 affine classes and 3,420,480 zero-containing sets reproduced.')
