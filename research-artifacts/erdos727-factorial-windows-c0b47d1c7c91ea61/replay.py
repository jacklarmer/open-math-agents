"""Reproduce both exhaustive censuses with a C compiler, then compare all rows."""
import argparse
from pathlib import Path
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--cc', default=os.environ.get('CC','cc'))
opts = parser.parse_args()
with TemporaryDirectory() as temporary:
    dest = Path(temporary)
    shutil.copy(here/'audit.py', dest)
    for source, stem in [('windows','windows'), ('verify_windows','verify')]:
        exe = dest/(source + ('.exe' if os.name=='nt' else ''))
        subprocess.run([opts.cc, '-O3', str(here/(source+'.c')), '-o', str(exe)], check=True)
        for label, upper in [('50m',50_000_000),('500m',500_000_000)]:
            with (dest/f'{stem}-{label}.txt').open('wb') as result:
                subprocess.run([str(exe),str(upper)],check=True,stdout=result)
    subprocess.run([sys.executable, str(dest/'audit.py')], check=True)
    assert (dest/'audit.json').read_bytes() == (here/'audit.json').read_bytes() or (
        (dest/'audit.json').read_text() == (here/'audit.json').read_text())
    rows = [s for s in (dest/'windows-500m.txt').read_text().splitlines() if s.startswith('w ')]
    assert rows == (here/'witnesses.txt').read_text().splitlines()
    print('Both enumerations reproduce the published counts and witness list.')
