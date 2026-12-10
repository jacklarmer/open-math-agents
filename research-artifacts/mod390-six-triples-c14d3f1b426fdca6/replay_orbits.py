"""Rerun both eight-set enumerations and compare every representative and multiplicity."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='eight-mod390-') as temp:
    root = Path(temp)
    for name in ['eight_orbits.py','measure.py','make_witnesses.py']:
        shutil.copyfile(here/name,root/name)
    subprocess.run([sys.executable,root/'eight_orbits.py'],cwd=root,check=True)
    generated = json.loads((root/'eight-orbits.json').read_bytes())
    expected = json.loads((here/'eight-orbits.json').read_bytes())
    assert generated == expected
    subprocess.run([sys.executable,root/'make_witnesses.py'],cwd=root,check=True)
    assert (root/'OrbitRepresentatives390.lean').read_bytes() == (here/'OrbitRepresentatives390.lean').read_bytes()
print('Reproduced all 39 representatives, their multiplicities, and their exact Lean witness list.')
