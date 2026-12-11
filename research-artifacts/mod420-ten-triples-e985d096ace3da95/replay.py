"""Verify the frozen archive, and optionally replay its Lean and finite-search results."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def check_files(manifest):
    for name, digest in manifest['files'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name


def lean_replay(project, manifest):
    project = Path(project).resolve(strict=True)
    lake = os.environ.get('LAKE','lake')
    info = subprocess.check_output([lake,'env',sys.executable,'-c',
        "import json,os,shutil; print(json.dumps([shutil.which('lean'), os.environ.get('LEAN_PATH', '')]))"],
        cwd=project, text=True)
    lean, paths = json.loads(info)
    entries = [str((project/entry).resolve()) for entry in paths.split(os.pathsep) if entry]
    with TemporaryDirectory(prefix='mod420-lean-') as scratch:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([scratch,*entries]))
        for name in manifest['moduleOrder']:
            source = Path(scratch)/(name+'.lean')
            shutil.copyfile(ROOT/'lean'/(name+'.lean'), source)
            run = subprocess.run([lean,'-j1','-DautoImplicit=false','-o',name+'.olean',source.name],
                                 cwd=scratch, env=env, capture_output=True, text=True, encoding='utf8')
            log = run.stdout+run.stderr
            if run.returncode or 'sorryAx' in log:
                raise RuntimeError(name+'\n'+log)
            for line in log.splitlines():
                if 'depends on axioms:' in line:
                    axioms = set(line.split('depends on axioms: [')[1].rstrip(']').split(', '))
                    assert axioms <= {'propext','Classical.choice','Quot.sound'}, line
            print(name, 'checked', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-project', help='Path to the pinned Mathlib Lake project with its cache.')
    parser.add_argument('--census', action='store_true', help='Rebuild the independent eight-point census.')
    args = parser.parse_args()
    manifest = json.loads((ROOT/'manifest.json').read_bytes())
    check_files(manifest)
    print('Verified',len(manifest['files']),'SHA-256 digests.')
    if args.lean_project:
        lean_replay(args.lean_project,manifest)
    if args.census:
        subprocess.run([sys.executable,ROOT/'search'/'census.py'],check=True)


if __name__=='__main__':
    main()
