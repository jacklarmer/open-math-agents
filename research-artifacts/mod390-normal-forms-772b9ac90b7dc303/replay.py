"""Rebuild the modulus-390 normal-form reduction inside the pinned Lake environment."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ENDPOINTS = {
    'NoPivotTransfer': {'Mod390.NoPivot.collision_of_two_pivots'},
    'CapacityJoin390': {'Mod390.collision_of_gcd_three', 'Mod390.capacity_of_cases'},
    'Ring390FourSound': {'Ring390.Four.verify_sound'},
    'Ring390Witness': {'Ring390.Witness.fourOutside_example', 'Ring390.Witness.fiveOutside_example'},
    'NoPivotJoin390': {'Mod390.gcd130_ne_one', 'Mod390.no_three_of_two_pivots',
                       'Mod390.four_outside_of_verified', 'Mod390.capacity_from_normal_forms'},
}
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def audit(name, output):
    if 'sorryAx' in output or "declaration uses 'sorry'" in output:
        raise RuntimeError(f'{name} contains an unfinished proof\n{output}')
    if name not in ENDPOINTS:
        return
    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    reports = {decl: {ax.strip() for ax in body.split(',') if ax.strip()} for decl, body in matches}
    for decl in ENDPOINTS[name]:
        if decl not in reports or reports[decl] - STANDARD_AXIOMS:
            raise RuntimeError(f'Missing or unexpected axiom report for {decl}\n{output}')
    print(output.strip(), flush=True)


def local_imports(source):
    for match in re.finditer(r'^(?:(?:public|private|meta)\s+)*import[ \t]+(.+)$', source, re.M):
        for name in match[1].partition('--')[0].split():
            if name.split('.')[0] not in {'Mathlib', 'Lean', 'Std', 'Init', 'Batteries'}:
                yield name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=2, help='maximum simultaneous Lean processes')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be a positive integer')
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'manifest.json').read_bytes())
    for name, digest in manifest['files'].items():
        if Path(name).name != name or sha256((here / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Unexpected source bytes or filename: {name}')
    order = manifest['order']
    if set(order) != {name[:-5] for name in manifest['files'] if name.endswith('.lean')}:
        raise ValueError('Module list and source files disagree')
    lean = shutil.which('lean')
    if not lean or not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run this script using lake env in a project with the pinned Mathlib dependencies.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if f"version {manifest['leanVersion']}," not in version:
        raise RuntimeError(f'Expected Lean {manifest["leanVersion"]}, found {version}')
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip())
    lean = prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    print(version, flush=True)
    libraries = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    for lib in map(Path, libraries):
        if not (lib / 'Mathlib' / 'Data' / 'ZMod' / 'Basic.olean').exists():
            continue
        checkout = next((p for p in (lib, *lib.parents) if (p / '.git').exists()), None)
        if checkout is not None and (checkout / 'Mathlib' / 'Data' / 'ZMod' / 'Basic.lean').exists():
            revision = subprocess.check_output(['git', '-C', checkout, 'rev-parse', 'HEAD'], text=True).strip()
            if revision != manifest['mathlibRevision']:
                raise RuntimeError(f'Unexpected Mathlib revision {revision}')
            print(f'Mathlib {revision}', flush=True)
        break
    with tempfile.TemporaryDirectory(prefix='mod390-structure-') as temp:
        root = Path(temp)
        graph = {}
        for name in order:
            source = name + '.lean'
            shutil.copyfile(here / source, root / source)
            graph[name] = set(local_imports((root / source).read_text(encoding='utf8')))
        if any(imports - graph.keys() for imports in graph.values()):
            raise ValueError('A local import is missing from the bundle')
        schedule = TopologicalSorter(graph)
        schedule.prepare()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *libraries]))

        def compile_module(name):
            command = [lean, '-j1', '-DautoImplicit=false', '-o', name + '.olean', name + '.lean']
            proc = subprocess.run(command, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = proc.stdout.decode('utf8', errors='replace')
            if proc.returncode:
                raise RuntimeError(f'{name} failed\n{output}')
            audit(name, output)
            print(f'Checked {name}', flush=True)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = {}
            while schedule.is_active():
                for name in schedule.get_ready():
                    futures[pool.submit(compile_module, name)] = name
                done, _ = wait(futures, return_when=FIRST_COMPLETED)
                for future in done:
                    future.result()
                    schedule.done(futures.pop(future))
    print(f'Checked {len(order)} Lean modules.', flush=True)


if __name__ == '__main__':
    main()
