"""Run under lake env in the pinned Mathlib project to replay the Lean results."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
MODULES = {'Formal': ['fourq_two_products', 'fourq_triangle'],
           'Classification': ['fourq_root_classification', 'fourq_least_hypotenuse']}
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN_VERSION = '4.33.1'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run(lean, libraries):
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if not re.search(r'\bversion ' + re.escape(LEAN_VERSION) + r'[, )]', version):
        raise RuntimeError(f'Expected Lean {LEAN_VERSION}, found {version}')
    mathlib = None
    for library in libraries:
        if not (library/'Mathlib.olean').is_file():
            continue
        mathlib = next((d for d in library.parents if (d/'Mathlib.lean').is_file()), None)
        if mathlib:
            break
    if mathlib is None:
        raise RuntimeError('Run this script inside the pinned Mathlib Lake environment.')
    revision = subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip()
    if revision != MATHLIB:
        raise RuntimeError(f'Expected Mathlib {MATHLIB}, found {revision}')
    result = {'lean': LEAN_VERSION, 'mathlib': revision, 'sha256': {}, 'theorem_axioms': {}}
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, *libraries])))
        for mod, names in MODULES.items():
            file = mod+'.lean'
            shutil.copyfile(SOURCE/file, folder/file)
            result['sha256'][file] = sha256((folder/file).read_bytes()).hexdigest()
            cmd = [lean, '-j1', '-DautoImplicit=false', '-DwarningAsError=true', '-o', mod+'.olean', file]
            res = subprocess.run(cmd, cwd=folder, env=env, text=True, encoding='utf8', stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            if res.returncode:
                raise RuntimeError(res.stdout)
            reports = re.findall(r"^'A260946\.(\w+)' depends on axioms:\s*\[([^\]]*)\]$", res.stdout, re.M)
            if {name for name, _ in reports} != set(names):
                raise RuntimeError(f'Unexpected theorem audit output: {res.stdout}')
            for name, axioms in reports:
                used = {x.strip() for x in axioms.split(',') if x.strip()}
                if used - ALLOWED:
                    raise RuntimeError(f'Unexpected axioms: {used - ALLOWED}')
                result['theorem_axioms']['A260946.'+name] = sorted(used)
    return result


if __name__ == '__main__':
    libs = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    print(json.dumps(run(shutil.which('lean') or 'lean', libs), indent=2))
