"""Replay the public source bundle with a pinned, built Formal Conjectures checkout."""
import argparse
from hashlib import sha1, sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
WITNESSES = 'f65f8b845ef42756d6020a7a6a66724eb6c369570cac6e21e863aceb17943259'
REGISTERED = 'a6d715088157f9e88b5e3e8d7728c1863ac85f67'
BASE = 'FormalConjectures/Arxiv/2607.08366/MinModulus.lean'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def need(test, message):
    if not test:
        raise ValueError(message)


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = p.stdout.decode('utf8', errors='replace')
    if p.returncode:
        raise RuntimeError(f'{Path(args[0]).name} failed with exit {p.returncode}\n{log[-12000:]}')
    return log


def gitblob(file):
    data = file.read_bytes()
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def witness_check():
    src = (ROOT / 'Mod330Partial.lean').read_text(encoding='utf8')
    data = (ROOT / 'witnesses.json').read_bytes()
    need(sha256(data).hexdigest() == WITNESSES, 'frozen witness hash mismatch')
    rows = json.loads(data)
    values = [0] + [v for v in range(1, 110, 2) if v % 5 == 0 or v % 11 == 0]
    need(rows['axisValues'] == values and rows['modulus'] == 110, 'axis mismatch')
    leanrows = re.search(r'def witnesses : List Witness := \[(.*?)\]', src, re.S)[1]
    literal = [list(map(int, x.split(','))) for x in re.findall(r'⟨([^⟩]*)⟩', leanrows)]
    checked = []
    for support, anchor, parts in rows['witnesses']:
        need(0 <= anchor < len(values) and 0 <= support < (1 << len(values)) and
             support & (1 << anchor) and len(parts) == len(set(parts)) == 4, 'invalid support')
        sums = set()
        for part in parts:
            need(0 <= part and (part & ~support) == 0 and not part & (1 << anchor), 'invalid subset')
            sums.add(sum(v - values[anchor] for i, v in enumerate(values) if part & (1 << i)) % 110)
        need(len(sums) == 1, 'centered residues differ')
        checked.append([support, values[anchor], sums.pop(), *parts])
    need(literal == checked and len(checked) == rows['witnessCount'] == 120, 'Lean/Python witness rows differ')
    count = 0
    for chosen in combinations(range(2, len(values)), 7):
        profile = 3 + sum(1 << i for i in chosen)
        need(any((support & profile) == support for support, *_ in checked), 'uncovered profile')
        count += 1
    need(count == rows['profiles'] == 3432, 'profile count mismatch')
    return {'witnesses': len(checked), 'profiles': count, 'sha256': WITNESSES}


def replay(project, lean):
    assembly = json.loads((ROOT / 'assembly.json').read_bytes())
    prereqs = json.loads((ROOT / 'official-prerequisites.json').read_bytes())
    data = (ROOT / 'Mod330Partial.lean').read_bytes()
    need(sha256(data).hexdigest() == assembly['sha256'], 'consolidated source hash mismatch')
    witnesses = witness_check()
    version = run([lean, '--version'], ROOT).strip()
    need('version 4.33.1,' in version and LEAN in version, 'Lean version mismatch')
    need(run(['git', 'rev-parse', 'HEAD'], project).strip() == FC, 'Formal Conjectures revision mismatch')
    need(gitblob(project / BASE) == '310e9266aa4629d99504933e7acabeeff3b8db22', 'base statement differs')
    deps = project / '.lake/packages'
    manifest = json.loads((project / 'lake-manifest.json').read_bytes())
    need(next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib') == MATHLIB,
         'Formal Conjectures mathlib manifest differs')
    mathlib = deps / 'mathlib'
    head = mathlib / '.git/HEAD'
    detached = head.read_text().strip() if head.is_file() else ''
    need(detached == MATHLIB or run(['git', 'rev-parse', 'HEAD'], mathlib).strip() == MATHLIB,
         'Mathlib checkout differs')
    lib = '.lake/build/lib/lean'
    need((project / lib / Path(BASE).with_suffix('.olean')).is_file(), 'build the base statement first')
    need(prereqs['head'] == REGISTERED, 'registered snapshot differs')
    expected = assembly['endpoints']
    with TemporaryDirectory(prefix='mod330-g5-') as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, project / lib, *sorted(deps.glob('*/' + lib))])),
                   LEAN_NUM_THREADS='1', MIMALLOC_EAGER_COMMIT='0', MIMALLOC_ARENA_EAGER_COMMIT='0')
        for row in reversed(prereqs['ancestors']):
            rel = Path('OMAReductions') / ('R_' + Path(row['path']).stem.replace('.', '_') + '.lean')
            need(gitblob(ROOT / rel) == row['blob'], 'registered prerequisite blob differs')
            (build / rel).parent.mkdir(exist_ok=True)
            shutil.copyfile(ROOT / rel, build / rel)
            print(f'Checking {rel.name}', file=sys.stderr, flush=True)
            run([lean, '-j1', '-M', '8192', '-o', str(rel.with_suffix('.olean')), str(rel)], build, env)
        shutil.copyfile(ROOT / 'Mod330Partial.lean', build / 'Mod330Partial.lean')
        print('Checking Mod330Partial.lean', file=sys.stderr, flush=True)
        output = run([lean, '-j1', '-M', '8192', '-o', 'Mod330Partial.olean', 'Mod330Partial.lean'], build, env)
        need('sorry' not in output and 'error:' not in output, 'unexpected proof diagnostic')
        def report(text):
            pairs = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text)
            result = {n: sorted(a.strip() for a in axioms.split(',')) for n, axioms in pairs}
            need(len(pairs) == len(expected) and set(result) == set(expected), 'unexpected endpoint list')
            need(all(set(v) == AXIOMS and len(v) == 3 for v in result.values()), 'unexpected axiom dependencies')
            return result
        axioms = report(output)
        (build / 'Audit.lean').write_text('import Mod330Partial\n' + '\n'.join('#print axioms ' + n for n in expected) + '\n', encoding='utf8')
        need(axioms == report(run([lean, '-j1', '-M', '8192', 'Audit.lean'], build, env)), 'fresh import differs')
    return {'formalConjectures': FC, 'mathlib': MATHLIB, 'leanVersion': '4.33.1', 'leanCommit': LEAN,
            'registeredSnapshot': REGISTERED, 'consolidatedSHA256': assembly['sha256'],
            'axioms': axioms, 'witnessCertificate': witnesses}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--formal-conjectures', type=Path, required=True)
    cli.add_argument('--lean', default='lean')
    cli.add_argument('--output', type=Path)
    args = cli.parse_args()
    lean = shutil.which(args.lean)
    need(lean is not None, 'Lean executable not found')
    result = replay(args.formal_conjectures.resolve(), lean)
    text = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.write_bytes(text.encode('utf8'))
    else:
        print(text, end='')
