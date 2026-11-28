"""Replay the published proof under `lake env` using the two pinned source trees."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


PROBLEM = 'FormalConjectures/ErdosProblems/1052.lean'
REDUCTION = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1'
MODULE = 'R_' + REDUCTION.replace('.', '_')
DECLARATIONS = '''mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add
    sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart
    primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod prod_primeFactors_pow_self
    prod_eq_two_mul kernel_balance two_dvd_of_isUnitaryPerfect filter_mem_singleton kernel_balance_one'''.split()


def check_digest(text, expected, label):
    actual = hashlib.sha256(text.encode('utf-8')).hexdigest()
    if actual != expected:
        raise ValueError(f'Unexpected SHA-256 for {label}: {actual}. See the commits in README.md.')


def build_dependency(formal_root, oma_root):
    source = (formal_root / PROBLEM).read_text(encoding='utf-8')
    red = (oma_root / 'reductions' / (REDUCTION + '.lean')).read_text(encoding='utf-8')
    check_digest(source, 'f845b976f10ea528f28b6b561b7d074fd76d34734cd5eeb77e3b7dee8397e1d4', PROBLEM)
    check_digest(red, '6e641f7ea1c14b4936014ba3273024c044e5ba56d3abe0eff90f729e6b4518ef', REDUCTION)
    definitions = source[source.index('def properUnitaryDivisors '):source.index('/--\nAre there only finitely')].rstrip()
    lines = ['import Mathlib.NumberTheory.Divisors', 'import Mathlib.Data.Nat.Factorization.Basic',
             'import Mathlib.Algebra.BigOperators.Ring.Finset', 'import Mathlib.Tactic', '',
             'namespace Erdos1052', definitions, 'end Erdos1052', '', 'namespace OMA.' + MODULE]
    for name in DECLARATIONS:
        start = red.index('theorem ' + name + ' ')
        next_declaration = re.search(r'^(?:theorem |end )', red[start+1:], re.M)
        block = red[start:start+1+next_declaration.start()].rstrip()
        while block.splitlines()[-1].startswith('--'):
            block = '\n'.join(block.splitlines()[:-1]).rstrip()
        lines.extend(['', block])
    lines.extend(['', 'end OMA.' + MODULE, ''])
    output = '\n'.join(lines)
    check_digest(output, '2af1eace70b0582d2d2a5fe6dd69d95853f9fa5e247ecbdf9b421bac31c2a484', 'upstream proof extraction')
    return output


RID = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3'
R3 = 'R_' + RID.replace('.', '_')


def dependency_from_r3(source, expected_sha):
    """Extract the proved mathematics, through the last lemma before H1."""
    check_digest(source, expected_sha, RID)
    imports = [s for s in source.splitlines() if s.startswith('import Mathlib.')]
    namespace = 'namespace OMA.' + R3
    start = source.index('\n' + namespace + '\n')
    end = source.index('\ndef H1 : Prop', start)
    return ('import OMAReductions.' + MODULE + '\n' + '\n'.join(imports) +
            '\n' + source[start:end].strip() + '\n\nend OMA.' + R3 + '\n')


def check_output(output, names):
    expected = ' '.join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names)
    actual = ' '.join(output.split())
    if actual != expected:
        raise RuntimeError(f'Unexpected Lean audit output:\n{output}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('formal_conjectures', type=Path)
    parser.add_argument('open_math_agents', type=Path)
    parser.add_argument('r3', type=Path, help='The submitted R3 Lean source')
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'checksums.json').read_text(encoding='utf-8'))
    source = args.r3.read_text(encoding='utf-8-sig')
    base = build_dependency(fc, args.open_math_agents.resolve())
    current = dependency_from_r3(source, manifest['r3_sha256'])
    with tempfile.TemporaryDirectory(prefix='unitary-exponents-') as directory:
        tmp = Path(directory)
        modpath = tmp / 'OMAReductions'
        modpath.mkdir()
        env = dict(os.environ)
        env['LEAN_PATH'] = os.pathsep.join([str(tmp), env.get('LEAN_PATH', '')])
        for module, code in [(MODULE,base), (R3,current)]:
            path = modpath / (module + '.lean')
            path.write_text(code, encoding='utf-8', newline='\n')
            subprocess.run(['lean','-j1','-R',tmp,'-o',path.with_suffix('.olean'),path],
                           cwd=fc, env=env, check=True)
        for file, metadata in manifest['proofs'].items():
            path = here / file
            check_digest(path.read_text(encoding='utf-8'), metadata['sha256'], file)
            result = subprocess.run(['lean', '-j1', path], cwd=fc, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf-8')
            print(result.stdout, end='', flush=True)
            result.check_returncode()
            check_output(result.stdout, metadata['theorems'])


if __name__ == '__main__':
    main()


