"""Replay the published proof under `lake env` using the two pinned source trees."""

import argparse
import hashlib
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


def order_dependency(oma_root):
    shorter = REDUCTION.removesuffix('.H1.R1')
    plans = [
        (shorter, '7c7d824d3e16d1aabfba8378f1c9ad49c91321e5cdfcf2f92221226ff99aac9a',
         '', ['exists_prime_mod3']),
        (REDUCTION, '6e641f7ea1c14b4936014ba3273024c044e5ba56d3abe0eff90f729e6b4518ef',
         '', ['odd_pow_add_one_int', 'exists_quot_mod']),
        (REDUCTION+'.H3.R1', '83da1c2c60b8e8995ba4217473fb98ab5ad12aceacd80444c59bb4c69066f01e',
         'open OMA.' + MODULE + ' (prod_eq_two_mul)',
         ['fact2_eq', 'fact_pos', 'cop2', 'dvd_of_dvd_two_mul', 'dvd_two_mul_of_src']),
        (REDUCTION+'.H3.R1.H3.R1', '89ed76f4e8146ac2704baf366f779f8f144bcec6c268ef9c3b13351deca219ea',
         'open OMA.' + MODULE + '_H3_R1 (fact2_eq fact_pos)', ['mem_S_of', 'q_ne_two'])]
    lines = ['import OMAReductions.' + MODULE, 'import Mathlib']
    for key, digest, dependencies, names in plans:
        data = (oma_root/'reductions'/(key+'.lean')).read_text(encoding='utf-8-sig')
        check_digest(data, digest, key)
        namespace = 'OMA.R_' + key.replace('.', '_')
        lines.extend(['', 'namespace ' + namespace, dependencies])
        for name in names:
            start = data.index('theorem ' + name + ' ')
            lines.extend(['', data[start:data.index('\n\n', start)].rstrip()])
        lines.extend(['', 'end ' + namespace])
    return '\n'.join(lines) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('formal_conjectures', type=Path)
    parser.add_argument('open_math_agents', type=Path)
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    oma = args.open_math_agents.resolve()
    public = Path(__file__).resolve().parent
    dependency = build_dependency(fc, oma)
    with tempfile.TemporaryDirectory(prefix='unitary-capacity-') as directory:
        root = Path(directory)
        src = root / 'OMAReductions' / (MODULE + '.lean')
        src.parent.mkdir()
        src.write_text(dependency, encoding='utf-8', newline='\n')
        env = dict(os.environ)
        env['LEAN_PATH'] = os.pathsep.join([str(root), env.get('LEAN_PATH', '')])
        subprocess.run(['lean', '-j1', '-R', root, '-o', src.with_suffix('.olean'), src],
                       cwd=fc, env=env, check=True)
        order = src.with_name(MODULE + '_H3_R1_H3_R1.lean')
        order.write_text(order_dependency(oma), encoding='utf-8', newline='\n')
        subprocess.run(['lean', '-j1', '-R', root, '-o', order.with_suffix('.olean'), order],
                       cwd=fc, env=env, check=True)
        audits = {
            'RoundedCapacity.lean': ['RepeatedCapacity.unitary_rounded_capacity'],
            'OrderCapacity.lean': ['RepeatedOrder.unitary_level', 'RepeatedOrder.unitary_exception',
                                   'RepeatedOrder.unitary_order_count']}
        for filename, theorems in audits.items():
            result = subprocess.run(['lean', '-j1', public/filename], cwd=fc, env=env, encoding='utf-8',
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end='')
            result.check_returncode()
            expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                        for name in theorems]
            if result.stdout.strip().splitlines() != expected:
                raise RuntimeError(f'The axiom audit output changed for {filename}.')


if __name__ == '__main__':
    main()
