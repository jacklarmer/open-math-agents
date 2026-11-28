"""Replay a CaDiCaL text LRAT certificate with positive RUP hints against a DIMACS CNF.

Usage: python verify_lrat.py formula.cnf proof.lrat
Exit status 0 certifies that the supplied formula is unsatisfiable.
"""

import argparse
import gzip
import sys
from dataclasses import dataclass
from pathlib import Path


class InvalidCertificate(ValueError):
    pass


def integer(token):
    digits = token[1:] if token.startswith(b"-") else token
    if not digits.isdigit() or token == b"-0":
        raise InvalidCertificate(f"invalid integer {token!r}")
    return int(token)


def normalized(literals):
    # Preserve every clause ID, including duplicate or tautological clauses.
    # Within a clause repeated occurrences count only once during propagation.
    return tuple(dict.fromkeys(literals))


def read_cnf(source):
    clauses = {}
    variables = None
    expected = None
    pending = []
    for line_no, raw in enumerate(source, 1):
        fields = raw.split()
        if not fields or fields[0] == b"c":
            continue
        try:
            if variables is None:
                if len(fields) != 4 or fields[:2] != [b"p", b"cnf"]:
                    raise InvalidCertificate("expected p cnf <variables> <clauses>")
                variables, expected = map(integer, fields[2:])
                if min(variables, expected) < 0:
                    raise InvalidCertificate("negative DIMACS header count")
                continue
            for field in fields:
                literal = integer(field)
                if literal == 0:
                    clauses[len(clauses) + 1] = normalized(pending)
                    pending.clear()
                elif abs(literal) <= variables:
                    pending.append(literal)
                else:
                    raise InvalidCertificate(f"literal {literal} exceeds the DIMACS variable count")
        except ValueError as exc:
            raise InvalidCertificate(f"CNF line {line_no}: {exc}") from exc
    if variables is None or pending or len(clauses) != expected:
        raise InvalidCertificate("missing header, unfinished clause, or incorrect DIMACS clause count")
    return clauses


def check_rup(clause, hints, live):
    false_literals = set(clause)
    conflict = any(-literal in false_literals for literal in clause)
    for hint in hints:
        if hint < 0:
            raise InvalidCertificate(f"negative RAT hint {hint} is unsupported")
        if hint not in live:
            raise InvalidCertificate(f"hint {hint} does not name a live clause")
        if conflict:
            continue
        unit = None
        for literal in live[hint]:
            if literal in false_literals:
                continue
            if unit is not None:
                raise InvalidCertificate(f"hint {hint} is neither unit nor conflicting")
            unit = literal
        if unit is None:
            conflict = True
        else:
            # If this unit was already true, adding its negation is a no-op.
            false_literals.add(-unit)
    if not conflict:
        raise InvalidCertificate("the RUP hints do not derive a conflict")


@dataclass(frozen=True)
class Verification:
    original_clauses: int
    additions: int
    deletions: int
    empty_clause_id: int
    deletion_records: int
    hints: int


def verify(cnf, proof):
    """Check two binary file streams. Raise InvalidCertificate on an invalid proof."""
    live = read_cnf(cnf)
    original = last_addition = len(live)
    empty_id = next((i for i, clause in live.items() if not clause), None)
    additions = deletions = deletion_records = hints = 0
    for line_no, raw in enumerate(proof, 1):
        fields = raw.split()
        if not fields or fields[0] == b"c":
            continue
        try:
            if len(fields) < 3 or fields[-1] != b"0":
                raise InvalidCertificate("incomplete text LRAT record")
            stamp = integer(fields[0])
            if stamp <= 0:
                raise InvalidCertificate("the record ID must be positive")
            if fields[1] == b"d":
                for field in fields[2:-1]:
                    deleted = integer(field)
                    if deleted not in live:
                        raise InvalidCertificate(f"deletion {deleted} does not name a live clause")
                    del live[deleted]
                    deletions += 1
                deletion_records += 1
                continue
            if stamp <= last_addition:
                raise InvalidCertificate(f"addition ID {stamp} is not fresh and increasing")
            terminator = fields.index(b"0", 1, len(fields) - 1)
            clause = normalized(map(integer, fields[1:terminator]))
            if 0 in clause:
                raise InvalidCertificate("zero is not a clause literal")
            check_rup(clause, map(integer, fields[terminator + 1:-1]), live)
            hints += len(fields) - terminator - 2
            live[stamp] = clause
            last_addition = stamp
            additions += 1
            if not clause and empty_id is None:
                empty_id = stamp
        except ValueError as exc:
            raise InvalidCertificate(f"LRAT line {line_no}: {exc}") from exc
    if empty_id is None:
        raise InvalidCertificate("no empty clause was supplied or derived")
    return Verification(original, additions, deletions, empty_id, deletion_records, hints)


def open_input(path):
    return gzip.open(path, "rb") if path.suffix.lower() == ".gz" else path.open("rb")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    try:
        with open_input(args.cnf) as cnf, open_input(args.proof) as proof:
            result = verify(cnf, proof)
    except (OSError, EOFError, ValueError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        return 1
    print(f"VERIFIED UNSAT (empty clause {result.empty_clause_id}, "
          f"{result.original_clauses} original clauses, {result.additions} additions, "
          f"{result.hints} hints, {result.deletions} clauses deleted in {result.deletion_records} records)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
