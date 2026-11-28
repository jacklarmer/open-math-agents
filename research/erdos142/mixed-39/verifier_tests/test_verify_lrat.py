import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_lrat import InvalidCertificate, verify


def replay(formula, proof):
    return verify(io.BytesIO(formula.encode("ascii")), io.BytesIO(proof.encode("ascii")))


class TestReplay(unittest.TestCase):
    # Resolution on the first variable derives both signs of the second variable.
    formula = "c fixture\np cnf 2 4\n1 2 0 -1 2 0\n1\n-2 0\n-1 -2 0\n"
    proof = "5 2 0 1 2 0\r\n5 d 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n"

    def test_resolution_and_deletion(self):
        result = replay(self.formula, self.proof)
        self.assertEqual((result.original_clauses, result.additions, result.deletions,
                          result.empty_clause_id), (4, 3, 2, 7))

    def test_duplicate_literals_and_sparse_ids(self):
        self.assertEqual(replay("p cnf 1 2\n1 1 0\n-1 0\n", "8 0 1 2 0\n").empty_clause_id, 8)

    def test_input_empty_clause(self):
        self.assertEqual(replay("p cnf 0 1\n0\n", "").empty_clause_id, 1)

    def test_tampering(self):
        damaged = [
            self.proof.replace("0 1 2 0", "0 1 1 0"),  # missing conflict
            self.proof.replace("0 5 6 0", "0 1 6 0"),  # use after deletion
            self.proof.replace("0 5 6 0", "0 -5 6 0"), # unsupported RAT
            self.proof.replace("0 5 6 0", "0 1 2 6 0"),
            self.proof.replace("6 -2", "5 -2"),        # recycled clause ID
            self.proof.replace("d 1 2", "d 1 1"),      # deletion of absent ID
            self.proof.replace("7 0 5 6 0", "7 0 5 6"),
            self.proof.replace("7 0 5 6 0", ""),
        ]
        for proof in damaged:
            with self.subTest(proof=proof), self.assertRaises(InvalidCertificate):
                replay(self.formula, proof)

    def test_sat_formulas_and_tautologies(self):
        fixtures = [
            ("p cnf 1 1\n1 0\n", "2 0 1 1 0\n"),
            ("p cnf 2 1\n1 2 0\n", "2 0 1 0\n"),
            ("p cnf 1 1\n1 -1 0\n", "2 0 1 0\n"),
            ("p cnf 1 1\n1 0\n", "2 1 -1 0 0\n3 0 1 2 0\n"),
            ("p cnf 1 1\n1 0\n", "2 -1 0 1 0\n3 0 1 2 0\n"),
            ("p cnf 0 0\n", "1 0 0\n"),
            ("p cnf 2 1\n1 2 0\n", "2 1 0 1 0\n"),
        ]
        for formula, proof in fixtures:
            with self.subTest(proof=proof), self.assertRaises(InvalidCertificate):
                replay(formula, proof)

    def test_malformed_input(self):
        for bad in ["", "p cnf 1 2\n1 0\n", "p cnf 1 1\n1\n", "p cnf 1 1\n2 0\n"]:
            with self.subTest(bad=bad), self.assertRaises(InvalidCertificate):
                replay(bad, "1 0 0\n")


if __name__ == "__main__":
    unittest.main()
