#!/usr/bin/env python3
"""Independent arithmetic, search, and #SAT regressions for the research simulator."""

from dataclasses import dataclass
import itertools
import math
import random
import unittest

from quantum_tensor_cross import (
    CNFTensorOracle, ExhaustiveSearch, PivotCore, QueryStatistics, StatevectorSearch,
    cross_count, determinant_adjugate, enumerate_residuals, grover_probabilities,
    parse_dimacs,
)


@dataclass
class ExplicitMatrix:
    values: tuple[tuple[int, ...], ...]

    @property
    def rows(self):
        return len(self.values)

    @property
    def columns(self):
        return len(self.values[0]) if self.values else 0

    def entry(self, row, column):
        return self.values[row][column]

    def row_sum(self, row):
        return sum(self.values[row])

    def column_sum(self, column):
        return sum(row[column] for row in self.values)


def brute_count(nvars, clauses):
    return sum(all(any(bool((a >> (abs(lit) - 1)) & 1) == (lit > 0)
                       for lit in clause) for clause in clauses)
               for a in range(1 << nvars))


class CrossCountingTests(unittest.TestCase):
    def test_integer_adjugate_and_empty_core(self):
        self.assertEqual(determinant_adjugate(()), (1, ()))
        self.assertEqual(determinant_adjugate(((2, 3), (5, 7))),
                         (-1, ((7, -3), (-5, 2))))
        with self.assertRaises(ValueError):
            determinant_adjugate(((1, 2), (2, 4)))

    def test_bordered_determinant_is_residual_numerator(self):
        a = ExplicitMatrix(((2, 3, 1), (5, 7, -2), (4, 8, 9)))
        c = PivotCore()
        c.extend(a, 0, 0)
        c.extend(a, 1, 1)
        residual = c.residual_numerator(a, 2, 2)
        determinant, _ = determinant_adjugate(a.values)
        self.assertEqual(residual, determinant)
        self.assertTrue(all(c.residual_numerator(a, i, j) == 0
                            for i in range(3) for j in range(3) if i < 2 or j < 2))

    def test_exact_controller_on_signed_integer_matrices(self):
        rng = random.Random(249)
        for rows, columns in itertools.product(range(1, 5), repeat=2):
            for _ in range(8):
                a = ExplicitMatrix(tuple(tuple(rng.randrange(-3, 4) for _ in range(columns))
                                         for _ in range(rows)))
                with self.subTest(shape=(rows, columns), matrix=a.values):
                    got = cross_count(a, ExhaustiveSearch())
                    self.assertEqual(got.count, sum(map(sum, a.values)))
                    self.assertLessEqual(len(got.pivot_rows), min(rows, columns))
                    self.assertEqual(len(set(got.pivot_rows)), len(got.pivot_rows))
                    self.assertEqual(len(set(got.pivot_columns)), len(got.pivot_columns))

    def test_sparse_correction_after_rank_one_core(self):
        a = ExplicitMatrix(tuple(tuple(1 + int(i == j and i > 0) for j in range(8))
                                 for i in range(8)))
        got = cross_count(a, ExhaustiveSearch(), pivot_budget=1)
        self.assertEqual(got.count, 71)
        self.assertEqual(len(got.pivot_rows), 1)
        self.assertEqual(got.residual_entries, 7)

    def test_rank_zero_and_zero_budget(self):
        for a in (ExplicitMatrix(()), ExplicitMatrix(((0, 0), (0, 0)))):
            self.assertEqual(cross_count(a, StatevectorSearch(2)).count, 0)
        a = ExplicitMatrix(((3, 0, -1), (0, 2, 0)))
        got = cross_count(a, StatevectorSearch(3), failure=1e-10, pivot_budget=0)
        self.assertEqual(got.count, 4)
        self.assertEqual(got.residual_entries, 3)

    def test_grover_rotation_and_uniform_iteration_bound(self):
        # Compare the statevector to the independent analytic two-dimensional
        # rotation law, including zero, one, and all marked items.
        for n in range(1, 18):
            m = math.isqrt(n) + 1
            for k in range(n + 1):
                flags = tuple(i < k for i in range(n))
                theta = math.asin(math.sqrt(k / n))
                average = 0.0
                for j in range(m):
                    probabilities = grover_probabilities(flags, j)
                    success = sum(probabilities[:k])
                    self.assertAlmostEqual(sum(probabilities), 1.0, places=11)
                    self.assertAlmostEqual(success, math.sin((2 * j + 1) * theta) ** 2,
                                           places=10)
                    average += success / m
                if k:
                    self.assertGreaterEqual(average + 1e-12, 0.25)

    def test_search_never_returns_a_false_positive(self):
        for n in range(1, 9):
            for mask in range(1 << n):
                search = StatevectorSearch(mask + n)
                predicate = lambda i: bool(mask & (1 << i))
                found = search.find(n, predicate, 0.2, 1)
                if found is not None:
                    self.assertTrue(predicate(found))

    def test_dyadic_enumeration_nondyadic_domains(self):
        for n in (1, 3, 7, 16, 23):
            targets = {i for i in range(n) if i % 5 == 2}
            got = enumerate_residuals(n, targets.__contains__, StatevectorSearch(n), 1e-10, 1)
            self.assertEqual(set(got), targets)
            self.assertEqual(len(got), len(set(got)))

    def test_tensor_contraction_declared_variables_and_boundaries(self):
        examples = [(0, ()), (0, ((),)), (5, ()), (5, ((),)),
                    (5, ((1,),)), (5, ((1, -1),)), (5, ((1, 1), (-1,))),
                    (5, ((1, -3, 1), (-3, 4), (5,)))]
        for n, clauses in examples:
            oracle = CNFTensorOracle(n, clauses, tuple(range(n // 2)), ())
            self.assertEqual(oracle.contract(), brute_count(n, clauses))
            self.assertEqual(sum(oracle.entry(i, 0) for i in range(oracle.rows)), oracle.contract())
            self.assertEqual(cross_count(oracle, StatevectorSearch(n), 1e-10).count,
                             brute_count(n, clauses))

    def test_random_cnf_with_internal_tensor_variables(self):
        rng = random.Random(12917)
        for case in range(72):
            n = rng.randrange(1, 7)
            clauses = tuple(tuple(rng.choice((-1, 1)) * rng.randrange(1, n + 1)
                                  for _ in range(rng.randrange(0, 4)))
                            for _ in range(rng.randrange(0, 7)))
            rows, columns = tuple(range(0, n, 3)), tuple(range(1, n, 3))
            oracle = CNFTensorOracle(n, clauses, rows, columns)
            expected = brute_count(n, clauses)
            with self.subTest(case=case, n=n, clauses=clauses):
                self.assertEqual(oracle.contract(), expected)
                self.assertEqual(cross_count(oracle, StatevectorSearch(case), 1e-10).count,
                                 expected)
                self.assertEqual(cross_count(oracle, StatevectorSearch(case + 800), 1e-10,
                                             pivot_budget=1).count, expected)
                for i in range(oracle.rows):
                    self.assertEqual(oracle.row_sum(i),
                                     sum(oracle.entry(i, j) for j in range(oracle.columns)))

    def test_dense_count_and_rare_solution_have_small_rank(self):
        rows, columns = tuple(range(4)), tuple(range(4, 8))
        dense = CNFTensorOracle(8, ((-1, 5),), rows, columns)
        got = cross_count(dense, StatevectorSearch(57), 1e-10)
        self.assertEqual(got.count, 192)
        self.assertEqual(len(got.pivot_rows), 2)
        rare = CNFTensorOracle(8, tuple((i,) for i in range(1, 9)), rows, columns)
        got = cross_count(rare, StatevectorSearch(13), 1e-10)
        self.assertEqual(got.count, 1)
        self.assertEqual(len(got.pivot_rows), 1)

    def test_no_hidden_exhaustive_correctness_certificate(self):
        # A deliberately broken search may return the wrong INTEGER. This guards
        # against silently claiming final quantum non-detection is a certificate.
        class AlwaysMiss:
            statistics = QueryStatistics()

            def find(self, size, predicate, failure, entry_queries):
                return None

        a = ExplicitMatrix(((1, 0), (0, 1)))
        self.assertEqual(cross_count(a, AlwaysMiss()).count, 0)

    def test_dimacs_and_invalid_inputs(self):
        self.assertEqual(parse_dimacs('c demo\np cnf 4 2\n1 -2\n0\n0\n'),
                         (4, ((1, -2), ())))
        for text in ('p cnf 1 1\n1', 'p cnf 1 1\n2 0', 'p cnf 1 0\n0',
                     '1 0', 'p cnf -1 0'):
            with self.assertRaises(ValueError):
                parse_dimacs(text)
        with self.assertRaises(ValueError):
            CNFTensorOracle(3, (), (0,), (0,))
        with self.assertRaises(ValueError):
            cross_count(ExplicitMatrix(((1,),)), ExhaustiveSearch(), pivot_budget=-1)

    def test_tiny_failure_budget_is_reported_clearly(self):
        matrix = ExplicitMatrix(((1,),))
        for budget in (None, 0):
            with self.assertRaisesRegex(ValueError, 'floating-point budget allocation'):
                cross_count(matrix, StatevectorSearch(), math.ulp(0.0), pivot_budget=budget)
        self.assertEqual(cross_count(matrix, StatevectorSearch(), 1e-300).count, 1)


if __name__ == '__main__':
    unittest.main()
