#!/usr/bin/env python3
"""Reference simulator for quantum cross interpolation of #SAT tensor slices.

The controller sees only sampled, verified Grover outcomes. The statevector backend
necessarily evaluates every basis entry on the host: its wall time is classical
simulation time, not quantum running time. Integer tensor values and pivot tests are
exact; floating point is used only for simulation of quantum amplitudes.

Run the built-in example:
    python3 scripts/quantum_tensor_cross.py --seed 7
Run a DIMACS instance, leaving unlisted variables inside each tensor contraction:
    python3 scripts/quantum_tensor_cross.py example.cnf --rows 1,2 --columns 3,4
See research/quantum_tensor_cross_counting.md for the algorithm and resource analysis.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
from fractions import Fraction
import json
import math
from pathlib import Path
import random
from typing import Callable, Protocol


class MatrixOracle(Protocol):
    """Exact entry access and exact row/column contraction access."""

    rows: int
    columns: int

    def entry(self, row: int, column: int) -> int: ...

    def row_sum(self, row: int) -> int: ...

    def column_sum(self, column: int) -> int: ...


@dataclass
class QueryStatistics:
    """Logical oracle counts, kept separate from host simulation work."""

    search_calls: int = 0
    phase_queries: int = 0
    verification_tests: int = 0
    entry_query_upper_bound: int = 0
    pivot_entry_queries: int = 0
    marginal_contractions: int = 0
    residual_value_queries: int = 0
    host_predicate_evaluations: int = 0


class PivotSearch(Protocol):
    """One-sided search: any returned index must satisfy the predicate."""

    statistics: QueryStatistics

    def find(self, size: int, predicate: Callable[[int], bool], failure: float,
             entry_queries: int) -> int | None: ...


def grover_probabilities(marked: tuple[bool, ...], iterations: int) -> list[float]:
    """Simulate uniform preparation, phase queries, and Grover diffusions."""
    if not marked or iterations < 0:
        raise ValueError('nonempty domain and nonnegative iterations required')
    amplitudes = [1.0 / math.sqrt(len(marked))] * len(marked)
    for _ in range(iterations):
        amplitudes = [-a if flag else a for a, flag in zip(amplitudes, marked)]
        twice_mean = 2.0 * math.fsum(amplitudes) / len(amplitudes)
        amplitudes = [twice_mean - a for a in amplitudes]
    return [a * a for a in amplitudes]


@dataclass
class StatevectorSearch:
    """Random-iteration Grover search; each reported pivot is checked exactly.

    A trial chooses j uniformly below floor(sqrt(size)) + 1 and runs j iterations.
    The existing Lean randomGrover_search theorem gives success at least 1/4 for
    every nonempty marked set. Repetition reduces the false-negative probability.
    The private host-side mark table is a simulation device, never a QRAM assumption
    and never exposed to the adaptive controller.
    """

    seed: int = 0
    statistics: QueryStatistics = field(default_factory=QueryStatistics)
    max_state_size: int = 1 << 16
    _rng: random.Random = field(init=False, repr=False)

    def __post_init__(self) -> None:
        self._rng = random.Random(self.seed)

    def find(self, size: int, predicate: Callable[[int], bool], failure: float,
             entry_queries: int) -> int | None:
        if size < 0 or not 0 < failure < 1 or entry_queries < 1:
            raise ValueError('invalid search size, failure probability, or entry cost')
        if size > self.max_state_size:
            raise ValueError('statevector simulation exceeds max_state_size')
        self.statistics.search_calls += 1
        if size == 0:
            return None
        if size == 1:
            self.statistics.verification_tests += 1
            self.statistics.entry_query_upper_bound += entry_queries
            self.statistics.host_predicate_evaluations += 1
            return 0 if predicate(0) else None
        # Building this table is host simulation work. It is not passed to the
        # algorithm and is not charged as a single quantum value query.
        marked = tuple(predicate(i) for i in range(size))
        self.statistics.host_predicate_evaluations += size
        trials = max(1, math.ceil(math.log(failure) / math.log(0.75)))
        iteration_range = math.isqrt(size) + 1
        for _ in range(trials):
            iterations = self._rng.randrange(iteration_range)
            weights = grover_probabilities(marked, iterations)
            measured = self._rng.choices(range(size), weights=weights, k=1)[0]
            self.statistics.phase_queries += iterations
            # Compute predicate, apply a phase, uncompute all temporary values.
            self.statistics.entry_query_upper_bound += 2 * entry_queries * iterations
            self.statistics.verification_tests += 1
            self.statistics.entry_query_upper_bound += entry_queries
            self.statistics.host_predicate_evaluations += 1
            if predicate(measured):
                return measured
        return None


@dataclass
class ExhaustiveSearch:
    """Deterministic reference backend, useful for checking the classical controller."""

    statistics: QueryStatistics = field(default_factory=QueryStatistics)

    def find(self, size: int, predicate: Callable[[int], bool], failure: float,
             entry_queries: int) -> int | None:
        self.statistics.search_calls += 1
        for i in range(size):
            self.statistics.host_predicate_evaluations += 1
            self.statistics.verification_tests += 1
            self.statistics.entry_query_upper_bound += entry_queries
            if predicate(i):
                return i
        return None


def determinant_adjugate(matrix: tuple[tuple[int, ...], ...]) -> tuple[int, tuple[tuple[int, ...], ...]]:
    """Exact Gauss-Jordan arithmetic, including the empty core det = 1."""
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError('core must be square')
    if n == 0:
        return 1, ()
    a = [[Fraction(x) for x in row] for row in matrix]
    inverse = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    determinant = Fraction(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            raise ValueError('singular pivot core')
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            inverse[j], inverse[pivot] = inverse[pivot], inverse[j]
            determinant = -determinant
        value = a[j][j]
        determinant *= value
        a[j] = [x / value for x in a[j]]
        inverse[j] = [x / value for x in inverse[j]]
        for i in range(n):
            if i == j:
                continue
            value = a[i][j]
            a[i] = [x - value * y for x, y in zip(a[i], a[j])]
            inverse[i] = [x - value * y for x, y in zip(inverse[i], inverse[j])]
    assert determinant.denominator == 1
    adjugate = [[determinant * x for x in row] for row in inverse]
    assert all(x.denominator == 1 for row in adjugate for x in row)
    return int(determinant), tuple(tuple(int(x) for x in row) for row in adjugate)


@dataclass
class PivotCore:
    """Selected rows/columns, their integer intersection, determinant, and adjugate."""

    row_indices: list[int] = field(default_factory=list)
    column_indices: list[int] = field(default_factory=list)
    entries: tuple[tuple[int, ...], ...] = ()
    determinant: int = 1
    adjugate: tuple[tuple[int, ...], ...] = ()

    @property
    def size(self) -> int:
        return len(self.row_indices)

    def residual_numerator(self, oracle: MatrixOracle, row: int, column: int) -> int:
        """det(C) A[row,column] - A[row,J] adj(C) A[I,column]."""
        middle = oracle.entry(row, column)
        left = [oracle.entry(row, j) for j in self.column_indices]
        right = [oracle.entry(i, column) for i in self.row_indices]
        return self.determinant * middle - sum(
            left[i] * self.adjugate[i][j] * right[j]
            for i in range(self.size) for j in range(self.size))

    def extend(self, oracle: MatrixOracle, row: int, column: int) -> int:
        """Append a verified nonzero Schur pivot; return entry reads used."""
        if row in self.row_indices or column in self.column_indices:
            raise ValueError('pivot must add a new row and column')
        new_column = [oracle.entry(i, column) for i in self.row_indices]
        new_row = [oracle.entry(row, j) for j in self.column_indices]
        corner = oracle.entry(row, column)
        enlarged = tuple(old + (value,) for old, value in zip(self.entries, new_column))
        enlarged += (tuple(new_row) + (corner,),)
        determinant, adjugate = determinant_adjugate(enlarged)
        self.entries, self.determinant, self.adjugate = enlarged, determinant, adjugate
        self.row_indices.append(row)
        self.column_indices.append(column)
        return len(new_column) + len(new_row) + 1

    def sum_numerator(self, oracle: MatrixOracle) -> int:
        """Compute the cross total using contracted marginals, without dense rows."""
        columns = [oracle.column_sum(j) for j in self.column_indices]
        rows = [oracle.row_sum(i) for i in self.row_indices]
        return sum(columns[i] * self.adjugate[i][j] * rows[j]
                   for i in range(self.size) for j in range(self.size))


def enumerate_residuals(size: int, predicate: Callable[[int], bool], search: PivotSearch,
                        failure: float, entry_queries: int) -> list[int]:
    """One-sided dyadic support enumeration; no coherent excluded-item list.

    Only nodes with a verified marked witness are split. Consequently at depth l
    at most min(2**l, 2*K) nodes are tested if K entries are marked. False negatives
    may omit entries but cannot create false entries or increase this node bound.
    """
    found: list[int] = []
    pending = [(0, size)] if size else []
    calls = 0
    while pending:
        start, length = pending.pop()
        calls += 1
        stage_failure = failure / (calls * (calls + 1))
        if stage_failure == 0:
            raise ValueError('failure probability too small for floating-point budget allocation')
        witness = search.find(length, lambda j: predicate(start + j), stage_failure,
                              entry_queries)
        if witness is None:
            continue
        if length == 1:
            found.append(start)
        else:
            half = length // 2
            pending.append((start + half, length - half))
            pending.append((start, half))
    return found


@dataclass(frozen=True)
class CountResult:
    """Exact integer on the successful-search event; no deterministic certificate implied."""

    count: int
    pivot_rows: tuple[int, ...]
    pivot_columns: tuple[int, ...]
    residual_entries: int
    failure_probability: float
    statistics: dict[str, int]


def cross_count(oracle: MatrixOracle, search: PivotSearch, failure: float = 1e-6,
                pivot_budget: int | None = None) -> CountResult:
    """Discover an exact cross; optionally finish by enumerating sparse defects.

    Rank is neither an input nor inspected by the controller. With no pivot budget,
    it stops only when quantum search finds no remaining pivot. With a budget, the
    second phase enumerates all nonzero residual entries and adds their corrections.
    A failed search can give an incorrect integer; the ideal algorithm's total
    failure probability is at most `failure`. Nonintegral output detects some, not
    all, premature stops and raises ArithmeticError.
    """
    if oracle.rows < 0 or oracle.columns < 0 or not 0 < failure < 1:
        raise ValueError('invalid matrix dimensions or failure probability')
    if pivot_budget is not None and pivot_budget < 0:
        raise ValueError('pivot_budget must be nonnegative')
    core = PivotCore()
    size = oracle.rows * oracle.columns
    used_correction = False
    while size and (pivot_budget is None or core.size < pivot_budget):
        stage = core.size
        stage_failure = (failure / 2) / ((stage + 1) * (stage + 2))
        if stage_failure == 0:
            raise ValueError('failure probability too small for floating-point budget allocation')
        witness = search.find(size, lambda q: core.residual_numerator(
            oracle, q // oracle.columns, q % oracle.columns) != 0,
            stage_failure, 2 * stage + 1)
        if witness is None:
            break
        row, column = divmod(witness, oracle.columns)
        reads = core.extend(oracle, row, column)
        search.statistics.pivot_entry_queries += reads
        search.statistics.entry_query_upper_bound += reads
    else:
        used_correction = size > 0 and pivot_budget is not None
    numerator = core.sum_numerator(oracle)
    search.statistics.marginal_contractions += 2 * core.size
    residuals: list[int] = []
    if used_correction:
        residuals = enumerate_residuals(size, lambda q: core.residual_numerator(
            oracle, q // oracle.columns, q % oracle.columns) != 0,
            search, failure / 2, 2 * core.size + 1)
        for q in residuals:
            numerator += core.residual_numerator(oracle, q // oracle.columns, q % oracle.columns)
            reads = 2 * core.size + 1
            search.statistics.residual_value_queries += reads
            search.statistics.entry_query_upper_bound += reads
    quotient, remainder = divmod(numerator, core.determinant)
    if remainder:
        raise ArithmeticError('nonintegral reconstruction: a search may have missed a residual')
    return CountResult(quotient, tuple(core.row_indices), tuple(core.column_indices),
                       len(residuals), failure, asdict(search.statistics))


@dataclass(frozen=True)
class Factor:
    """Integer tensor, indexed in little-endian order on distinct named bit legs."""

    scope: tuple[int, ...]
    values: tuple[int, ...]

    def pinned(self, pins: dict[int, bool]) -> Factor:
        remaining = tuple(v for v in self.scope if v not in pins)
        positions = {v: i for i, v in enumerate(remaining)}
        values = []
        for assignment in range(1 << len(remaining)):
            old_index = sum((int(pins[v]) if v in pins else
                             (assignment >> positions[v]) & 1) << i
                            for i, v in enumerate(self.scope))
            values.append(self.values[old_index])
        return Factor(remaining, tuple(values))


@dataclass
class CNFTensorOracle:
    """CNF factor network with exposed row/column bits and summed internal bits.

    All declared variables are counted, including unused ones. Local exact tensor
    elimination is a small reference backend, not the repository's asymptotically
    faster native contraction engine. That engine can replace the same entry and
    marginal interfaces without altering the cross controller.
    """

    nvars: int
    clauses: tuple[tuple[int, ...], ...]
    row_variables: tuple[int, ...]
    column_variables: tuple[int, ...]
    contractions: int = 0
    factors: tuple[Factor, ...] = field(init=False, repr=False)

    def __post_init__(self) -> None:
        if self.nvars < 0:
            raise ValueError('negative variable count')
        boundary = self.row_variables + self.column_variables
        if len(set(boundary)) != len(boundary) or any(v < 0 or v >= self.nvars for v in boundary):
            raise ValueError('row/column variables must be disjoint declared variables')
        if any(lit == 0 or abs(lit) > self.nvars for clause in self.clauses for lit in clause):
            raise ValueError('literal outside declared variable range')
        factors = []
        for clause in self.clauses:
            scope = tuple(sorted({abs(lit) - 1 for lit in clause}))
            positions = {v: i for i, v in enumerate(scope)}
            values = tuple(int(any(bool((a >> positions[abs(lit) - 1]) & 1) == (lit > 0)
                                   for lit in clause)) for a in range(1 << len(scope)))
            factors.append(Factor(scope, values))
        self.factors = tuple(factors)

    @property
    def rows(self) -> int:
        return 1 << len(self.row_variables)

    @property
    def columns(self) -> int:
        return 1 << len(self.column_variables)

    @staticmethod
    def _assignment(variables: tuple[int, ...], index: int) -> dict[int, bool]:
        if not 0 <= index < 1 << len(variables):
            raise IndexError('boundary assignment out of range')
        return {v: bool((index >> i) & 1) for i, v in enumerate(variables)}

    def contract(self, pins: dict[int, bool] | None = None) -> int:
        """Exact variable elimination of clause indicator tensors."""
        pins = {} if pins is None else dict(pins)
        if any(v < 0 or v >= self.nvars for v in pins):
            raise ValueError('pin outside declared variables')
        self.contractions += 1
        factors = [f.pinned(pins) for f in self.factors]
        remaining = set(range(self.nvars)) - pins.keys()
        while remaining:
            def width(v: int) -> tuple[int, int]:
                legs = {u for f in factors if v in f.scope for u in f.scope}
                return len(legs), v
            variable = min(remaining, key=width)
            remaining.remove(variable)
            bucket = [f for f in factors if variable in f.scope]
            factors = [f for f in factors if variable not in f.scope]
            if not bucket:
                factors.append(Factor((), (2,)))
                continue
            output_scope = tuple(sorted({u for f in bucket for u in f.scope} - {variable}))
            positions = {v: i for i, v in enumerate(output_scope)}
            values = []
            for assignment in range(1 << len(output_scope)):
                subtotal = 0
                for bit in (0, 1):
                    product = 1
                    for factor in bucket:
                        index = sum((bit if v == variable else
                                     (assignment >> positions[v]) & 1) << i
                                    for i, v in enumerate(factor.scope))
                        product *= factor.values[index]
                    subtotal += product
                values.append(subtotal)
            factors.append(Factor(output_scope, tuple(values)))
        assert all(not f.scope for f in factors)
        return math.prod(f.values[0] for f in factors)

    def entry(self, row: int, column: int) -> int:
        return self.contract(self._assignment(self.row_variables, row) |
                             self._assignment(self.column_variables, column))

    def row_sum(self, row: int) -> int:
        return self.contract(self._assignment(self.row_variables, row))

    def column_sum(self, column: int) -> int:
        return self.contract(self._assignment(self.column_variables, column))


def parse_dimacs(text: str) -> tuple[int, tuple[tuple[int, ...], ...]]:
    """Read a complete DIMACS CNF, preserving empty clauses and declared variables."""
    nvars = expected = None
    literals: list[int] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith('c'):
            continue
        if line.startswith('p'):
            parts = line.split()
            if nvars is not None or len(parts) != 4 or parts[1] != 'cnf':
                raise ValueError('expected one p cnf header')
            nvars, expected = int(parts[2]), int(parts[3])
            continue
        if nvars is None:
            raise ValueError('clauses before DIMACS header')
        literals.extend(int(s) for s in line.split())
    if nvars is None or nvars < 0 or expected is None or expected < 0:
        raise ValueError('missing or invalid DIMACS header')
    clauses, current = [], []
    for lit in literals:
        if lit == 0:
            clauses.append(tuple(current))
            current = []
        else:
            if abs(lit) > nvars:
                raise ValueError('literal exceeds declared variable count')
            current.append(lit)
    if current or len(clauses) != expected:
        raise ValueError('unterminated clause or incorrect clause count')
    return nvars, tuple(clauses)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dimacs', nargs='?', type=Path)
    parser.add_argument('--rows', default=None, help='comma-separated 1-based exposed row variables')
    parser.add_argument('--columns', default=None, help='comma-separated 1-based exposed column variables')
    parser.add_argument('--seed', type=int, default=7)
    parser.add_argument('--failure', type=float, default=1e-6)
    parser.add_argument('--pivot-budget', type=int, default=None,
                        help='switch from cross discovery to sparse residual enumeration after k pivots')
    parser.add_argument('--backend', choices=('statevector', 'exhaustive'), default='statevector')
    args = parser.parse_args()
    if args.dimacs:
        nvars, clauses = parse_dimacs(args.dimacs.read_text())
    else:
        nvars, clauses = 6, ((1, 3), (-1, 4), (2, 5), (-5, 6))
    split = nvars // 2
    parse_vars = lambda s: tuple(int(v) - 1 for v in s.split(',') if v.strip())
    rows = tuple(range(split)) if args.rows is None else parse_vars(args.rows)
    columns = tuple(range(split, nvars)) if args.columns is None else parse_vars(args.columns)
    oracle = CNFTensorOracle(nvars, clauses, rows, columns)
    backend = StatevectorSearch(args.seed) if args.backend == 'statevector' else ExhaustiveSearch()
    result = cross_count(oracle, backend, args.failure, args.pivot_budget)
    print(json.dumps({'backend': args.backend,
                      'simulation_only': args.backend == 'statevector',
                      'rows': oracle.rows, 'columns': oracle.columns,
                      'host_tensor_contractions': oracle.contractions,
                      **asdict(result)}, indent=2))


if __name__ == '__main__':
    main()
