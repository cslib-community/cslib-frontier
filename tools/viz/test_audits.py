# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Dedicated unit and linear-scaling tests for `tools/viz/audits.py`."""

from __future__ import annotations

import gc
from pathlib import Path
import random
import sys
import time
import unittest

_VIZ_DIR = str(Path(__file__).resolve().parent)
if _VIZ_DIR not in sys.path:
    sys.path.insert(0, _VIZ_DIR)

import audits  # noqa: E402


def _reference_strip_outer_parens(s: str) -> str:
    """Reference quadratic implementation of `_strip_outer_parens` for differential testing."""
    t = s.strip()
    while len(t) >= 2 and t[0] == "(" and t[-1] == ")":
        depth = 0
        wraps = True
        for idx, ch in enumerate(t):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(t) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            t = t[1:-1].strip()
        else:
            break
    return t


class StripOuterParensTests(unittest.TestCase):
    @staticmethod
    def _min_cpu_ms(fn, payload: str, repeats: int = 5) -> float:
        fn(payload)
        best = float("inf")
        for _ in range(repeats):
            gc.collect()
            t0 = time.process_time()
            fn(payload)
            dt = (time.process_time() - t0) * 1000.0
            if dt < best:
                best = dt
        return best

    def test_strip_outer_parens_edge_cases(self) -> None:
        cases = (
            ("", ""),
            ("   ", ""),
            ("x", "x"),
            ("()", ""),
            ("( )", ""),
            ("( () )", ""),
            ("(x)", "x"),
            ("  ( ( ( x ) ) )  ", "x"),
            ("(a)(b)", "(a)(b)"),
            ("(a) + (b)", "(a) + (b)"),
            ("((a)(b))", "(a)(b)"),
            ("((a) (b))", "(a) (b)"),
            ("(()", "(()"),
            ("((a)", "((a)"),
            ("(a)))", "(a)))"),
            ("(()))", "(()))"),
            ("(()(()))", "()(())"),
            ('"(a)"', '"(a)"'),
            ('("(a)")', '"(a)"'),
            ("((a) ) ( (b))", "((a) ) ( (b))"),
        )
        for raw, expected in cases:
            with self.subTest(raw=raw):
                self.assertEqual(audits._strip_outer_parens(raw), expected)
                self.assertEqual(audits._strip_outer_parens(raw), _reference_strip_outer_parens(raw))

    def test_strip_outer_parens_differential_parity(self) -> None:
        rng = random.Random(20261208)
        atoms = ("(", ")", " ", "\t", "a", "x", '"', "'", "()", "(a)", "((x))")
        for _ in range(2000):
            sample = "".join(rng.choice(atoms) for _ in range(rng.randint(0, 30)))
            self.assertEqual(
                audits._strip_outer_parens(sample),
                _reference_strip_outer_parens(sample),
                repr(sample),
            )

    def test_strip_outer_parens_and_clean_note_linear_scaling_adversarial(self) -> None:
        cases = (
            ("nested_parens", audits._strip_outer_parens, lambda n: "(" * (n // 2) + "x" + ")" * (n // 2)),
            ("spaced_parens", audits._strip_outer_parens, lambda n: "( " * (n // 4) + "x" + " )" * (n // 4)),
            ("unbalanced_open", audits._strip_outer_parens, lambda n: "(" * (n // 2) + "x" + ")" * (n // 4)),
            ("clean_note_nested_parens", audits._clean_note, lambda n: "(" * (n // 2) + "x" + ")" * (n // 2)),
        )
        for label, fn, gen in cases:
            with self.subTest(case=label):
                t16 = self._min_cpu_ms(fn, gen(16384))
                t64 = self._min_cpu_ms(fn, gen(65536))
                self.assertLess(t64, 200.0, f"{label}: 64K took {t64:.2f}ms")
                self.assertLess(t64 / max(t16, 0.5), 9.0, f"{label}: t16={t16:.2f}ms, t64={t64:.2f}ms")


if __name__ == "__main__":
    unittest.main()
