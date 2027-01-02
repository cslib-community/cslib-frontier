"""Tests for the rules that say which gates a diff needs."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate_rules import REVIEW, SCOPE, SOURCE, ChangedFile, required_gates  # noqa: E402


class RequiredGatesTests(unittest.TestCase):
    def needs(self, *files: tuple[str, int, int]) -> set[str]:
        return set(required_gates([ChangedFile(*file) for file in files]))

    def test_every_diff_needs_a_review_and_a_library_change_nothing_more(self):
        self.assertEqual(self.needs(), {REVIEW})
        self.assertEqual(self.needs(("CslibFrontier/A.lean", 900, 0)), {REVIEW})

    def test_results_entries_need_a_source_check(self):
        for change in ((1, 0), (0, 1)):
            self.assertEqual(self.needs(("CslibFrontierResults/Entries/A.lean", *change)),
                             {REVIEW, SOURCE})
        self.assertEqual(self.needs(("CslibFrontierResults/Basic.lean", 5, 0)), {REVIEW})

    def test_any_change_to_the_build_or_workflows_needs_sign_off(self):
        for path in (".github/workflows/new.yml", ".github/actions/a/action.yml", "lean-toolchain",
                     "lakefile.toml", "tools/x/lake-manifest.json"):
            with self.subTest(path=path):
                self.assertEqual(self.needs((path, 0, 4)), {REVIEW, SCOPE})

    def test_allowlists_may_shrink_but_not_grow(self):
        path = "scripts/hygiene_baseline.json"
        self.assertEqual(self.needs((path, 0, 9)), {REVIEW})
        self.assertEqual(self.needs((path, 1, 9)), {REVIEW, SCOPE})
        self.assertEqual(self.needs(("scripts/reduction_witnesses_baseline.json", 3, 0)), {REVIEW})

    def test_policy_and_enforcement_need_sign_off_only_when_they_grow(self):
        for path, other in (("policy/review.md", "AGENTS.md"),
                            ("scripts/gates.py", "scripts/check_docs.py")):
            with self.subTest(path=path):
                self.assertEqual(self.needs((path, 10, 0)), {REVIEW, SCOPE})
                self.assertEqual(self.needs((path, 10, 0), (other, 0, 10)), {REVIEW})
        self.assertEqual(self.needs(("scripts/test_gates.py", 50, 0)), {REVIEW})

    def test_the_reason_names_what_needs_sign_off(self):
        reasons = required_gates([ChangedFile("policy/review.md", 7, 2)])
        self.assertEqual(reasons[SCOPE], "maintainer sign-off: adds 5 net lines to policy")


if __name__ == "__main__":
    unittest.main()
