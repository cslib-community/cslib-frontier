"""Offline tests for the `Depends-on:` lines read by scripts/queue_depends.py."""

from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import queue_depends as qd  # noqa: E402
from test_gh_records import REPO, fake_github  # noqa: E402


class ParseTests(unittest.TestCase):
    def test_numbers_are_read_from_whole_lines_in_order_without_repeats(self) -> None:
        body = ("Summary.\n\nDepends-on: #12\n- **Depends-on:** #7, #12 and #9.\n"
                "depends-on: #3 #4\n")
        self.assertEqual(qd.parse(body), qd.Declared((12, 7, 9, 3, 4), ()))

    def test_prose_fences_and_empty_bodies_declare_nothing(self) -> None:
        body = ("This depends on #5.\nSee Depends-on: #6 above.\n"
                "```\nDepends-on: #7\n```\n~~~\nDepends-on: #8\n~~~\n<!-- Depends-on: #9 -->\n")
        for text in (body, "", None):
            self.assertEqual(qd.parse(text), qd.Declared((), ()))

    def test_a_longer_fence_is_not_closed_by_a_shorter_one_inside_it(self) -> None:
        body = ("Example:\n````markdown\nDepends-on: #4\n```\nDepends-on: #5\n```\n"
                "Depends-on: #6\n````\nDepends-on: #7\n")
        self.assertEqual(qd.parse(body), qd.Declared((7,), ()))

    def test_inline_triple_backticks_and_list_item_fences_preserve_depends_on_semantics(self) -> None:
        # Line-leading inline triple-backtick code span and top-level 4-space fence do not hide
        # a live `Depends-on:` line.
        for prefix in ("```foo``` breaks parser", "    ```"):
            with self.subTest(prefix=prefix):
                self.assertEqual(qd.parse(f"{prefix}\n\nDepends-on: #9999\n"),
                                 qd.Declared((9999,), ()))
        # Quoted `Depends-on:` inside a 5-space nested list-item fence is ignored.
        list_fenced = (
            "1. Notes:\n"
            "   - Example:\n"
            "     ```text\n"
            "     Depends-on: #8888\n"
            "     ```\n"
            "Depends-on: #7777\n"
        )
        self.assertEqual(qd.parse(list_fenced), qd.Declared((7777,), ()))

    def test_references_need_a_separator_and_a_pull_request_number(self) -> None:
        lines = ["Depends-on: #4#5", "Depends-on: #4and#5", "Depends-on: #4; #5",
                 "Depends-on: #0", "Depends-on: #04", f"Depends-on: #{2**31}",
                 "Depends-on: #" + "9" * 5000, "Depends-on: #4, #" + "9" * 5000]
        declared = qd.parse("\n".join(lines) + f"\nDepends-on: #{2**31 - 1},#8\n")
        self.assertEqual(declared, qd.Declared((2**31 - 1, 8), tuple(lines)))

    def test_a_line_that_is_not_a_list_of_numbers_is_malformed(self) -> None:
        body = ("Depends-on: the lower PR\nDepends-on: #4 once CI passes\nDepends-on:\n"
                "Depends-on: https://github.com/o/r/pull/5\nDepends-on: #6\n")
        declared = qd.parse(body)
        self.assertEqual(declared.numbers, (6,))
        self.assertEqual(declared.malformed, (
            "Depends-on: the lower PR", "Depends-on: #4 once CI passes", "Depends-on:",
            "Depends-on: https://github.com/o/r/pull/5"))

    def test_dangling_and_repeated_separators_and_unicode_digits_are_malformed(self) -> None:
        bad = [
            "Depends-on: #123 and",
            "Depends-on: #123 and.",
            "Depends-on: and #123",
            "Depends-on: , #123, , and and ,",
            "Depends-on: #123,",
            "Depends-on: #123, , #456",
            "Depends-on: #123,,#456",
            "Depends-on: #123 and and #456",
            "Depends-on: #123 and, #456",
            "Depends-on: #123 .",
            "Depends-on: #123..",
            "Depends-on: .",
            "Depends-on: #1٢٣",
        ]
        good = "Depends-on: #7, #12, and #9."
        declared = qd.parse("\n".join(bad) + f"\n{good}\n")
        self.assertEqual(declared, qd.Declared((7, 12, 9), tuple(bad)))


class UnmetTests(unittest.TestCase):
    def unmet(self, body: str, pulls: dict[int, dict]) -> list[str]:
        routes = {f"repos/{REPO}/pulls/{number}": pull for number, pull in pulls.items()}
        return qd.unmet(fake_github(routes), body, "main")

    def test_a_dependency_counts_once_it_merged_into_the_same_base(self) -> None:
        def pull(state: str, merged: bool, base: str = "main") -> dict:
            return {"state": state, "merged": merged, "base": {"ref": base}}

        reasons = self.unmet("Depends-on: #4, #5, #6, #7, #8", {
            4: pull("closed", True), 5: pull("open", False), 6: pull("closed", False),
            7: pull("closed", True, "feat/lower")})
        self.assertEqual(reasons, [
            "waits for #5, which is open", "waits for #6, which is closed",
            "waits for #7 to reach `main`; it merged into `feat/lower`",
            "`Depends-on:` names #8, which is not a pull request"])

    def test_malformed_lines_are_short_reasons(self) -> None:
        self.assertEqual(self.unmet("Depends-on: later", {}),
                         ["malformed `Depends-on:` line: Depends-on: later"])
        [reason] = self.unmet("Depends-on: #" + "9" * 5000, {})
        self.assertLess(len(reason), 300)


if __name__ == "__main__":
    unittest.main()
