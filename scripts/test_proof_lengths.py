"""Unit tests for scripts/proof_lengths.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import proof_lengths as pl  # noqa: E402


class ProofLengthsTests(unittest.TestCase):
    def test_self_check_passes(self) -> None:
        pl.self_check()

    def test_private_meta_def_terminates_preceding_theorem(self) -> None:
        # Regression: `CslibFrontier/Tactic/Negligible.lean:92 natCast_mul_ofNat_eq` was
        # previously miscounted at 507 body lines because `private meta def` right after it
        # was not recognized as a top-level command boundary.
        source = (
            "module\n"
            "-- upstream: candidate\n\n"
            "theorem natCast_mul_ofNat_eq (m : Nat) : m = m :=\n"
            "  rfl\n\n"
            "/-- Helper declaration in meta phase. -/\n"
            "private meta def helper (x : Nat) : Nat :=\n"
            "  let y := x + 1\n"
            "  let z := y + 2\n"
            "  z\n\n"
            "private meta partial def helperRec (n : Nat) : Nat :=\n"
            "  match n with\n"
            "  | 0 => 0\n"
            "  | k + 1 => helperRec k\n"
        )
        rows = pl.scan(source, "CslibFrontier/Tactic/Negligible.lean")
        self.assertEqual(
            [(r["name"], r["body_lines"], r["group"]) for r in rows],
            [("natCast_mul_ofNat_eq", 1, "Tactics")],
        )

    def test_long_proofs_are_new_or_clearly_longer(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + f"  {name}_step\n" * lines + "\n"

        old = {"A.lean": proof("grown", 61) + proof("touched", 61) + proof("moved", 80)}
        new = {"A.lean": proof("grown", 72) + proof("touched", 71) + proof("short", 60),
               "B.lean": proof("moved", 80) + proof("new", 61)
               + proof("moved", 80).replace("theorem moved", "theorem renamed")}
        self.assertEqual([row["name"] for row in pl.long_proofs(old, new)], ["grown", "new"])
        # Only the same declaration supplies an old length, also when it moves with a changed body.
        shared = "public section\nnamespace {0}\n" + proof("shared", 90) + "end {0}\nend\n"
        later = shared.format("B.C").replace("_step", "_other").replace("  shared_other\n", "", 20)
        old = {"A.lean": shared.format("A"), "M.lean": shared.format("M").replace("_step", "_m")}
        new = {"A.lean": shared.format("A"), "B.lean": later,
               "N.lean": shared.format("M").replace("_step", "_n")}
        self.assertEqual([(row["full_name"], row["body_lines"]) for row in pl.long_proofs(old, new)],
                         [("B.C.shared", 70)])

    def test_names_exclude_root_and_universe_parameters(self) -> None:
        source = ("namespace N\ntheorem a.{u₁, u₂} (x : Nat) : x = x := rfl\n"
                  "theorem _root_.M.b.{u} : True := trivial\n")
        self.assertEqual([row["full_name"] for row in pl.scan(source, "A.lean")], ["N.a", "M.b"])

    def test_meta_command_boundaries(self) -> None:
        cases = (
            "meta def f : Nat := 0\n  ",
            "private meta def f : Nat := 0\n",
            "public meta def f : Nat := 0\n",
            "protected meta def f : Nat := 0\n",
            "private meta partial def f : Nat := 0\n",
            "meta structure S where\n  x : Nat\n",
            "meta section\n",
            "public meta section\n",
            "@[expose] public meta section\n",
            "@[expose]\npublic meta section\n",
        )
        for boundary in cases:
            with self.subTest(boundary=boundary.splitlines()[0]):
                source = (
                    "theorem t : True := by\n"
                    "  trivial\n\n"
                    f"{boundary}"
                    "  -- body/inner line\n"
                    "  let ignored := 1\n"
                    "  ignored\n"
                )
                rows = pl.scan(source, "CslibFrontier/Tactic/Example.lean")
                self.assertEqual([(r["name"], r["body_lines"]) for r in rows], [("t", 1)])

    def test_meta_prefixed_section_is_one_command_start(self) -> None:
        source = (
            "theorem first : True :=\n"
            "  True.intro\n"
            "public meta section\n"
            "meta def helper : Nat := 1\n"
            "end\n"
            "@[expose]\n"
            "public meta section\n"
            "meta theorem mt : True := by\n"
            "  trivial\n"
            "private meta lemma ml : True :=\n"
            "  True.intro\n"
            "end\n"
        )
        _, syntax = pl.masks(source)
        starts = pl.command_starts(syntax)
        heads = [syntax[s:].splitlines()[0] for s in starts]
        self.assertEqual(
            heads,
            [
                "theorem first : True :=",
                "public meta section",
                "meta def helper : Nat := 1",
                "end",
                "@[expose]",
                "meta theorem mt : True := by",
                "private meta lemma ml : True :=",
                "end",
            ],
        )
        rows = pl.scan(source, "CslibFrontier/Tactic/Example.lean")
        self.assertEqual(
            [(r["name"], r["kind"], r["body_lines"]) for r in rows],
            [("first", "theorem", 1), ("mt", "theorem", 1), ("ml", "lemma", 1)],
        )

    def test_real_tactic_negligible_theorem_count(self) -> None:
        path = pl.ROOT / "CslibFrontier/Tactic/Negligible.lean"
        if not path.is_file():
            self.skipTest(f"{path} not present")
        rows = pl.scan(path.read_text(encoding="utf-8"), "CslibFrontier/Tactic/Negligible.lean")
        by_name = {r["name"]: r for r in rows}
        self.assertIn("natCast_mul_ofNat_eq", by_name)
        self.assertEqual(by_name["natCast_mul_ofNat_eq"]["body_lines"], 1)
        self.assertEqual(by_name["natCast_mul_ofNat_eq"]["group"], "Tactics")

    def test_groups_are_unshadowed_and_preserve_existing_names(self) -> None:
        prefixes = [prefix for _, prefix in pl.GROUPS]
        for idx, prefix in enumerate(prefixes):
            for earlier in prefixes[:idx]:
                self.assertFalse(
                    prefix.startswith(earlier),
                    f"group prefix {prefix!r} is shadowed by earlier prefix {earlier!r}",
                )

        def group_of(rel: str) -> str:
            rows = pl.scan("theorem t : True := True.intro\n", f"CslibFrontier/{rel}")
            return rows[0]["group"]

        # Preserve every original group label and path assignment.
        expected = {
            "Computability/Circuit/Frontier/X.lean": "Circuits: frontier",
            "Computability/Circuit/Boolean/X.lean": "Circuits: Boolean",
            "Computability/Circuit/Monotone/X.lean": "Circuits: monotone",
            "Computability/Circuit/Arithmetic/X.lean": "Circuits: arithmetic",
            "Computability/Circuit/Basic.lean": "Circuits: shared infrastructure",
            "Computability/Machines/Turing/MultiTape/Universal/X.lean": "Machines: universal interpreter",
            "Computability/Machines/Turing/MultiTape/Complexity/X.lean": "Machines: complexity calculus",
            "Computability/Machines/Other.lean": "Machines: other",
            "Computability/Complexity/CookLevin/X.lean": "Cook-Levin",
            "Computability/Complexity/X.lean": "Complexity classes and reductions",
            "Computability/PCP/X.lean": "PCP",
            "Computability/LogSpaceDerandomization/X.lean": "Logspace derandomization",
            "Computability/DecisionTree/X.lean": "Decision trees",
            "Computability/Communication/X.lean": "Communication complexity",
            "Foundations/BooleanAnalysis/X.lean": "Boolean analysis",
            "Foundations/Combinatorics/Expander/X.lean": "Expanders",
            "Foundations/LinearAlgebra/X.lean": "Linear algebra",
            "Foundations/Combinatorics/X.lean": "Combinatorics: other",
            "Foundations/Data/X.lean": "Shared data structures",
            "Foundations/Probability/X.lean": "Probability foundations",
            "Probability/X.lean": "Probability constructions",
            "Logics/Propositional/X.lean": "Propositional logic",
            "Logics/FirstOrder/X.lean": "First/second-order logic",
            "Crypto/X.lean": "Cryptography",
            # Newly bucketed top-level areas and major subdirectories.
            "Algorithms/WordRAM/X.lean": "Algorithms: Word RAM",
            "Algorithms/Lean/X.lean": "Algorithms: Lean",
            "Algorithms/Dijkstra/X.lean": "Algorithms: other",
            "DataStructure/Dictionary/X.lean": "Data structures: dictionaries",
            "DataStructure/PriorityQueue/X.lean": "Data structures: other",
            "Computability/Distributed/X.lean": "Distributed computing",
            "Computability/PolyTime/X.lean": "Polynomial-time computability",
            "Computability/WordRAM/X.lean": "Word RAM",
            "Computability/QueryComplexity/X.lean": "Query complexity",
            "Computability/MCSP/X.lean": "MCSP",
            "Computability/WangTile/X.lean": "Wang tiles",
            "Computability/Probabilistic/X.lean": "Probabilistic computability",
            "Computability/Automata/X.lean": "Computability: other",
            "Foundations/Geometry/X.lean": "Geometry foundations",
            "Foundations/Analysis/X.lean": "Analysis foundations",
            "Foundations/Quantum/X.lean": "Quantum foundations",
            "Foundations/Algebra/X.lean": "Algebra foundations",
            "Foundations/NumberTheory/X.lean": "Foundations: other",
            "GameTheory/X.lean": "Game theory",
            "MachineLearning/X.lean": "Machine learning",
            "Languages/X.lean": "Languages",
            "Privacy/X.lean": "Privacy",
            "Tactic/X.lean": "Tactics",
        }
        for rel, label in expected.items():
            with self.subTest(rel=rel):
                self.assertEqual(group_of(rel), label)

    def test_every_top_level_library_directory_is_bucketed(self) -> None:
        lib = pl.ROOT / "CslibFrontier"
        if not lib.is_dir():
            self.skipTest(f"{lib} not present")
        top_dirs = sorted(p.name for p in lib.iterdir() if p.is_dir())
        for dirname in top_dirs:
            rel = f"{dirname}/Placeholder.lean"
            with self.subTest(directory=dirname):
                matched = any(rel.startswith(prefix) for _, prefix in pl.GROUPS)
                self.assertTrue(matched, f"CslibFrontier/{dirname}/ falls into Other library modules")

    def test_normalize_and_match_path_filters(self) -> None:
        self.assertEqual(
            pl.normalize_path_filters(["CslibFrontier/Crypto/", "./CslibFrontier/Crypto",
                                       "CslibFrontier/GameTheory/Market/Negishi.lean"]),
            ["CslibFrontier/Crypto", "CslibFrontier/GameTheory/Market/Negishi.lean"],
        )
        self.assertEqual(
            pl.normalize_path_filters([str(pl.ROOT / "CslibFrontier" / "Crypto")]),
            ["CslibFrontier/Crypto"],
        )
        for bad in ("scripts/proof_lengths.py", "../CslibFrontier", ".", "CslibFrontierTests"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pl.normalize_path_filters([bad])
        filters = ["CslibFrontier/Crypto", "CslibFrontier/GameTheory/Market/Negishi.lean"]
        self.assertTrue(pl.matches_paths("CslibFrontier/Crypto/A.lean", filters))
        self.assertTrue(pl.matches_paths("CslibFrontier/GameTheory/Market/Negishi.lean", filters))
        self.assertFalse(pl.matches_paths("CslibFrontier/CryptoExtra/A.lean", filters))
        self.assertFalse(pl.matches_paths("CslibFrontier/GameTheory/Market/Other.lean", filters))
        self.assertTrue(pl.matches_paths("CslibFrontier/Anything.lean", []))

    def test_file_totals_reports_files_and_declaration_deltas(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + "  trivial\n" * lines + "\n"

        old = {
            "CslibFrontier/A.lean": proof("big", 100) + proof("dead", 10) + proof("same", 5),
            "CslibFrontier/Removed.lean": proof("gone", 12),
        }
        new = {
            "CslibFrontier/A.lean": proof("big", 30) + proof("helper", 20) + proof("same", 5),
            "CslibFrontier/NewHelper.lean": proof("shared", 15),
        }
        per_file, changed = pl.file_totals(old, new)
        self.assertEqual(
            [(r["file"], r["before_proofs"], r["after_proofs"],
              r["before_lines"], r["after_lines"], r["delta"]) for r in per_file],
            [
                ("CslibFrontier/A.lean", 3, 3, 115, 55, -60),
                ("CslibFrontier/NewHelper.lean", 0, 1, 0, 15, 15),
                ("CslibFrontier/Removed.lean", 1, 0, 12, 0, -12),
            ],
        )
        self.assertEqual(
            [(r["full_name"], r["before_lines"], r["after_lines"], r["delta"]) for r in changed],
            [
                ("big", 100, 30, -70),
                ("helper", 0, 20, 20),
                ("shared", 0, 15, 15),
                ("gone", 12, 0, -12),
                ("dead", 10, 0, -10),
            ],
        )

    def test_base_and_file_totals_honor_ref_in_git_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "PATH": os.environ.get("PATH", ""),
            }

            def git(*args: str) -> str:
                return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

            git("init", "-q")
            (repo / "CslibFrontier").mkdir()
            target = repo / "CslibFrontier" / "Sample.lean"
            target.write_text("theorem big : True := by\n" + "  trivial\n" * 100, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            target.write_text("theorem big : True := by\n" + "  trivial\n" * 40, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "shrink")
            c2 = git("rev-parse", "HEAD")

            target.write_text(
                "theorem big : True := by\n" + "  trivial\n" * 40
                + "theorem added_long : True := by\n" + "  trivial\n" * 70,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "later")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf_base = io.StringIO()
                with contextlib.redirect_stdout(buf_base):
                    pl.report_changes(c1, False, head_ref=c2)
                self.assertIn("0 added or lengthened proofs", buf_base.getvalue())
                self.assertNotIn("added_long", buf_base.getvalue())

                buf_totals = io.StringIO()
                with contextlib.redirect_stdout(buf_totals):
                    pl.report_file_totals(c1, c2, 20, [])
                out = buf_totals.getvalue()
                self.assertIn("100 -> 40\t-60", out)
                self.assertNotIn("added_long", out)

                target.unlink()
                added = repo / "CslibFrontier" / "New.lean"
                added.write_text("theorem new_proof : True := by\n" + "  trivial\n" * 70,
                                 encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "at comparison path: CslibFrontier/Typo"):
                    pl.report_file_totals(c1, None, 20, ["CslibFrontier/Typo"])
                with self.assertRaisesRegex(ValueError, "at comparison path: CslibFrontier/New"):
                    pl.report_file_totals(c1, c2, 20, ["CslibFrontier/New.lean"])
                buf_working = io.StringIO()
                with contextlib.redirect_stdout(buf_working):
                    pl.report_file_totals(c1, None, 20,
                                          ["CslibFrontier/Sample.lean", "CslibFrontier/New.lean"])
                self.assertIn("100 -> 0\t-100", buf_working.getvalue())
                self.assertIn("0 -> 70\t+70", buf_working.getvalue())
                buf_base_working = io.StringIO()
                with contextlib.redirect_stdout(buf_base_working):
                    pl.report_changes(c1, False)
                self.assertNotIn("new_proof", buf_base_working.getvalue())
            finally:
                pl.ROOT = old_root

    def _init_temp_repo(self, tmp: str) -> tuple[pathlib.Path, object]:
        repo = pathlib.Path(tmp)
        env = {
            "GIT_AUTHOR_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_COMMITTER_EMAIL": "test@example.com",
            "PATH": os.environ.get("PATH", ""),
        }

        def git(*args: str) -> str:
            return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

        git("init", "-q")
        (repo / "CslibFrontier").mkdir()
        return repo, git

    def test_warn_over_and_limit_cli_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            target = repo / "CslibFrontier" / "Sample.lean"
            target.write_text("theorem small : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            target.write_text(
                "theorem small : True := by\n  trivial\n"
                "theorem mid : True := by\n" + "  trivial\n" * 65,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "update")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                for args in (
                    ["--top", "5"],
                    ["--path", "CslibFrontier/Sample.lean", "--top", "5"],
                    ["--file-totals", c1],
                ):
                    with self.subTest(valid_args=args):
                        buf = io.StringIO()
                        with contextlib.redirect_stdout(buf):
                            pl.main(args)
                        self.assertTrue(buf.getvalue())

                for bad_args, pattern in (
                    (["--warn-over", "200"], "--warn-over and --limit require --base"),
                    (["--limit", "5"], "--warn-over and --limit require --base"),
                    (["--top", "5", "--warn-over", "200"], "--warn-over and --limit require --base"),
                    (["--base", c1, "--warn-over", "59"], "--warn-over must be 0 or >= 60"),
                    (["--base", c1, "--warn-over", "-1"], "--warn-over must be 0 or >= 60"),
                    (["--base", c1, "--limit", "-1"], "--limit must be non-negative"),
                ):
                    with self.subTest(bad_args=bad_args):
                        err = io.StringIO()
                        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as ctx:
                            pl.main(bad_args)
                        self.assertEqual(ctx.exception.code, 2)
                        self.assertIn(pattern, err.getvalue())
            finally:
                pl.ROOT = old_root

    def test_report_changes_warn_over_tier_and_github_annotations(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + "  trivial\n" * lines + "\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            big = repo / "CslibFrontier" / "Big.lean"
            other = repo / "CslibFrontier" / "Other.lean"
            big.write_text(proof("legacy_big", 600) + proof("keep", 10), encoding="utf-8")
            other.write_text(proof("small", 5), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            big.write_text(
                proof("legacy_big", 10)
                + proof("huge_one", 210)
                + proof("huge_two", 220)
                + proof("mid_proof", 80),
                encoding="utf-8",
            )
            other.write_text(proof("small", 5) + proof("mid_other", 70), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "refactor-and-add")
            c2 = git("rev-parse", "HEAD")

            summary_path = repo / "step_summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--limit", "1"])
                out = buf.getvalue()
                self.assertIn("### Compression-pass target (> 200 lines, advisory)", out)
                self.assertIn("2 added or lengthened proofs over 200 lines", out)
                self.assertIn("`huge_two` (CslibFrontier/Big.lean:", out)
                self.assertIn("`huge_one` (CslibFrontier/Big.lean:", out)
                self.assertIn("[file proof lines: 610 -> 520, -90]", out)
                self.assertIn("### Long-proof notice (advisory)", out)
                self.assertIn("4 added or lengthened proofs over 60 lines", out)

                warnings = [line for line in out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(warnings), 1)
                self.assertIn("file=CslibFrontier/Big.lean", warnings[0])
                self.assertIn("`huge_two` has 220 proof-body lines (> 200)", warnings[0])

                summary = summary_path.read_text(encoding="utf-8")
                self.assertIn("### Compression-pass target (> 200 lines, advisory)", summary)
                self.assertIn("### Long-proof notice (advisory)", summary)
                self.assertNotIn("::warning", summary)

                buf_zero_limit = io.StringIO()
                with contextlib.redirect_stdout(buf_zero_limit):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--limit", "0"])
                self.assertIn("### Compression-pass target (> 200 lines, advisory)",
                              buf_zero_limit.getvalue())
                self.assertNotIn("::warning", buf_zero_limit.getvalue())

                buf_disabled = io.StringIO()
                with contextlib.redirect_stdout(buf_disabled):
                    pl.main(["--base", c1, "--ref", c2, "--github", "--warn-over", "0"])
                disabled_out = buf_disabled.getvalue()
                self.assertNotIn("### Compression-pass target", disabled_out)
                self.assertNotIn("::warning", disabled_out)
                self.assertIn("4 added or lengthened proofs over 60 lines", disabled_out)
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_escape_github(self) -> None:
        raw = "a%b\rc\nd:e,f"
        self.assertEqual(pl.escape_github(raw), "a%25b%0Dc%0Ad:e,f")
        self.assertEqual(pl.escape_github(raw, True), "a%25b%0Dc%0Ad%3Ae%2Cf")
        self.assertEqual(pl.escape_github(raw, prop=True), "a%25b%0Dc%0Ad%3Ae%2Cf")

    def test_report_changes_threshold_crossings_preserve_long_proofs(self) -> None:
        def proof(name: str, lines: int) -> str:
            return f"theorem {name} : True := by\n" + f"  {name}_step\n" * lines + "\n"

        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            cross = repo / "CslibFrontier" / "Cross.lean"
            moved = repo / "CslibFrontier" / "Moved.lean"
            dest = repo / "CslibFrontier" / "Dest.lean"
            cross.write_text(
                proof("cross_199", 199)
                + proof("cross_200", 200)
                + proof("cross_large", 195)
                + proof("at_200", 195)
                + proof("touched_over", 205)
                + proof("grown_over", 205)
                + proof("shrunk_over", 250)
                + proof("cross_custom", 79),
                encoding="utf-8",
            )
            moved.write_text(proof("moved_verbatim", 210), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            cross.write_text(
                proof("cross_199", 201)
                + proof("cross_200", 201)
                + proof("cross_large", 206)
                + proof("at_200", 200)
                + proof("touched_over", 215)
                + proof("grown_over", 216)
                + proof("shrunk_over", 220)
                + proof("cross_custom", 81),
                encoding="utf-8",
            )
            moved.unlink()
            dest.write_text(proof("moved_verbatim", 210), encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "crossings")
            c2 = git("rev-parse", "HEAD")

            solo = repo / "CslibFrontier" / "Solo.lean"
            solo.write_text(proof("sole_cross", 199), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "solo-base")
            c3 = git("rev-parse", "HEAD")

            solo.write_text(proof("sole_cross", 201), encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "solo-cross")
            c4 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                _, _, old_src, new_src = pl.comparison_sources(c1, c2, [])
                self.assertEqual(
                    [row["full_name"] for row in pl.long_proofs(old_src, new_src)],
                    ["grown_over", "cross_large"],
                )

                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                compression_block, notice_block = out.split("### Long-proof notice (advisory)")
                self.assertIn("4 added or lengthened proofs over 200 lines", compression_block)
                for expected in ("grown_over", "cross_large", "cross_199", "cross_200"):
                    self.assertIn(f"`{expected}`", compression_block)
                for excluded in ("at_200", "touched_over", "shrunk_over", "moved_verbatim", "cross_custom"):
                    self.assertNotIn(f"`{excluded}`", compression_block)
                self.assertIn("2 added or lengthened proofs over 60 lines", notice_block)
                notice_bullets = [line for line in notice_block.splitlines() if line.startswith("- ")]
                self.assertEqual(len(notice_bullets), 2)
                self.assertTrue(any("`grown_over`" in line for line in notice_bullets))
                self.assertTrue(any("`cross_large`" in line for line in notice_bullets))
                self.assertFalse(any("`cross_199`" in line or "`cross_200`" in line
                                     for line in notice_bullets))
                warnings = [line for line in out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(warnings), 4)
                self.assertTrue(any("`cross_199` has 201 proof-body lines (> 200)" in w for w in warnings))
                self.assertTrue(any("`cross_200` has 201 proof-body lines (> 200)" in w for w in warnings))

                buf_custom = io.StringIO()
                with contextlib.redirect_stdout(buf_custom):
                    pl.main(["--base", c1, "--ref", c2, "--warn-over", "80", "--github"])
                custom_comp, custom_notice = buf_custom.getvalue().split("### Long-proof notice (advisory)")
                self.assertIn("`cross_custom`", custom_comp)
                self.assertIn("2 added or lengthened proofs over 60 lines", custom_notice)

                buf_solo = io.StringIO()
                with contextlib.redirect_stdout(buf_solo):
                    pl.main(["--base", c3, "--ref", c4, "--github"])
                solo_out = buf_solo.getvalue()
                self.assertIn("1 added or lengthened proofs over 200 lines", solo_out)
                self.assertIn("`sole_cross` (CslibFrontier/Solo.lean:1) [file proof lines: 199 -> 201, +2]",
                              solo_out)
                self.assertIn("0 added or lengthened proofs over 60 lines", solo_out)
                solo_warnings = [line for line in solo_out.splitlines() if line.startswith("::warning ")]
                self.assertEqual(len(solo_warnings), 1)
                self.assertIn("`sole_cross` has 201 proof-body lines (> 200)", solo_warnings[0])
            finally:
                pl.ROOT = old_root

    def test_single_use_private_helpers_filters_scopes_and_noise(self) -> None:
        old = {
            "CslibFrontier/Helpers.lean": (
                "namespace N\n"
                "private lemma pre_existing : True := by\n  trivial\n"
                "theorem main : True := by\n  exact pre_existing\n"
                "end N\n"
            )
        }
        new = {
            "CslibFrontier/Helpers.lean": (
                "namespace N\n"
                "private lemma pre_existing : True := by\n  trivial\n"
                "private lemma once_used : True := by\n  trivial\n"
                "private theorem «dotted.name» : True := by\n  trivial\n"
                "private lemma reused : True := by\n  trivial\n"
                "private lemma unused_commented : True := by\n  trivial\n"
                "@[tag private]\n"
                "theorem public_with_attr : True := by\n  trivial\n"
                "theorem main : True := by\n"
                "  -- unused_commented\n"
                "  have _ := \"unused_commented\"\n"
                "  have _ := pre_existing\n"
                "  have _ := once_used\n"
                "  have _ := «dotted.name»\n"
                "  have _ := reused\n"
                "  have _ := public_with_attr\n"
                "  exact reused\n"
                "end N\n"
            )
        }
        hits = pl.single_use_private_helpers(old, new)
        self.assertEqual(
            [row["full_name"] for row in hits["CslibFrontier/Helpers.lean"]],
            ["N.once_used", "N.«dotted.name»"],
        )

    def test_report_changes_per_file_summary_silent_for_small_pr_and_tactic_defs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            small = repo / "CslibFrontier" / "Small.lean"
            small.write_text("theorem base : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Small +4 proof-line change with 0 single-use helpers, plus long `def`/`instance := by`
            # bodies (which proof_lengths.py does not track, matching policy/review.md).
            small.write_text(
                "theorem base : True := by\n  trivial\n"
                "theorem tiny_add : True := by\n" + "  trivial\n" * 4
                + "def long_tactic_def : Nat := by\n" + "  have _ : True := trivial\n" * 35 + "  exact 0\n"
                + "instance long_tactic_inst : Nonempty Nat := by\n"
                + "  have _ : True := trivial\n" * 35 + "  exact ⟨0⟩\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "small-plus-tactic-defs")
            c2 = git("rev-parse", "HEAD")

            # Exactly at LARGE_FILE_DELTA (+100 net lines) and 4 single-use helpers (< 5): still silent.
            helpers_4 = "".join(
                f"private lemma h_{i} : True := by\n" + "  trivial\n" * 10 for i in range(1, 5)
            )
            small.write_text(
                "theorem base : True := by\n  trivial\n"
                + helpers_4
                + "theorem block_a : True := by\n" + "  trivial\n" * 30
                + "theorem block_b : True := by\n" + "  trivial\n" * 26
                + "theorem call_four : True := by\n"
                "  have _ := h_1\n  have _ := h_2\n  have _ := h_3\n  exact h_4\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "at-boundary")
            c3 = git("rev-parse", "HEAD")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                for rev in (c2, c3):
                    summary_path.write_text("", encoding="utf-8")
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        pl.main(["--base", c1, "--ref", rev, "--github"])
                    out = buf.getvalue()
                    self.assertIn("0 added or lengthened proofs over 60 lines", out)
                    self.assertNotIn("### Per-file proof-body summary (advisory)", out)
                    self.assertNotIn("long_tactic_def", out)
                    self.assertNotIn("long_tactic_inst", out)
                    self.assertNotIn("### Per-file proof-body summary (advisory)",
                                     summary_path.read_text(encoding="utf-8"))
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_report_changes_per_file_summary_triggers_on_large_delta_without_long_proofs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            big = repo / "CslibFrontier" / "ManyShort.lean"
            tiny = repo / "CslibFrontier" / "Tiny.lean"
            big.write_text("theorem old_t : True := by\n  trivial\n", encoding="utf-8")
            tiny.write_text("theorem keep : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Add +120 net proof lines spread across six 20-line public theorems (0 single-use helpers,
            # 0 proofs > 60 lines), plus an unrelated +4-line change in Tiny.lean.
            short_thms = "".join(
                f"theorem short_{i} : True := by\n" + "  trivial\n" * 20 for i in range(1, 7)
            )
            big.write_text("theorem old_t : True := by\n  trivial\n" + short_thms, encoding="utf-8")
            tiny.write_text(
                "theorem keep : True := by\n  trivial\n"
                "theorem tiny : True := by\n" + "  trivial\n" * 4,
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "large-delta-short-theorems")
            c2 = git("rev-parse", "HEAD")

            summary_path = repo / "summary.md"
            old_root = pl.ROOT
            old_summary = os.environ.get("GITHUB_STEP_SUMMARY")
            os.environ["GITHUB_STEP_SUMMARY"] = str(summary_path)
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2, "--github"])
                out = buf.getvalue()
                self.assertIn("0 added or lengthened proofs over 60 lines", out)
                self.assertIn("### Per-file proof-body summary (advisory)", out)
                self.assertIn("Net proof-body lines across 2 changed file(s): 2 -> 126 (+124);", out)
                self.assertIn(
                    "Note: 1 file(s) add > 100 net proof-body lines despite 0 added or lengthened proofs > 60 lines.",
                    out,
                )
                self.assertIn("| `CslibFrontier/ManyShort.lean` | 1 -> 121 | +120 | 0 |", out)
                # Non-flagged file is omitted from the table.
                self.assertNotIn("`CslibFrontier/Tiny.lean`", out)
                self.assertIn("### Per-file proof-body summary (advisory)",
                              summary_path.read_text(encoding="utf-8"))
            finally:
                pl.ROOT = old_root
                if old_summary is None:
                    os.environ.pop("GITHUB_STEP_SUMMARY", None)
                else:
                    os.environ["GITHUB_STEP_SUMMARY"] = old_summary

    def test_report_changes_per_file_summary_triggers_on_single_use_private_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            split = repo / "CslibFrontier" / "Split.lean"
            split.write_text(
                "private lemma old_helper : True := by\n  trivial\n"
                "theorem main_thm : True := by\n" + "  trivial\n" * 49 + "  exact old_helper\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Refactor shrinks the file (51 -> 44, -7) while introducing 5 newly added single-use
            # private helpers and 1 reused private helper: must still trigger via helper threshold.
            helpers = "".join(
                f"private lemma step_{idx} : True := by\n" + "  trivial\n" * 5 for idx in range(1, 6)
            )
            helpers += "private lemma reused_helper : True := by\n" + "  trivial\n" * 10
            split.write_text(
                "private lemma old_helper : True := by\n  trivial\n"
                + helpers
                + "theorem main_thm : True := by\n"
                "  have _ := old_helper\n"
                "  have _ := step_1\n"
                "  have _ := step_2\n"
                "  have _ := step_3\n"
                "  have _ := step_4\n"
                "  have _ := step_5\n"
                "  have _ := reused_helper\n"
                "  exact reused_helper\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "split-into-five-helpers")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertIn("0 added or lengthened proofs over 60 lines", out)
                self.assertIn("### Per-file proof-body summary (advisory)", out)
                self.assertIn(
                    "0 file(s) adding > 100 lines; 1 file(s) with >= 5 newly added single-use "
                    "`private theorem`/`private lemma` helpers (5 total across changed files).",
                    out,
                )
                self.assertIn("| `CslibFrontier/Split.lean` | 51 -> 44 | -7 | 5 |", out)
                self.assertNotIn("despite 0 added or lengthened proofs > 60 lines", out)
            finally:
                pl.ROOT = old_root

    def test_single_use_private_helpers_ignores_foreign_qualified_names(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            f = repo / "CslibFrontier" / "Qualified.lean"
            f.write_text("theorem existing : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            # Five unused private helpers under `Helpers` whose leaf names match `Nat.*` lemmas
            # called once each in a separate theorem must NOT trip the single-use helper gate.
            f.write_text(
                "theorem existing : True := by\n  trivial\n"
                "namespace Helpers\n"
                "private lemma zero_le : True := by\n  trivial\n"
                "private lemma le_refl : True := by\n  trivial\n"
                "private lemma lt_succ_self : True := by\n  trivial\n"
                "private lemma succ_ne_zero : True := by\n  trivial\n"
                "private lemma add_zero : True := by\n  trivial\n"
                "end Helpers\n"
                "theorem use_nat (n : Nat) : True := by\n"
                "  have _ := Nat.zero_le n\n"
                "  have _ := Nat.le_refl n\n"
                "  have _ := Nat.lt_succ_self n\n"
                "  have _ := Nat.succ_ne_zero n\n"
                "  have _ := Nat.add_zero n\n"
                "  trivial\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-q", "-m", "foreign-qualified")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertNotIn("### Per-file proof-body summary (advisory)", out)
            finally:
                pl.ROOT = old_root

        # Direct unit check: same-namespace qualification (`Helpers.zero_le`, `_root_.Helpers.le_refl`)
        # still counts, whereas foreign qualification (`Nat.lt_succ_self`, `_root_.Nat.add_zero`)
        # and lowercase dot-notation on a root-level helper do not.
        hits = pl.single_use_private_helpers(
            {},
            {
                "CslibFrontier/Q.lean": (
                    "private lemma root_unused : True := by\n  trivial\n"
                    "namespace Helpers\n"
                    "private lemma zero_le : True := by\n  trivial\n"
                    "private lemma le_refl : True := by\n  trivial\n"
                    "private lemma lt_succ_self : True := by\n  trivial\n"
                    "private lemma add_zero : True := by\n  trivial\n"
                    "end Helpers\n"
                    "theorem caller (x : Nat) : True := by\n"
                    "  have _ := x.root_unused\n"
                    "  have _ := Helpers.zero_le\n"
                    "  have _ := _root_.Helpers.le_refl\n"
                    "  have _ := Nat.lt_succ_self 0\n"
                    "  have _ := _root_.Nat.add_zero 0\n"
                    "  trivial\n"
                )
            },
        )
        self.assertEqual(
            [row["full_name"] for row in hits["CslibFrontier/Q.lean"]],
            ["Helpers.zero_le", "Helpers.le_refl"],
        )

    def test_report_changes_note_qualifies_unchanged_long_proof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            f = repo / "CslibFrontier" / "UnchangedLong.lean"
            unchanged_long = "theorem pre_existing_long : True := by\n" + "  trivial\n" * 100
            f.write_text(unchanged_long, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            short_additions = "".join(
                f"theorem s_{i} : True := by\n" + "  trivial\n" * 20 for i in range(1, 7)
            )
            f.write_text(unchanged_long + short_additions, encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "add-120-short")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertIn(
                    "Note: 1 file(s) add > 100 net proof-body lines despite 0 added or lengthened proofs > 60 lines.",
                    out,
                )
            finally:
                pl.ROOT = old_root

    def test_report_changes_per_file_summary_caps_at_top_15_flagged_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo, git = self._init_temp_repo(tmp)
            keep = repo / "CslibFrontier" / "Keep.lean"
            keep.write_text("theorem k : True := by\n  trivial\n", encoding="utf-8")
            git("add", ".")
            git("commit", "-q", "-m", "base")
            c1 = git("rev-parse", "HEAD")

            keep.write_text(
                "theorem k : True := by\n  trivial\n"
                "theorem k2 : True := by\n  trivial\n",
                encoding="utf-8",
            )
            for idx in range(1, 19):
                f = repo / "CslibFrontier" / f"Big{idx:02d}.lean"
                # 100 + idx lines spread across three short theorems (<= 40 lines each).
                a = 35
                b = 35
                c = 30 + idx
                f.write_text(
                    f"theorem t1_{idx} : True := by\n" + "  trivial\n" * a
                    + f"theorem t2_{idx} : True := by\n" + "  trivial\n" * b
                    + f"theorem t3_{idx} : True := by\n" + "  trivial\n" * c,
                    encoding="utf-8",
                )
            git("add", ".")
            git("commit", "-q", "-m", "big18")
            c2 = git("rev-parse", "HEAD")

            old_root = pl.ROOT
            try:
                pl.ROOT = repo
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    pl.main(["--base", c1, "--ref", c2])
                out = buf.getvalue()
                self.assertIn("Showing top 15 of 18 files exceeding summary thresholds", out)
                self.assertIn("`CslibFrontier/Big18.lean`", out)
                self.assertIn("`CslibFrontier/Big04.lean`", out)
                self.assertNotIn("`CslibFrontier/Big03.lean`", out)
                self.assertNotIn("`CslibFrontier/Keep.lean`", out)
            finally:
                pl.ROOT = old_root


if __name__ == "__main__":
    unittest.main()
