"""Unit tests for scripts/check_tactic_registry.py."""

from __future__ import annotations

import contextlib
import io
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_tactic_registry as ctr  # noqa: E402


class TacticRegistryTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)

    def write(self, rel: str, text: str) -> pathlib.Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def seed_valid_repo(self) -> None:
        self.write(
            "CslibFrontier/Tactic/Foo.lean",
            'module\nsyntax (name := fooTac) "foo" : tactic\n',
        )
        self.write(
            "CslibFrontier/Tactic/Helper.lean",
            "module\npublic meta def sharedHelper : Nat := 0\n",
        )
        self.write(
            "CslibFrontier/Computability/DomainTac.lean",
            'module\nscoped syntax (name := domTac) "dom_tac" : tactic\n',
        )
        self.write(
            "CslibFrontier/Computability/EncCmd.lean",
            'module\nsyntax (name := encCmd) "enc_structure " ident : command\n',
        )
        # Local/private macros and comments should NOT require registry entries.
        self.write(
            "CslibFrontier/Algorithms/LocalOnly.lean",
            (
                "module\n"
                '-- syntax "fake_comment" : tactic\n'
                'local macro "local_helper" : tactic => `(tactic| rfl)\n'
                'private syntax "priv_helper" : tactic\n'
            ),
        )
        # Ordinary non-tactic combinator module that IS registered explicitly.
        self.write(
            "CslibFrontier/DataStructure/Memory/TripleFrame.lean",
            "module\ndef FramedTriple : Prop := True\n",
        )
        self.write(
            "manual/tactics-registry.md",
            (
                "# Tactics registry\n\n"
                "## Core tactics\n\n"
                "| Tactic / Command | Module | Goal / Use | Scope / Notes |\n"
                "|---|---|---|---|\n"
                "| `foo` | [`Tactic.Foo`](../CslibFrontier/Tactic/Foo.lean) | Proves foo | Global |\n"
                "| `dom_tac` | [`Computability.DomainTac`](../CslibFrontier/Computability/DomainTac.lean) | Domain | Scoped |\n"
                "| `enc_structure` | `CslibFrontier.Computability.EncCmd` | Encodings | Command |\n"
                "| `FramedTriple` | [`DataStructure.Memory.TripleFrame`](../CslibFrontier/DataStructure/Memory/TripleFrame.lean) | Combinator | Spec |\n\n"
                "## Internal tactic helpers\n\n"
                "| Helper | Module | Role | Used by |\n"
                "|---|---|---|---|\n"
                "| `Helper` | [`Tactic.Helper`](../CslibFrontier/Tactic/Helper.lean) | Shared helper | `Tactic.Foo` |\n"
            ),
        )

    def run_main(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = ctr.main(list(argv), root=self.root)
        return code, out.getvalue(), err.getvalue()

    def test_valid_registry_passes_check_and_report(self) -> None:
        self.seed_valid_repo()
        code, out, err = self.run_main("--check")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("5 registered module(s)", out)
        self.assertIn("4 user-facing, 1 internal helpers", out)

        # Default mode without flags is --check.
        code_def, out_def, err_def = self.run_main()
        self.assertEqual((code_def, err_def), (0, ""))
        self.assertEqual(out_def, out)

        code_rep, out_rep, err_rep = self.run_main("--report")
        self.assertEqual((code_rep, err_rep), (0, ""))
        self.assertIn("5 registered module(s)", out_rep)

    def test_missing_top_level_tactic_module_fails(self) -> None:
        self.seed_valid_repo()
        self.write(
            "CslibFrontier/Tactic/Unlisted.lean",
            'module\nsyntax "unlisted" : tactic\n',
        )
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn("unregistered top-level tactic module `CslibFrontier.Tactic.Unlisted`", err)

        # --report still exits 0 while printing the issue.
        code_rep, out_rep, err_rep = self.run_main("--report")
        self.assertEqual((code_rep, err_rep), (0, ""))
        self.assertIn("CslibFrontier.Tactic.Unlisted", out_rep)

    def test_missing_domain_tactic_or_command_module_fails(self) -> None:
        self.seed_valid_repo()
        self.write(
            "CslibFrontier/Computability/NewDomain.lean",
            'module\nmacro (name := newDom) "new_dom"\n  : tactic => `(tactic| trivial)\n',
        )
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn(
            "unregistered domain tactic/command module `CslibFrontier.Computability.NewDomain`",
            err,
        )

    def test_stale_nonexistent_module_fails(self) -> None:
        self.seed_valid_repo()
        reg = self.root / "manual/tactics-registry.md"
        reg.write_text(
            reg.read_text(encoding="utf-8")
            + "| `ghost` | [`Tactic.Ghost`](../CslibFrontier/Tactic/Ghost.lean) | Gone | — |\n",
            encoding="utf-8",
        )
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn("module `CslibFrontier.Tactic.Ghost` does not exist on disk", err)

    def test_duplicate_module_entry_fails(self) -> None:
        self.seed_valid_repo()
        reg = self.root / "manual/tactics-registry.md"
        reg.write_text(
            reg.read_text(encoding="utf-8")
            + "| `foo2` | `CslibFrontier.Tactic.Foo` | Duplicate | — |\n",
            encoding="utf-8",
        )
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn("duplicate module `CslibFrontier.Tactic.Foo`", err)

    def test_mismatched_module_link_target_fails(self) -> None:
        self.seed_valid_repo()
        reg = self.root / "manual/tactics-registry.md"
        reg.write_text(
            reg.read_text(encoding="utf-8").replace(
                "../CslibFrontier/Tactic/Foo.lean",
                "../CslibFrontier/Tactic/Helper.lean",
                1,
            ),
            encoding="utf-8",
        )
        code, _, err = self.run_main("--check")
        self.assertEqual(code, 1)
        self.assertIn("does not point to `CslibFrontier/Tactic/Foo.lean`", err)

    def test_scoped_module_helpers_exemption_and_staleness(self) -> None:
        self.seed_valid_repo()
        self.write(
            "CslibFrontier/Algorithms/ScopedHelper.lean",
            'module\nscoped macro "alg_helper" : tactic => `(tactic| omega)\n',
        )
        allowed = frozenset({"CslibFrontier.Algorithms.ScopedHelper"})
        rep_ok = ctr.check_registry(self.root, scoped_helpers=allowed)
        self.assertEqual(rep_ok.errors, ())

        stale = frozenset({"CslibFrontier.Algorithms.GoneHelper"})
        rep_stale = ctr.check_registry(self.root, scoped_helpers=allowed | stale)
        self.assertTrue(any("stale SCOPED_MODULE_HELPERS entry" in e for e in rep_stale.errors))

        # Redundant entry: listed both in SCOPED_MODULE_HELPERS and in the registry.
        reg = self.root / "manual/tactics-registry.md"
        reg.write_text(
            reg.read_text(encoding="utf-8")
            + "| `alg_helper` | [`Algorithms.ScopedHelper`](../CslibFrontier/Algorithms/ScopedHelper.lean) | Helper | Scoped |\n",
            encoding="utf-8",
        )
        rep_red = ctr.check_registry(self.root, scoped_helpers=allowed)
        self.assertTrue(any("redundant SCOPED_MODULE_HELPERS entry" in e for e in rep_red.errors))

    def test_malformed_row_fenced_table_and_code_span_pipes(self) -> None:
        self.seed_valid_repo()
        reg = self.root / "manual/tactics-registry.md"
        # Add a fenced code block containing a fake table (must be ignored) and a row with a
        # pipe inside backticks (must still split columns accurately).
        self.write(
            "CslibFrontier/Computability/PipeOp.lean",
            'module\nsyntax "pipe_tac" : tactic\n',
        )
        text_table = (
            reg.read_text(encoding="utf-8")
            + "| `pipe_tac` (`a ||| b`) | [`Computability.PipeOp`](../CslibFrontier/Computability/PipeOp.lean) | Bitwise OR | — |\n"
        )
        fenced = (
            "\n```markdown\n"
            "| Tactic | Module |\n"
            "|---|---|\n"
            "| `fake` | `Tactic.DoesNotExist` |\n"
            "```\n"
        )
        reg.write_text(text_table + fenced, encoding="utf-8")
        code, _, err = self.run_main("--check")
        self.assertEqual((code, err), (0, ""))

        # Malformed module name inside a table fails cleanly.
        reg.write_text(text_table + "| `bad` | not a module! | Bad | — |\n", encoding="utf-8")
        code_bad, _, err_bad = self.run_main("--check")
        self.assertEqual(code_bad, 1)
        self.assertIn("malformed Module entry", err_bad)

    def test_missing_registry_file_and_custom_registry_flag(self) -> None:
        self.seed_valid_repo()
        missing = self.root / "manual/does-not-exist.md"
        code, _, err = self.run_main("--check", "--registry", str(missing))
        self.assertEqual(code, 1)
        self.assertIn("missing tactics registry file", err)

    def test_real_repository_registry_passes(self) -> None:
        report = ctr.check_registry(ctr.ROOT)
        self.assertEqual(report.errors, (), "\n".join(report.errors))
        self.assertGreaterEqual(len(report.top_level_tactics), 30)


if __name__ == "__main__":
    unittest.main()
