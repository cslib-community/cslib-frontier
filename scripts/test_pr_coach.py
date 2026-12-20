# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit tests for `scripts/pr_coach.py` (`--check` dry-run and `--fix` auto-fixer)."""

from __future__ import annotations

import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import pr_coach as pc  # noqa: E402


def _write(root: Path, rel: str, text: str) -> Path:
    path = root / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _init_git_repo(repo: Path) -> None:
    env = {
        "GIT_AUTHOR_NAME": "Samuel Schlesinger",
        "GIT_AUTHOR_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Samuel Schlesinger",
        "GIT_COMMITTER_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
        "PATH": "/usr/bin:/bin",
    }

    def git(*args: str) -> None:
        subprocess.run(
            ["git", "-C", str(repo), *args],
            check=True,
            capture_output=True,
            text=True,
            env=env,
        )

    git("init", "-q", "-b", "main")
    git("config", "gc.auto", "0")
    git("config", "maintenance.auto", "false")


def _git_commit(repo: Path, msg: str) -> None:
    env = {
        "GIT_AUTHOR_NAME": "Samuel Schlesinger",
        "GIT_AUTHOR_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "Samuel Schlesinger",
        "GIT_COMMITTER_EMAIL": "SamuelSchlesinger@users.noreply.github.com",
        "PATH": "/usr/bin:/bin",
    }
    subprocess.run(["git", "-C", str(repo), "add", "."], check=True, env=env)
    subprocess.run(
        ["git", "-C", str(repo), "commit", "-q", "-m", msg],
        check=True,
        capture_output=True,
        env=env,
    )


class DeadLocalSimpTests(unittest.TestCase):
    def test_removes_standalone_and_composite_dead_local_simp(self) -> None:
        src = (
            "@[local simp]\n"
            "private theorem h1 (n : Nat) : n + 0 = n := by omega\n"
            "@[local simp, local grind =] private theorem h2 (n : Nat) : 0 + n = n := by omega\n"
            "theorem main (n : Nat) : n + 0 = n := by\n"
            "  simp only [h1]\n"
        )
        out_check, f_check = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=False
        )
        self.assertEqual(out_check, src)
        self.assertEqual(len(f_check), 2)
        self.assertTrue(all(f.rule == "dead-local-simp" and not f.fixed for f in f_check))

        out_fix, f_fix = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
        )
        self.assertEqual(len(f_fix), 2)
        self.assertTrue(all(f.fixed for f in f_fix))
        self.assertNotIn("@[local simp]\n", out_fix)
        self.assertIn("@[local grind =] private theorem h2", out_fix)
        # Idempotent on second run.
        out_again, f_again = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", out_fix, scope_lines=None, apply_fix=True
        )
        self.assertEqual(out_again, out_fix)
        self.assertEqual(f_again, [])

    def test_preserves_live_local_simp_and_comments(self) -> None:
        src = (
            "-- @[local simp] inside a comment\n"
            "@[local simp] private theorem h1 (n : Nat) : n + 0 = n := by omega\n"
            "theorem use_it (n : Nat) : n + 0 = n := by\n"
            "  simp\n"
        )
        out, findings = pc.check_and_fix_dead_local_simp(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
        )
        self.assertEqual(out, src)
        self.assertEqual(findings, [])


class DeprecatedCondLemmaTests(unittest.TestCase):
    def test_replaces_deprecated_conds_respecting_comments_strings_and_qualifiers(self) -> None:
        src = (
            "-- Keep dif_pos and if_pos in comments\n"
            "def note : String := \"if_neg inside string\"\n"
            "theorem if_pos : True := trivial\n"
            "theorem use_them (h : True) : True := by\n"
            "  rw [dif_pos h, dif_neg h, if_pos h, if_neg h, Foo.if_pos h]\n"
        )
        out, findings = pc.check_and_fix_deprecated_conds(
            "CslibFrontier/Demo.lean", src, scope_lines=None, apply_fix=True
        )
        self.assertEqual(len(findings), 4)
        self.assertIn("-- Keep dif_pos and if_pos in comments", out)
        self.assertIn('"if_neg inside string"', out)
        self.assertIn("theorem if_pos : True := trivial", out)
        self.assertIn(
            "rw [dite_eq_left h, dite_eq_right h, ite_eq_left h, ite_eq_right h, Foo.if_pos h]",
            out,
        )
        # Idempotent.
        out2, f2 = pc.check_and_fix_deprecated_conds(
            "CslibFrontier/Demo.lean", out, scope_lines=None, apply_fix=True
        )
        self.assertEqual(out2, out)
        self.assertEqual(f2, [])


class PublicImportTests(unittest.TestCase):
    def test_downgrades_proof_only_and_handles_unused_public_imports(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Demo/Types.lean",
                "module\npublic structure MyType where\n  val : Nat\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Helper.lean",
                "module\npublic theorem helper_fact (n : Nat) : n = n := rfl\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Unused.lean",
                "module\npublic theorem completely_unused : True := trivial\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Instances.lean",
                "module\npublic instance : Inhabited Unit := ⟨()⟩\n",
            )
            target = (
                "module\n"
                "public import CslibFrontier.Demo.Types\n"
                "public import CslibFrontier.Demo.Helper\n"
                "public import CslibFrontier.Demo.Unused\n"
                "public import CslibFrontier.Demo.Instances\n"
                "\n"
                "public theorem uses_types (x : MyType) : x.val = x.val := by\n"
                "  exact helper_fact x.val\n"
            )
            _write(repo, "CslibFrontier/Demo/Main.lean", target)

            # Default `--fix` downgrades proof-only and unused `public import`s cleanly while
            # keeping `Types` (used in public signature) and `Instances` (exports an instance).
            out, findings = pc.check_and_fix_public_imports(
                repo, "CslibFrontier/Demo/Main.lean", target, apply_fix=True
            )
            rules = {f.rule for f in findings}
            self.assertEqual(rules, {"proof-only-public-import", "unused-public-import"})
            self.assertIn("public import CslibFrontier.Demo.Types\n", out)
            self.assertIn("public import CslibFrontier.Demo.Instances\n", out)
            self.assertIn("\nimport CslibFrontier.Demo.Helper\n", out)
            self.assertIn("\nimport CslibFrontier.Demo.Unused\n", out)

            # With `--remove-unused-imports`, completely unused `public import` is removed.
            out_rm, _ = pc.check_and_fix_public_imports(
                repo,
                "CslibFrontier/Demo/Main.lean",
                target,
                apply_fix=True,
                remove_unused_imports=True,
            )
            self.assertNotIn("CslibFrontier.Demo.Unused", out_rm)
            self.assertIn("\nimport CslibFrontier.Demo.Helper\n", out_rm)

    def test_barrel_file_public_imports_are_preserved(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Demo/Leaf.lean",
                "module\npublic theorem leaf_thm : True := trivial\n",
            )
            barrel = "module\npublic import CslibFrontier.Demo.Leaf\n"
            _write(repo, "CslibFrontier/Demo.lean", barrel)
            out, findings = pc.check_and_fix_public_imports(
                repo, "CslibFrontier/Demo.lean", barrel, apply_fix=True
            )
            self.assertEqual(out, barrel)
            self.assertEqual(findings, [])

    def test_exposed_def_preserves_public_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _write(
                repo,
                "CslibFrontier/Demo/Op.lean",
                "module\npublic def helperOp (n : Nat) : Nat := n + 1\n",
            )
            src = (
                "module\n"
                "public import CslibFrontier.Demo.Op\n"
                "@[expose] public section\n"
                "def wrapped (n : Nat) : Nat := helperOp n\n"
                "end\n"
            )
            _write(repo, "CslibFrontier/Demo/Wrap.lean", src)
            out, findings = pc.check_and_fix_public_imports(
                repo, "CslibFrontier/Demo/Wrap.lean", src, apply_fix=True
            )
            self.assertEqual(out, src)
            self.assertEqual(findings, [])


class TitleAndMainResultsTests(unittest.TestCase):
    def test_pr_body_checks_required_sections(self) -> None:
        self.assertEqual(
            pc.check_pr_body(
                "## Main results\n- `foo`\n\n## AI assistance\nGemini.\n",
                touches_library=True,
            ),
            [],
        )
        missing = pc.check_pr_body("Plain summary only.", touches_library=True)
        self.assertEqual(
            {f.rule for f in missing},
            {"pr-body-ai-assistance", "pr-body-summary"},
        )
    def test_pr_title_validation_and_suggestions(self) -> None:
        self.assertEqual(pc.check_pr_title("feat(scripts): add pr_coach auto-fixer"), [])
        bad = pc.check_pr_title("docs(scripts): Add pr_coach auto-fixer.")
        self.assertEqual(len(bad), 1)
        self.assertEqual(bad[0].rule, "pr-title-format")
        suggested = pc.suggest_pr_title_fix("docs(scripts): Add pr_coach auto-fixer.")
        self.assertTrue(pc.PR_TITLE_RE.match(suggested), suggested)

        suggested2 = pc.suggest_pr_title_fix("Fix typo in proof.")
        self.assertTrue(pc.PR_TITLE_RE.match(suggested2), suggested2)

    def test_main_results_preservation_and_drift_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_git_repo(repo)
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n\n## Main results\n\n* `demo_thm`: core theorem.\n-/\n"
                "theorem demo_thm : True := trivial\n",
            )
            _git_commit(repo, "feat(Demo): add Mod")

            # Case 1: drop `## Main results` completely.
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n-/\ntheorem demo_thm : True := trivial\n",
            )
            base_sha = pc._resolve_merge_base(repo, "main")
            f_drop = pc.check_main_results_preservation(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                (repo / "CslibFrontier/Demo/Mod.lean").read_text(encoding="utf-8"),
                base_sha=base_sha,
            )
            self.assertTrue(any(f.rule == "main-results-dropped" for f in f_drop))

            # Case 2: keep `## Main results` but rename theorem without updating docstring.
            _write(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                "/-!\n# Demo\n\n## Main results\n\n* `demo_thm`: core theorem.\n-/\n"
                "theorem demo_thm_renamed : True := trivial\n",
            )
            f_drift = pc.check_main_results_preservation(
                repo,
                "CslibFrontier/Demo/Mod.lean",
                (repo / "CslibFrontier/Demo/Mod.lean").read_text(encoding="utf-8"),
                base_sha=base_sha,
            )
            self.assertTrue(any(f.rule == "main-results-missing-decl" for f in f_drift))


class EndToEndCLITests(unittest.TestCase):
    def test_git_diff_hunk_scoping_and_cli_check_then_fix(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_git_repo(repo)
            _write(
                repo,
                "CslibFrontier/Demo/Dep.lean",
                "module\npublic theorem dep_ok : True := trivial\n",
            )
            _write(
                repo,
                "CslibFrontier/Demo/Target.lean",
                "module\n"
                "public import CslibFrontier.Demo.Dep\n"
                "/-!\n# Target\n\n## Main results\n\n* `legacy`: old lemma.\n-/\n"
                "theorem legacy (h : True) : True := by rw [if_pos h]\n",
            )
            _git_commit(repo, "feat(Demo): seed base")

            # Add new lines with dead `@[local simp]` and deprecated `dif_pos` while leaving
            # untouched legacy `if_pos` on line 7 untouched!
            _write(
                repo,
                "CslibFrontier/Demo/Target.lean",
                "module\n"
                "public import CslibFrontier.Demo.Dep\n"
                "/-!\n# Target\n\n## Main results\n\n* `legacy`: old lemma.\n* `added`: new lemma.\n-/\n"
                "theorem legacy (h : True) : True := by rw [if_pos h]\n"
                "@[local simp]\n"
                "private theorem dead_helper : True := dep_ok\n"
                "theorem added (h : True) : True := by rw [dif_pos h]\n",
            )

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc_check = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--check",
                    "--diff",
                    "--json",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_check, 1)
            payload = json.loads(buf.getvalue())
            rules = {f["rule"] for f in payload["findings"]}
            self.assertEqual(
                rules,
                {"dead-local-simp", "deprecated-if-lemma", "proof-only-public-import"},
            )
            # Legacy untouched line (`if_pos`) must NOT be flagged in diff-hunk mode.
            cond_findings = [f for f in payload["findings"] if f["rule"] == "deprecated-if-lemma"]
            self.assertEqual(len(cond_findings), 1)
            self.assertIn("dif_pos", cond_findings[0]["message"])

            # Apply `--fix`: exits 0 when all findings are fixed, and preserves untouched legacy line.
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc_fix = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--fix",
                    "--json",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_fix, 0)
            fixed_text = (repo / "CslibFrontier/Demo/Target.lean").read_text(encoding="utf-8")
            self.assertIn("theorem legacy (h : True) : True := by rw [if_pos h]", fixed_text)
            self.assertIn("theorem added (h : True) : True := by rw [dite_eq_left h]", fixed_text)
            self.assertNotIn("@[local simp]", fixed_text)
            self.assertIn("\nimport CslibFrontier.Demo.Dep\n", fixed_text)

            # Re-running `--check` after `--fix` exits 0 with 0 findings.
            buf3 = io.StringIO()
            with redirect_stdout(buf3):
                rc_clean = pc.main([
                    "--root", str(repo),
                    "--base", "main",
                    "--check",
                    "--title", "feat(Demo): add lemma",
                ])
            self.assertEqual(rc_clean, 0)


if __name__ == "__main__":
    unittest.main()
