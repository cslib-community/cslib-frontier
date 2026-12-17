#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Unit and integration tests for scripts/pr_preflight.py."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pr_preflight as pf  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "pr_preflight.py"

VALID_QPASS = """\
Quality pass:
- Q1 Reuse: checked — searched Mathlib and CslibFrontier siblings; no duplicate found.
- Q2 Shipped tactics & combinators: checked — used `simp` and `omega`.
- Q3 Hypotheses, generality & boundary values: checked — verified `n = 0` boundary.
- Q4 Proof structure, symmetry, length & imports: checked — 12-line proof, private imports.
- Q5 Public surface, callers & faithfulness: checked — single public theorem with caller.
"""


def _git_env(
    name: str = "Ada Lovelace",
    email: str = "adalovelace@users.noreply.github.com",
) -> dict[str, str]:
    return {
        **os.environ,
        "GIT_AUTHOR_NAME": name,
        "GIT_AUTHOR_EMAIL": email,
        "GIT_COMMITTER_NAME": name,
        "GIT_COMMITTER_EMAIL": email,
    }


class TempRepoTestCase(unittest.TestCase):
    """Helper base creating an isolated temporary git repository."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="pr-preflight-test-")
        self.addCleanup(self._tmp.cleanup)
        self.repo = Path(self._tmp.name) / "repo"
        self.repo.mkdir()
        self._git("init", "-b", "main")
        self._git("config", "user.name", "Ada Lovelace")
        self._git("config", "user.email", "adalovelace@users.noreply.github.com")
        self._write("README.md", "# Demo\n")
        self._commit("initial commit")

    def _git(
        self,
        *args: str,
        name: str = "Ada Lovelace",
        email: str = "adalovelace@users.noreply.github.com",
    ) -> str:
        proc = subprocess.run(
            ["git", "-c", "commit.gpgsign=false", *args],
            cwd=self.repo,
            env=_git_env(name, email),
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout

    def _write(self, rel: str, text: str) -> Path:
        target = self.repo / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        return target

    def _commit(
        self,
        msg: str,
        *,
        name: str = "Ada Lovelace",
        email: str = "adalovelace@users.noreply.github.com",
    ) -> None:
        self._git("add", "-A", name=name, email=email)
        self._git("commit", "-m", msg, name=name, email=email)

    def _run_cli(self, *args: str) -> tuple[int, dict]:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPT),
                "--root",
                str(self.repo),
                "--base",
                "main",
                "--skip-repo-checks",
                "--json",
                *args,
            ],
            capture_output=True,
            text=True,
        )
        self.assertIn(proc.returncode, (0, 1), f"unexpected rc={proc.returncode}:\n{proc.stderr}")
        return proc.returncode, json.loads(proc.stdout)

    @staticmethod
    def _check_map(payload: dict) -> dict[str, dict]:
        return {c["name"]: c for c in payload["checks"]}


class BranchAndAlignmentTests(TempRepoTestCase):
    def test_empty_diff_fails_branch_sanity(self) -> None:
        self._git("checkout", "-b", "feat/empty")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        checks = self._check_map(payload)
        self.assertEqual(checks["branch-sanity"]["status"], "FAIL")

    def test_clean_library_pr_passes_all_local_checks(self) -> None:
        self._git("checkout", "-b", "feat/mceliece-keygen")
        self._write(
            "CslibFrontier/Crypto/Protocols/McEliece/WordEquivalence.lean",
            "module\n"
            "-- upstream: candidate\n"
            "public section\n"
            "structure SampledWordCode where\n"
            "  bits : Nat\n"
            "theorem mcElieceWordPKE_correct (c : SampledWordCode) : c.bits = c.bits := rfl\n"
            "end\n",
        )
        self._commit("feat(Crypto/McEliece): add SampledWordCode")
        body = self._write(
            "../body.md",
            "## Summary\n\n"
            "Adds `SampledWordCode` and `mcElieceWordPKE_correct` in "
            "`CslibFrontier/Crypto/Protocols/McEliece/WordEquivalence.lean`.\n\n"
            + VALID_QPASS
            + "\n## Validation\n\n- `check_hygiene.py` passed.\n",
        )
        rc, payload = self._run_cli(
            "--title",
            "feat(Crypto/McEliece): add `SampledWordCode` and `mcElieceWordPKE_correct`",
            "--body-file",
            str(body),
            "--require-noreply",
            "--require-clean",
            "--require-body",
        )
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        checks = self._check_map(payload)
        for name in (
            "branch-sanity",
            "title-diff-alignment",
            "body-diff-alignment",
            "quality-pass",
            "scope-coherence",
            "identity-hygiene",
            "conflict-and-forbidden-markers",
        ):
            self.assertEqual(checks[name]["status"], "PASS", f"{name}: {checks[name]}")

    def test_mispushed_wrong_branch_fails_title_and_body_alignment(self) -> None:
        """Reproduces the #17869 failure mode: McEliece title/body against SplayTree diff."""
        self._git("checkout", "-b", "fix/mceliece-mispushed")
        self._write(
            "CslibFrontier/DataStructure/SplayTree/Deque/Greedy.lean",
            "module\n-- upstream: candidate\npublic section\n"
            "theorem greedy_row_empty : True := trivial\nend\n",
        )
        self._commit("fix(DataStructure/SplayTree): prune dead popped keys")
        body = self._write(
            "../wrong_body.md",
            "## Summary\n\n"
            "Generalizes `WordCodeParams` (`CslibFrontier/Crypto/Protocols/McEliece/"
            "WordEquivalence.lean`) with `SampledWordCode`, `mcElieceWordKeyGen`, and "
            "`niederreiterWordPKE_correct`, plus `CslibFrontierTests/Crypto/McEliece.lean`.\n",
        )
        rc, payload = self._run_cli(
            "--title",
            "fix(Crypto/McEliece): generalize WordCodeParams to sample secret codes",
            "--body-file",
            str(body),
        )
        self.assertEqual(rc, 1)
        checks = self._check_map(payload)
        self.assertEqual(checks["title-diff-alignment"]["status"], "FAIL")
        self.assertEqual(checks["body-diff-alignment"]["status"], "FAIL")
        self.assertEqual(checks["quality-pass"]["status"], "FAIL")

    def test_dirty_tree_warns_by_default_and_fails_with_require_clean(self) -> None:
        self._git("checkout", "-b", "feat/dirty")
        self._write("scripts/tool.py", "print('ok')\n")
        rc_warn, payload_warn = self._run_cli()
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["branch-sanity"]["status"], "WARN")

        rc_fail, payload_fail = self._run_cli("--require-clean")
        self.assertEqual(rc_fail, 1)
        self.assertEqual(self._check_map(payload_fail)["branch-sanity"]["status"], "FAIL")

    def test_reused_imported_file_in_body_passes_while_unreferenced_file_warns(self) -> None:
        self._git("checkout", "-b", "feat/reuse-check")
        self._write(
            "CslibFrontier/Crypto/Client.lean",
            "module\nimport CslibFrontier.Foundations.SharedBase\n"
            "public section\ntheorem client_ok : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): use SharedBase")

        ok_body = self._write(
            "../ok_reuse.md",
            "Reuses `CslibFrontier/Foundations/SharedBase.lean` from `CslibFrontier/Crypto/Client.lean` "
            "to prove `client_ok`.\n\n" + VALID_QPASS,
        )
        rc_ok, payload_ok = self._run_cli("--body-file", str(ok_body))
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(self._check_map(payload_ok)["body-diff-alignment"]["status"], "PASS")

        warn_body = self._write(
            "../warn_forgot.md",
            "Updates `CslibFrontier/Crypto/Client.lean` and adds `CslibFrontierTests/Crypto/ForgottenTest.lean` "
            "covering `client_ok`.\n\n" + VALID_QPASS,
        )
        rc_warn, payload_warn = self._run_cli("--body-file", str(warn_body))
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["body-diff-alignment"]["status"], "WARN")


class QualityPassTests(TempRepoTestCase):
    def test_placeholder_qpass_fails_on_library_pr(self) -> None:
        self._git("checkout", "-b", "feat/qpass-fail")
        self._write(
            "CslibFrontier/Demo/A.lean",
            "module\n-- upstream: candidate\npublic section\ntheorem demo_a : True := trivial\nend\n",
        )
        self._commit("feat(Demo): add demo_a")
        body = self._write(
            "../qpass_bad.md",
            "Adds `demo_a` in `CslibFrontier/Demo/A.lean`.\n\n"
            "Quality pass:\n"
            "- Q1 Reuse: checked — searched siblings.\n"
            "- Q2 Tactics: TODO\n"
            "- Q3 Hypotheses: checked — boundary ok.\n"
            "- Q4 Proofs: checked — 1 line.\n"
            "- Q5 Public surface: …\n",
        )
        rc, payload = self._run_cli("--body-file", str(body))
        self.assertEqual(rc, 1)
        qp = self._check_map(payload)["quality-pass"]
        self.assertEqual(qp["status"], "FAIL")
        self.assertTrue(any("Q2" in d and "Q5" in d for d in qp["details"]))

    def test_non_library_pr_allows_omitted_quality_pass(self) -> None:
        self._git("checkout", "-b", "chore/script-only")
        self._write("scripts/helper.py", "def helper_fn():\n    return 1\n")
        self._commit("chore(scripts): add helper_fn")
        body = self._write("../nonlib.md", "Adds `helper_fn` in `scripts/helper.py`.\n")
        rc, payload = self._run_cli("--title", "chore(scripts): add helper", "--body-file", str(body))
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        self.assertEqual(self._check_map(payload)["quality-pass"]["status"], "PASS")


class ScopeAndStackTests(TempRepoTestCase):
    def test_unrelated_top_level_areas_warn_and_strict_scope_fails(self) -> None:
        self._git("checkout", "-b", "feat/unrelated-areas")
        self._write("CslibFrontier/Crypto/A.lean", "module\npublic section\nend\n")
        self._write("CslibFrontier/GameTheory/B.lean", "module\npublic section\nend\n")
        self._commit("feat: touch two unrelated areas")

        rc_warn, payload_warn = self._run_cli()
        self.assertEqual(rc_warn, 0)
        self.assertEqual(self._check_map(payload_warn)["scope-coherence"]["status"], "WARN")

        rc_fail, payload_fail = self._run_cli("--strict-scope")
        self.assertEqual(rc_fail, 1)
        self.assertEqual(self._check_map(payload_fail)["scope-coherence"]["status"], "FAIL")

    def test_connected_areas_via_import_pass_strict_scope(self) -> None:
        self._git("checkout", "-b", "feat/connected-areas")
        self._write(
            "CslibFrontier/Foundations/Helper.lean",
            "module\npublic section\ntheorem helper : True := trivial\nend\n",
        )
        self._write(
            "CslibFrontier/Crypto/Client.lean",
            "module\nimport CslibFrontier.Foundations.Helper\n"
            "public section\ntheorem client : True := trivial\nend\n",
        )
        self._commit("feat(Crypto): extract Foundations helper and update client")
        rc, payload = self._run_cli("--strict-scope")
        self.assertEqual(rc, 0, json.dumps(payload, indent=2))
        self.assertEqual(self._check_map(payload)["scope-coherence"]["status"], "PASS")

    def test_malformed_depends_on_and_stack_depth_limit(self) -> None:
        self._git("checkout", "-b", "feat/stack-check")
        self._write("scripts/x.py", "x = 1\n")
        self._commit("chore(scripts): x")

        bad_dep = self._write("../bad_dep.md", "Depends-on: PR 123\n")
        rc_bad, payload_bad = self._run_cli("--body-file", str(bad_dep))
        self.assertEqual(rc_bad, 1)
        self.assertEqual(self._check_map(payload_bad)["scope-coherence"]["status"], "FAIL")

        rc_deep, payload_deep = self._run_cli("--stack-depth", "4")
        self.assertEqual(rc_deep, 1)
        self.assertEqual(self._check_map(payload_deep)["scope-coherence"]["status"], "FAIL")

        ok_dep = self._write("../ok_dep.md", "Depends-on: #123, #124\n")
        rc_ok, payload_ok = self._run_cli("--body-file", str(ok_dep), "--stack-depth", "3")
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(self._check_map(payload_ok)["scope-coherence"]["status"], "PASS")


class IdentityAndMarkerTests(TempRepoTestCase):
    def test_identity_hygiene_rejects_local_and_enforces_noreply(self) -> None:
        self._git("checkout", "-b", "feat/bad-email")
        self._write("scripts/a.py", "a = 1\n")
        self._commit("chore: local email", name="Dev", email="dev@localhost.local")
        rc, payload = self._run_cli()
        self.assertEqual(rc, 1)
        self.assertEqual(self._check_map(payload)["identity-hygiene"]["status"], "FAIL")

        self._git("checkout", "main")
        self._git("checkout", "-b", "feat/regular-email")
        self._write("scripts/b.py", "b = 1\n")
        self._commit("chore: regular email", name="Ada", email="ada@math.org")
        rc_ok, _ = self._run_cli()
        self.assertEqual(rc_ok, 0)
        rc_nr, payload_nr = self._run_cli("--require-noreply")
        self.assertEqual(rc_nr, 1)
        self.assertEqual(self._check_map(payload_nr)["identity-hygiene"]["status"], "FAIL")

    def test_conflict_markers_and_forbidden_lean_constructs(self) -> None:
        self._git("checkout", "-b", "feat/markers")
        # Markdown setext underline alone must NOT false-positive
        self._write("docs.md", "Title\n=======\nBody text.\n")
        # Comments mentioning `sorry` must NOT false-positive
        self._write(
            "CslibFrontier/Clean.lean",
            "module\n/-! Proved with zero sorry or axiom bypasses. -/\n"
            "-- no native_decide here\n"
            "public section\ntheorem clean_ok : True := trivial\nend\n",
        )
        self._commit("feat: clean comments and setext markdown")
        rc_ok, payload_ok = self._run_cli()
        self.assertEqual(rc_ok, 0, json.dumps(payload_ok, indent=2))
        self.assertEqual(
            self._check_map(payload_ok)["conflict-and-forbidden-markers"]["status"], "PASS"
        )

        # Now add real forbidden constructs and a conflict marker
        self._write(
            "CslibFrontier/Bad.lean",
            "module\npublic section\n"
            "axiom bad_ax : False\n"
            "opaque bad_op : Nat := 0\n"
            "theorem bad_s : True := by sorry\n"
            "theorem bad_nd : 1 = 1 := by native_decide\n"
            "end\n",
        )
        self._write(
            "notes.md",
            "<<<<<<< HEAD\nours\n=======\ntheirs\n>>>>>>> main\n",
        )
        self._commit("bad: markers and forbidden lean")
        rc_bad, payload_bad = self._run_cli()
        self.assertEqual(rc_bad, 1)
        m = self._check_map(payload_bad)["conflict-and-forbidden-markers"]
        self.assertEqual(m["status"], "FAIL")
        joined = "\n".join(m["details"])
        for expected in ("conflict marker", "sorry", "native_decide", "axiom", "opaque"):
            self.assertIn(expected, joined)


class RepoCheckPlanningAndRenderingTests(unittest.TestCase):
    def test_plan_repo_checks_triggers_operator_manual_only_when_manual_changes(self) -> None:
        snap_lib = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="0" * 40,
            head_ref=None,
            branch="feat/demo",
            is_dirty=False,
            commits=(),
            added=("CslibFrontier/Demo/X.lean",),
            modified=(),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        names_lib = [s.name for s in pf.plan_repo_checks(ROOT, snap_lib)]
        self.assertIn("hygiene-added-lines", names_lib)
        self.assertIn("root-namespaces", names_lib)
        self.assertIn("changed-files", names_lib)
        self.assertIn("encoding-readability", names_lib)
        self.assertIn("hub-impact", names_lib)
        self.assertIn("proof-lengths", names_lib)
        self.assertIn("results-registry", names_lib)
        self.assertIn("bib-sources", names_lib)
        self.assertNotIn("operator-manual", names_lib)
        self.assertNotIn("foundations-layering", names_lib)

        snap_manual = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="0" * 40,
            head_ref=None,
            branch="doc/manual",
            is_dirty=False,
            commits=(),
            added=(),
            modified=("manual/index.md",),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        names_manual = [s.name for s in pf.plan_repo_checks(ROOT, snap_manual)]
        self.assertEqual(names_manual, ["operator-manual"])

    def test_markdown_rendering_includes_table_and_findings(self) -> None:
        snap = pf.DiffSnapshot(
            base_ref="origin/main",
            merge_base="abcdef1234567890",
            head_ref=None,
            branch="feat/test",
            is_dirty=False,
            commits=(),
            added=("scripts/pr_preflight.py",),
            modified=(),
            deleted=(),
            untracked=(),
            diff_text="",
        )
        results = [
            pf.CheckResult("branch-sanity", "PASS", 0.02, "1 commit, 1 file"),
            pf.CheckResult("identity-hygiene", "FAIL", 0.01, "1 issue", ("bad email",)),
        ]
        md = pf.render_markdown(snap, results, 0.03)
        self.assertIn("PR Preflight Check: **FAIL**", md)
        self.assertIn("| `branch-sanity` | **PASS** |", md)
        self.assertIn("#### Findings", md)
        self.assertIn("bad email", md)


if __name__ == "__main__":
    unittest.main()
