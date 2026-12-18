"""Unit tests for scripts/check_single_def_vectors.py."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_single_def_vectors as csdv  # noqa: E402


class SingleDefVectorsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="single-def-vectors-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.write(
            "CslibFrontier/Crypto/Primitives/DemoHash.lean",
            "module\n"
            "-- upstream: candidate\n"
            "public import CslibFrontier.Init\n"
            "public section\n"
            "namespace Cslib.Crypto.DemoHash\n"
            "def hash (xs : List Nat) : Nat := xs.length\n"
            "theorem hash_collision_bound (xs : List Nat) : hash xs = xs.length := rfl\n"
            "end Cslib.Crypto.DemoHash\n",
        )
        self.write(
            "CslibFrontierTests/Crypto/DemoHash.lean",
            "module\n"
            "-- upstream: local-only (test)\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem vec_empty : hash [] = 0 := by decide\n"
            "private def checkThree : Bool := hash [1, 2, 3] == 3\n"
            "theorem vec_helper : checkThree = true := by decide\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        self.base_sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_main(self, *args: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = csdv.main(["--root", str(self.root), *args])
        return code, out.getvalue(), err.getvalue()

    def test_empty_repo_without_standards_files_exits_zero(self) -> None:
        for mode in (("--base", self.base_sha), ("--all",), ("--report",)):
            with self.subTest(mode=mode):
                code, out, err = self.run_main(*mode)
                self.assertEqual((code, err), (0, ""))
                self.assertIn("no standards files matching", out)

        code, out, err = self.run_main("--report", "--json")
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(out)
        self.assertEqual(payload["summary"]["standards_files"], 0)
        self.assertTrue(payload["summary"]["ok"])

    def test_valid_single_definition_entries_pass(self) -> None:
        self.write(
            "results/standards-demo.md",
            "# Demo standard\n\n"
            "| Kind | Count |\n"
            "|---|---|\n"
            "| Summary | 1 |\n\n"
            "```markdown\n"
            "| Algorithm | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Fake | `NonExistent.foo` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `nope` |\n"
            "```\n\n"
            "<!--\n"
            "| Algorithm | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Commented | `NonExistent.bar` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `nope` |\n"
            "-->\n\n"
            "| Standard | Canonical constant | Security theorem | Test vector | Status |\n"
            "|---|---|---|---|---|\n"
            "| Demo-1 | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.DemoHash.hash_collision_bound` "
            "| [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty`, `vec_helper` | Verified |\n"
            "| Demo-2 | — | — | — | Planned |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 verified", out)
        self.assertIn("1 skipped", out)

        json_path = self.root / "out" / "report.json"
        code, _, err = self.run_main("--report", "--json", str(json_path))
        self.assertEqual((code, err), (0, ""))
        payload = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertTrue(payload["summary"]["ok"])
        self.assertEqual(payload["summary"]["ok_entries"], 1)
        self.assertEqual(payload["summary"]["skipped_entries"], 1)
        self.assertEqual(
            payload["entries"][0]["verified_vectors"],
            ["vec_empty", "vec_helper"],
        )

    def test_catches_two_definition_drift_toy_copy(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/ToyDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def toyHash (xs : List Nat) : Nat := xs.length\n"
            "theorem vec_toy : toyHash [1] = 1 := by decide\n",
        )
        self.write(
            "results/standards-drift.md",
            "| Item | Canonical constant | Test file | Vector declaration |\n"
            "|---|---|---|---|\n"
            "| Toy | `DemoHash.hash` | `CslibFrontierTests/Crypto/ToyDrift.lean` | `vec_toy` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)

    def test_catches_local_shadowing_drift_and_allows_qualified_call(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/ShadowDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def hash (xs : List Nat) : Nat := xs.length\n"
            "theorem vec_shadow : hash [1, 2] = 2 := by decide\n",
        )
        self.write(
            "results/standards-shadow.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Shadow | `Cslib.Crypto.DemoHash.hash` "
            "| [ShadowDrift.lean](../CslibFrontierTests/Crypto/ShadowDrift.lean) `vec_shadow` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("two_definition_drift", err)
        self.assertIn("locally shadowed", err)

        # Qualifying the canonical constant bypasses the local shadow legitimately.
        self.write(
            "CslibFrontierTests/Crypto/ShadowDrift.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "private def hash (xs : List Nat) : Nat := 999\n"
            "theorem vec_shadow : Cslib.Crypto.DemoHash.hash [1, 2] = 2 := by decide\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("passed", out)

    def test_ignores_comments_and_strings_and_rejects_native_decide_and_sorry(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/Sneaky.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "theorem vec_comment : 1 = 1 := by\n"
            "  -- Cslib.Crypto.DemoHash.hash\n"
            "  decide\n"
            "theorem vec_string : \"Cslib.Crypto.DemoHash.hash\" = \"Cslib.Crypto.DemoHash.hash\" := by decide\n"
            "theorem vec_native : Cslib.Crypto.DemoHash.hash [] = 0 := by native_decide\n"
            "theorem vec_sorry : decide (Cslib.Crypto.DemoHash.hash [] = 0) = true := by sorry\n",
        )
        self.write(
            "results/standards-sneaky.md",
            "| Item | Constant | Test vector |\n"
            "|---|---|---|\n"
            "| Comment | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_comment` |\n"
            "| String | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_string` |\n"
            "| Native | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_native` |\n"
            "| Sorry | `Cslib.Crypto.DemoHash.hash` | [Sneaky.lean](../CslibFrontierTests/Crypto/Sneaky.lean) `vec_sorry` |\n",
        )
        code, _, err = self.run_main("--all")
        self.assertEqual(code, 1)
        self.assertEqual(err.count("two_definition_drift"), 2)
        self.assertIn("uses_native_decide", err)
        self.assertIn("sorry_in_vector_test", err)

    def test_catches_security_theorem_drift(self) -> None:
        self.write(
            "CslibFrontier/Crypto/Primitives/Other.lean",
            "module\n"
            "public section\n"
            "namespace Cslib.Crypto.Other\n"
            "def otherHash (x : Nat) : Nat := x\n"
            "theorem unrelated_thm : otherHash 0 = 0 := rfl\n"
            "end Cslib.Crypto.Other\n",
        )
        self.write(
            "results/standards-thm-drift.md",
            "| Item | Canonical constant | Security theorem | Test file |\n"
            "|---|---|---|---|\n"
            "| Drift | `Cslib.Crypto.DemoHash.hash` | `Cslib.Crypto.Other.unrelated_thm` "
            "| `CslibFrontierTests.Crypto.DemoHash` |\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("security_theorem_drift", err)

    def test_ratchet_baseline_and_custom_glob(self) -> None:
        self.write(
            "custom/std-alpha.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Broken | `Cslib.Crypto.DemoHash.hash` | [Missing.lean](../CslibFrontierTests/Crypto/Missing.lean) `vec_x` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "legacy broken entry")
        legacy_base = self.git("rev-parse", "HEAD").strip()

        # Untouched legacy broken entry passes in ratchet mode relative to legacy_base.
        code, _, err = self.run_main("--base", legacy_base, "--standards-glob", "custom/std-*.md")
        self.assertEqual((code, err), (0, ""))

        # Fails in --all mode unless baselined.
        code, _, err = self.run_main("--all", "--standards-glob", "custom/std-*.md")
        self.assertEqual(code, 1)
        self.assertIn("missing_test_file", err)

        baseline = self.write(
            "scripts/std_baseline.json",
            json.dumps({
                "custom/std-alpha.md::Cslib.Crypto.DemoHash.hash": {
                    "file": "custom/std-alpha.md",
                    "why": "tracked follow-up",
                }
            }),
        )
        code, out, err = self.run_main(
            "--all",
            "--standards-glob",
            "custom/std-*.md",
            "--baseline",
            str(baseline),
        )
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 baselined", out)

        # Report mode always exits 0 even without baseline.
        code, out, err = self.run_main("--report", "--standards-glob", "custom/std-*.md")
        self.assertEqual((code, err), (0, ""))
        self.assertIn("missing_test_file", out)

    def test_ratchet_triggers_when_referenced_test_file_breaks(self) -> None:
        self.write(
            "results/standards-live.md",
            "| Item | Canonical constant | Test vector |\n"
            "|---|---|---|\n"
            "| Live | `Cslib.Crypto.DemoHash.hash` | [DemoHash.lean](../CslibFrontierTests/Crypto/DemoHash.lean) `vec_empty` |\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "add clean standards file")
        clean_base = self.git("rev-parse", "HEAD").strip()

        # Break the test file without touching results/standards-live.md.
        self.write(
            "CslibFrontierTests/Crypto/DemoHash.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "open Cslib.Crypto.DemoHash\n"
            "theorem vec_empty : hash [] = 0 := rfl\n",
        )
        code, _, err = self.run_main("--base", clean_base)
        self.assertEqual(code, 1)
        self.assertIn("missing_decide_proof", err)

    def test_file_level_anonymous_example_and_missing_import(self) -> None:
        self.write(
            "CslibFrontierTests/Crypto/AnonVec.lean",
            "module\n"
            "import CslibFrontier.Crypto.Primitives.DemoHash\n"
            "example : Cslib.Crypto.DemoHash.hash [1] = 1 := by decide\n",
        )
        self.write(
            "results/standards-anon.md",
            "| Item | Canonical constant | Test file |\n"
            "|---|---|---|\n"
            "| Anon | `Cslib.Crypto.DemoHash.hash` | `CslibFrontierTests/Crypto/AnonVec.lean` |\n",
        )
        code, out, err = self.run_main("--base", self.base_sha)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("1 verified", out)

        # Removing all library imports flags missing_library_import.
        self.write(
            "CslibFrontierTests/Crypto/AnonVec.lean",
            "module\n"
            "example : Cslib.Crypto.DemoHash.hash [1] = 1 := by decide\n",
        )
        code, _, err = self.run_main("--base", self.base_sha)
        self.assertEqual(code, 1)
        self.assertIn("missing_library_import", err)


if __name__ == "__main__":
    unittest.main()
