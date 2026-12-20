#!/usr/bin/env python3
"""Unit and real-Lean tests for `scripts/CheckAxioms.lean`."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "CheckAxioms.lean"


@unittest.skipUnless(shutil.which("lean"), "Lean toolchain is required")
class CheckAxiomsTests(unittest.TestCase):
    def _compile_fixture(self, src: Path, build: Path, rel: str) -> None:
        olean = (build / rel).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        env = {**os.environ, "LEAN_PATH": str(build)}
        res = subprocess.run(
            ["lean", f"--root={src}", "-o", str(olean), str(src / rel)],
            cwd=ROOT,
            env=env,
            text=True,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def _run_check(self, src: Path, build: Path, *extra: str) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "LEAN_PATH": str(build)}
        return subprocess.run(
            ["lean", "--run", str(SCRIPT), "--src-dir", str(src), *extra],
            cwd=ROOT,
            env=env,
            text=True,
            capture_output=True,
            timeout=60,
        )

    def test_clean_modules_pass_and_disallowed_public_and_private_axioms_fail(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-") as tmp:
            root = Path(tmp)
            src = root / "src"
            build = root / "build"
            (src / "CslibFrontier").mkdir(parents=True)

            # 1. Clean module-system files (including propext/Classical.choice/Quot.sound) pass.
            (src / "CslibFrontier" / "Good.lean").write_text(
                "module\n"
                "public theorem good_rfl : (1 : Nat) = 1 := rfl\n"
                "private theorem good_priv : True := trivial\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/Good.lean")
            ok = self._run_check(src, build)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn("Axiom audit passed:", ok.stdout)

            # 2. Unreferenced private `sorry` inside a `module` file MUST be caught!
            (src / "CslibFrontier" / "PrivateSorry.lean").write_text(
                "module\n"
                "private theorem hidden_sorry : False := sorry\n"
                "public theorem innocent : True := trivial\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/PrivateSorry.lean")
            priv_bad = self._run_check(src, build)
            self.assertEqual(priv_bad.returncode, 1, priv_bad.stdout + priv_bad.stderr)
            self.assertIn("sorryAx", priv_bad.stderr)
            (src / "CslibFrontier" / "PrivateSorry.lean").unlink()

            # 3. Custom public axiom MUST be caught!
            (src / "CslibFrontier" / "CustomAx.lean").write_text(
                "module\n"
                "public axiom bogusAxiom : False\n"
                "public theorem usesBogus : False := bogusAxiom\n",
                encoding="utf-8",
            )
            self._compile_fixture(src, build, "CslibFrontier/CustomAx.lean")
            ax_bad = self._run_check(src, build)
            self.assertEqual(ax_bad.returncode, 1, ax_bad.stdout + ax_bad.stderr)
            self.assertIn("bogusAxiom", ax_bad.stderr)

    def test_empty_directory_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test-check-axioms-empty-") as tmp:
            src = Path(tmp) / "src"
            build = Path(tmp) / "build"
            (src / "CslibFrontier").mkdir(parents=True)
            res = self._run_check(src, build)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("no Lean modules found", res.stderr)


if __name__ == "__main__":
    unittest.main()
