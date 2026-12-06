"""Unit tests for scripts/ci/run_python_tests.py."""

from __future__ import annotations

import contextlib
import io
from pathlib import Path
import tempfile
import unittest

from scripts.ci import run_python_tests as runner


class DiscoverModulesTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-python-tests-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_discovers_largest_first_and_follows_only_packages(self) -> None:
        self.write("scripts/test_small.py", "x = 1\n")
        self.write("scripts/test_large.py", "x = " + "1" * 200 + "\n")
        self.write("scripts/helper.py", "x = 1\n")
        self.write("scripts/test-not-ident.py", "x = 1\n")
        self.write("scripts/pkg/__init__.py", "")
        self.write("scripts/pkg/test_nested.py", "x = " + "1" * 50 + "\n")
        self.write("scripts/nonpkg/test_ignored.py", "x = 1\n")
        self.write("scripts/__pycache__/test_cache.py", "x = 1\n")

        modules = [name for name, _ in runner.discover_modules(self.scripts)]
        self.assertEqual(modules, ["test_large", "pkg.test_nested", "test_small"])

    def test_missing_start_dir_returns_empty(self) -> None:
        self.assertEqual(runner.discover_modules(self.root / "missing"), [])


class RunSuiteTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="run-python-tests-")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.scripts = self.root / "scripts"
        self.scripts.mkdir()

    def write(self, rel: str, text: str) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def run_suite(self, **kwargs) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_suite(self.scripts, root=self.root, out=out, err=err, **kwargs)
        return code, out.getvalue(), err.getvalue()

    def test_passes_with_both_script_local_and_repo_package_imports(self) -> None:
        self.write("scripts/helper_mod.py", "VALUE = 41\n")
        self.write("scripts/ci/pkg_mod.py", "BONUS = 1\n")
        self.write(
            "scripts/test_imports.py",
            "import os, unittest\n"
            "import helper_mod\n"
            "from scripts.ci import pkg_mod\n"
            "class T(unittest.TestCase):\n"
            "    def test_values_and_cwd(self):\n"
            "        self.assertEqual(helper_mod.VALUE + pkg_mod.BONUS, 42)\n"
            f"        self.assertEqual(os.path.realpath(os.getcwd()), {str(self.root.resolve())!r})\n"
            "    @unittest.skip('expected skip')\n"
            "    def test_skipped(self):\n"
            "        self.fail('should skip')\n",
        )
        self.write(
            "scripts/test_second.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_ok(self):\n"
            "        self.assertTrue(True)\n",
        )

        code, out, err = self.run_suite(workers=2)
        self.assertEqual(code, 0, out + err)
        self.assertEqual(err, "")
        self.assertIn("Ran 2 modules (3 tests, 1 skipped)", out)
        self.assertIn("2 ok, 0 failed", out)
        self.assertIn("Slowest modules:", out)

    def test_reports_failing_module_output_and_exits_nonzero(self) -> None:
        self.write(
            "scripts/test_ok.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_ok(self): pass\n",
        )
        self.write(
            "scripts/test_bad.py",
            "import unittest\n"
            "class T(unittest.TestCase):\n"
            "    def test_boom(self):\n"
            "        print('stdout-marker')\n"
            "        self.fail('stderr-marker')\n",
        )

        code, out, err = self.run_suite(workers=2)
        self.assertEqual(code, 1)
        self.assertIn("FAIL", out)
        self.assertIn("1 ok, 1 failed", out)
        self.assertIn("=== FAIL: test_bad", err)
        self.assertIn("stdout-marker", err)
        self.assertIn("stderr-marker", err)

    def test_zero_discovered_modules_exits_nonzero(self) -> None:
        code, _, err = self.run_suite(workers=2)
        self.assertEqual(code, 1)
        self.assertIn("no test modules", err)

    def test_missing_start_dir_exits_nonzero(self) -> None:
        out, err = io.StringIO(), io.StringIO()
        code = runner.run_suite(self.root / "missing", root=self.root, out=out, err=err)
        self.assertEqual(code, 1)
        self.assertIn("does not exist", err.getvalue())

    def test_invalid_workers_rejected_by_cli(self) -> None:
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr), self.assertRaises(SystemExit) as ctx:
            runner.main(["--workers", "0"])
        self.assertEqual(ctx.exception.code, 2)
        self.assertIn("--workers must be at least 1", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
