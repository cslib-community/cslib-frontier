#!/usr/bin/env python3
"""Unit tests for `scripts/satlib_bench.py` without network access or Lean builds."""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import threading
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import satlib_bench  # noqa: E402


def _make_tar_gz(entries: dict[str, bytes]) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tar:
        for name, data in entries.items():
            info = tarfile.TarInfo(name=name)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    return buf.getvalue()


class _BytesResponse:
    def __init__(self, payload: bytes) -> None:
        self._payload = payload

    def read(self) -> bytes:
        return self._payload

    def __enter__(self) -> _BytesResponse:
        return self

    def __exit__(self, *_args) -> None:
        return None


class SatlibBenchTests(unittest.TestCase):
    def test_lrat_ok_requires_zero_exit_code_and_verified_marker(self) -> None:
        cnf = Path("x.cnf")
        proof = Path("x.lrat")

        with patch.object(
            satlib_bench.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(["lrat-check"], 0, "c VERIFIED\n", ""),
        ):
            self.assertTrue(satlib_bench.lrat_ok("lrat-check", cnf, proof, 10.0))

        for rc, stdout, stderr in (
            (1, "c VERIFIED\n", ""),
            (-11, "", "c VERIFIED\n"),
            (0, "c NOT VERIFIED\n", ""),
            (0, "c VERIFIED_FALSE\n", ""),
            (0, "", ""),
        ):
            with self.subTest(rc=rc, stdout=stdout, stderr=stderr), patch.object(
                satlib_bench.subprocess,
                "run",
                return_value=subprocess.CompletedProcess(["lrat-check"], rc, stdout, stderr),
            ):
                self.assertFalse(satlib_bench.lrat_ok("lrat-check", cnf, proof, 10.0))

        with patch.object(
            satlib_bench.subprocess,
            "run",
            side_effect=subprocess.TimeoutExpired(["lrat-check"], 10.0),
        ):
            self.assertFalse(satlib_bench.lrat_ok("lrat-check", cnf, proof, 10.0))

    def test_validate_family_and_fetch_reject_path_traversal(self) -> None:
        for good in ("uf20-91", "uuf250-1065", "custom_1.2"):
            with self.subTest(good=good):
                self.assertEqual(satlib_bench.validate_family(good), good)

        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp) / "cache"
            for bad in (
                "",
                ".",
                "..",
                "../escape",
                "a/b",
                "a\\b",
                "uf20..91",
                "-uf20",
                "uf20.",
                "uf20-91\n",
                "uf20-91?x=1",
            ):
                with self.subTest(bad=bad):
                    with self.assertRaises(ValueError):
                        satlib_bench.validate_family(bad)
                    with patch.object(satlib_bench.urllib.request, "urlopen") as mock_open:
                        with self.assertRaises(ValueError):
                            satlib_bench.fetch(cache, bad)
                        mock_open.assert_not_called()

    def test_fetch_is_atomic_on_extract_failure_and_strips_tar_paths(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp) / "cache"
            # Corrupted gzip payload must not leave a partial family dir or staging dir behind.
            with patch.object(
                satlib_bench.urllib.request,
                "urlopen",
                return_value=_BytesResponse(b"not-a-valid-tar-gz"),
            ), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises((tarfile.TarError, EOFError, OSError)):
                    satlib_bench.fetch(cache, "uf20-91")
            self.assertFalse((cache / "uf20-91").exists())
            self.assertEqual(list(cache.iterdir()) if cache.exists() else [], [])

            # Valid archive extracts nested / traversal-looking names safely as basenames.
            payload = _make_tar_gz({
                "nested/dir/a.cnf": b"p cnf 1 1\n1 0\n%\n0\n",
                "../../evil.cnf": b"p cnf 1 1\n-1 0\n",
                "README.txt": b"ignored\n",
            })
            with patch.object(
                satlib_bench.urllib.request,
                "urlopen",
                return_value=_BytesResponse(payload),
            ), contextlib.redirect_stderr(io.StringIO()):
                files = satlib_bench.fetch(cache, "uf20-91")
            self.assertEqual([p.name for p in files], ["a.cnf", "evil.cnf"])
            self.assertTrue(all(p.parent == cache / "uf20-91" for p in files))
            # No leftover staging directories.
            self.assertEqual([p.name for p in cache.iterdir()], ["uf20-91"])

    def test_run_cdcl_guards_non_integer_model_tokens_and_clean_guards_header(self) -> None:
        with patch.object(
            satlib_bench.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(
                ["cdcl"], 10, "c conflicts 3\nc solve time 5 ms\nv 1 -2 0\n", ""
            ),
        ):
            good = satlib_bench.run_cdcl("cdcl", Path("a.cnf"), None, 5.0)
        self.assertEqual(good.answer, "SAT")
        self.assertEqual(good.conflicts, 3)
        self.assertEqual(good.solve_ms, 5)
        self.assertEqual(good.model, [1, -2, 0])
        self.assertTrue(satlib_bench.satisfies(good.model, 2, [[1, 2], [-2]]))

        # Malformed non-integer token on `v ` line must not raise ValueError; invalidates model.
        with patch.object(
            satlib_bench.subprocess,
            "run",
            return_value=subprocess.CompletedProcess(["cdcl"], 10, "v 1 oops 0\n", ""),
        ):
            bad = satlib_bench.run_cdcl("cdcl", Path("a.cnf"), None, 5.0)
        self.assertEqual(bad.answer, "SAT")
        self.assertEqual(bad.model, [])
        self.assertFalse(satlib_bench.satisfies(bad.model, 2, [[1]]))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for bad_cnf in (
                "p cnf\n1 0\n",
                "p cnf -1 1\n1 0\n",
                "p cnf 1 abc\n1 0\n",
                "p cnf 1 -1\n1 0\n",
                "p cnf 1 1 extra\n1 0\n",
                "pfoo 1 1\n1 0\n",
                "p cnf 1 1\n1\n",
            ):
                src = root / "bad.cnf"
                src.write_text(bad_cnf, encoding="utf-8")
                with self.subTest(bad_cnf=bad_cnf), self.assertRaises(ValueError):
                    satlib_bench.clean(src, root / "out.cnf")

    def test_bench_one_isolates_concurrent_same_basename_instances_and_cleans_up(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work = root / "work"
            work.mkdir()
            src1 = root / "sub1" / "dup.cnf"
            src2 = root / "sub2" / "dup.cnf"
            src1.parent.mkdir()
            src2.parent.mkdir()
            src1.write_text("p cnf 1 1\n1 0\n%\n0\n", encoding="utf-8")
            src2.write_text("p cnf 1 1\n-1 0\n%\n0\n", encoding="utf-8")

            barrier = threading.Barrier(2, timeout=5)
            seen_paths: list[Path] = []
            lock = threading.Lock()

            def fake_cdcl(_cdcl: str, cnf: Path, _proof: Path | None, _timeout: float) -> satlib_bench.Run:
                barrier.wait()
                text = cnf.read_text(encoding="utf-8")
                with lock:
                    seen_paths.append(cnf)
                lit = -1 if "-1 0" in text else 1
                return satlib_bench.Run(answer="SAT", ms=1.0, conflicts=0, solve_ms=1, model=[lit, 0])

            def fake_minisat(_minisat: str, _cnf: Path, _timeout: float) -> satlib_bench.Run:
                return satlib_bench.Run(answer="SAT", ms=1.0, conflicts=0)

            args = argparse.Namespace(
                cdcl="cdcl", minisat="minisat", lrat_check=None, timeout=5.0
            )
            with patch.object(satlib_bench, "run_cdcl", side_effect=fake_cdcl), \
                    patch.object(satlib_bench, "run_minisat", side_effect=fake_minisat), \
                    concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                rows = list(pool.map(lambda p: satlib_bench.bench_one(args, "uf20-91", p, work), [src1, src2]))

            self.assertEqual(len(seen_paths), 2)
            self.assertNotEqual(seen_paths[0], seen_paths[1])
            self.assertEqual([r["checked"] for r in rows], ["model ok", "model ok"])
            # All temporary subdirectories inside `work` are removed after `bench_one`.
            self.assertEqual(list(work.iterdir()), [])

    def test_cli_validation_rejects_bad_numeric_and_family_arguments(self) -> None:
        bad_invocations = (
            ["--minisat", "m", "--per-family", "0"],
            ["--minisat", "m", "--per-family", "-2"],
            ["--minisat", "m", "--jobs", "0"],
            ["--minisat", "m", "--jobs", "-1"],
            ["--minisat", "m", "--timeout", "0"],
            ["--minisat", "m", "--timeout", "-5"],
            ["--minisat", "m", "--timeout", "nan"],
            ["--minisat", "m", "--timeout", "inf"],
            ["--minisat", "m", "--families"],
            ["--minisat", "m", "--families", "../etc"],
            ["--minisat", "m", "--families", "uf20/91"],
            ["--minisat", "m", "--families", "--flag"],
        )
        for argv in bad_invocations:
            with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as ctx:
                    satlib_bench.main(argv)
                self.assertEqual(ctx.exception.code, 2)

    def test_main_end_to_end_verifies_models_and_fails_on_nonzero_lrat_or_bad_v_line(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache = root / "cache"
            (cache / "uf20-91").mkdir(parents=True)
            (cache / "uf20-91" / "sat1.cnf").write_text("p cnf 1 1\n1 0\n%\n0\n", encoding="utf-8")
            (cache / "uuf50-218").mkdir(parents=True)
            (cache / "uuf50-218" / "unsat1.cnf").write_text(
                "p cnf 1 2\n1 0\n-1 0\n%\n0\n", encoding="utf-8"
            )

            def write_script(name: str, body: str) -> str:
                p = root / name
                p.write_text(f"#!{sys.executable}\n{body}\n", encoding="utf-8")
                p.chmod(0o755)
                return str(p)

            good_cdcl = write_script(
                "cdcl_ok.py",
                "import pathlib, sys\n"
                "text = pathlib.Path(sys.argv[1]).read_text()\n"
                "if '-1 0' in text:\n"
                "    if len(sys.argv) > 2: pathlib.Path(sys.argv[2]).write_text('1 0\\n')\n"
                "    print('c conflicts 1\\nc solve time 2 ms')\n"
                "    sys.exit(20)\n"
                "print('c conflicts 0\\nc solve time 1 ms\\nv 1 0')\n"
                "sys.exit(10)",
            )
            bad_v_cdcl = write_script(
                "cdcl_badv.py",
                "import sys\nprint('v 1 not_an_int 0')\nsys.exit(10)",
            )
            minisat = write_script(
                "minisat.py",
                "import pathlib, sys\n"
                "text = pathlib.Path(sys.argv[2]).read_text()\n"
                "print('conflicts             : 1')\n"
                "sys.exit(20 if '-1 0' in text else 10)",
            )
            lrat_ok_bin = write_script("lrat_ok.py", "import sys\nprint('c VERIFIED')\nsys.exit(0)")
            lrat_fail_bin = write_script("lrat_fail.py", "import sys\nprint('c VERIFIED')\nsys.exit(1)")

            stdout, stderr = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
                rc = satlib_bench.main([
                    "--cdcl", good_cdcl, "--minisat", minisat, "--lrat-check", lrat_ok_bin,
                    "--cache", str(cache), "--families", "uf20-91", "uuf50-218",
                    "--per-family", "1", "--jobs", "2", "--timeout", "10",
                ])
            self.assertEqual(rc, 0, stdout.getvalue() + stderr.getvalue())
            self.assertIn("model ok", stdout.getvalue())
            self.assertIn("lrat ok", stdout.getvalue())

            # Non-zero lrat-check printing `c VERIFIED` must fail the run.
            stdout, stderr = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
                rc_lrat = satlib_bench.main([
                    "--cdcl", good_cdcl, "--minisat", minisat, "--lrat-check", lrat_fail_bin,
                    "--cache", str(cache), "--families", "uuf50-218",
                    "--per-family", "1", "--jobs", "1", "--timeout", "10",
                ])
            self.assertEqual(rc_lrat, 1)
            self.assertIn("LRAT REJECTED", stdout.getvalue())

            # Malformed `v ` line must fail cleanly as MODEL WRONG, not crash with ValueError.
            stdout, stderr = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
                rc_badv = satlib_bench.main([
                    "--cdcl", bad_v_cdcl, "--minisat", minisat,
                    "--cache", str(cache), "--families", "uf20-91",
                    "--per-family", "1", "--jobs", "1", "--timeout", "10",
                ])
            self.assertEqual(rc_badv, 1)
            self.assertIn("MODEL WRONG", stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
