#!/usr/bin/env python3
"""Run Python `unittest` test modules in parallel subprocesses.

Discovers every test module under `--start-dir` matching `--pattern` using the same package
traversal rules as `python3 -m unittest discover -s DIR -p PATTERN`, and runs each module in its
own `python3 -B -m unittest <module>` subprocess from the repository root with `--start-dir` on
`PYTHONPATH`. Isolating each module in a subprocess prevents cross-module `sys.path`, environment,
or `os.chdir` interference while keeping all cores busy (scheduling the largest files first so
long-running suites start immediately).

Usage: python3 -B scripts/ci/run_python_tests.py [--start-dir DIR] [--pattern GLOB] [--workers N]
Exit status: 0 when at least one module is discovered and every module passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import fnmatch
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import TextIO

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_WORKERS = min(os.cpu_count() or 4, 8)
DEFAULT_TIMEOUT = 600.0
RAN_RE = re.compile(r"^Ran (\d+) tests? in ", re.M)
SKIPPED_RE = re.compile(r"\bskipped=(\d+)\b")


@dataclass(frozen=True)
class ModuleResult:
    module: str
    returncode: int
    duration: float
    tests: int | None
    skipped: int
    stdout: str
    stderr: str


def discover_modules(start_dir: Path, pattern: str = "test_*.py") -> list[tuple[str, Path]]:
    """Discover test modules under `start_dir`, matching `unittest.TestLoader.discover`.

    Recurses into non-symlink subdirectories only when they contain `__init__.py`, also tracking
    visited `(st_dev, st_ino)` pairs so symlink cycles or duplicate mounts cannot loop infinitely.
    Returns `(module_name, path)` pairs sorted by file size descending (then module name) so the
    heaviest suites start first.
    """
    if not start_dir.is_dir():
        return []
    try:
        root_stat = start_dir.stat()
    except OSError:
        return []
    visited: set[tuple[int, int]] = {(root_stat.st_dev, root_stat.st_ino)}
    found: list[tuple[str, Path]] = []

    def walk(directory: Path) -> None:
        try:
            entries = sorted(directory.iterdir())
        except OSError:
            return
        for entry in entries:
            if entry.is_dir():
                if (
                    not entry.is_symlink()
                    and entry.name != "__pycache__"
                    and (entry / "__init__.py").is_file()
                ):
                    try:
                        entry_stat = entry.stat()
                    except OSError:
                        continue
                    key = (entry_stat.st_dev, entry_stat.st_ino)
                    if key in visited:
                        continue
                    visited.add(key)
                    walk(entry)
            elif (entry.is_file() and entry.suffix == ".py"
                  and entry.stem.isidentifier()
                  and fnmatch.fnmatch(entry.name, pattern)):
                module = ".".join(entry.relative_to(start_dir).with_suffix("").parts)
                found.append((module, entry))

    walk(start_dir)
    found.sort(key=lambda item: (-item[1].stat().st_size, item[0]))
    return found


def parse_unittest_counts(stderr: str) -> tuple[int | None, int]:
    """Extract `(tests_run, skipped)` from the final `unittest` summary in `stderr`."""
    ran = None
    for ran in RAN_RE.finditer(stderr):
        pass
    if ran is None:
        return None, 0
    tail = stderr[ran.end():]
    skipped = SKIPPED_RE.search(tail)
    return int(ran.group(1)), (int(skipped.group(1)) if skipped else 0)


def _decode_stream(data: bytes | str | None) -> str:
    if data is None:
        return ""
    if isinstance(data, bytes):
        return data.decode("utf-8", errors="replace")
    return data


def run_module(
    module: str,
    start_dir: Path,
    root: Path,
    *,
    timeout: float | None = DEFAULT_TIMEOUT,
) -> ModuleResult:
    """Run one discovered unittest module in an isolated Python subprocess."""
    env = os.environ.copy()
    existing = env.get("PYTHONPATH")
    env["PYTHONPATH"] = f"{start_dir}{os.pathsep}{existing}" if existing else str(start_dir)
    started = time.monotonic()
    effective_timeout = None if timeout is None or timeout <= 0 else timeout
    try:
        completed = subprocess.run(
            [sys.executable, "-B", "-m", "unittest", module],
            cwd=root,
            env=env,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=effective_timeout,
        )
    except subprocess.TimeoutExpired as exc:
        duration = time.monotonic() - started
        stderr = _decode_stream(exc.stderr)
        if stderr and not stderr.endswith("\n"):
            stderr += "\n"
        stderr += f"run_python_tests: timed out after {effective_timeout:g}s\n"
        return ModuleResult(
            module=module,
            returncode=124,
            duration=duration,
            tests=None,
            skipped=0,
            stdout=_decode_stream(exc.stdout),
            stderr=stderr,
        )
    duration = time.monotonic() - started
    tests, skipped = parse_unittest_counts(completed.stderr)
    returncode = completed.returncode
    # Mirror Python 3.12+'s `unittest` exit code 5 on older Pythons so empty test modules fail.
    if returncode == 0 and tests == 0:
        returncode = 5
    return ModuleResult(
        module=module,
        returncode=returncode,
        duration=duration,
        tests=tests,
        skipped=skipped,
        stdout=completed.stdout,
        stderr=completed.stderr,
    )


def run_suite(
    start_dir: Path,
    *,
    pattern: str = "test_*.py",
    workers: int = DEFAULT_WORKERS,
    root: Path = ROOT,
    slowest: int = 10,
    timeout: float | None = DEFAULT_TIMEOUT,
    out: TextIO | None = None,
    err: TextIO | None = None,
) -> int:
    """Discover and run all matching modules in parallel, reporting timings and any failures."""
    out = sys.stdout if out is None else out
    err = sys.stderr if err is None else err
    if not root.is_dir():
        err.write(f"run_python_tests: root directory does not exist: {root}\n")
        return 1
    if not start_dir.is_dir():
        err.write(f"run_python_tests: start directory does not exist: {start_dir}\n")
        return 1
    modules = discover_modules(start_dir, pattern)
    if not modules:
        err.write(f"run_python_tests: no test modules matching {pattern!r} in {start_dir}\n")
        return 1

    max_workers = max(1, min(workers, len(modules)))
    started = time.monotonic()
    results: list[ModuleResult] = []
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futures = {
            pool.submit(run_module, module, start_dir, root, timeout=timeout): module
            for module, _ in modules
        }
        for future in as_completed(futures):
            result = future.result()
            results.append(result)
            if result.returncode == 0:
                count_str = ""
                if result.tests is not None:
                    noun = "test" if result.tests == 1 else "tests"
                    skip_str = f", {result.skipped} skipped" if result.skipped else ""
                    count_str = f" ({result.tests} {noun}{skip_str})"
                out.write(f"ok   {result.duration:6.2f}s  {result.module}{count_str}\n")
            else:
                out.write(
                    f"FAIL {result.duration:6.2f}s  {result.module} (exit {result.returncode})\n"
                )
            out.flush()

    wall = time.monotonic() - started
    failures = sorted((r for r in results if r.returncode != 0), key=lambda r: r.module)
    for failed in failures:
        err.write(f"\n=== FAIL: {failed.module} (exit {failed.returncode}, {failed.duration:.2f}s) ===\n")
        if failed.stdout:
            err.write(failed.stdout)
            if not failed.stdout.endswith("\n"):
                err.write("\n")
        if failed.stderr:
            err.write(failed.stderr)
            if not failed.stderr.endswith("\n"):
                err.write("\n")
    err.flush()

    total_tests = sum(r.tests for r in results if r.tests is not None)
    total_skipped = sum(r.skipped for r in results)
    skip_summary = f", {total_skipped} skipped" if total_skipped else ""
    out.write(
        f"\nRan {len(results)} modules ({total_tests} tests{skip_summary}) in {wall:.2f}s "
        f"with {max_workers} worker(s): "
        f"{len(results) - len(failures)} ok, {len(failures)} failed.\n"
    )
    if slowest > 0:
        top = sorted(results, key=lambda r: (-r.duration, r.module))[:slowest]
        out.write("Slowest modules:\n")
        for item in top:
            out.write(f"  {item.duration:6.2f}s  {item.module}\n")
    out.flush()
    return 1 if failures else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--start-dir",
        default="scripts",
        help="directory to search for test modules, relative to --root (default: scripts)",
    )
    parser.add_argument(
        "--pattern",
        default="test_*.py",
        help="filename glob for test modules (default: test_*.py)",
    )
    parser.add_argument(
        "-j",
        "--workers",
        type=int,
        default=DEFAULT_WORKERS,
        help=f"maximum parallel test subprocesses (default: {DEFAULT_WORKERS})",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root working directory",
    )
    parser.add_argument(
        "--slowest",
        type=int,
        default=10,
        help="number of slowest modules to print in the summary (default: 10)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=DEFAULT_TIMEOUT,
        help=f"per-module timeout in seconds; 0 disables (default: {DEFAULT_TIMEOUT:g})",
    )
    args = parser.parse_args(argv)
    if args.workers < 1:
        parser.error("--workers must be at least 1")
    if not math.isfinite(args.timeout) or args.timeout < 0:
        parser.error("--timeout must be a finite nonnegative number of seconds")
    root = args.root.resolve()
    start_dir = Path(args.start_dir)
    if not start_dir.is_absolute():
        start_dir = (root / start_dir).resolve()
    return run_suite(
        start_dir,
        pattern=args.pattern,
        workers=args.workers,
        root=root,
        slowest=args.slowest,
        timeout=args.timeout,
    )


if __name__ == "__main__":
    raise SystemExit(main())
