#!/usr/bin/env python3
"""Run Mathlib's `lint-style` across root-barrel and glob-built libraries.

Usage: python3 -B scripts/lint_style.py [--github] [--fix] [--no-build] [--root DIR] [MODULE ...]

`mathlib/lint-style` reads 1-hop imports from each target module's `.lean` file on `LEAN_SRC_PATH`
and defaults to `lakefile.toml`'s `defaultTargets` library roots. Libraries built from Lake
`.submodules` globs (`roots = []`, `globs = ["Lib.+"]`, such as `CslibFrontierResults`) have no
checked-in root barrel on disk.

For any requested module that has no checked-in `<Module>.lean` file but has a matching source
directory `<Module>/`, this wrapper writes an ephemeral `<Module>.lean` import list inside a
temporary directory outside the repository, prepends that directory to `LEAN_SRC_PATH`, and runs
the compiled `lint-style` binary directly from the repository root. Checked-in barrel files (such
as `CslibFrontier.lean`) are read directly without generating a shadow copy.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_MODULES = ("CslibFrontier", "CslibFrontierResults")
IDENT_PART = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")


def discover_submodules(root: Path, module: str) -> list[str]:
    """Return every Lean module name under `<root>/<module>/` in deterministic sorted order."""
    parts = module.split(".")
    if not parts or not all(IDENT_PART.fullmatch(part) for part in parts):
        raise ValueError(f"invalid module name: {module!r}")
    directory = root.joinpath(*parts)
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError(f"missing library directory: {directory}")
    modules: list[str] = []
    for path in sorted(directory.rglob("*.lean")):
        if path.is_symlink() or not path.is_file():
            continue
        rel_parts = path.relative_to(root).with_suffix("").parts
        if not all(IDENT_PART.fullmatch(part) for part in rel_parts):
            raise ValueError(f"unsupported module path under {module}: {path.relative_to(root)}")
        modules.append(".".join(rel_parts))
    if not modules:
        raise ValueError(f"no Lean source files found under {directory}")
    return modules


def write_ephemeral_barrels(root: Path, modules: list[str], temp_dir: Path) -> list[Path]:
    """Write temporary barrel files for glob-built modules lacking a checked-in `<Module>.lean`."""
    created: list[Path] = []
    for module in modules:
        parts = module.split(".")
        if not parts or not all(IDENT_PART.fullmatch(part) for part in parts):
            continue
        source_file = root.joinpath(*parts).with_suffix(".lean")
        source_dir = root.joinpath(*parts)
        if source_file.is_file() or not source_dir.is_dir():
            continue
        submodules = discover_submodules(root, module)
        barrel = temp_dir.joinpath(*parts).with_suffix(".lean")
        barrel.parent.mkdir(parents=True, exist_ok=True)
        barrel.write_text(
            "".join(f"import {sub}\n" for sub in submodules),
            encoding="utf-8",
        )
        created.append(barrel)
    return created


def resolve_lint_style(root: Path, *, allow_build: bool = True) -> tuple[str, dict[str, str]]:
    """Return `(lint_style_binary, lake_env)` using `lake env`, building `@mathlib/lint-style` if needed."""
    probe = (
        "import json, os, shutil; "
        "print(json.dumps({'binary': shutil.which('lint-style'), 'env': dict(os.environ)}))"
    )

    def _capture() -> tuple[str | None, dict[str, str]]:
        completed = subprocess.run(
            ["lake", "env", sys.executable, "-c", probe],
            cwd=root,
            capture_output=True,
            text=True,
            check=True,
        )
        lines = [line for line in completed.stdout.splitlines() if line.strip()]
        if not lines:
            raise RuntimeError("`lake env` probe produced no output")
        data = json.loads(lines[-1])
        return data["binary"], data["env"]

    binary, env = _capture()
    if binary:
        return binary, env
    if not allow_build:
        raise RuntimeError(
            "`lint-style` binary not found in `lake env`; build `@mathlib/lint-style` first"
        )
    subprocess.run(["lake", "build", "@mathlib/lint-style"], cwd=root, check=True)
    binary, env = _capture()
    if not binary:
        raise RuntimeError("`lint-style` binary still not found after `lake build @mathlib/lint-style`")
    return binary, env


def run_lint_style(
    modules: list[str],
    *,
    root: Path = ROOT,
    github: bool = False,
    fix: bool = False,
    allow_build: bool = True,
) -> int:
    """Run `mathlib/lint-style` on `modules`, supplying ephemeral barrels for glob-built libraries."""
    binary, env = resolve_lint_style(root, allow_build=allow_build)
    flags: list[str] = []
    if github:
        flags.append("--github")
    if fix:
        flags.append("--fix")
    with tempfile.TemporaryDirectory(prefix="cslib-frontier-lint-style-") as temp:
        temp_dir = Path(temp)
        created = write_ephemeral_barrels(root, modules, temp_dir)
        if created:
            existing = env.get("LEAN_SRC_PATH", "")
            env["LEAN_SRC_PATH"] = (
                f"{temp_dir}{os.pathsep}{existing}" if existing else str(temp_dir)
            )
        completed = subprocess.run(
            [binary, *flags, *modules],
            cwd=root,
            env=env,
        )
        return completed.returncode


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--github", action="store_true",
                        help="forward `--github` problem-matcher formatting to `lint-style`")
    parser.add_argument("--fix", action="store_true",
                        help="forward `--fix` to `lint-style`")
    parser.add_argument("--no-build", action="store_true",
                        help="fail if `@mathlib/lint-style` is not already built")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="repository root (default: checkout containing this script)")
    parser.add_argument("modules", nargs="*",
                        help=f"target modules/libraries (default: {' '.join(DEFAULT_MODULES)})")
    args = parser.parse_args(argv)
    modules = list(args.modules) if args.modules else list(DEFAULT_MODULES)
    try:
        return run_lint_style(
            modules,
            root=args.root.resolve(),
            github=args.github,
            fix=args.fix,
            allow_build=not args.no_build,
        )
    except (OSError, RuntimeError, ValueError, subprocess.CalledProcessError) as error:
        print(f"lint_style: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
