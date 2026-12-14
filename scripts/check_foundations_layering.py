#!/usr/bin/env python3
"""Ratchet preventing new reverse-layering imports from `CslibFrontier.Foundations.*` into
downstream domain subtrees.

Usage: python3 scripts/check_foundations_layering.py [--base REF | --report] [--root DIR]

Modules under `CslibFrontier/Foundations/` should not add new imports of downstream domains
(`Algorithms`, `Computability`, `Crypto`, `GameTheory`, `Logics`, `MachineLearning`, `Probability`,
`Systems`). In `--base REF` mode (default `origin/main`), each added, modified, copied, renamed, or
untracked `.lean` file under `CslibFrontier/Foundations/` is compared against the merge base of
`REF` and `HEAD` (or `REF` itself in shallow checkouts). Pre-existing reverse imports on the same
file (or its previous path for a rename within `CslibFrontier/Foundations/`) remain allowed so
existing modules are not disrupted, while removing an edge automatically tightens the ratchet once
merged. `--report` prints the current whole-tree count by downstream domain and exits 0.

Sources only: no Lean, no build outputs.
"""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
_CI_DIR = str(Path(__file__).resolve().parent / "ci")
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)
from select_guide import AmbiguousHeader, parse_header_spans_text  # noqa: E402

FOUNDATIONS_DIR = "CslibFrontier/Foundations"
DOWNSTREAM_DOMAINS = frozenset({
    "Algorithms",
    "Computability",
    "Crypto",
    "GameTheory",
    "Logics",
    "MachineLearning",
    "Probability",
    "Systems",
})


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args], cwd=root, capture_output=True, text=True, encoding="utf-8"
    )


def comparison_base(root: Path, ref: str) -> str:
    """Return the merge base of `ref` and `HEAD`, or `ref` itself when there is none."""
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {ref}: {resolved.stderr.strip()}")
    commit = resolved.stdout.strip()
    base = _git(root, "merge-base", commit, "HEAD")
    if base.returncode == 0 and base.stdout.strip():
        return base.stdout.strip()
    return commit


def find_downstream_imports(text: str) -> list[tuple[int, str, str]]:
    """Return `(line_no, module, domain)` for each header import of a downstream domain."""
    if "CslibFrontier" not in text or "import" not in text:
        return []
    _, spans = parse_header_spans_text(text, resolve_module_paths=False)
    found: list[tuple[int, str, str]] = []
    for start, imp in spans:
        parts = imp.module.split(".")
        if len(parts) >= 2 and parts[0] == "CslibFrontier" and parts[1] in DOWNSTREAM_DOMAINS:
            found.append((text.count("\n", 0, start) + 1, imp.module, parts[1]))
    return found


def changed_foundations_files(root: Path, cmp_base: str) -> list[tuple[str, str | None]]:
    """Return sorted `(current_rel_path, base_rel_path_or_None)` pairs for changed or untracked
    `.lean` files under `CslibFrontier/Foundations/`.

    Renames within `CslibFrontier/Foundations/` retain their prior path so moving an existing file
    does not re-flag its pre-existing imports; copies and files moved in from outside
    `CslibFrontier/Foundations/` are treated as newly added (`None`).
    """
    diff = _git(
        root, "diff", "--no-ext-diff", "-M", "--name-status", "-z",
        cmp_base, "--", FOUNDATIONS_DIR,
    )
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    tokens = diff.stdout.split("\0")
    entries: dict[str, str | None] = {}
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i]
        if status.startswith(("R", "C")):
            old_path, new_path = tokens[i + 1], tokens[i + 2]
            i += 3
            if not new_path.endswith(".lean"):
                continue
            if status.startswith("R") and old_path.startswith(f"{FOUNDATIONS_DIR}/"):
                entries[new_path] = old_path
            else:
                entries[new_path] = None
        else:
            path = tokens[i + 1]
            i += 2
            if status == "D" or not path.endswith(".lean"):
                continue
            entries[path] = None if status == "A" else path

    untracked = _git(
        root, "ls-files", "--others", "--exclude-standard", "-z", "--", FOUNDATIONS_DIR
    )
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path.endswith(".lean"):
            entries.setdefault(path, None)
    return sorted(entries.items())


def check_ratchet(root: Path, base_ref: str) -> list[str]:
    """Return error lines for any net-new `Foundations.*` -> downstream imports since `base_ref`."""
    resolved_root = root.resolve()
    cmp_base = comparison_base(resolved_root, base_ref)
    errors: list[str] = []
    for cur_rel, base_rel in changed_foundations_files(resolved_root, cmp_base):
        cur_path = resolved_root / cur_rel
        if not cur_path.is_file():
            continue
        cur_text = cur_path.read_text(encoding="utf-8")
        try:
            cur_imports = find_downstream_imports(cur_text)
        except AmbiguousHeader as err:
            errors.append(f"{cur_rel}: cannot parse module header for layering check ({err})")
            continue
        if not cur_imports:
            continue
        base_modules: set[str] = set()
        if base_rel is not None:
            shown = _git(resolved_root, "show", f"{cmp_base}:{base_rel}")
            if shown.returncode:
                sys.exit(f"git show {cmp_base}:{base_rel} failed: {shown.stderr.strip()}")
            try:
                base_modules = {mod for _, mod, _ in find_downstream_imports(shown.stdout)}
            except AmbiguousHeader:
                base_modules = set()
        seen: set[str] = set()
        for line_no, mod, domain in cur_imports:
            if mod not in base_modules and mod not in seen:
                seen.add(mod)
                errors.append(
                    f"{cur_rel}:{line_no}: new reverse-layering import `{mod}` "
                    f"(`{FOUNDATIONS_DIR}/` may not add imports from downstream `{domain}`)"
                )
    return errors


def scan_all(root: Path) -> tuple[list[tuple[str, int, str, str]], list[str]]:
    """Scan every `.lean` file under `CslibFrontier/Foundations/` for downstream imports."""
    base = root.resolve() / FOUNDATIONS_DIR
    if not base.is_dir():
        return [], []
    edges: list[tuple[str, int, str, str]] = []
    errors: list[str] = []
    for path in sorted(base.rglob("*.lean")):
        if path.is_symlink():
            continue
        rel = path.relative_to(root.resolve()).as_posix()
        try:
            imports = find_downstream_imports(path.read_text(encoding="utf-8"))
        except AmbiguousHeader as err:
            errors.append(f"{rel}: cannot parse module header for layering check ({err})")
            continue
        seen: set[str] = set()
        for line_no, mod, domain in imports:
            if mod not in seen:
                seen.add(mod)
                edges.append((rel, line_no, mod, domain))
    return edges, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default="origin/main",
        help="block new reverse-layering imports relative to this ref (default: origin/main)",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="report all current Foundations -> downstream import edges and succeed",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (for tests)")
    args = parser.parse_args(argv)

    if args.report:
        edges, errors = scan_all(args.root)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        by_domain = Counter(domain for _, _, _, domain in edges)
        files = {rel for rel, _, _, _ in edges}
        breakdown = ", ".join(f"{d}: {by_domain[d]}" for d in sorted(by_domain))
        summary = (
            f"Foundations layering report: {len(edges)} reverse import(s) across "
            f"{len(files)} file(s)"
        )
        print(f"{summary} ({breakdown})." if breakdown else f"{summary}.")
        return 0

    errors = check_ratchet(args.root, args.base)
    if errors:
        print(
            "Foundations layering ratchet failed: move the module to the downstream domain "
            "or hoist the shared dependency into `CslibFrontier/Foundations/`:",
            file=sys.stderr,
        )
        for err in errors:
            print(f"  {err}", file=sys.stderr)
        return 1
    print("Foundations layering ratchet passed (no new reverse-layering imports).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
