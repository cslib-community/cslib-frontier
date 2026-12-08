#!/usr/bin/env python3
"""Advisory check reporting high-fan-in edits and cross-topic heavy-leaf public imports.

Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Under Lean 4 and Lake 5's `module` system (`Lake/Build/Module.lean`, `ModuleImportInfo.addImport`),
editing a module `M`'s public `.olean` invalidates downstream modules as follows:
1. Exported imports (`public [meta] import`, or any `import` in a classic file without `module`)
   propagate `transTrace` / `artsTrace` invalidation transitively, while plain private `import`
   rebuilds only one hop because its own exported `.olean` and `transTrace` stay unchanged when its
   public surface and axiom set do not change.
2. `[public] meta import` (without `all`) mixes `metaTransTrace` across the unrestricted import
   closure (`{M} ∪ Reach_any+(M)`), rebuilding `meta import` clients and re-exporting invalidation
   into `transTrace` for `public meta import` clients.
3. Classic files without `module` mix `legacyTransTrace` across `{M} ∪ Reach_any+(M)`, rebuilding
   and re-exporting invalidation to their importers.
4. `[meta] import all` chains propagate from any rebuilt module (`allTransTrace` / `allArtsTrace`).

Under AGENTS.md, new helper lemmas should generally go in a small topic module instead of appending
to a hub module. This script scans `import` headers across `CslibFrontier/`, `CslibFrontierTests/`
and `CslibFrontierKiCadTests/` (excluding the root aggregator `CslibFrontier.lean`; no Lean
invocation needed), computes direct importer counts and Lake 5 transitive rebuild counts for each
modified library module relative to `--base`, and also flags newly added cross-topic `public import`s
of low-fan-in heavy-leaf modules whose incremental transitive public library dependency footprint
reaches `--heavy-leaf-deps`. It prints an advisory summary and never fails the job on findings.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

try:
    from scripts.ci.select_guide import (
        AmbiguousHeader,
        HeaderImport,
        parse_header_details_text,
    )
except ModuleNotFoundError:
    _CI_DIR = str(Path(__file__).resolve().parent / "ci")
    if _CI_DIR not in sys.path:
        sys.path.insert(0, _CI_DIR)
    from select_guide import (
        AmbiguousHeader,
        HeaderImport,
        parse_header_details_text,
    )

try:
    from scripts.proof_lengths import masks
except ModuleNotFoundError:
    _SCRIPTS_DIR = str(Path(__file__).resolve().parent)
    if _SCRIPTS_DIR not in sys.path:
        sys.path.insert(0, _SCRIPTS_DIR)
    from proof_lengths import masks


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_THRESHOLD = 500
HIGH_THRESHOLD = 2000
DEFAULT_HEAVY_LEAF_DEPS = 100
HEAVY_LEAF_MAX_IMPORTERS = 2

_IMPORT_HEADER_RE = re.compile(r"\s*(?:module\b\s*)?(?:prelude\b\s*)?")
_IMPORT_LINE_RE = re.compile(
    r"(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
    r"(?:(?:«[^»\n]+»|[^\s.]+)(?:\.(?:«[^»\n]+»|[^\s.]+))*)\s*"
)


class ReverseGraph(NamedTuple):
    """Reverse import edges across `CslibFrontier/` and `CslibFrontierTests/`.

    - `any_importers[M]`: modules that directly import `M` with any modifier.
    - `exported_importers[M]`: modules whose `transTrace` mixes `M` (`public [meta] import`, or any
      import in a classic file without `module`).
    - `meta_importers[M]`: modules that import `M` with `[public] meta import` (without `all`),
      mixing `M`'s `metaTransTrace` into their elaboration `trace`.
    - `public_meta_importers[M]`: modules that import `M` with `public meta import` (or `meta` in a
      non-`module` file), mixing `M`'s `metaTransTrace` into their exported `transTrace`.
    - `all_importers[M]`: modules that import `M` with `[meta] import all`, mixing `M`'s
      `allTransTrace` and `allArtsTrace` into their elaboration `trace`.
    - `non_module_files`: scanned modules without a `module` header keyword, which mix
      `legacyTransTrace` across their unrestricted transitive import closure.
    """

    any_importers: dict[str, set[str]]
    exported_importers: dict[str, set[str]]
    meta_importers: dict[str, set[str]]
    public_meta_importers: dict[str, set[str]]
    all_importers: dict[str, set[str]]
    non_module_files: frozenset[str]


def scan_local_imports_text(text: str) -> tuple[bool, list[HeaderImport]]:
    """Return `(has_module_kw, local_imports)` from Lean source `text`."""
    try:
        has_module, imports = parse_header_details_text(text, resolve_module_paths=False)
    except AmbiguousHeader:
        return True, []
    return has_module, [
        imp
        for imp in imports
        if imp.module == "CslibFrontier"
        or imp.module.startswith(("CslibFrontier.", "CslibFrontierTests.", "CslibFrontierKiCadTests."))
    ]


def scan_local_imports(path: Path) -> tuple[bool, list[HeaderImport]]:
    """Return `(has_module_kw, local_imports)` from the header of `path`."""
    return scan_local_imports_text(path.read_text(encoding="utf-8", errors="replace"))


def _scan_import_graphs(
    root: Path,
) -> tuple[ReverseGraph, int, dict[str, set[str]], dict[str, set[str]]]:
    """Scan `CslibFrontier/`, `CslibFrontierTests/`, and `CslibFrontierKiCadTests/` in one pass.

    Returns `(reverse_graph, total_modules, lib_pub_imports, lib_any_importers)`.
    """
    any_imp: dict[str, set[str]] = defaultdict(set)
    exp_imp: dict[str, set[str]] = defaultdict(set)
    meta_imp: dict[str, set[str]] = defaultdict(set)
    pub_meta_imp: dict[str, set[str]] = defaultdict(set)
    all_imp: dict[str, set[str]] = defaultdict(set)
    non_mod: set[str] = set()
    lib_pub_imp: dict[str, set[str]] = defaultdict(set)
    lib_any_imp: dict[str, set[str]] = defaultdict(set)
    total = 0
    for dirname in ("CslibFrontier", "CslibFrontierTests", "CslibFrontierKiCadTests"):
        base_dir = root / dirname
        if not base_dir.is_dir():
            continue
        is_lib = dirname == "CslibFrontier"
        for path in base_dir.rglob("*.lean"):
            if path.is_symlink():
                continue
            mod = ".".join(path.relative_to(root).with_suffix("").parts)
            total += 1
            has_module, imports = scan_local_imports(path)
            if not has_module:
                non_mod.add(mod)
            for imp in imports:
                dep = imp.module
                if dep == mod:
                    continue
                any_imp[dep].add(mod)
                is_exported = imp.is_public or not has_module
                if is_exported:
                    exp_imp[dep].add(mod)
                if imp.is_meta and not imp.is_all:
                    meta_imp[dep].add(mod)
                if is_exported and imp.is_meta:
                    pub_meta_imp[dep].add(mod)
                if imp.is_all:
                    all_imp[dep].add(mod)
                if is_lib and dep.startswith("CslibFrontier."):
                    lib_any_imp[dep].add(mod)
                    if is_exported:
                        lib_pub_imp[mod].add(dep)
    graph = ReverseGraph(
        any_importers=dict(any_imp),
        exported_importers=dict(exp_imp),
        meta_importers=dict(meta_imp),
        public_meta_importers=dict(pub_meta_imp),
        all_importers=dict(all_imp),
        non_module_files=frozenset(non_mod),
    )
    return graph, total, dict(lib_pub_imp), dict(lib_any_imp)


def build_reverse_graph(root: Path) -> tuple[ReverseGraph, int]:
    """Return `(reverse_graph, total_modules)` over `CslibFrontier/` and `CslibFrontierTests/`."""
    graph, total, _, _ = _scan_import_graphs(root)
    return graph, total


def rebuilt_importers(graph: ReverseGraph, module: str) -> set[str]:
    """Return downstream modules rebuilt by Lake 5 when `module`'s public `.olean` changes."""
    reach_any: set[str] = {module}
    any_queue: deque[str] = deque([module])
    while any_queue:
        u = any_queue.popleft()
        for v in graph.any_importers.get(u, ()):
            if v not in reach_any:
                reach_any.add(v)
                any_queue.append(v)

    trans_changed: set[str] = {module}
    rebuilt: set[str] = set()
    pub_queue: deque[str] = deque([module])
    all_queue: deque[str] = deque()

    def mark_rebuilt(node: str) -> None:
        if node != module and node not in rebuilt:
            rebuilt.add(node)
            all_queue.append(node)

    def mark_trans_changed(node: str) -> None:
        if node not in trans_changed:
            trans_changed.add(node)
            pub_queue.append(node)
        mark_rebuilt(node)

    for d in reach_any:
        if d != module and d in graph.non_module_files:
            mark_trans_changed(d)
        for v in graph.public_meta_importers.get(d, ()):
            mark_trans_changed(v)
        for v in graph.meta_importers.get(d, ()):
            mark_rebuilt(v)

    while pub_queue or all_queue:
        while pub_queue:
            u = pub_queue.popleft()
            for v in graph.exported_importers.get(u, ()):
                mark_trans_changed(v)
            for x in graph.any_importers.get(u, ()):
                mark_rebuilt(x)
        while all_queue:
            u = all_queue.popleft()
            for w in graph.all_importers.get(u, ()):
                mark_rebuilt(w)
    return rebuilt


def transitive_importers(graph: ReverseGraph, module: str) -> int:
    """Count downstream modules rebuilt by Lake 5 when `module`'s public `.olean` changes."""
    return len(rebuilt_importers(graph, module))


def _comparison_base(root: Path, base: str) -> str:
    resolved = subprocess.run(
        ["git", "merge-base", base, "HEAD"],
        cwd=root, text=True, capture_output=True, check=False,
    )
    return resolved.stdout.strip() if resolved.returncode == 0 and resolved.stdout.strip() else base


def _topic_key(mod: str) -> tuple[str, ...]:
    parts = mod.split(".")
    return tuple(parts[:3]) if len(parts) >= 4 else tuple(parts[:2])


def _is_import_only_file(text: str) -> bool:
    """Return True if the non-comment/non-string body has only `module`/`prelude`/`import`."""
    try:
        syntax = masks(text)[1]
    except ValueError:
        return False
    pos = _IMPORT_HEADER_RE.match(syntax).end()
    while match := _IMPORT_LINE_RE.match(syntax, pos):
        pos = match.end()
    return not syntax[pos:].strip()


def modified_library_modules(root: Path, base: str) -> list[str]:
    """Return paths of existing `CslibFrontier/**/*.lean` files modified (not added) vs `base`."""
    cmp_base = _comparison_base(root, base)
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--diff-filter=M", "--name-only", "-z", cmp_base, "--",
         "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    paths = [p for p in diff.stdout.split("\0") if p.endswith(".lean") and (root / p).is_file()]
    return sorted(paths)


def changed_library_modules(root: Path, base: str) -> tuple[str, list[tuple[str, str]]]:
    """Return `(cmp_base, [(status, rel_path), ...])` for added (`A`) and modified (`M`)
    `CslibFrontier/**/*.lean` files vs `base`, including untracked files."""
    cmp_base = _comparison_base(root, base)
    diff = subprocess.run(
        ["git", "diff", "--no-ext-diff", "--no-renames", "--diff-filter=AM", "--name-status", "-z",
         cmp_base, "--", "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    fields = [f for f in diff.stdout.split("\0") if f]
    seen: dict[str, str] = {}
    for status, rel in zip(fields[0::2], fields[1::2]):
        path = root / rel
        if rel.endswith(".lean") and path.is_file() and not path.is_symlink():
            seen[rel] = status
    untracked = subprocess.run(
        ["git", "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    for rel in untracked.stdout.split("\0"):
        path = root / rel
        if rel.endswith(".lean") and rel not in seen and path.is_file() and not path.is_symlink():
            seen[rel] = "A"
    return cmp_base, [(seen[rel], rel) for rel in sorted(seen)]


def _analyze_modified(
    graph: ReverseGraph, modified: list[str], threshold: int,
) -> list[tuple[str, int, int]]:
    hits: list[tuple[str, int, int]] = []
    for rel in modified:
        mod = ".".join(Path(rel).with_suffix("").parts)
        direct = len(graph.any_importers.get(mod, ()))
        if direct == 0:
            continue
        trans = transitive_importers(graph, mod)
        if trans >= threshold:
            hits.append((rel, direct, trans))
    hits.sort(key=lambda row: (-row[2], -row[1], row[0]))
    return hits


def analyze(
    root: Path,
    base: str,
    threshold: int = DEFAULT_THRESHOLD,
    *,
    _modified: list[str] | None = None,
    _graph: tuple[ReverseGraph, int] | None = None,
) -> tuple[list[tuple[str, int, int]], int]:
    """Return `([(rel_path, direct, transitive), ...], total_modules)` meeting `threshold`."""
    modified = modified_library_modules(root, base) if _modified is None else _modified
    if not modified:
        return [], 0
    graph, total = build_reverse_graph(root) if _graph is None else _graph
    return _analyze_modified(graph, modified, threshold), total


def heavy_leaf_public_imports(
    root: Path,
    base: str,
    *,
    min_deps: int = DEFAULT_HEAVY_LEAF_DEPS,
    max_importers: int = HEAVY_LEAF_MAX_IMPORTERS,
    _lib_graphs: tuple[dict[str, set[str]], dict[str, set[str]]] | None = None,
    _changed: tuple[str, list[tuple[str, str]]] | None = None,
) -> list[tuple[str, str, int, int, int]]:
    """Return advisory `(rel, dep, rev_lib, total_fwd, delta)` for added cross-topic heavy-leaf
    `public import`s."""
    if min_deps <= 0:
        return []
    cmp_base, changed = changed_library_modules(root, base) if _changed is None else _changed
    if not changed:
        return []
    if _lib_graphs is None:
        _, _, pub_imports, lib_any_importers = _scan_import_graphs(root)
    else:
        pub_imports, lib_any_importers = _lib_graphs

    closure_cache: dict[str, frozenset[str]] = {}

    def pub_closure(start: str) -> frozenset[str]:
        cached = closure_cache.get(start)
        if cached is not None:
            return cached
        seen: set[str] = {start}
        queue: deque[str] = deque([start])
        while queue:
            u = queue.popleft()
            for v in pub_imports.get(u, ()):
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        res = frozenset(seen)
        closure_cache[start] = res
        return res

    hits: list[tuple[str, str, int, int, int]] = []
    for status, rel in changed:
        mod = ".".join(Path(rel).with_suffix("").parts)
        if len(mod.split(".")) <= 2:
            continue
        text = (root / rel).read_text(encoding="utf-8", errors="replace")
        if _is_import_only_file(text):
            continue
        has_module, cur_imports = scan_local_imports_text(text)
        if not has_module:
            continue
        cur_pub = {
            imp.module
            for imp in cur_imports
            if imp.is_public and imp.module.startswith("CslibFrontier.")
        }
        if not cur_pub:
            continue
        if status == "A":
            base_pub: set[str] = set()
        else:
            prev = subprocess.run(
                ["git", "show", f"{cmp_base}:{rel}"],
                cwd=root, text=True, capture_output=True, check=False,
            )
            if prev.returncode != 0:
                continue
            base_has_module, base_imports = scan_local_imports_text(prev.stdout)
            if base_has_module:
                base_pub = {
                    imp.module
                    for imp in base_imports
                    if imp.is_public and imp.module.startswith("CslibFrontier.")
                }
            else:
                base_pub = {
                    imp.module for imp in base_imports if imp.module.startswith("CslibFrontier.")
                }
        added_pubs = cur_pub - base_pub
        if not added_pubs:
            continue
        mod_topic = _topic_key(mod)
        for dep in sorted(added_pubs):
            if mod_topic == _topic_key(dep):
                continue
            rev_lib = len(lib_any_importers.get(dep, ()))
            if rev_lib > max_importers:
                continue
            fwd_dep = pub_closure(dep)
            other_fwd: set[str] = set()
            for other in cur_pub:
                if other != dep:
                    other_fwd.update(pub_closure(other))
            delta = len(fwd_dep - other_fwd)
            if delta >= min_deps:
                hits.append((rel, dep, rev_lib, len(fwd_dep), delta))
    hits.sort(key=lambda row: (-row[4], -row[3], row[0], row[1]))
    return hits


def format_markdown(hits: list[tuple[str, int, int]], total: int, threshold: int) -> str:
    lines = [
        "### High-fan-in module impact (advisory)",
        "",
        f"This change modifies {len(hits)} module(s) with at least **{threshold}** transitive "
        f"importers rebuilt by Lake 5 on a public `.olean` change (out of {total:,} "
        "`CslibFrontier` / `CslibFrontierTests` modules, respecting `module` private-import "
        "cutoff, `[public] meta import`, `import all`, and non-`module` traces). Any public "
        "interface edit forces Lake to rebuild those dependents across concurrent PRs, merge "
        "groups, and contributor worktrees.",
        "",
        "| Module | Direct importers | Transitive importers | Share |",
        "| --- | ---: | ---: | ---: |",
    ]
    for rel, direct, trans in hits:
        share = f"{(100.0 * trans / total):.1f}%" if total else "0.0%"
        lines.append(f"| `{rel}` | {direct:,} | {trans:,} | {share} |")
    lines += [
        "",
        "If this only adds standalone helper lemmas, consider placing them in a smaller topic "
        "module instead of appending to a hub (see `AGENTS.md`, *Placement and reuse*). "
        "Necessary hub edits should stay sequenced in the merge queue.",
    ]
    return "\n".join(lines) + "\n"


def format_heavy_leaf_markdown(
    hits: list[tuple[str, str, int, int, int]], min_deps: int, max_importers: int,
) -> str:
    lines = [
        "### Cross-topic heavy-leaf public imports (advisory)",
        "",
        f"This change adds {len(hits)} cross-topic `public import`(s) of low-fan-in library "
        f"module(s) (≤ {max_importers} library importer(s)) pulling in at least **{min_deps}** "
        "incremental transitive public `CslibFrontier` dependencies.",
        "",
        "| Module | Added `public import` | Library importers | Transitive public deps | Incremental deps |",
        "| --- | --- | ---: | ---: | ---: |",
    ]
    for rel, dep, rev_lib, total_fwd, delta in hits:
        lines.append(f"| `{rel}` | `{dep}` | {rev_lib:,} | {total_fwd:,} | +{delta:,} |")
    lines += [
        "",
        "Consider demoting the import to a plain private `import` or extracting shared "
        "definitions into a smaller module.",
    ]
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="origin/main",
                        help="comparison revision (default: origin/main)")
    parser.add_argument("--threshold", type=int, default=DEFAULT_THRESHOLD,
                        help=f"minimum transitive importer count to report (default: {DEFAULT_THRESHOLD})")
    parser.add_argument(
        "--heavy-leaf-deps",
        type=int,
        default=DEFAULT_HEAVY_LEAF_DEPS,
        help=(
            "minimum incremental transitive public library deps for cross-topic heavy-leaf "
            f"public imports; 0 disables (default: {DEFAULT_HEAVY_LEAF_DEPS})"
        ),
    )
    parser.add_argument(
        "--heavy-leaf-max-importers",
        type=int,
        default=HEAVY_LEAF_MAX_IMPORTERS,
        help=(
            "maximum direct library importers for a module to count as a heavy leaf "
            f"(default: {HEAVY_LEAF_MAX_IMPORTERS})"
        ),
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root")
    parser.add_argument("--github", action="store_true",
                        help="emit GitHub Actions notice annotations and step summary")
    args = parser.parse_args(argv)
    try:
        if args.heavy_leaf_deps > 0:
            cmp_base, changed = changed_library_modules(args.root, args.base)
            modified = [rel for status, rel in changed if status == "M"]
        else:
            cmp_base, changed = "", []
            modified = modified_library_modules(args.root, args.base)
        if modified or changed:
            graph, total, pub_imports, lib_any_importers = _scan_import_graphs(args.root)
            hits, total = analyze(
                args.root,
                args.base,
                threshold=args.threshold,
                _modified=modified,
                _graph=(graph, total),
            )
            heavy_hits = (
                heavy_leaf_public_imports(
                    args.root,
                    args.base,
                    min_deps=args.heavy_leaf_deps,
                    max_importers=args.heavy_leaf_max_importers,
                    _lib_graphs=(pub_imports, lib_any_importers),
                    _changed=(cmp_base, changed),
                )
                if args.heavy_leaf_deps > 0
                else []
            )
        else:
            hits, total, heavy_hits = [], 0, []
    except (subprocess.SubprocessError, OSError) as error:
        print(f"Hub-impact check skipped: {error}")
        return 0
    if not hits and not heavy_hits:
        print(f"No modified library modules exceed {args.threshold} transitive importers.")
        return 0
    for rel, direct, trans in hits:
        share = f"{(100.0 * trans / total):.1f}%" if total else "0.0%"
        msg = (f"{rel} has {trans:,} transitive importers ({share} of {total:,} modules; "
               f"{direct:,} direct). Consider placing new helper lemmas in a small topic module "
               "instead of appending to a hub.")
        print(f"hub-impact: {msg}")
        if args.github:
            severity = "warning" if trans >= HIGH_THRESHOLD else "notice"
            print(f"::{severity} file={rel},title=High-fan-in module edited::{msg}")
    for rel, dep, rev_lib, total_fwd, delta in heavy_hits:
        msg = (
            f"{rel} adds cross-topic `public import {dep}` ({rev_lib:,} library importer(s); "
            f"{total_fwd:,} transitive public library deps, +{delta:,} incremental). Consider "
            "demoting to plain `import` or extracting shared definitions to a smaller module."
        )
        print(f"heavy-leaf-import: {msg}")
        if args.github:
            print(f"::notice file={rel},title=Cross-topic heavy-leaf public import::{msg}")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if args.github and summary:
        with Path(summary).open("a", encoding="utf-8") as handle:
            if hits:
                handle.write("\n" + format_markdown(hits, total, args.threshold))
            if heavy_hits:
                handle.write(
                    "\n"
                    + format_heavy_leaf_markdown(
                        heavy_hits, args.heavy_leaf_deps, args.heavy_leaf_max_importers
                    )
                )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
