#!/usr/bin/env python3
"""Verify that `manual/tactics-registry.md` stays synchronized with `CslibFrontier/`.

Usage: python3 scripts/check_tactic_registry.py [--check | --report] [--root DIR] [--registry FILE]

Checks three invariants (stdlib only, no Lean installation or build outputs):

1. Every top-level `CslibFrontier/Tactic/*.lean` module is listed in `manual/tactics-registry.md`
   (either in a user-facing tactic table or in the explicit `Internal tactic helpers` table).
2. Every module listed in `manual/tactics-registry.md` exists on disk under `CslibFrontier/`
   (converting `CslibFrontier.Foo.Bar` or `Foo.Bar` to `CslibFrontier/Foo/Bar.lean`), matches its
   Markdown link target when linked, and appears at most once across the registry.
3. Every non-`local`, non-`private` domain tactic or command module outside `CslibFrontier/Tactic/`
   (declaring `syntax`, `macro`, or `elab` of category `tactic` or `command`, such as `wram_exec`,
   `enc_structure`, `word_enc_structure`, `tm_step`, `cp_step`, `growth_poly`, `bigO`, `ram_keep`,
   or `framed_triple`) is listed, apart from the small documented `SCOPED_MODULE_HELPERS` set of
   algorithm-internal scoped macros.

`--check` (the default) exits 0 when the registry is clean and 1 on any missing, stale, duplicate,
or malformed entry. `--report` prints a full inventory summary (and any issues) and always exits 0.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from proof_lengths import masks  # noqa: E402

DEFAULT_REGISTRY_REL = "manual/tactics-registry.md"
MODULE_PREFIX = "CslibFrontier."
INTERNAL_SECTION_RE = re.compile(r"^internal\s+tactic\s+helpers\b", re.I)

# Algorithm-internal scoped helper macros outside `CslibFrontier/Tactic/` that are intentionally
# kept out of the general-purpose registry (each entry is still checked for staleness).
SCOPED_MODULE_HELPERS: frozenset[str] = frozenset({
    "CslibFrontier.Algorithms.WordRAM.DFS.CSR",
    "CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Internal",
})

_FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
_HEADING_RE = re.compile(r"^\s*#{1,6}\s+(.+?)\s*#*\s*$")
_MD_LINK_RE = re.compile(r"^\[([^\]]+)\]\(([^)\s]+)\)$")
_MODULE_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
_TABLE_SEP_CELL_RE = re.compile(r"^:?-{3,}:?$")

_DECL_START_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:public|scoped|local|private|meta|nonrec)\s+)*)"
    r"(?P<kw>syntax|macro|elab)\b"
)
_CATEGORY_RE = re.compile(r":\s*(?:tactic|command)\b")


@dataclass(frozen=True)
class RegistryEntry:
    """One module row parsed from a Markdown table in `manual/tactics-registry.md`."""

    module: str
    raw_module: str
    link_target: str | None
    line: int
    section: str
    is_internal: bool


@dataclass(frozen=True)
class RegistryReport:
    """Structured result of checking `manual/tactics-registry.md` against `CslibFrontier/`."""

    entries: tuple[RegistryEntry, ...]
    top_level_tactics: frozenset[str]
    domain_tactics: frozenset[str]
    scoped_helpers: frozenset[str]
    errors: tuple[str, ...]

    @property
    def ok(self) -> bool:
        return not self.errors


def normalize_module(raw: str) -> str:
    """Normalize `Foo.Bar` or `CslibFrontier.Foo.Bar` to a full `CslibFrontier.*` module name."""
    cleaned = raw.strip().strip("`").strip()
    if cleaned.startswith(MODULE_PREFIX):
        return cleaned
    return MODULE_PREFIX + cleaned


def module_to_relpath(module: str) -> str:
    """Convert `CslibFrontier.Foo.Bar` (or `Foo.Bar`) to `CslibFrontier/Foo/Bar.lean`."""
    full = normalize_module(module)
    return full.replace(".", "/") + ".lean"


def relpath_to_module(relpath: str) -> str:
    """Convert `CslibFrontier/Foo/Bar.lean` to `CslibFrontier.Foo.Bar`."""
    return relpath.removesuffix(".lean").replace("/", ".")


def _split_table_row(line: str) -> list[str]:
    """Split a Markdown pipe table row into stripped cell contents, respecting code spans."""
    stripped = line.strip()
    if stripped.startswith("|"):
        stripped = stripped[1:]
    if stripped.endswith("|"):
        stripped = stripped[:-1]
    cells: list[str] = []
    cur: list[str] = []
    in_code = False
    i = 0
    while i < len(stripped):
        ch = stripped[i]
        if ch == "`":
            in_code = not in_code
            cur.append(ch)
        elif ch == "\\" and not in_code and i + 1 < len(stripped) and stripped[i + 1] == "|":
            cur.append("|")
            i += 1
        elif ch == "|" and not in_code:
            cells.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def _is_separator_row(cells: list[str]) -> bool:
    return bool(cells) and all(_TABLE_SEP_CELL_RE.fullmatch(c.replace(" ", "")) for c in cells)


def parse_registry(text: str) -> tuple[list[RegistryEntry], list[str]]:
    """Parse all Markdown tables with a `Module` column from `text`."""
    entries: list[RegistryEntry] = []
    errors: list[str] = []
    lines = text.splitlines()
    fence: str | None = None
    section = ""
    i = 0
    while i < len(lines):
        line = lines[i]
        lineno = i + 1
        fmatch = _FENCE_RE.match(line)
        if fence is not None:
            if fmatch and fmatch.group(1)[0] == fence[0] and len(fmatch.group(1)) >= len(fence):
                fence = None
            i += 1
            continue
        if fmatch:
            fence = fmatch.group(1)
            i += 1
            continue
        hmatch = _HEADING_RE.match(line)
        if hmatch:
            section = hmatch.group(1).strip()
            i += 1
            continue
        if line.lstrip().startswith("|") and i + 1 < len(lines) and lines[i + 1].lstrip().startswith("|"):
            header = _split_table_row(line)
            sep = _split_table_row(lines[i + 1])
            if len(header) == len(sep) and _is_separator_row(sep):
                mod_col = next((idx for idx, col in enumerate(header) if col.lower() == "module"), None)
                i += 2
                is_internal = bool(INTERNAL_SECTION_RE.match(section))
                while i < len(lines) and lines[i].lstrip().startswith("|"):
                    row_line = i + 1
                    cells = _split_table_row(lines[i])
                    if mod_col is not None:
                        if mod_col >= len(cells) or not cells[mod_col]:
                            errors.append(
                                f"line {row_line}: missing Module cell in section `{section}`"
                            )
                        else:
                            cell = cells[mod_col]
                            link_match = _MD_LINK_RE.fullmatch(cell)
                            if link_match:
                                raw_mod = link_match.group(1).strip().strip("`").strip()
                                link_target: str | None = link_match.group(2).strip()
                            else:
                                raw_mod = cell.strip().strip("`").strip()
                                link_target = None
                            if not _MODULE_NAME_RE.fullmatch(raw_mod):
                                errors.append(
                                    f"line {row_line}: malformed Module entry `{cell}`"
                                )
                            else:
                                entries.append(
                                    RegistryEntry(
                                        module=normalize_module(raw_mod),
                                        raw_module=raw_mod,
                                        link_target=link_target,
                                        line=row_line,
                                        section=section,
                                        is_internal=is_internal,
                                    )
                                )
                    i += 1
                continue
        i += 1
    return entries, errors


def _head_before_body(kw: str, chunk: str) -> str:
    """Return the syntax/macro/elab header before any top-level `=>` body separator."""
    if kw == "syntax":
        return chunk
    depth = 0
    for idx in range(len(chunk) - 1):
        ch = chunk[idx]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and chunk[idx : idx + 2] == "=>":
            return chunk[:idx]
    return chunk


def defines_public_tactic_or_command(text: str) -> bool:
    """Whether Lean source `text` defines a non-`local`, non-`private` tactic or command."""
    if not (("tactic" in text or "command" in text) and any(k in text for k in ("syntax", "macro", "elab"))):
        return False
    try:
        _, masked = masks(text)
    except ValueError:
        masked = text
    lines = masked.splitlines()
    for idx, line in enumerate(lines):
        match = _DECL_START_RE.match(line)
        if not match:
            continue
        mods = set(match.group("mods").split())
        if "local" in mods or "private" in mods:
            continue
        kw = match.group("kw")
        chunk = line
        for nxt_idx in range(idx + 1, min(len(lines), idx + 12)):
            nxt = lines[nxt_idx]
            if not nxt.strip() or not nxt[0].isspace():
                break
            chunk += " " + nxt.strip()
        if _CATEGORY_RE.search(_head_before_body(kw, chunk)):
            return True
    return False


def discover_top_level_tactic_modules(root: Path) -> set[str]:
    """Return all top-level `CslibFrontier/Tactic/*.lean` module names under `root`."""
    tactic_dir = root / "CslibFrontier" / "Tactic"
    if not tactic_dir.is_dir():
        return set()
    return {
        f"CslibFrontier.Tactic.{path.stem}"
        for path in sorted(tactic_dir.glob("*.lean"))
        if path.is_file()
    }


def discover_domain_tactic_modules(root: Path) -> set[str]:
    """Return non-`local`, non-`private` tactic/command modules outside `CslibFrontier/Tactic/`."""
    base = root / "CslibFrontier"
    if not base.is_dir():
        return set()
    found: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(base):
        rel_dir = Path(dirpath).relative_to(root).as_posix()
        if rel_dir == "CslibFrontier/Tactic" or rel_dir.startswith("CslibFrontier/Tactic/"):
            dirnames[:] = []
            continue
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for fn in sorted(filenames):
            if not fn.endswith(".lean"):
                continue
            path = Path(dirpath) / fn
            text = path.read_text(encoding="utf-8", errors="replace")
            if defines_public_tactic_or_command(text):
                found.add(relpath_to_module(path.relative_to(root).as_posix()))
    return found


def check_registry(
    root: Path = ROOT,
    registry_path: Path | None = None,
    *,
    scoped_helpers: frozenset[str] | None = None,
) -> RegistryReport:
    """Validate `manual/tactics-registry.md` against the `CslibFrontier/` source tree."""
    root = root.resolve()
    reg_path = (registry_path or (root / DEFAULT_REGISTRY_REL)).resolve()
    if scoped_helpers is None:
        scoped_helpers = SCOPED_MODULE_HELPERS if root == ROOT.resolve() else frozenset()

    top_level = discover_top_level_tactic_modules(root)
    domain_all = discover_domain_tactic_modules(root)
    errors: list[str] = []

    if not reg_path.is_file():
        errors.append(f"missing tactics registry file: {reg_path}")
        return RegistryReport(
            entries=(),
            top_level_tactics=frozenset(top_level),
            domain_tactics=frozenset(domain_all),
            scoped_helpers=scoped_helpers,
            errors=tuple(errors),
        )

    entries, parse_errors = parse_registry(reg_path.read_text(encoding="utf-8"))
    errors.extend(parse_errors)

    seen: dict[str, int] = {}
    registered: set[str] = set()
    for entry in entries:
        if entry.module in seen:
            errors.append(
                f"line {entry.line}: duplicate module `{entry.module}` "
                f"(first listed at line {seen[entry.module]})"
            )
        else:
            seen[entry.module] = entry.line
            registered.add(entry.module)

        expected_rel = module_to_relpath(entry.module)
        expected_file = root / expected_rel
        if not expected_file.is_file():
            errors.append(
                f"line {entry.line}: module `{entry.module}` does not exist on disk "
                f"(expected `{expected_rel}`)"
            )
        if entry.link_target is not None:
            link_path = entry.link_target.split("#", 1)[0]
            resolved_link = (reg_path.parent / link_path).resolve()
            if resolved_link != expected_file.resolve():
                errors.append(
                    f"line {entry.line}: link `{entry.link_target}` for `{entry.module}` "
                    f"does not point to `{expected_rel}`"
                )

    for mod in sorted(top_level - registered):
        errors.append(
            f"unregistered top-level tactic module `{mod}` "
            f"(`{module_to_relpath(mod)}` is missing from `{DEFAULT_REGISTRY_REL}`)"
        )

    required_domain = domain_all - scoped_helpers
    for mod in sorted(required_domain - registered):
        errors.append(
            f"unregistered domain tactic/command module `{mod}` "
            f"(`{module_to_relpath(mod)}` defines a non-local tactic/command and is missing from "
            f"`{DEFAULT_REGISTRY_REL}`)"
        )

    for mod in sorted(scoped_helpers - domain_all):
        errors.append(
            f"stale SCOPED_MODULE_HELPERS entry `{mod}` "
            "(no longer defines a non-local tactic/command outside `CslibFrontier/Tactic/`)"
        )
    for mod in sorted(scoped_helpers & registered):
        errors.append(
            f"redundant SCOPED_MODULE_HELPERS entry `{mod}` "
            "(already registered in `manual/tactics-registry.md`; remove from SCOPED_MODULE_HELPERS)"
        )

    return RegistryReport(
        entries=tuple(entries),
        top_level_tactics=frozenset(top_level),
        domain_tactics=frozenset(domain_all),
        scoped_helpers=scoped_helpers,
        errors=tuple(errors),
    )


def format_report(report: RegistryReport) -> str:
    """Format a human-readable summary of the registry check."""
    internal = [e for e in report.entries if e.is_internal]
    user_facing = [e for e in report.entries if not e.is_internal]
    lines = [
        f"Tactics registry: {len(report.entries)} registered module(s) "
        f"({len(user_facing)} user-facing, {len(internal)} internal helpers); "
        f"{len(report.top_level_tactics)} top-level `CslibFrontier/Tactic/*.lean` module(s); "
        f"{len(report.domain_tactics)} domain tactic/command module(s) "
        f"({len(report.scoped_helpers)} allowlisted scoped helper(s))."
    ]
    if report.errors:
        lines.append(f"\nFound {len(report.errors)} issue(s):")
        for err in report.errors:
            lines.append(f"  - {err}")
    return "\n".join(lines)


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="validate the registry and exit 1 on any issue (default)",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="print a full registry summary and always exit 0",
    )
    parser.add_argument("--root", type=Path, default=root, help="repository root")
    parser.add_argument(
        "--registry",
        type=Path,
        default=None,
        help=f"path to tactics registry Markdown file (default: <root>/{DEFAULT_REGISTRY_REL})",
    )
    args = parser.parse_args(argv)
    report = check_registry(args.root, args.registry)
    if args.report:
        print(format_report(report))
        return 0
    if report.errors:
        for err in report.errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    print(format_report(report))
    return 0


if __name__ == "__main__":
    sys.exit(main())
