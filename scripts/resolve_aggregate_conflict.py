#!/usr/bin/env python3
"""Git merge driver for the `mk_all` import aggregates: merge their import lines as sets.

`lake exe mk_all` writes each aggregate (`CslibFrontier.lean`, `CslibFrontierResults.lean`) as a fixed
header followed by one import line per module, in hash order (`aggregate_order.import_key`). Two
branches that add modules between the same neighbours conflict as text, and `merge=union` keeps
imports that one side deleted and can misorder the added ones. This driver merges the import lines
three ways keyed by module name: it keeps every module that either side added and drops every module
of the base that either side deleted without conflict, refusing duplicate modules in any side,
conflicting modifiers (`import M` vs `public import M`), and edit-vs-delete conflicts, then writes
the header and the lines in that order. The header (the lines before the first import) must be the
same in all three versions and every later line an import (`import M` or `public import M`).
Otherwise the driver falls back to `git merge-file`'s text merge, returning zero when that merge
is clean and nonzero when it leaves conflicts or fails.

`.gitattributes` names the driver `leanagg` for the aggregates; enable it once per clone with

    git config merge.leanagg.driver "python3 scripts/resolve_aggregate_conflict.py %O %A %B"

Where it is not configured (on GitHub, or in another clone), git uses its ordinary text merge.
The driver sees only the aggregate, not the merged tree: when a merge also moves modules,
regenerate the aggregates with `lake exe mk_all`. CI's `lake exe mk_all --check` rejects anything
else.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

try:
    from .aggregate_order import import_key
except ImportError:
    _SCRIPTS_DIR = str(pathlib.Path(__file__).resolve().parent)
    if _SCRIPTS_DIR not in sys.path:
        sys.path.insert(0, _SCRIPTS_DIR)
    from aggregate_order import import_key

IMPORT = re.compile(r"(?:public )?import (\S+)")


class Refusal(Exception):
    """The set merge does not apply; a person resolves the conflict."""


def split(text: str, side: str) -> tuple[list[str], list[str]]:
    """The header lines before the first import, and the import lines, of one version."""
    if text and not text.endswith("\n"):
        raise Refusal(f"the {side} version does not end with a newline")
    lines = text.split("\n")[:-1]
    start = next((i for i, line in enumerate(lines) if IMPORT.fullmatch(line)), len(lines))
    for line in lines[start:]:
        if not IMPORT.fullmatch(line):
            raise Refusal(f"the {side} version has a line after its imports that is not an "
                          f"import: {line!r}")
    return lines[:start], lines[start:]


def _index_imports(lines: list[str], side: str) -> dict[str, str]:
    """Map each imported module name to its import line, refusing duplicate modules."""
    indexed: dict[str, str] = {}
    for line in lines:
        module = IMPORT.fullmatch(line).group(1)
        if module in indexed:
            raise Refusal(f"the {side} version imports `{module}` more than once")
        indexed[module] = line
    return indexed


def merge_aggregate(base: str, ours: str, theirs: str) -> str:
    """Merge three versions of an aggregate, or raise `Refusal`."""
    (header, base_lines), (ours_header, ours_lines), (theirs_header, theirs_lines) = (
        split(text, side) for text, side in ((base, "base"), (ours, "ours"), (theirs, "theirs")))
    if not header == ours_header == theirs_header:
        raise Refusal("the headers before the imports differ")
    base_map = _index_imports(base_lines, "base")
    ours_map = _index_imports(ours_lines, "ours")
    theirs_map = _index_imports(theirs_lines, "theirs")
    merged: list[tuple[str, str]] = []
    for module in base_map.keys() | ours_map.keys() | theirs_map.keys():
        b, o, t = base_map.get(module), ours_map.get(module), theirs_map.get(module)
        if o == t or t == b:
            chosen = o
        elif o == b:
            chosen = t
        elif b is None:
            raise Refusal(f"both sides added `{module}` differently")
        elif o is None or t is None:
            raise Refusal(f"one side deleted `{module}` and the other changed it")
        else:
            raise Refusal(f"both sides changed `{module}` differently")
        if chosen is not None:
            merged.append((module, chosen))
    merged.sort(key=lambda item: import_key(item[0]))
    lines = [line for _, line in merged]
    return "".join(f"{line}\n" for line in header + lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("base", help="the merge base's version (%%O)")
    parser.add_argument("ours", help="our version, which receives the result (%%A)")
    parser.add_argument("theirs", help="their version (%%B)")
    args = parser.parse_args(argv)
    try:
        texts = [pathlib.Path(p).read_bytes().decode("utf-8")
                 for p in (args.base, args.ours, args.theirs)]
        merged = merge_aggregate(*texts).encode("utf-8")
        ours = pathlib.Path(args.ours).resolve()
        fd, tmp = tempfile.mkstemp(dir=ours.parent, prefix=f".{ours.name}.")
        try:
            with os.fdopen(fd, "wb") as out:
                out.write(merged)
            os.replace(tmp, ours)
        except BaseException:
            pathlib.Path(tmp).unlink(missing_ok=True)
            raise
        return 0
    except Exception as err:  # noqa: BLE001 - every failure falls back to a text merge
        print(f"resolve_aggregate_conflict: {err}; falling back to a text merge",
              file=sys.stderr)
    try:
        status = subprocess.run(
            ["git", "merge-file", "-L", "ours", "-L", "base", "-L", "theirs",
             "--", args.ours, args.base, args.theirs],
            timeout=60,
        ).returncode
    except subprocess.TimeoutExpired:
        print("resolve_aggregate_conflict: git merge-file timed out", file=sys.stderr)
        return 1
    return 0 if status == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
