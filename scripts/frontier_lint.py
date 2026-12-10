#!/usr/bin/env python3
"""Thin CLI wrapper around compiled Lean-native `.lake/build/bin/frontier_lint`.

Usage:
  python3 scripts/frontier_lint.py tactics [--base REF] [--github] [--all | --report]
      [--limit N] [--summary-file PATH] [--lib-dir PATH] [--root PATH]

Computes added/modified line spans under `CslibFrontier/` via `git diff -U0`, sends
`module\\tline1-line2,...` on stdin to the compiled `frontier_lint` binary (falling back to
`lake exe frontier_lint`), and renders Markdown summaries and GitHub `::notice` annotations.
Advisory (`tactics`) always exits 0.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_changed_files as ccf  # noqa: E402
from parallel_defs import module_of  # noqa: E402
from proof_lengths import escape_github  # noqa: E402

TACTICS_TITLE = "Tactic adoption and hygiene notice"
DEFAULT_LIMIT = 20
_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
_GIT_C_ESCAPES = {
    "a": 7, "b": 8, "t": 9, "n": 10, "v": 11, "f": 12, "r": 13, '"': 34, "\\": 92,
}


@dataclass(frozen=True)
class Finding:
    rule: str
    path: str
    line: int
    message: str


def _parse_diff_dst_path(raw: str) -> str | None:
    """Parse the destination path after `+++ ` in a `--dst-prefix=b/` diff header."""
    raw = raw.removesuffix("\r")
    if raw.startswith('"'):
        buf = bytearray()
        i, n = 1, len(raw)
        while i < n:
            ch = raw[i]
            if ch == '"':
                break
            if ch == "\\" and i + 1 < n:
                nxt = raw[i + 1]
                if nxt in _GIT_C_ESCAPES:
                    buf.append(_GIT_C_ESCAPES[nxt])
                    i += 2
                    continue
                if i + 3 < n and all(c in "01234567" for c in raw[i + 1 : i + 4]):
                    buf.append(int(raw[i + 1 : i + 4], 8))
                    i += 4
                    continue
            buf.extend(ch.encode("utf-8"))
            i += 1
        path = buf.decode("utf-8", errors="surrogateescape")
    else:
        path = raw.split("\t", 1)[0]
    if path == "/dev/null":
        return None
    return path[2:] if path.startswith("b/") else path


def parse_added_diff(diff: str) -> dict[str, list[tuple[int, int]]]:
    """Parse `git diff -U0 --src-prefix=a/ --dst-prefix=b/` into added/modified 1-based spans."""
    by_file: dict[str, list[tuple[int, int]]] = {}
    current: str | None = None
    in_header = False
    for line in diff.split("\n"):
        if line.startswith("diff --git "):
            current = None
            in_header = True
            continue
        if in_header:
            if line.startswith("+++ "):
                raw_dst = line[4:].removesuffix("\r")
                current = _parse_diff_dst_path(raw_dst)
                in_header = False
            elif line.startswith("@@ "):
                in_header = False
            continue
        if current is not None and line.startswith("@@ "):
            m = _HUNK_RE.match(line)
            if m:
                start = int(m.group(1))
                count = 1 if m.group(2) is None else int(m.group(2))
                if count > 0:
                    by_file.setdefault(current, []).append((start, start + count - 1))
    return by_file


def changed_tactic_ranges(root: Path, base_ref: str) -> tuple[dict[str, list[tuple[int, int]] | None], bool]:
    """Return `({rel_path: spans_or_None}, had_changed_files)` for `CslibFrontier/**/*.lean`."""
    added, modified = ccf.changed_files(root, base_ref)
    added_lean = {p for p in added if p.startswith("CslibFrontier/") and p.endswith(".lean")}
    mod_lean = [
        p for p in modified
        if p.startswith("CslibFrontier/") and p.endswith(".lean") and p not in added_lean
    ]
    had_changed = bool(added_lean or mod_lean)
    out: dict[str, list[tuple[int, int]] | None] = {p: None for p in sorted(added_lean)}
    if mod_lean:
        base = ccf.comparison_base(root, base_ref)
        diff = ccf.git(
            root, "-c", "core.quotePath=false", "diff",
            "--no-ext-diff", "--no-renames", "--no-color",
            "--src-prefix=a/", "--dst-prefix=b/", "--diff-filter=MT", "-U0",
            base, "--", *mod_lean,
        )
        if diff.returncode:
            raise RuntimeError(f"git diff failed: {diff.stderr.strip()}")
        parsed = parse_added_diff(diff.stdout)
        for p in sorted(mod_lean):
            spans = parsed.get(p)
            if spans:
                out[p] = spans
    return out, had_changed


def format_stdin(ranges: dict[str, list[tuple[int, int]] | None]) -> str:
    lines: list[str] = []
    for rel, spans in sorted(ranges.items()):
        mod = module_of(rel)
        if spans is None:
            lines.append(f"{mod}\t*")
        else:
            spec = ",".join(f"{a}-{b}" for a, b in spans)
            lines.append(f"{mod}\t{spec}")
    return "\n".join(lines) + ("\n" if lines else "")


def format_markdown(
    findings: list[Finding],
    files_scanned: int,
    limit: int,
    *,
    report_mode: bool = False,
    incomplete: list[str] = (),
) -> str:
    head = f"### {TACTICS_TITLE} (advisory)\n\n"
    lines: list[str] = []
    if not findings:
        if files_scanned == 0 and incomplete:
            lines.append(head + "No `CslibFrontier/` files were completely scanned.\n")
        else:
            lines.append(
                head + f"No tactic-adoption or hygiene findings across {files_scanned} file(s) scanned.\n"
            )
    else:
        counts = Counter(f.rule for f in findings)
        summary_parts = [f"`{r}`: {n}" for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
        shown = findings[:limit] if limit > 0 else []
        more = f" Showing first {limit}." if 0 < limit < len(findings) else ""
        lines.append(
            head + f"{len(findings)} advisory finding(s) across {files_scanned} file(s) scanned "
            + f"({', '.join(summary_parts)}).{more}\n"
        )
        if report_mode:
            lines += ["| Rule | Count |", "|---|---|"]
            for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
                lines.append(f"| `{r}` | {n} |")
            lines.append("")
        for f in shown:
            lines.append(f"- `{f.rule}` ({f.path}:{f.line}): {f.message}")
    if incomplete:
        lines += ["", f"**Incomplete coverage ({len(incomplete)} file(s) not fully scanned):**"]
        for msg in (incomplete[:limit] if limit > 0 else incomplete):
            lines.append(f"- {msg}")
    return "\n".join(lines).rstrip("\n") + "\n"


def format_annotations(findings: list[Finding], limit: int, *, incomplete: list[str] = ()) -> list[str]:
    if limit <= 0:
        return []
    out = [
        f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
        f"title={escape_github(f'Tactic adoption ({f.rule})', prop=True)}::"
        f"{escape_github(f.message)}"
        for f in findings[:limit]
    ]
    for msg in incomplete[:limit]:
        out.append(
            f"::warning title={escape_github('Tactic adoption (incomplete coverage)', prop=True)}::"
            f"{escape_github(msg)}"
        )
    return out


def publish(report: str, *, github: bool, summary_paths: list[Path]) -> None:
    print(report, end="")
    seen: set[Path] = set()
    targets = list(summary_paths)
    if github and os.environ.get("GITHUB_STEP_SUMMARY"):
        targets.append(Path(os.environ["GITHUB_STEP_SUMMARY"]))
    for path in targets:
        resolved = path.resolve()
        if resolved in seen:
            continue
        seen.add(resolved)
        prefix = "\n" if path.is_file() and path.stat().st_size > 0 else ""
        with path.open("a", encoding="utf-8") as fh:
            fh.write(prefix + report)


def resolve_binary(root: Path) -> list[str]:
    for base in (root, ROOT):
        binary = base / ".lake/build/bin/frontier_lint"
        if binary.is_file() and os.access(binary, os.X_OK):
            return [str(binary)]
    return ["lake", "exe", "frontier_lint"]


def run_binary(
    root: Path, subcmd: str, lib_dir: Path, *, scan_all: bool, stdin_text: str
) -> list[dict]:
    cmd = [*resolve_binary(root), subcmd, "--lib-dir", str(lib_dir), "--src-dir", str(root)]
    if scan_all:
        cmd.append("--all")
    run_cwd = root if (root / "lean-toolchain").is_file() else ROOT
    proc = subprocess.run(cmd, cwd=run_cwd, input=stdin_text, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"frontier_lint {subcmd} failed (exit {proc.returncode}): {proc.stderr.strip()[-1000:]}")
    return [json.loads(line) for line in proc.stdout.splitlines() if line.startswith("{")]


def run_tactics(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir or (root / ".lake/build/lib/lean")).resolve()
    summary_paths = [args.summary_file] if args.summary_file is not None else []
    scan_all = args.all or args.report
    if not scan_all:
        ranges, had_changed = changed_tactic_ranges(root, args.base)
        if not ranges:
            msg = (
                f"### {TACTICS_TITLE} (advisory)\n\n"
                + ("No added or modified lines in `CslibFrontier/` to scan.\n"
                   if had_changed else "No `CslibFrontier/` file added or modified.\n")
            )
            publish(msg, github=args.github, summary_paths=summary_paths)
            return 0
        stdin_text = format_stdin(ranges)
    else:
        stdin_text = ""

    if not lib_dir.is_dir():
        msg = f"### {TACTICS_TITLE} (advisory)\n\n{TACTICS_TITLE} skipped: no build outputs in `{lib_dir}`; run `lake build` first.\n"
        publish(msg, github=args.github, summary_paths=summary_paths)
        return 0

    rows = run_binary(root, "tactics", lib_dir, scan_all=scan_all, stdin_text=stdin_text)
    stats = next((r for r in rows if r.get("summary")), None)
    if stats is None:
        raise RuntimeError("frontier_lint returned no summary row")
    findings = [
        Finding(r["rule"], r["path"], int(r["line"]), r["message"])
        for r in rows if "rule" in r
    ]
    findings.sort(key=lambda f: (f.path, f.line, f.rule))
    incomplete = [f"{m}: missing `.olean` output" for m in stats.get("missing", [])] + list(
        stats.get("incomplete", [])
    )
    report = format_markdown(
        findings, int(stats.get("scanned", 0)), args.limit,
        report_mode=args.report, incomplete=incomplete,
    )
    publish(report, github=args.github, summary_paths=summary_paths)
    if args.github:
        for ann in format_annotations(findings, args.limit, incomplete=incomplete):
            print(ann)
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="subcommand", required=True)
    tac = sub.add_parser("tactics", help="run Lean-native tactic-adoption and proof-hygiene checks")
    tac.add_argument("--base", default="origin/main", help="comparison ref (default origin/main)")
    tac.add_argument("--all", action="store_true", help="scan every built module under CslibFrontier/")
    tac.add_argument("--report", action="store_true", help="scan all modules with per-rule summary table")
    tac.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help=f"max listed findings (default {DEFAULT_LIMIT})")
    tac.add_argument("--github", action="store_true", help="write $GITHUB_STEP_SUMMARY and ::notice annotations")
    tac.add_argument("--summary-file", type=Path, default=None, help="append Markdown report to PATH")
    tac.add_argument("--lib-dir", type=Path, default=None, help="compiled .olean/.ilean directory")
    tac.add_argument("--root", type=Path, default=ROOT, help="repository checkout root")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    summary_file = getattr(args, "summary_file", None)
    summary_paths = [summary_file] if summary_file is not None else []
    try:
        if args.subcommand == "tactics":
            return run_tactics(args)
    except (Exception, SystemExit) as error:  # advisory: never fail the caller
        if isinstance(error, SystemExit) and error.code == 0:
            return 0
        msg = f"### {TACTICS_TITLE} (advisory)\n\n{TACTICS_TITLE} skipped: the tool failed ({error}).\n"
        publish(msg, github=getattr(args, "github", False), summary_paths=summary_paths)
        return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
