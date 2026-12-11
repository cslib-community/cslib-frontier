#!/usr/bin/env python3
"""Thin CLI wrapper around compiled Lean-native `.lake/build/bin/frontier_lint`.

Usage:
  python3 scripts/frontier_lint.py tactics [--base REF] [--github] [--all | --report]
      [--limit N] [--summary-file PATH] [--lib-dir PATH] [--root PATH]
  python3 scripts/frontier_lint.py dead-code [--base REF] [--pure-imports] [--github]
      [--all | --report] [--whole-file] [--limit N] [--baseline PATH]
      [--summary-file PATH] [--lib-dir PATH] [--root PATH]

Computes changed files / line spans via `git diff`, invokes the compiled `frontier_lint` binary
(falling back to `lake exe frontier_lint`), applies ratchet baselines / base-diff filtering, and
renders summaries and GitHub annotations.
Advisory modes (`tactics`, `dead-code --pure-imports`) always exit 0; blocking `dead-code` exits 1
on newly introduced or regressing dead code.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_changed_files as ccf  # noqa: E402
from parallel_defs import module_of  # noqa: E402
from proof_lengths import escape_github  # noqa: E402
try:
    from ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402
except ModuleNotFoundError:
    from scripts.ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402

TACTICS_TITLE = "Tactic adoption and hygiene notice"
PURE_IMPORTS_TITLE = "Unused private and pure-lemma imports"
DEFAULT_LIMIT = 20
CHECKED_ROOTS = ("CslibFrontier/", "CslibFrontierTests/")
IMPORT_ALL_SCAN_ROOTS = (
    "CslibFrontier",
    "CslibFrontierTests",
    "CslibFrontierResults",
    "guide",
    "scripts",
    "tools",
)
DEFAULT_DEAD_CODE_BASELINE = ROOT / "scripts/dead_code_baseline.json"
_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
_GIT_C_ESCAPES = {
    "a": 7, "b": 8, "t": 9, "n": 10, "v": 11, "f": 12, "r": 13, '"': 34, "\\": 92,
}
_IMPORT_ALL_GIT_GREP_RE = r"(^|[^[:alnum:]_'!?])import([[:space:]]+all([[:space:]]|«|$|--|/-)|[[:space:]]*($|--|/-))"


@dataclass(frozen=True)
class Finding:
    rule: str
    path: str
    line: int
    message: str
    name: str = ""

    @property
    def key(self) -> str:
        return f"{self.rule}:{self.name}"

    def format_line(self) -> str:
        return f"{self.path}:{self.line}: {self.message}"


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
    bases = (root,) if root.resolve() == ROOT.resolve() else (root, ROOT)
    for base in bases:
        binary = base / ".lake/build/bin/frontier_lint"
        if binary.is_file() and os.access(binary, os.X_OK):
            src = base / "scripts/FrontierLint.lean"
            if src.is_file() and binary.stat().st_mtime < src.stat().st_mtime:
                return ["lake", "exe", "frontier_lint"]
            return [str(binary)]
    return ["lake", "exe", "frontier_lint"]


def run_binary(
    root: Path, subcmd: str, lib_dir: Path, *, scan_all: bool, stdin_text: str, extra_args: list[str] = ()
) -> list[dict]:
    args = [subcmd, "--lib-dir", str(lib_dir), "--src-dir", str(root)]
    if scan_all:
        args.append("--all")
    args.extend(extra_args)
    cmd = [*resolve_binary(root), *args]
    run_cwd = root if (root / "lean-toolchain").is_file() else ROOT
    proc = subprocess.run(cmd, cwd=run_cwd, input=stdin_text, capture_output=True, text=True)
    if proc.returncode == 2 and cmd[0] != "lake":
        cmd = ["lake", "exe", "frontier_lint", *args]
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


def find_import_all_targets(root: Path, *, git_ref: str | None = None) -> set[str]:
    """Return module names imported via uncommented `import all` anywhere in `root` (or at `git_ref`)."""
    targets: set[str] = set()

    def _scan_text(text: str) -> None:
        if "import" not in text or "all" not in text:
            return
        for cand in (text, text.replace("\t", " ")) if "\t" in text else (text,):
            try:
                _, imps = parse_header_details_text(cand, resolve_module_paths=False)
                targets.update(imp.module for imp in imps if imp.is_all)
                return
            except AmbiguousHeader:
                continue

    if git_ref is not None:
        rels: set[str] = set()
        ls = ccf.git(root, "ls-tree", "-z", git_ref)
        if ls.returncode == 0:
            for entry in ls.stdout.split("\0"):
                if "\t" in entry:
                    meta, name = entry.split("\t", 1)
                    if meta.split(" ", 1)[0] in ("100644", "100755") and name.endswith(".lean"):
                        rels.add(name)
        grep = ccf.git(
            root, "grep", "-l", "-I", "-z", "-E", _IMPORT_ALL_GIT_GREP_RE, git_ref, "--",
            *[f"{top}/*.lean" for top in IMPORT_ALL_SCAN_ROOTS],
        )
        if grep.returncode in (0, 1):
            prefix = f"{git_ref}:"
            rels.update(item.removeprefix(prefix) for item in grep.stdout.split("\0") if item)
        for rel in sorted(rels):
            show = ccf.git(root, "show", f"{git_ref}:{rel}")
            if show.returncode == 0:
                _scan_text(show.stdout)
        return targets

    paths: set[Path] = {
        p for p in root.iterdir() if p.is_file() and not p.is_symlink() and p.suffix == ".lean"
    }
    existing_roots = [top for top in IMPORT_ALL_SCAN_ROOTS if (root / top).is_dir()]
    used_git = False
    if existing_roots and (root / ".git").exists():
        grep = ccf.git(
            root, "grep", "-l", "-I", "-z", "-E", _IMPORT_ALL_GIT_GREP_RE, "--",
            *[f"{top}/*.lean" for top in existing_roots],
        )
        if grep.returncode in (0, 1):
            used_git = True
            paths.update(root / rel for rel in grep.stdout.split("\0") if rel)
            untracked = ccf.git(root, "ls-files", "--others", "--exclude-standard", "-z", "--", *existing_roots)
            if untracked.returncode == 0:
                paths.update(root / rel for rel in untracked.stdout.split("\0") if rel.endswith(".lean"))
    if existing_roots and not used_git:
        for top in existing_roots:
            for dp, dns, fns in os.walk(root / top):
                dns[:] = [d for d in dns if d != ".lake"]
                paths.update(Path(dp) / fn for fn in fns if fn.endswith(".lean"))
    for p in paths:
        if p.is_file():
            _scan_text(p.read_text(encoding="utf-8", errors="replace"))
    return targets


def changed_dead_code_files(root: Path, base_ref: str) -> tuple[str, list[str], dict[str, str]]:
    """Return `(base_sha, added_lean, modified_map)` under `CHECKED_ROOTS` with rename detection."""
    base = ccf.comparison_base(root, base_ref)
    diff = ccf.git(root, "diff", "--no-ext-diff", "-M", "--name-status", "-z", base, "--")
    if diff.returncode:
        raise RuntimeError(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    added: list[str] = []
    modified: dict[str, str] = {}
    i, n = 0, len(fields)
    while i < n:
        status = fields[i]
        if not status:
            break
        if status.startswith(("R", "C")):
            if i + 2 >= n:
                break
            old_p, new_p = fields[i + 1], fields[i + 2]
            i += 3
            if status.startswith("R"):
                modified[new_p] = old_p
            else:
                added.append(new_p)
        else:
            if i + 1 >= n:
                break
            p = fields[i + 1]
            i += 2
            if status == "A":
                added.append(p)
            elif status in ("M", "T"):
                modified[p] = p
    untracked = ccf.git(root, "ls-files", "--others", "--exclude-standard", "-z")
    for p in untracked.stdout.split("\0"):
        if p and p not in modified:
            added.append(p)
    added_lean = sorted(
        p for p in (set(added) - set(modified)) if p.endswith(".lean") and p.startswith(CHECKED_ROOTS)
    )
    mod_lean = {
        new_p: old_p for new_p, old_p in modified.items()
        if new_p.endswith(".lean") and new_p.startswith(CHECKED_ROOTS)
    }
    return base, added_lean, mod_lean


def load_dead_code_baseline(path: Path | None) -> dict[str, list[str]]:
    if path is None or not path.is_file():
        return {}
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(f"malformed dead-code baseline {path}: expected JSON object")
    out: dict[str, list[str]] = {}
    for k, v in raw.items():
        if not isinstance(k, str) or not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            raise ValueError(f"malformed dead-code baseline entry for {k!r}")
        out[k] = list(v)
    return out


def check_baseline_ratchet(
    root: Path, base_sha: str, rel_baseline: str, current: dict[str, list[str]]
) -> list[str]:
    """Fail if `rel_baseline` increased any `(path, key)` count relative to `base_sha`."""
    res = ccf.git(root, "show", f"{base_sha}:{rel_baseline}")
    if res.returncode != 0:
        return []
    raw = json.loads(res.stdout)
    if not isinstance(raw, dict):
        return []
    base_map = {str(p): Counter(str(k) for k in ks) for p, ks in raw.items() if isinstance(ks, list)}
    errors: list[str] = []
    for p, ks in sorted(current.items()):
        cur_c = Counter(ks)
        old_c = base_map.get(p, Counter())
        for k, n in sorted(cur_c.items()):
            if n > old_c[k]:
                errors.append(
                    f"{rel_baseline}: ratchet violation for `{p}` `{k}` ({old_c[k]} -> {n}; baseline may only shrink)"
                )
    return errors


def _parse_single_file_diff(diff: str) -> tuple[set[int], list[tuple[int, list[str]]], list[str]]:
    """Extract `(added_lines, hunks_with_deleted, all_deleted_lines)` from `git diff -U0` of one file."""
    added: set[int] = set()
    hunks: list[tuple[int, list[str]]] = []
    deleted: list[str] = []
    cur_anchor: int | None = None
    cur_del: list[str] = []
    for line in diff.splitlines():
        if line.startswith("@@ "):
            if cur_anchor is not None:
                hunks.append((cur_anchor, cur_del))
            m = _HUNK_RE.match(line)
            if m:
                start = int(m.group(1))
                count = 1 if m.group(2) is None else int(m.group(2))
                cur_anchor = start
                cur_del = []
                for ln in range(start, start + count):
                    added.add(ln)
            else:
                cur_anchor = None
                cur_del = []
        elif line.startswith("-") and not line.startswith("--- "):
            body = line[1:]
            deleted.append(body)
            if cur_anchor is not None:
                cur_del.append(body)
    if cur_anchor is not None:
        hunks.append((cur_anchor, cur_del))
    return added, hunks, deleted


def _header_imports_and_dups(text: str) -> tuple[bool, list[tuple[bool, bool, bool, str]], Counter[str]]:
    """Parse header imports via `select_guide` and return `(is_mod, imports, duplicate_keys)`."""
    for cand in (text, text.replace("\t", " ")) if "\t" in text else (text,):
        try:
            is_mod, imps = parse_header_details_text(cand, resolve_module_paths=False)
            tuples = [(imp.is_public if is_mod else False, imp.is_meta, imp.is_all, imp.module) for imp in imps]
            by_pm: dict[tuple[str, bool], list[tuple[int, bool, bool]]] = defaultdict(list)
            for idx, (ep, em, ea, mod) in enumerate(tuples):
                by_pm[(mod, em)].append((idx, ep, ea))
            dups: Counter[str] = Counter()
            for (mod, _), entries in by_pm.items():
                if len(entries) < 2:
                    continue
                subsumed: set[int] = set()
                for idx, ep, ea in entries:
                    if any(
                        oidx != idx and oep >= ep and oea >= ea and (oep, oea) != (ep, ea)
                        for oidx, oep, oea in entries
                    ):
                        subsumed.add(idx)
                        dups[mod] += 1
                seen: set[tuple[bool, bool]] = set()
                for idx, ep, ea in entries:
                    if idx in subsumed:
                        continue
                    if (ep, ea) in seen:
                        dups[mod] += 1
                    else:
                        seen.add((ep, ea))
            return is_mod, tuples, dups
        except AmbiguousHeader:
            continue
    return False, [], Counter()


def classify_dead_code_findings(
    root: Path,
    base: str,
    findings: list[Finding],
    added_set: set[str],
    modified_map: dict[str, str],
    baseline: dict[str, list[str]],
    *,
    pure_imports: bool,
    whole_file: bool,
) -> tuple[list[Finding], list[Finding]]:
    """Split dead-code findings into `(new_findings, preexisting_findings)`."""
    if whole_file or not findings:
        return list(findings), []
    by_path: dict[str, list[Finding]] = defaultdict(list)
    for f in findings:
        by_path[f.path].append(f)

    # Check if any modified file with an orphaned private lost `import all` exemption since `base`.
    base_ia: set[str] | None = None
    if not pure_imports and any(
        f.rule == "private" and f.path in modified_map and f.path not in added_set for f in findings
    ):
        base_ia = find_import_all_targets(root, git_ref=base)

    new_fs: list[Finding] = []
    pre_fs: list[Finding] = []
    for rel, path_fs in sorted(by_path.items()):
        if rel in added_set or rel not in modified_map:
            new_fs.extend(path_fs)
            continue
        old_rel = modified_map[rel]
        base_show = ccf.git(root, "show", f"{base}:{old_rel}")
        if base_show.returncode != 0:
            new_fs.extend(path_fs)
            continue
        base_text = base_show.stdout
        if old_rel == rel:
            diff_res = ccf.git(root, "diff", "--no-ext-diff", "--no-renames", "-U0", base, "--", rel)
        else:
            diff_res = ccf.git(root, "diff", "--no-ext-diff", "-M", "-U0", base, "--", old_rel, rel)
        added_lines, hunks, deleted_lines = _parse_single_file_diff(diff_res.stdout if diff_res.returncode == 0 else "")
        deleted_blob = "\n".join(deleted_lines)
        deleted_body = [
            ln for ln in deleted_lines
            if ln.strip() and not ln.lstrip().startswith(("--", "import ", "public import ", "meta import ", "public meta import "))
        ]
        _, base_imps, base_dups = _header_imports_and_dups(base_text)
        base_priv_mods = {mod for ep, em, ea, mod in base_imps if not ep and not em and not ea}
        base_pub_mods = {mod for ep, em, ea, mod in base_imps if ep and not em and not ea}
        rem_baseline = Counter(baseline.get(old_rel, ()))
        lost_import_all = base_ia is not None and module_of(old_rel) in base_ia

        for f in path_fs:
            if f.rule == "duplicate_import":
                if base_dups[f.name] > 0:
                    base_dups[f.name] -= 1
                    pre_fs.append(f)
                else:
                    new_fs.append(f)
            elif f.rule == "private":
                leaf = f.name.rsplit(".", 1)[-1]
                leaf_pat = rf"(?<![\w']){re.escape(leaf)}(?![\w'])"
                if not pure_imports and rem_baseline[f.key] > 0:
                    if leaf and re.search(leaf_pat, base_text):
                        rem_baseline[f.key] -= 1
                        pre_fs.append(f)
                    else:
                        new_fs.append(f)
                else:
                    attr_removed = any(
                        max(1, f.line - 2) <= anchor <= f.line and any("@[" in dl for dl in hdel)
                        for anchor, hdel in hunks
                    )
                    ref_deleted = bool(leaf and re.search(leaf_pat, deleted_blob))
                    if f.line in added_lines or attr_removed or ref_deleted or lost_import_all:
                        new_fs.append(f)
                    else:
                        pre_fs.append(f)
            elif f.rule == "import":
                if f.name not in base_priv_mods:
                    new_fs.append(f)
                elif not pure_imports and rem_baseline[f.key] > 0:
                    rem_baseline[f.key] -= 1
                    pre_fs.append(f)
                elif deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            elif f.rule == "pure_import":
                if f.name not in base_priv_mods or deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            elif f.rule == "public_pure_import":
                if f.name not in base_pub_mods or deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            else:
                new_fs.append(f)
    return new_fs, pre_fs


def format_dead_code_summary(findings: list[Finding], scanned: int, *, pure_imports: bool) -> str:
    counts = Counter(f.rule for f in findings)
    if pure_imports:
        pub = counts["public_pure_import"]
        pub_s = f", {pub} public pure-lemma import(s)" if pub else ""
        head = f"Scanned {scanned} file(s): {counts['pure_import']} unused private import(s){pub_s}."
    else:
        dup = counts["duplicate_import"]
        dup_s = f", {dup} duplicate/subsumed import(s)" if dup else ""
        head = (
            f"Scanned {scanned} file(s): {counts['private']} orphaned private declaration(s), "
            f"{counts['import']} unused tactic import(s){dup_s}."
        )
    lines = [head]
    if findings:
        lines.append("")
        lines.extend(f"  {f.format_line()}" for f in findings)
    return "\n".join(lines) + "\n"


def format_pure_imports_markdown(
    reported: list[Finding],
    preexisting_count: int,
    scanned: int,
    limit: int,
    *,
    incomplete: list[str] = (),
) -> str:
    head = f"### {PURE_IMPORTS_TITLE} (advisory)\n\n"
    if not reported:
        lines = [head + f"No newly unused private or pure-lemma imports across {scanned} file(s) scanned.\n"]
    else:
        counts = Counter(f.rule for f in reported)
        parts = [f"`{r}`: {n}" for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
        shown = reported[:limit] if limit > 0 else reported
        more = f" Showing first {limit}." if 0 < limit < len(reported) else ""
        lines = [
            head + f"{len(reported)} advisory finding(s) across {scanned} file(s) scanned ({', '.join(parts)}).{more}\n",
            "| File | Line | Kind | Import |",
            "| --- | ---: | --- | --- |",
        ]
        for f in shown:
            kind_lbl = "`public import`" if f.rule == "public_pure_import" else "`import`"
            lines.append(f"| `{f.path}` | {f.line} | {kind_lbl} | `{f.name}` |")
        lines.append("")
        lines.append(
            "Remove genuinely unused private imports (or demote proof-only `public import`s to plain `import`), "
            "or add `-- shake: keep` on the import line."
        )
    if preexisting_count:
        lines += ["", f"*Also noted {preexisting_count} pre-existing unused import(s) in modified file(s).*"]
    if incomplete:
        lines += ["", f"**Incomplete coverage ({len(incomplete)} file(s) not fully scanned):**"]
        lines.extend(f"- {msg}" for msg in (incomplete[:limit] if limit > 0 else incomplete))
    return "\n".join(lines).rstrip("\n") + "\n"


_MISSING_ILEAN_SUFFIX = ": missing `.ilean` output"


def _report_build_output_errors(missing: list[str], raw_incomplete: list[str]) -> bool:
    """Print blocking `.olean`/`.ilean` build-output errors to stderr; return True if any occurred."""
    if not missing and not raw_incomplete:
        return False
    for m in missing:
        print(f"ERROR: missing compiled `.olean` output for `{m}` (run `lake build` first).", file=sys.stderr)
    for msg in raw_incomplete:
        if msg.endswith(_MISSING_ILEAN_SUFFIX):
            print(f"ERROR: {msg} (run `lake build` first).", file=sys.stderr)
        else:
            print(f"ERROR: failed to load `.olean` output: {msg}", file=sys.stderr)
    return True


def run_dead_code(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir or (root / ".lake/build/lib/lean")).resolve()
    summary_paths = [args.summary_file] if args.summary_file is not None else []
    scan_all = args.all or args.report
    baseline_path = args.baseline if args.baseline is not None else (
        root / "scripts/dead_code_baseline.json"
        if (root / "scripts/dead_code_baseline.json").is_file() else None
    )
    baseline = load_dead_code_baseline(baseline_path) if not args.pure_imports else {}

    added_lean: list[str] = []
    modified_map: dict[str, str] = {}
    base_sha = ""
    if not scan_all:
        base_sha, added_lean, modified_map = changed_dead_code_files(root, args.base)
        if not args.pure_imports and baseline_path is not None and baseline_path.is_file():
            try:
                rel_bl = baseline_path.resolve().relative_to(root).as_posix()
            except ValueError:
                rel_bl = None
            if rel_bl is not None:
                ratchet_errs = check_baseline_ratchet(root, base_sha, rel_bl, baseline)
                if ratchet_errs:
                    for err in ratchet_errs:
                        print(f"ERROR: {err}", file=sys.stderr)
                    return 1
        all_changed = sorted(set(added_lean) | set(modified_map))
        if not all_changed:
            if args.pure_imports:
                msg = f"### {PURE_IMPORTS_TITLE} (advisory)\n\nNo checked Lean file added or modified.\n"
                publish(msg, github=args.github, summary_paths=summary_paths)
            else:
                print("Dead-code check passed (0 changed Lean file(s)).")
            return 0
        stdin_text = "\n".join(module_of(p) for p in all_changed) + "\n"
    else:
        stdin_text = ""

    if not lib_dir.is_dir():
        if args.pure_imports:
            msg = (
                f"### {PURE_IMPORTS_TITLE} (advisory)\n\n"
                f"{PURE_IMPORTS_TITLE} skipped: no build outputs in `{lib_dir}`; run `lake build` first.\n"
            )
            publish(msg, github=args.github, summary_paths=summary_paths)
            return 0
        print(f"ERROR: dead-code check requires compiled `.olean` outputs in `{lib_dir}`; run `lake build` first.", file=sys.stderr)
        return 1

    ia_targets = find_import_all_targets(root)
    extra_args: list[str] = []
    if args.pure_imports:
        extra_args.append("--pure-imports")
    with tempfile.NamedTemporaryFile("w", prefix="fl-import-all-", suffix=".txt", encoding="utf-8", delete=False) as tf:
        tf.write("\n".join(sorted(ia_targets)) + ("\n" if ia_targets else ""))
        ia_path = Path(tf.name)
    try:
        extra_args.extend(["--import-all-file", str(ia_path)])
        rows = run_binary(root, "dead-code", lib_dir, scan_all=scan_all, stdin_text=stdin_text, extra_args=extra_args)
    finally:
        ia_path.unlink(missing_ok=True)

    stats = next((r for r in rows if r.get("summary")), None)
    if stats is None:
        raise RuntimeError("frontier_lint dead-code returned no summary row")
    scanned = int(stats.get("scanned", 0))
    missing = list(stats.get("missing", []))
    raw_incomplete = list(stats.get("incomplete", []))
    incomplete = [f"{m}: missing `.olean` output" for m in missing] + raw_incomplete
    findings = [
        Finding(r["rule"], r["path"], int(r["line"]), r["message"], r.get("name", ""))
        for r in rows if "rule" in r
    ]
    findings.sort(key=lambda f: (f.path, f.line, f.rule, f.name))

    if scan_all:
        print(format_dead_code_summary(findings, scanned, pure_imports=args.pure_imports), end="")
        if args.all and not args.pure_imports:
            if _report_build_output_errors(missing, raw_incomplete):
                return 1
            if not baseline:
                return 1 if findings else 0
            rem = {p: Counter(ks) for p, ks in baseline.items()}
            extra = []
            for f in findings:
                c = rem.get(f.path)
                if c and c[f.key] > 0:
                    c[f.key] -= 1
                else:
                    extra.append(f)
            if extra:
                for f in extra:
                    print(f"ERROR: {f.format_line()}", file=sys.stderr)
                return 1
        return 0

    if not args.pure_imports and _report_build_output_errors(missing, raw_incomplete):
        return 1

    new_fs, pre_fs = classify_dead_code_findings(
        root, base_sha, findings, set(added_lean), modified_map, baseline,
        pure_imports=args.pure_imports, whole_file=args.whole_file,
    )
    reported = new_fs + pre_fs if args.whole_file else new_fs

    if args.pure_imports:
        report = format_pure_imports_markdown(
            reported, len(pre_fs) if not args.whole_file else 0, scanned, args.limit, incomplete=incomplete,
        )
        publish(report, github=args.github, summary_paths=summary_paths)
        if args.github and args.limit > 0:
            for f in reported[: args.limit]:
                title = (
                    "Public pure-lemma import (advisory)"
                    if f.rule == "public_pure_import" else "Unused private import (advisory)"
                )
                print(
                    f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
                    f"title={escape_github(title, prop=True)}::{escape_github(f.message)}"
                )
            for msg in incomplete[: args.limit]:
                print(
                    f"::warning title={escape_github('Unused imports (incomplete coverage)', prop=True)}::"
                    f"{escape_github(msg)}"
                )
        return 0

    if pre_fs and not args.whole_file:
        print(f"Note: {len(pre_fs)} pre-existing dead-code finding(s) in modified file(s) (not blocking):")
        for f in pre_fs:
            print(f"  {f.format_line()}")
    if reported:
        for f in reported:
            print(f"ERROR: {f.format_line()}", file=sys.stderr)
        return 1
    print(f"Dead-code check passed ({scanned} changed Lean file(s)).")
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

    dc = sub.add_parser("dead-code", help="run Lean-native orphaned-private and unused/duplicate-import checks")
    dc.add_argument("--base", default="origin/main", help="comparison ref (default origin/main)")
    dc.add_argument("--pure-imports", action="store_true", help="advisory scan for unused private and proof-only public imports (exits 0)")
    dc.add_argument("--all", action="store_true", help="scan every built module under checked roots")
    dc.add_argument("--report", action="store_true", help="report all findings across built modules and exit 0")
    dc.add_argument("--whole-file", action="store_true", help="with --base, include pre-existing findings in modified files")
    dc.add_argument("--baseline", type=Path, default=None, help="optional ratchet baseline JSON path")
    dc.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help=f"max listed findings/annotations (default {DEFAULT_LIMIT})")
    dc.add_argument("--github", action="store_true", help="with --pure-imports, write $GITHUB_STEP_SUMMARY and ::notice annotations")
    dc.add_argument("--summary-file", type=Path, default=None, help="append Markdown report to PATH")
    dc.add_argument("--lib-dir", type=Path, default=None, help="compiled .olean/.ilean directory")
    dc.add_argument("--root", type=Path, default=ROOT, help="repository checkout root")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    summary_file = getattr(args, "summary_file", None)
    summary_paths = [summary_file] if summary_file is not None else []
    advisory = args.subcommand == "tactics" or (args.subcommand == "dead-code" and args.pure_imports)
    title = TACTICS_TITLE if args.subcommand == "tactics" else PURE_IMPORTS_TITLE
    try:
        if args.subcommand == "tactics":
            return run_tactics(args)
        if args.subcommand == "dead-code":
            return run_dead_code(args)
    except (Exception, SystemExit) as error:
        if isinstance(error, SystemExit) and error.code == 0:
            return 0
        if not advisory:
            print(f"ERROR: frontier_lint {args.subcommand} failed: {error}", file=sys.stderr)
            return 1
        msg = f"### {title} (advisory)\n\n{title} skipped: the tool failed ({error}).\n"
        publish(msg, github=getattr(args, "github", False), summary_paths=summary_paths)
        return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
