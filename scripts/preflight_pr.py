#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Single-command pre-PR author preflight CLI orchestrating review-hygiene checks.

Usage:
  python3 scripts/preflight_pr.py [--base origin/main] [--pr-body FILE] [--json]
      [--strict] [--skip-lean] [--check-imports] [--no-color] [--root DIR]

Orchestrates and summarizes the recurring pre-PR review gates in one report:
1. Proof lengths & single-use `private` split chains (`scripts/proof_lengths.py --base <base>`),
   explicitly highlighting standalone proofs > 100 lines and combined single-use `private`
   split chains > 100 lines.
2. Frontier lint across all 4 modes (`scripts/frontier_lint.py` `tactics`, `dead-code`,
   `dead-code --pure-imports`, and `projections` with `--base <base>`).
3. Duplication scans (`scripts/parallel_defs.py --theorems --base <base>` and
   `scripts/proof_copies.py --base <base>`).
4. External-`module` opacity check: scans added/modified `.lean` files under `CslibFrontier/`
   declaring `module` for public non-`@[expose]` `def`s lacking a matching public
   `*_spec`/`*_eq`/equation lemma in the same file (plus an optional live external `module`
   import probe with `--check-imports`).
5. Repository hygiene & PR metadata (`scripts/check_hygiene.py`,
   `scripts/check_root_namespaces.py`, `scripts/check_foundations_layering.py`,
   `scripts/check_encoding_readability.py`, plus `scripts/check_quality_pass.py --strict` and
   `scripts/check_pr_names.py --strict` when `--pr-body FILE` is supplied).
6. Feature-PR `Entries/` advisory: warns when a PR modifies both `CslibFrontier/` library
   files and `CslibFrontierResults/Entries/`, recommending splitting registry entries into a
   separate PR so Lean code is not blocked on primary-source verification.

Scope & relationship to sibling tools:
- Complements `scripts/pr_preflight.py` (fast source-only pre-push branch/title/body/identity
  and forbidden-marker gate) and `scripts/check.sh` / `scripts/full_check.py` (full CI mirror).
- This tool is an opt-in local author preflight helper; it does not replace `lake build`,
  `lake lint`, or hosted CI.

Exit codes:
  0  All blocking checks passed (and no warnings when `--strict` is set).
  1  At least one blocking finding (or any advisory warning under `--strict`).
  2  Usage, git, or input-file error.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_changed_files import NAME  # noqa: E402
from check_pr_names import _split_scope_name, _strip_in_prefixes  # noqa: E402
from proof_lengths import masks, signature_end  # noqa: E402

try:
    from ci.select_checks import is_subtree_agents_md  # noqa: E402
except ModuleNotFoundError:
    from scripts.ci.select_checks import is_subtree_agents_md  # noqa: E402

SCHEMA_VERSION = 1
DEFAULT_JOBS = 4
PROOF_HIGHLIGHT_THRESHOLD = 100
DEFAULT_SUBPROCESS_TIMEOUT_S = 180
GIT_TIMEOUT_S = 60
PROBE_TIMEOUT_S = 120
MAX_DETAILS_SHOWN = 25

MODULE_HEADER_RE = re.compile(r"\A\s*module(?![\w'!?])")
_MODIFIER_RE = re.compile(
    r"(?:(scoped)(?:[ \t]*\[[^\]]*\])?|"
    r"(private|protected|public|noncomputable|partial|unsafe|nonrec|local|meta))"
    r"(?![\w'!?])(?:[ \t]+|$)"
)
_SCOPE_NAME_RE = re.compile(r"(?:[^ \t«\n]|«[^»\n]*»)+")
_SCOPE_KW_RE = re.compile(r"^(namespace|section|mutual|end)(?![\w'!?])(?:[ \t]+(.*))?$")
_DECL_KW_RE = re.compile(
    r"^(class[ \t]+inductive|theorem|lemma|def|abbrev|instance|axiom|opaque|"
    r"irreducible_def|structure|class|inductive|coinductive|alias)(?![\w'!?])"
    r"(?:[ \t]+(.*))?$"
)
_BODY_KW_RE = re.compile(
    r"^(?:example|syntax|macro_rules|macro|elab_rules|elab|run_cmd|run_elab|run_meta|"
    r"builtin_initialize|initialize|notation|infixl|infixr|infix|prefix|postfix)(?![\w'!?])"
)
_POSTHOC_ATTR_RE = re.compile(r"^attribute\s*\[(.*?)\]\s+(.+)$")
_TO_ADDITIVE_RE = re.compile(r"(?:^|,)\s*to_additive\??(?![\w'!?])")
_EXISTING_RE = re.compile(r"existing(?![\w'!?])")

_LONG_PROOF_BULLET_RE = re.compile(
    r"^- (\d+) lines: `([^`]+)` \(([^)]+)\)"
)
_PRIVATE_SPLIT_BULLET_RE = re.compile(
    r"^- (\d+) lines \((\d+) combined with ([^)]+)\): `([^`]+)` \(([^)]+)\)"
)
_ZERO_LONG_PROOFS_RE = re.compile(r"(?m)^0 added or lengthened proofs over\b")
_PROOF_EXTRA_HEADINGS = (
    "### compression-pass target",
    "### long unnamed example proofs",
    "### semicolon-packing notice",
    "### single-use private proof-split notice",
    "### per-file proof-body summary",
)


class PreflightError(RuntimeError):
    """Operational error (invalid git ref, non-git root, unreadable input file)."""


@dataclass(frozen=True)
class DiffInfo:
    """Changed paths relative to the comparison merge base (including untracked files)."""

    base_ref: str
    merge_base: str
    added: tuple[str, ...]
    modified: tuple[str, ...]
    deleted: tuple[str, ...]

    @property
    def all_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified) | set(self.deleted)))

    @property
    def present_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified)))


@dataclass(frozen=True)
class OpaqueDefFinding:
    """A public non-`@[expose]` `def` in a `module` file lacking a public spec/eq lemma."""

    path: str
    line: int
    name: str
    fqn: str
    reason: str

    def format_line(self) -> str:
        return f"{self.path}:{self.line}: `{self.fqn}`: {self.reason}"

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class CheckResult:
    """Outcome of a single preflight check."""

    name: str
    category: str
    status: str  # "PASS", "WARN", "FAIL", "SKIP"
    blocking: bool
    duration_s: float
    summary: str
    details: tuple[str, ...] = ()
    command: tuple[str, ...] = ()
    returncode: int | None = None
    extra: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "category": self.category,
            "status": self.status,
            "blocking": self.blocking,
            "duration_s": round(self.duration_s, 3),
            "summary": self.summary,
            "details": list(self.details),
            "command": list(self.command),
            "returncode": self.returncode,
            "extra": self.extra,
        }


# --- Git & Diff Discovery -----------------------------------------------------------------------


def _run_git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            ["git", *args],
            cwd=root,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=GIT_TIMEOUT_S,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise PreflightError(f"git {' '.join(args[:2])} failed: {exc}") from exc


def resolve_merge_base(root: Path, base_ref: str) -> str:
    """Return merge-base SHA of `base_ref` and `HEAD`, falling back to `base_ref` commit SHA."""
    if not base_ref or not base_ref.strip():
        raise PreflightError("--base must be a non-empty git revision")
    top = _run_git(root, "rev-parse", "--show-toplevel")
    if top.returncode != 0:
        raise PreflightError(f"{root} is not a git repository: {top.stderr.strip()}")
    resolved = _run_git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if resolved.returncode != 0:
        raise PreflightError(
            f"cannot resolve comparison base {base_ref!r}: {resolved.stderr.strip()}"
        )
    commit = resolved.stdout.strip()
    mb = _run_git(root, "merge-base", commit, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        return mb.stdout.strip()
    return commit


def collect_diff_info(root: Path, base_ref: str) -> DiffInfo:
    """Collect added, modified, deleted, and untracked paths relative to `base_ref`."""
    merge_base = resolve_merge_base(root, base_ref)
    diff = _run_git(
        root,
        "diff",
        "--no-ext-diff",
        "--no-renames",
        "--name-status",
        "-z",
        merge_base,
        "--",
    )
    if diff.returncode != 0:
        raise PreflightError(f"git diff failed: {diff.stderr.strip()}")

    added: set[str] = set()
    modified: set[str] = set()
    deleted: set[str] = set()
    fields = diff.stdout.split("\0")
    for status, path in zip(fields[0::2], fields[1::2]):
        if not path:
            continue
        if status == "U":
            raise PreflightError(f"unresolved merge conflict in {path}")
        if status == "A":
            added.add(path)
        elif status in ("M", "T"):
            modified.add(path)
        elif status == "D":
            deleted.add(path)

    untracked = _run_git(root, "ls-files", "--others", "--exclude-standard", "-z")
    if untracked.returncode != 0:
        raise PreflightError(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path and path not in modified:
            added.add(path)

    return DiffInfo(
        base_ref=base_ref,
        merge_base=merge_base,
        added=tuple(sorted(added)),
        modified=tuple(sorted(modified)),
        deleted=tuple(sorted(deleted)),
    )


# --- Subprocess Runner Helpers ------------------------------------------------------------------


def _exec_subprocess(
    cmd: tuple[str, ...],
    cwd: Path,
    *,
    timeout: int = DEFAULT_SUBPROCESS_TIMEOUT_S,
) -> tuple[int | None, str, str, float, str | None]:
    """Execute `cmd` in `cwd`, returning `(returncode, stdout, stderr, elapsed_s, error_msg)`."""
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            list(cmd),
            cwd=cwd,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr, time.monotonic() - t0, None
    except subprocess.TimeoutExpired as exc:
        return None, "", "", time.monotonic() - t0, f"timed out after {timeout}s: {exc}"
    except OSError as exc:
        return None, "", "", time.monotonic() - t0, f"execution error: {exc}"


def _nonblank_lines(text: str, limit: int = MAX_DETAILS_SHOWN) -> tuple[str, ...]:
    lines = [line.rstrip() for line in text.splitlines() if line.strip()]
    return tuple(lines[:limit])


def _first_meaningful_line(stdout: str, stderr: str, *, fallback: str = "ok") -> str:
    for stream in (stderr, stdout):
        for raw in stream.splitlines():
            line = raw.strip()
            if not line or line.startswith("### ") or line in ("{", "}"):
                continue
            return line[:140]
    return fallback


def _missing_script_result(name: str, category: str, script: str, *, blocking: bool) -> CheckResult:
    return CheckResult(
        name=name,
        category=category,
        status="SKIP",
        blocking=blocking,
        duration_s=0.0,
        summary=f"script not found: scripts/{script}",
    )


# --- Check 1: Proof lengths & single-use private splits -----------------------------------------


def parse_proof_lengths_output(stdout: str) -> dict[str, Any]:
    """Parse `scripts/proof_lengths.py --base ...` stdout for >100L proofs & private splits."""
    standalone_over_100: list[dict[str, Any]] = []
    standalone_61_to_100: list[dict[str, Any]] = []
    splits_over_100: list[dict[str, Any]] = []
    splits_61_to_100: list[dict[str, Any]] = []
    other_notices: list[str] = []

    section = ""
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("### "):
            section = line.lower()
            if section.startswith((
                "### compression-pass target",
                "### long unnamed example proofs",
                "### semicolon-packing notice",
                "### per-file proof-body summary",
            )):
                other_notices.append(line.lstrip("# ").strip())
            continue
        if not line.startswith("- "):
            continue
        if section.startswith("### long-proof notice"):
            match = _LONG_PROOF_BULLET_RE.match(line)
            if match:
                count = int(match.group(1))
                entry = {
                    "lines": count,
                    "name": match.group(2),
                    "location": match.group(3),
                }
                if count > PROOF_HIGHLIGHT_THRESHOLD:
                    standalone_over_100.append(entry)
                else:
                    standalone_61_to_100.append(entry)
        elif section.startswith("### single-use private proof-split notice"):
            match = _PRIVATE_SPLIT_BULLET_RE.match(line)
            if match:
                body_lines = int(match.group(1))
                combined = int(match.group(2))
                entry = {
                    "body_lines": body_lines,
                    "combined_lines": combined,
                    "helpers": match.group(3),
                    "name": match.group(4),
                    "location": match.group(5),
                }
                if combined > PROOF_HIGHLIGHT_THRESHOLD:
                    splits_over_100.append(entry)
                else:
                    splits_61_to_100.append(entry)

    low = stdout.lower()
    has_zero_long = _ZERO_LONG_PROOFS_RE.search(low) is not None
    has_extra_heading = any(h in low for h in _PROOF_EXTRA_HEADINGS)
    has_findings = bool(
        standalone_over_100
        or standalone_61_to_100
        or splits_over_100
        or splits_61_to_100
        or other_notices
        or (not has_zero_long)
        or has_extra_heading
    )
    return {
        "standalone_over_100": standalone_over_100,
        "standalone_61_to_100": standalone_61_to_100,
        "private_splits_over_100": splits_over_100,
        "private_splits_61_to_100": splits_61_to_100,
        "other_notices": other_notices,
        "has_findings": has_findings,
    }


def run_proof_lengths(root: Path, merge_base: str, *, timeout: int) -> CheckResult:
    """Run `scripts/proof_lengths.py --base <merge_base>` and highlight >100L proofs/splits."""
    script_path = root / "scripts" / "proof_lengths.py"
    if not script_path.is_file():
        return _missing_script_result(
            "proof-lengths", "proof-lengths", "proof_lengths.py", blocking=False
        )
    cmd = (sys.executable, "-B", str(script_path), "--base", merge_base)
    rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
    if err is not None:
        return CheckResult(
            name="proof-lengths",
            category="proof-lengths",
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=err,
            details=(err,),
            command=cmd,
            returncode=rc,
        )
    if rc != 0:
        combined = (stdout + ("\n" + stderr if stderr else "")).strip()
        return CheckResult(
            name="proof-lengths",
            category="proof-lengths",
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=_first_meaningful_line(stdout, stderr, fallback=f"exited with status {rc}"),
            details=_nonblank_lines(combined),
            command=cmd,
            returncode=rc,
        )

    parsed = parse_proof_lengths_output(stdout)
    over_100 = parsed["standalone_over_100"]
    splits_100 = parsed["private_splits_over_100"]
    mid_long = parsed["standalone_61_to_100"]
    mid_splits = parsed["private_splits_61_to_100"]

    details: list[str] = []
    for item in over_100:
        details.append(
            f"[>100L standalone] {item['location']}: `{item['name']}` ({item['lines']}L)"
        )
    for item in splits_100:
        details.append(
            f"[>100L private-split] {item['location']}: `{item['name']}` "
            f"({item['body_lines']}L caller, {item['combined_lines']}L combined with "
            f"{item['helpers']})"
        )
    for item in mid_long:
        details.append(f"[61-100L] {item['location']}: `{item['name']}` ({item['lines']}L)")
    for item in mid_splits:
        details.append(
            f"[61-100L private-split] {item['location']}: `{item['name']}` "
            f"({item['body_lines']}L caller, {item['combined_lines']}L combined)"
        )
    for notice in parsed["other_notices"]:
        details.append(f"[notice] {notice}")

    if not parsed["has_findings"]:
        return CheckResult(
            name="proof-lengths",
            category="proof-lengths",
            status="PASS",
            blocking=False,
            duration_s=dt,
            summary="0 proofs >60L (0 >100L standalone, 0 >100L private-split)",
            command=cmd,
            returncode=rc,
            extra=parsed,
        )

    if not details:
        details = list(_nonblank_lines(stdout))

    parts: list[str] = []
    if over_100:
        parts.append(f"{len(over_100)} standalone >100L")
    if splits_100:
        parts.append(f"{len(splits_100)} private-split >100L")
    if mid_long:
        parts.append(f"{len(mid_long)} proof(s) 61-100L")
    if mid_splits:
        parts.append(f"{len(mid_splits)} private-split 61-100L")
    if parsed["other_notices"]:
        parts.append(f"{len(parsed['other_notices'])} extra notice(s)")
    summary = ", ".join(parts) if parts else _first_meaningful_line(stdout, stderr)
    return CheckResult(
        name="proof-lengths",
        category="proof-lengths",
        status="WARN",
        blocking=False,
        duration_s=dt,
        summary=summary,
        details=tuple(details[:MAX_DETAILS_SHOWN]),
        command=cmd,
        returncode=rc,
        extra=parsed,
    )


# --- Check 2: Frontier lint (all 4 modes) -------------------------------------------------------


def _classify_advisory_subprocess(
    name: str,
    category: str,
    cmd: tuple[str, ...],
    rc: int | None,
    stdout: str,
    stderr: str,
    dt: float,
    err: str | None,
    *,
    clean_markers: tuple[str, ...],
    warn_override_markers: tuple[str, ...] = (),
) -> CheckResult:
    if err is not None:
        return CheckResult(
            name=name,
            category=category,
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=err,
            details=(err,),
            command=cmd,
            returncode=rc,
        )
    combined = (stdout + ("\n" + stderr if stderr else "")).strip()
    if rc != 0:
        return CheckResult(
            name=name,
            category=category,
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=_first_meaningful_line(stdout, stderr, fallback=f"exited with status {rc}"),
            details=_nonblank_lines(combined),
            command=cmd,
            returncode=rc,
        )
    low = combined.lower()
    if "skipped:" in low:
        return CheckResult(
            name=name,
            category=category,
            status="SKIP",
            blocking=False,
            duration_s=dt,
            summary=_first_meaningful_line(stdout, stderr, fallback="skipped"),
            details=_nonblank_lines(combined),
            command=cmd,
            returncode=rc,
        )
    has_warn_override = any(m in low for m in warn_override_markers)
    is_clean = any(m in low for m in clean_markers) and not has_warn_override
    if is_clean:
        return CheckResult(
            name=name,
            category=category,
            status="PASS",
            blocking=False,
            duration_s=dt,
            summary=_first_meaningful_line(stdout, stderr, fallback="clean"),
            command=cmd,
            returncode=rc,
        )
    return CheckResult(
        name=name,
        category=category,
        status="WARN",
        blocking=False,
        duration_s=dt,
        summary=_first_meaningful_line(stdout, stderr, fallback="advisory findings"),
        details=_nonblank_lines(combined),
        command=cmd,
        returncode=rc,
    )


def _run_blocking_subprocess(
    name: str,
    category: str,
    cmd: tuple[str, ...],
    root: Path,
    *,
    timeout: int,
) -> CheckResult:
    rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
    if err is not None:
        return CheckResult(
            name=name,
            category=category,
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=err,
            details=(err,),
            command=cmd,
            returncode=rc,
        )
    combined = (stdout + ("\n" + stderr if stderr else "")).strip()
    if rc != 0:
        return CheckResult(
            name=name,
            category=category,
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=_first_meaningful_line(stdout, stderr, fallback=f"exited with status {rc}"),
            details=_nonblank_lines(combined),
            command=cmd,
            returncode=rc,
        )
    return CheckResult(
        name=name,
        category=category,
        status="PASS",
        blocking=True,
        duration_s=dt,
        summary=_first_meaningful_line(stdout, stderr, fallback="ok"),
        command=cmd,
        returncode=rc,
    )


def run_frontier_lint_checks(
    root: Path,
    merge_base: str,
    *,
    skip_lean: bool,
    timeout: int,
) -> list[CheckResult]:
    """Run all 4 modes of `scripts/frontier_lint.py` (`tactics`, `dead-code`,
    `dead-code --pure-imports`, `projections`)."""
    modes: tuple[tuple[str, tuple[str, ...], bool, tuple[str, ...], tuple[str, ...]], ...] = (
        (
            "frontier-lint-tactics",
            ("tactics", "--base", merge_base),
            False,
            (
                "no tactic-adoption or hygiene findings",
                "no `cslibfrontier/` file added or modified",
                "no added or modified lines in `cslibfrontier/`",
            ),
            ("incomplete coverage", "no `cslibfrontier/` files were completely scanned"),
        ),
        (
            "frontier-lint-dead-code",
            ("dead-code", "--base", merge_base),
            True,
            (),
            (),
        ),
        (
            "frontier-lint-pure-imports",
            ("dead-code", "--pure-imports", "--base", merge_base),
            False,
            (
                "no newly unused private or pure-lemma imports",
                "no checked lean file added or modified",
            ),
            ("incomplete coverage",),
        ),
        (
            "frontier-lint-projections",
            ("projections", "--base", merge_base),
            True,
            (),
            (),
        ),
    )

    results: list[CheckResult] = []
    if skip_lean:
        for name, _, blocking, _, _ in modes:
            results.append(
                CheckResult(
                    name=name,
                    category="frontier-lint",
                    status="SKIP",
                    blocking=blocking,
                    duration_s=0.0,
                    summary="skipped (--skip-lean)",
                )
            )
        return results

    script_path = root / "scripts" / "frontier_lint.py"
    if not script_path.is_file():
        return [
            _missing_script_result(name, "frontier-lint", "frontier_lint.py", blocking=blocking)
            for name, _, blocking, _, _ in modes
        ]

    for name, subargs, blocking, clean_markers, warn_markers in modes:
        cmd = (sys.executable, "-B", str(script_path), *subargs)
        if blocking:
            results.append(
                _run_blocking_subprocess(name, "frontier-lint", cmd, root, timeout=timeout)
            )
        else:
            rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
            results.append(
                _classify_advisory_subprocess(
                    name,
                    "frontier-lint",
                    cmd,
                    rc,
                    stdout,
                    stderr,
                    dt,
                    err,
                    clean_markers=clean_markers,
                    warn_override_markers=warn_markers,
                )
            )
    return results


# --- Check 3: Duplication scans -----------------------------------------------------------------


def run_duplication_checks(
    root: Path,
    merge_base: str,
    *,
    skip_lean: bool,
    timeout: int,
) -> list[CheckResult]:
    """Run `scripts/parallel_defs.py --theorems --base <base>` and `scripts/proof_copies.py`."""
    results: list[CheckResult] = []

    if skip_lean:
        results.append(
            CheckResult(
                name="parallel-theorems",
                category="duplication",
                status="SKIP",
                blocking=False,
                duration_s=0.0,
                summary="skipped (--skip-lean)",
            )
        )
    else:
        pdefs = root / "scripts" / "parallel_defs.py"
        if not pdefs.is_file():
            results.append(
                _missing_script_result(
                    "parallel-theorems", "duplication", "parallel_defs.py", blocking=False
                )
            )
        else:
            cmd = (sys.executable, "-B", str(pdefs), "--theorems", "--base", merge_base)
            rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
            results.append(
                _classify_advisory_subprocess(
                    "parallel-theorems",
                    "duplication",
                    cmd,
                    rc,
                    stdout,
                    stderr,
                    dt,
                    err,
                    clean_markers=(
                        "no theorem among the",
                        "no `cslibfrontier/` theorems added or modified",
                    ),
                    warn_override_markers=("incomplete comparison:",),
                )
            )

    pcopies = root / "scripts" / "proof_copies.py"
    if not pcopies.is_file():
        results.append(
            _missing_script_result("proof-copies", "duplication", "proof_copies.py", blocking=False)
        )
    else:
        cmd = (sys.executable, "-B", str(pcopies), "--base", merge_base)
        rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
        results.append(
            _classify_advisory_subprocess(
                "proof-copies",
                "duplication",
                cmd,
                rc,
                stdout,
                stderr,
                dt,
                err,
                clean_markers=(
                    "no repeated proof block in the",
                    "no `cslibfrontier/` file added or modified",
                ),
            )
        )

    return results


# --- Check 4: External-`module` opacity check ---------------------------------------------------


@dataclass(frozen=True)
class _OpacityScope:
    label: str
    is_ns: bool
    is_public: bool
    is_exposed: bool


@dataclass(frozen=True)
class _DefDecl:
    short_name: str
    leaf: str
    fqn: str
    ns_prefix: str
    line: int
    is_public: bool
    is_exposed: bool
    has_simps: bool


@dataclass(frozen=True)
class _ThmDecl:
    short_name: str
    leaf: str
    fqn: str
    ns_prefix: str
    line: int
    signature: str
    is_simp: bool
    extra_names: tuple[str, ...]


def _scan_brackets(text: str, pos: int, depth: int) -> tuple[int, int]:
    """Scan `text[pos:]` tracking `[`/`]` depth; return `(close_idx_or_len, new_depth)`."""
    for i in range(pos, len(text)):
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return i, 0
    return len(text), depth


def _split_top_level_commas(text: str) -> list[str]:
    """Split a Lean `@[...]` attribute body on top-level commas outside brackets."""
    items: list[str] = []
    start = 0
    depth = 0
    for idx, ch in enumerate(text):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            items.append(text[start:idx].strip())
            start = idx + 1
    tail = text[start:].strip()
    if tail:
        items.append(tail)
    return items


def _parse_attr_flags(attr_body: str) -> tuple[bool, bool, bool, bool]:
    """Inspect an `@[...]` body -> `(has_expose, has_no_expose, has_simps, has_simp)`."""
    has_expose = False
    has_no_expose = False
    has_simps = False
    has_simp = False
    for item in _split_top_level_commas(attr_body):
        toks = item.split()
        while toks and toks[0] in ("scoped", "local", "global"):
            toks.pop(0)
        if not toks:
            continue
        head = toks[0].split("[", 1)[0].split("(", 1)[0]
        if head == "expose":
            has_expose = True
        elif head in ("no_expose", "-expose"):
            has_no_expose = True
        elif head in ("simps", "simps!", "simps?"):
            has_simps = True
        elif head in ("simp", "simp?"):
            has_simp = True
    return has_expose, has_no_expose, has_simps, has_simp


def _skip_parens(text: str, pos: int) -> int:
    depth = 0
    for i in range(pos, len(text)):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i + 1
    return len(text)


def _extract_to_additive_names(attr_body: str) -> list[str]:
    if "to_additive" not in attr_body:
        return []
    names: list[str] = []
    n = len(attr_body)
    for match in _TO_ADDITIVE_RE.finditer(attr_body):
        pos = match.end()
        while pos < n and attr_body[pos].isspace():
            pos += 1
        while pos < n and attr_body[pos] == "(":
            pos = _skip_parens(attr_body, pos)
            while pos < n and attr_body[pos].isspace():
                pos += 1
        if _EXISTING_RE.match(attr_body, pos):
            continue
        ident = NAME.match(attr_body, pos)
        if ident and ident.group(0) != "_":
            names.append(ident.group(0))
    return names


def _parse_modifiers(text: str) -> tuple[set[str], str]:
    mods: set[str] = set()
    pos = 0
    while match := _MODIFIER_RE.match(text, pos):
        mods.add(match.group(1) or match.group(2))
        pos = match.end()
    return mods, text[pos:]


def _qualify(ns_prefix: str, name: str) -> str:
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{ns_prefix}.{name}" if ns_prefix else name


def _strip_universe_params(raw_name: str) -> str:
    idx = raw_name.find(".{")
    return raw_name[:idx] if idx >= 0 else raw_name


def _decl_name(rest: str) -> str | None:
    rest = rest.lstrip()
    if not rest:
        return None
    match = NAME.match(rest)
    if not match:
        return None
    name = _strip_universe_params(match.group(0))
    return None if name in ("_", "where") else name


def _extract_theorem_signature(syntax: str, start_offset: int) -> str:
    """Slice a theorem/lemma's statement signature starting from `start_offset`."""
    window = syntax[start_offset : start_offset + 8192]
    try:
        end_idx, _ = signature_end(window)
        return window[:end_idx]
    except ValueError:
        assign = window.find(":=")
        return window[:assign] if assign >= 0 else window[:512]


def _extract_conclusion_lhs(signature: str) -> str | None:
    """Return the LHS of a top-level `=` or `↔` in the theorem's conclusion, if any."""
    # Find the top-level `:` separating binders from the return type.
    depth = 0
    colon_pos = -1
    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if i + 1 < n and signature[i + 1] == "=":
                break
            colon_pos = i
            break
        i += 1
    if colon_pos < 0:
        return None

    ret = signature[colon_pos + 1 :]
    # Take the final conclusion after top-level `→` or `∀ ...,` clauses.
    depth = 0
    concl_start = 0
    i = 0
    m = len(ret)
    while i < m:
        ch = ret[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                concl_start = i + 1
            elif ch == "-" and i + 1 < m and ret[i + 1] == ">":
                concl_start = i + 2
                i += 1
        i += 1

    concl = ret[concl_start:].strip()
    # Strip leading top-level `∀ ...,` quantifier prefix(es).
    while concl.startswith(("∀", "forall ")):
        depth = 0
        comma = -1
        for idx, ch in enumerate(concl):
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                depth = max(0, depth - 1)
            elif ch == "," and depth == 0:
                comma = idx
                break
        if comma < 0:
            break
        concl = concl[comma + 1 :].strip()

    # Find top-level `=` or `↔` in the conclusion.
    depth = 0
    for idx, ch in enumerate(concl):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "↔":
                return concl[:idx]
            if ch == "=":
                prev_ch = concl[idx - 1] if idx > 0 else ""
                next_ch = concl[idx + 1] if idx + 1 < len(concl) else ""
                if prev_ch not in (":", "<", ">", "!", "=") and next_ch not in ("=", ">"):
                    return concl[:idx]
    return None


def _name_variants(def_decl: _DefDecl) -> tuple[str, ...]:
    bases: list[str] = []
    for raw in (def_decl.short_name, def_decl.leaf):
        clean = raw.strip("«»")
        if clean and clean not in bases:
            bases.append(clean)
        if clean and clean[0].isupper():
            lowered = clean[0].lower() + clean[1:]
            if lowered not in bases:
                bases.append(lowered)
    return tuple(bases)


def _namespaces_compatible(def_decl: _DefDecl, thm: _ThmDecl) -> bool:
    if thm.fqn.startswith(def_decl.fqn + "_") or thm.fqn.startswith(def_decl.fqn + "."):
        return True
    if thm.ns_prefix == def_decl.ns_prefix:
        return True
    if def_decl.ns_prefix and thm.ns_prefix.startswith(def_decl.ns_prefix + "."):
        return True
    if thm.ns_prefix and def_decl.ns_prefix.startswith(thm.ns_prefix + "."):
        return True
    return False


def _matches_spec_or_eq_name(def_decl: _DefDecl, thm: _ThmDecl) -> bool:
    if not _namespaces_compatible(def_decl, thm):
        return False
    bases = _name_variants(def_decl)
    thm_names = [thm.short_name, thm.leaf, *thm.extra_names]
    if thm.fqn.startswith(def_decl.fqn + ".") and thm.leaf in (
        "spec",
        "eq",
        "def",
        "iff",
        "apply",
        "eval",
        "val",
    ):
        return True
    for raw_tname in thm_names:
        tname = raw_tname.strip("«»")
        for base in bases:
            if tname in (
                f"{base}_spec",
                f"{base}_eq",
                f"{base}_def",
                f"{base}_iff",
                f"{base}_apply",
                f"{base}_eval",
                f"{base}_val",
                f"{base}_unfold",
                f"mem_{base}_iff",
                f"mem_{base}",
            ):
                return True
            if tname.startswith((
                f"{base}_spec_",
                f"{base}_eq_",
                f"{base}_def_",
                f"{base}_iff_",
                f"{base}_apply_",
                f"{base}_eval_",
                f"{base}_val_",
            )):
                return True
            if tname.startswith(f"{base}_") and (
                tname.endswith("_spec")
                or tname.endswith("_eq")
                or "_eq_" in tname[len(base) :]
                or "_spec_" in tname[len(base) :]
            ):
                return True
            if tname.endswith(f"_eq_{base}"):
                return True
    return False


def _mentions_def_ident(text: str, def_decl: _DefDecl) -> bool:
    for candidate in (def_decl.fqn, def_decl.short_name, def_decl.leaf):
        clean = candidate.strip("«»")
        if not clean:
            continue
        pat = re.compile(rf"(?<![\w'!?]){re.escape(clean)}(?![\w'!?])")
        if pat.search(text):
            return True
    return False


def _matches_equation_lemma(def_decl: _DefDecl, thm: _ThmDecl) -> bool:
    if not _namespaces_compatible(def_decl, thm):
        return False
    lhs = _extract_conclusion_lhs(thm.signature)
    if lhs is not None and _mentions_def_ident(lhs, def_decl):
        return True
    if thm.is_simp and _mentions_def_ident(thm.signature, def_decl):
        return True
    return False


def scan_module_opacity(text: str, rel_path: str) -> list[OpaqueDefFinding]:
    """Scan a Lean source file for public non-`@[expose]` `def`s lacking a public spec/eq API.

    Files that do not declare `module` at the top return an empty list.
    """
    _, syntax = masks(text)
    if not MODULE_HEADER_RE.match(syntax):
        return []

    lines = syntax.splitlines(keepends=True)
    line_offsets: list[int] = []
    offset = 0
    for ln in lines:
        line_offsets.append(offset)
        offset += len(ln)

    scopes: list[_OpacityScope] = [_OpacityScope("", False, False, False)]
    defs: list[_DefDecl] = []
    pub_thms: list[_ThmDecl] = []
    posthoc_exposed: set[str] = set()

    body_indent: int | None = None
    pending_expose = False
    pending_no_expose = False
    pending_simps = False
    pending_simp = False
    pending_to_additive: list[str] = []
    pending_mods: set[str] = set()
    # (kind, is_public, is_exposed, has_simps, is_simp, to_add, ns_prefix, lineno, offset)
    pending_decl: tuple[str, bool, bool, bool, bool, list[str], str, int, int] | None = None

    attr_depth = 0
    attr_buf: list[str] = []
    attr_indent = 0

    def reset_pending_attrs() -> None:
        nonlocal pending_expose, pending_no_expose, pending_simps, pending_simp
        pending_expose = False
        pending_no_expose = False
        pending_simps = False
        pending_simp = False
        pending_to_additive.clear()

    def apply_attr_body(body: str) -> None:
        nonlocal pending_expose, pending_no_expose, pending_simps, pending_simp
        exp, no_exp, simps, simp = _parse_attr_flags(body)
        if exp:
            pending_expose = True
        if no_exp:
            pending_no_expose = True
        if simps:
            pending_simps = True
        if simp:
            pending_simp = True
        pending_to_additive.extend(_extract_to_additive_names(body))

    def record_decl(
        kind: str,
        rest_after_kind: str,
        is_public: bool,
        is_exposed: bool,
        has_simps: bool,
        is_simp: bool,
        to_add: list[str],
        ns_prefix: str,
        lineno: int,
        decl_offset: int,
    ) -> None:
        raw_name = _decl_name(rest_after_kind)
        if raw_name is None:
            return
        leaf = _split_scope_name(raw_name)[-1]
        fqn = _qualify(ns_prefix, raw_name)
        if kind == "def":
            defs.append(
                _DefDecl(
                    short_name=raw_name,
                    leaf=leaf,
                    fqn=fqn,
                    ns_prefix=ns_prefix,
                    line=lineno,
                    is_public=is_public,
                    is_exposed=is_exposed,
                    has_simps=has_simps,
                )
            )
        elif kind in ("theorem", "lemma") and is_public:
            sig = _extract_theorem_signature(syntax, decl_offset)
            pub_thms.append(
                _ThmDecl(
                    short_name=raw_name,
                    leaf=leaf,
                    fqn=fqn,
                    ns_prefix=ns_prefix,
                    line=lineno,
                    signature=sig,
                    is_simp=is_simp,
                    extra_names=tuple(to_add),
                )
            )

    for idx, raw_with_nl in enumerate(lines):
        lineno = idx + 1
        raw_line = raw_with_nl.rstrip("\r\n")
        if attr_depth > 0:
            close_idx, attr_depth = _scan_brackets(raw_line, 0, attr_depth)
            attr_buf.append(raw_line[:close_idx])
            if attr_depth > 0:
                attr_buf.append("\n")
                continue
            apply_attr_body("".join(attr_buf))
            attr_buf.clear()
            rest = raw_line[close_idx + 1 :].strip()
            if not rest:
                continue
            indent = attr_indent
        else:
            stripped = raw_line.strip()
            if not stripped:
                continue
            indent = len(raw_line) - len(raw_line.lstrip())
            if pending_decl is not None:
                (
                    kind,
                    is_pub,
                    is_exp,
                    h_simps,
                    h_simp,
                    to_add,
                    ns_pfx,
                    d_line,
                    d_off,
                ) = pending_decl
                pending_decl = None
                record_decl(
                    kind,
                    stripped,
                    is_pub,
                    is_exp,
                    h_simps,
                    h_simp,
                    to_add,
                    ns_pfx,
                    d_line,
                    d_off,
                )
                continue
            if body_indent is not None:
                if indent > body_indent:
                    continue
                if indent == body_indent and (
                    stripped.startswith("|")
                    or stripped == "where"
                    or stripped.startswith("where ")
                ):
                    continue
                body_indent = None
            rest = stripped

        while rest:
            after_in = _strip_in_prefixes(rest)
            if after_in != rest:
                rest = after_in
                continue
            if rest.startswith("@["):
                close_idx, depth = _scan_brackets(rest, 2, 1)
                if depth > 0:
                    attr_depth = depth
                    attr_buf = [rest[2:], "\n"]
                    attr_indent = indent
                    rest = ""
                    break
                apply_attr_body(rest[2:close_idx])
                rest = rest[close_idx + 1 :].lstrip()
                continue
            break

        if not rest:
            continue

        mods, tail = _parse_modifiers(rest)
        if mods and not tail:
            pending_mods |= mods
            continue
        modifiers = pending_mods | mods
        pending_mods.clear()

        if scope_match := _SCOPE_KW_RE.match(tail):
            kw = scope_match.group(1)
            arg = (scope_match.group(2) or "").strip()
            name_match = _SCOPE_NAME_RE.match(arg) if arg else None
            label = name_match.group(0) if name_match else ""
            outer = scopes[-1]
            if "private" in modifiers or "local" in modifiers:
                next_pub = False
            else:
                next_pub = outer.is_public or "public" in modifiers
            next_exp = (outer.is_exposed or pending_expose) and not pending_no_expose
            if not next_pub:
                next_exp = False
            reset_pending_attrs()
            if kw == "namespace" and label:
                for part in _split_scope_name(label):
                    scopes.append(_OpacityScope(part, True, next_pub, next_exp))
            elif kw == "section":
                parts = _split_scope_name(label) if label else [""]
                for part in parts:
                    scopes.append(_OpacityScope(part, False, next_pub, next_exp))
            elif kw == "mutual":
                scopes.append(_OpacityScope("", False, next_pub, next_exp))
            elif kw == "end":
                if not label:
                    if len(scopes) > 1:
                        scopes.pop()
                else:
                    parts = _split_scope_name(label)
                    count = len(parts)
                    if (
                        count
                        and len(scopes) - 1 >= count
                        and [s.label for s in scopes[-count:]] == parts
                    ):
                        del scopes[-count:]
                    elif len(scopes) > 1:
                        scopes.pop()
            continue

        if attr_cmd := _POSTHOC_ATTR_RE.match(tail):
            exp, no_exp, _, _ = _parse_attr_flags(attr_cmd.group(1))
            if exp and not no_exp:
                ns_prefix = ".".join(s.label for s in scopes if s.is_ns)
                for target in attr_cmd.group(2).split():
                    clean_target = _strip_universe_params(target)
                    posthoc_exposed.add(clean_target)
                    posthoc_exposed.add(_qualify(ns_prefix, clean_target))
            reset_pending_attrs()
            continue

        if decl_match := _DECL_KW_RE.match(tail):
            kind = " ".join(decl_match.group(1).split())
            after = (decl_match.group(2) or "").strip()
            outer = scopes[-1]
            is_public = (
                "private" not in modifiers
                and "local" not in modifiers
                and (outer.is_public or "public" in modifiers)
            )
            is_exposed = (outer.is_exposed or pending_expose) and not pending_no_expose
            h_simps = pending_simps
            h_simp = pending_simp
            to_add = pending_to_additive.copy()
            reset_pending_attrs()
            ns_prefix = ".".join(s.label for s in scopes if s.is_ns)
            body_indent = indent
            decl_offset = line_offsets[idx] + indent
            if not after:
                pending_decl = (
                    kind,
                    is_public,
                    is_exposed,
                    h_simps,
                    h_simp,
                    to_add,
                    ns_prefix,
                    lineno,
                    decl_offset,
                )
            else:
                record_decl(
                    kind,
                    after,
                    is_public,
                    is_exposed,
                    h_simps,
                    h_simp,
                    to_add,
                    ns_prefix,
                    lineno,
                    decl_offset,
                )
            continue

        if _BODY_KW_RE.match(tail):
            body_indent = indent
        reset_pending_attrs()

    findings: list[OpaqueDefFinding] = []
    for d in defs:
        if not d.is_public:
            continue
        if d.is_exposed or d.has_simps:
            continue
        if d.fqn in posthoc_exposed or d.short_name in posthoc_exposed:
            continue
        has_api = any(
            _matches_spec_or_eq_name(d, t) or _matches_equation_lemma(d, t)
            for t in pub_thms
        )
        if not has_api:
            findings.append(
                OpaqueDefFinding(
                    path=rel_path,
                    line=d.line,
                    name=d.short_name,
                    fqn=d.fqn,
                    reason=(
                        "public non-`@[expose]` `def` in a `module` file without a matching "
                        "public `*_spec`/`*_eq`/equation lemma; add `@[expose]` or verify a "
                        "public specification API"
                    ),
                )
            )
    return findings


def run_module_opacity_check(
    root: Path, diff: DiffInfo
) -> tuple[CheckResult, list[OpaqueDefFinding]]:
    """Scan added/modified `CslibFrontier/**/*.lean` `module` files for opaque public `def`s."""
    t0 = time.monotonic()
    candidates = [
        p
        for p in diff.present_changed
        if p.startswith("CslibFrontier/") and p.endswith(".lean") and (root / p).is_file()
    ]
    module_files = 0
    all_findings: list[OpaqueDefFinding] = []
    read_errors: list[str] = []

    for rel in candidates:
        try:
            text = (root / rel).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            read_errors.append(f"{rel}: {exc}")
            continue
        _, syn = masks(text)
        if MODULE_HEADER_RE.match(syn):
            module_files += 1
            all_findings.extend(scan_module_opacity(text, rel))

    dt = time.monotonic() - t0
    if read_errors:
        return (
            CheckResult(
                name="module-opacity",
                category="module-opacity",
                status="FAIL",
                blocking=True,
                duration_s=dt,
                summary=f"failed to read {len(read_errors)} changed Lean file(s)",
                details=tuple(read_errors[:MAX_DETAILS_SHOWN]),
            ),
            all_findings,
        )

    if not all_findings:
        return (
            CheckResult(
                name="module-opacity",
                category="module-opacity",
                status="PASS",
                blocking=False,
                duration_s=dt,
                summary=(
                    f"0 opaque public def(s) lacking _spec/_eq across {module_files} "
                    "changed module file(s)"
                ),
                extra={"module_files_scanned": module_files, "findings": []},
            ),
            [],
        )

    return (
        CheckResult(
            name="module-opacity",
            category="module-opacity",
            status="WARN",
            blocking=False,
            duration_s=dt,
            summary=(
                f"{len(all_findings)} public non-@[expose] def(s) without matching public "
                f"_spec/_eq lemma across {module_files} module file(s)"
            ),
            details=tuple(f.format_line() for f in all_findings[:MAX_DETAILS_SHOWN]),
            extra={
                "module_files_scanned": module_files,
                "findings": [f.to_dict() for f in all_findings],
            },
        ),
        all_findings,
    )


def _lean_name_literal(fqn: str) -> str:
    """Format an FQN as a safe Lean name literal (escaping non-simple components)."""
    parts = _split_scope_name(fqn)
    formatted: list[str] = []
    for part in parts:
        clean = part.strip("«»")
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", clean):
            formatted.append(clean)
        else:
            formatted.append(f"«{clean}»")
    return "`" + ".".join(formatted)


def run_module_import_probe(
    root: Path,
    findings: list[OpaqueDefFinding],
    *,
    skip_lean: bool,
    timeout: int = PROBE_TIMEOUT_S,
) -> CheckResult:
    """Optionally compile a temporary external `module` import probe via `lake env lean`."""
    if skip_lean:
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="SKIP",
            blocking=False,
            duration_s=0.0,
            summary="skipped (--skip-lean)",
        )
    if not findings:
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="PASS",
            blocking=False,
            duration_s=0.0,
            summary="0 candidate opaque def(s) to probe",
        )

    lake = shutil.which("lake")
    lib_dir = root / ".lake" / "build" / "lib" / "lean"
    if lake is None or not lib_dir.is_dir():
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="SKIP",
            blocking=False,
            duration_s=0.0,
            summary="probe skipped: `lake` or `.lake/build/lib/lean` build outputs unavailable",
        )

    by_path: dict[str, list[OpaqueDefFinding]] = {}
    for item in findings:
        by_path.setdefault(item.path, []).append(item)

    t0 = time.monotonic()
    confirmed_opaque: list[str] = []
    confirmed_exposed: list[str] = []
    missing_in_olean: list[str] = []
    probe_errors: list[str] = []
    unbuilt: list[str] = []

    with tempfile.TemporaryDirectory(prefix="preflight-opacity-probe-") as tmpdir:
        for idx, (rel, items) in enumerate(sorted(by_path.items())):
            mod = rel.removesuffix(".lean").replace("/", ".")
            olean = (lib_dir / rel.removesuffix(".lean")).with_suffix(".olean")
            if not olean.is_file():
                unbuilt.append(mod)
                continue
            names_arr = ", ".join(_lean_name_literal(f.fqn) for f in items)
            probe_src = (
                "module\n"
                f"import {mod}\n"
                "meta import Lean.Elab.Command\n\n"
                "run_cmd do\n"
                "  let env ← Lean.getEnv\n"
                f"  for n in #[{names_arr}] do\n"
                "    match env.find? n with\n"
                '    | none => Lean.logInfo m!"MISSING:{n}"\n'
                "    | some info =>\n"
                '      Lean.logInfo m!"{if info.hasValue then "EXPOSED" else "OPAQUE"}:{n}"\n'
            )
            probe_file = Path(tmpdir) / f"Probe{idx}.lean"
            probe_file.write_text(probe_src, encoding="utf-8")
            rc, stdout, stderr, _, err = _exec_subprocess(
                (lake, "env", "lean", str(probe_file)), root, timeout=timeout
            )
            if err is not None:
                probe_errors.append(f"{mod}: {err}")
                continue
            if rc != 0:
                msg = _first_meaningful_line(stdout, stderr, fallback=f"exit {rc}")
                probe_errors.append(f"{mod}: external module probe failed: {msg}")
                continue
            by_fqn = {f.fqn: f for f in items}
            for raw in stdout.splitlines():
                line = raw.strip()
                if line.startswith("OPAQUE:"):
                    fqn = line.removeprefix("OPAQUE:")
                    item = by_fqn.get(fqn)
                    loc = f"{item.path}:{item.line}" if item else rel
                    confirmed_opaque.append(f"{loc}: `{fqn}` confirmed opaque to external `module`")
                elif line.startswith("EXPOSED:"):
                    confirmed_exposed.append(line.removeprefix("EXPOSED:"))
                elif line.startswith("MISSING:"):
                    fqn = line.removeprefix("MISSING:")
                    missing_in_olean.append(f"{mod}: `{fqn}` missing from `.olean` (stale build?)")

    dt = time.monotonic() - t0
    if probe_errors:
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="FAIL",
            blocking=True,
            duration_s=dt,
            summary=f"{len(probe_errors)} external module probe error(s)",
            details=tuple(probe_errors[:MAX_DETAILS_SHOWN]),
        )
    if unbuilt and not confirmed_opaque and not confirmed_exposed and not missing_in_olean:
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="SKIP",
            blocking=False,
            duration_s=dt,
            summary=f"probe skipped: {len(unbuilt)} module(s) not built (e.g. `{unbuilt[0]}`)",
        )
    if confirmed_opaque or missing_in_olean:
        details = [*confirmed_opaque, *missing_in_olean]
        if unbuilt:
            details.append(f"Unbuilt module(s) skipped: {', '.join(unbuilt[:5])}")
        parts = []
        if confirmed_opaque:
            parts.append(f"{len(confirmed_opaque)} def(s) confirmed opaque")
        if missing_in_olean:
            parts.append(f"{len(missing_in_olean)} missing in stale .olean")
        return CheckResult(
            name="module-opacity-probe",
            category="module-opacity",
            status="WARN",
            blocking=False,
            duration_s=dt,
            summary=", ".join(parts),
            details=tuple(details[:MAX_DETAILS_SHOWN]),
            extra={
                "confirmed_opaque": confirmed_opaque,
                "confirmed_exposed": confirmed_exposed,
                "missing_in_olean": missing_in_olean,
                "unbuilt_modules": unbuilt,
            },
        )
    return CheckResult(
        name="module-opacity-probe",
        category="module-opacity",
        status="PASS",
        blocking=False,
        duration_s=dt,
        summary=f"all {len(confirmed_exposed)} probed def(s) exposed externally",
        extra={"confirmed_exposed": confirmed_exposed, "unbuilt_modules": unbuilt},
    )


# --- Check 5: Repo hygiene & PR metadata --------------------------------------------------------


def _is_metadata_path(path: str) -> bool:
    return (
        path in ("AGENTS.md", "ROADMAP.md", "references.bib")
        or path.startswith("roadmap/")
        or is_subtree_agents_md(path)
    )


def run_hygiene_and_metadata_checks(
    root: Path,
    diff: DiffInfo,
    *,
    pr_body_path: Path | None,
    timeout: int,
) -> list[CheckResult]:
    """Run repo hygiene ratchets and optional `--pr-body` strict metadata checks."""
    results: list[CheckResult] = []
    merge_base = diff.merge_base
    changed_all = diff.all_changed
    changed_lean_hygiene = [
        p
        for p in diff.present_changed
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
        and (root / p).is_file()
    ]
    changed_lean_lib = [
        p for p in changed_all if p.startswith("CslibFrontier/") and p.endswith(".lean")
    ]
    changed_metadata = any(_is_metadata_path(p) for p in changed_all)
    changed_enc_base = "scripts/encoding_readability_baseline.json" in changed_all

    # 5a. check_hygiene.py (source + metadata)
    hygiene_script = root / "scripts" / "check_hygiene.py"
    if not hygiene_script.is_file():
        results.append(
            _missing_script_result("hygiene", "hygiene", "check_hygiene.py", blocking=True)
        )
        results.append(
            _missing_script_result(
                "hygiene-added-lines", "hygiene", "check_hygiene.py", blocking=True
            )
        )
    else:
        if changed_lean_hygiene or changed_metadata:
            h_args: list[str] = ["--check-simp"]
            if changed_metadata:
                h_args.append("--check-metadata")
            h_args.extend(changed_lean_hygiene)
            cmd = (sys.executable, "-B", str(hygiene_script), *h_args)
            results.append(
                _run_blocking_subprocess("hygiene", "hygiene", cmd, root, timeout=timeout)
            )
        else:
            results.append(
                CheckResult(
                    name="hygiene",
                    category="hygiene",
                    status="PASS",
                    blocking=True,
                    duration_s=0.0,
                    summary="0 changed Lean or metadata file(s)",
                )
            )
        # 5b. check_hygiene.py --added-only --base <base> --max-lines 2000 --lines-only
        lines_cmd = (
            sys.executable,
            "-B",
            str(hygiene_script),
            "--added-only",
            "--base",
            merge_base,
            "--max-lines",
            "2000",
            "--lines-only",
        )
        results.append(
            _run_blocking_subprocess(
                "hygiene-added-lines", "hygiene", lines_cmd, root, timeout=timeout
            )
        )

    # 5c. check_root_namespaces.py --base <base>
    rn_script = root / "scripts" / "check_root_namespaces.py"
    if not rn_script.is_file():
        results.append(
            _missing_script_result(
                "root-namespaces", "hygiene", "check_root_namespaces.py", blocking=True
            )
        )
    else:
        cmd = (sys.executable, "-B", str(rn_script), "--base", merge_base)
        results.append(
            _run_blocking_subprocess("root-namespaces", "hygiene", cmd, root, timeout=timeout)
        )

    # 5d. check_foundations_layering.py --base <base>
    fl_script = root / "scripts" / "check_foundations_layering.py"
    if not fl_script.is_file():
        results.append(
            _missing_script_result(
                "foundations-layering", "hygiene", "check_foundations_layering.py", blocking=True
            )
        )
    else:
        cmd = (sys.executable, "-B", str(fl_script), "--base", merge_base)
        results.append(
            _run_blocking_subprocess("foundations-layering", "hygiene", cmd, root, timeout=timeout)
        )

    # 5e. check_encoding_readability.py --base <base> (only when library Lean or baseline changed)
    er_script = root / "scripts" / "check_encoding_readability.py"
    if not er_script.is_file():
        results.append(
            _missing_script_result(
                "encoding-readability", "hygiene", "check_encoding_readability.py", blocking=True
            )
        )
    elif changed_lean_lib or changed_enc_base:
        cmd = (sys.executable, "-B", str(er_script), "--base", merge_base)
        results.append(
            _run_blocking_subprocess("encoding-readability", "hygiene", cmd, root, timeout=timeout)
        )
    else:
        results.append(
            CheckResult(
                name="encoding-readability",
                category="hygiene",
                status="PASS",
                blocking=True,
                duration_s=0.0,
                summary="0 changed CslibFrontier/ file(s)",
            )
        )

    # 5f & 5g. PR metadata checks (`--pr-body FILE`)
    if pr_body_path is None:
        results.append(
            CheckResult(
                name="pr-quality-pass",
                category="pr-metadata",
                status="SKIP",
                blocking=True,
                duration_s=0.0,
                summary="skipped (pass --pr-body FILE to check)",
            )
        )
        results.append(
            CheckResult(
                name="pr-names",
                category="pr-metadata",
                status="SKIP",
                blocking=True,
                duration_s=0.0,
                summary="skipped (pass --pr-body FILE to check)",
            )
        )
    else:
        qp_script = root / "scripts" / "check_quality_pass.py"
        if not qp_script.is_file():
            results.append(
                _missing_script_result(
                    "pr-quality-pass", "pr-metadata", "check_quality_pass.py", blocking=True
                )
            )
        else:
            cmd = (
                sys.executable,
                "-B",
                str(qp_script),
                "--file",
                str(pr_body_path),
                "--base",
                merge_base,
                "--strict",
            )
            rc, stdout, stderr, dt, err = _exec_subprocess(cmd, root, timeout=timeout)
            if err is not None or rc != 0:
                combined = (stdout + ("\n" + stderr if stderr else "")).strip()
                results.append(
                    CheckResult(
                        name="pr-quality-pass",
                        category="pr-metadata",
                        status="FAIL",
                        blocking=True,
                        duration_s=dt,
                        summary=err
                        or _first_meaningful_line(
                            stdout, stderr, fallback=f"exited with status {rc}"
                        ),
                        details=(err,) if err else _nonblank_lines(combined),
                        command=cmd,
                        returncode=rc,
                    )
                )
            elif "quality pass notice" in stdout.lower():
                results.append(
                    CheckResult(
                        name="pr-quality-pass",
                        category="pr-metadata",
                        status="WARN",
                        blocking=False,
                        duration_s=dt,
                        summary=_first_meaningful_line(stdout, stderr, fallback="format advisory"),
                        details=_nonblank_lines(stdout),
                        command=cmd,
                        returncode=rc,
                    )
                )
            else:
                results.append(
                    CheckResult(
                        name="pr-quality-pass",
                        category="pr-metadata",
                        status="PASS",
                        blocking=True,
                        duration_s=dt,
                        summary=_first_meaningful_line(
                            stdout, stderr, fallback="non-library PR or Q1-Q5 complete"
                        ),
                        command=cmd,
                        returncode=rc,
                    )
                )

        pn_script = root / "scripts" / "check_pr_names.py"
        if not pn_script.is_file():
            results.append(
                _missing_script_result(
                    "pr-names", "pr-metadata", "check_pr_names.py", blocking=True
                )
            )
        else:
            cmd = (
                sys.executable,
                "-B",
                str(pn_script),
                "--file",
                str(pr_body_path),
                "--base",
                merge_base,
                "--strict",
            )
            results.append(
                _run_blocking_subprocess("pr-names", "pr-metadata", cmd, root, timeout=timeout)
            )

    return results


# --- Check 6: Feature-PR Entries/ advisory ------------------------------------------------------


def check_entries_split_advisory(diff: DiffInfo) -> CheckResult:
    """Warn if a PR modifies both `CslibFrontier/` and `CslibFrontierResults/Entries/`."""
    lib_files = [p for p in diff.all_changed if p.startswith("CslibFrontier/")]
    entry_files = [p for p in diff.all_changed if p.startswith("CslibFrontierResults/Entries/")]
    if lib_files and entry_files:
        details = [
            "Recommendation: split `CslibFrontierResults/Entries/` changes into a separate "
            "registry PR so Lean library code is not blocked on primary-source verification.",
            *(f"Entry file: {p}" for p in entry_files[: MAX_DETAILS_SHOWN - 1]),
        ]
        return CheckResult(
            name="entries-split-advisory",
            category="pr-scope",
            status="WARN",
            blocking=False,
            duration_s=0.0,
            summary=(
                f"PR touches {len(lib_files)} `CslibFrontier/` file(s) AND "
                f"{len(entry_files)} `CslibFrontierResults/Entries/` file(s); consider splitting"
            ),
            details=tuple(details),
            extra={"library_files": lib_files, "entry_files": entry_files},
        )
    return CheckResult(
        name="entries-split-advisory",
        category="pr-scope",
        status="PASS",
        blocking=False,
        duration_s=0.0,
        summary="no mixed CslibFrontier/ + CslibFrontierResults/Entries/ changes",
        extra={"library_files": lib_files, "entry_files": entry_files},
    )


# --- Evaluation, Rendering & CLI ----------------------------------------------------------------


def evaluate_passed(results: list[CheckResult], *, strict: bool) -> bool:
    if any(r.status == "FAIL" for r in results):
        return False
    if strict and any(r.status == "WARN" for r in results):
        return False
    return True


def build_json_payload(
    diff: DiffInfo,
    results: list[CheckResult],
    *,
    strict: bool,
    skip_lean: bool,
    check_imports: bool,
    elapsed_s: float,
) -> dict[str, Any]:
    passed = evaluate_passed(results, strict=strict)
    by_name = {r.name: r for r in results}
    pl_extra = by_name.get("proof-lengths").extra if "proof-lengths" in by_name else {}
    op_extra = by_name.get("module-opacity").extra if "module-opacity" in by_name else {}
    ent_res = by_name.get("entries-split-advisory")
    return {
        "schema_version": SCHEMA_VERSION,
        "verdict": "PASS" if passed else "FAIL",
        "passed": passed,
        "strict": strict,
        "skip_lean": skip_lean,
        "check_imports": check_imports,
        "elapsed_s": round(elapsed_s, 3),
        "base_ref": diff.base_ref,
        "merge_base": diff.merge_base,
        "changed_files": {
            "added": list(diff.added),
            "modified": list(diff.modified),
            "deleted": list(diff.deleted),
        },
        "counts": {
            "pass": sum(1 for r in results if r.status == "PASS"),
            "warn": sum(1 for r in results if r.status == "WARN"),
            "fail": sum(1 for r in results if r.status == "FAIL"),
            "skip": sum(1 for r in results if r.status == "SKIP"),
        },
        "highlights": {
            "standalone_proofs_over_100": pl_extra.get("standalone_over_100", []),
            "private_split_chains_over_100": pl_extra.get("private_splits_over_100", []),
            "opaque_module_defs": op_extra.get("findings", []),
            "mixed_entries_advisory": bool(ent_res and ent_res.status == "WARN"),
        },
        "checks": [r.to_dict() for r in results],
    }


def _colorize(text: str, code: str, *, use_color: bool) -> str:
    return f"\033[{code}m{text}\033[0m" if use_color else text


def render_terminal_report(
    diff: DiffInfo,
    results: list[CheckResult],
    *,
    strict: bool,
    skip_lean: bool,
    elapsed_s: float,
    use_color: bool,
) -> str:
    passed = evaluate_passed(results, strict=strict)
    verdict_raw = "PASS" if passed else "FAIL"
    verdict = _colorize(verdict_raw, "1;32" if passed else "1;31", use_color=use_color)
    status_colors = {"PASS": "32", "WARN": "33", "FAIL": "1;31", "SKIP": "36"}

    name_w = max(24, *(len(r.name) for r in results)) if results else 24
    header = (
        f"Pre-PR Preflight Report: {verdict} ({elapsed_s:.2f}s)\n"
        f"Base: {diff.base_ref} ({diff.merge_base[:10]}) | "
        f"Files: {len(diff.all_changed)} (+{len(diff.added)} ~{len(diff.modified)} "
        f"-{len(diff.deleted)}) | "
        f"Strict: {'on' if strict else 'off'} | "
        f"Skip-Lean: {'on' if skip_lean else 'off'}"
    )
    sep = "-" * (name_w + 56)
    lines = [
        header,
        "",
        f"{'Check':<{name_w}}  {'Status':<6}  {'Time':>6}  Summary",
        sep,
    ]
    for r in results:
        st_padded = f"{r.status:<6}"
        st_colored = _colorize(st_padded, status_colors.get(r.status, "0"), use_color=use_color)
        summary = " ".join(r.summary.split())
        if len(summary) > 96:
            summary = summary[:95] + "…"
        lines.append(f"{r.name:<{name_w}}  {st_colored}  {r.duration_s:5.2f}s  {summary}")
    lines.append(sep)
    counts = {k: sum(1 for r in results if r.status == k) for k in ("PASS", "WARN", "FAIL", "SKIP")}
    lines.append(
        f"Totals: {counts['PASS']} pass, {counts['WARN']} warn, "
        f"{counts['FAIL']} fail, {counts['SKIP']} skip"
    )

    flagged = [r for r in results if r.status in ("FAIL", "WARN") and r.details]
    if flagged:
        lines.extend(["", _colorize("Findings & Advisories:", "1", use_color=use_color)])
        # Show blocking FAILs before advisory WARNs.
        ordered = sorted(flagged, key=lambda r: (0 if r.status == "FAIL" else 1))
        for r in ordered:
            tag = _colorize(r.status, status_colors.get(r.status, "0"), use_color=use_color)
            lines.append(f"\n[{tag}] {r.name}:")
            for detail in r.details[:MAX_DETAILS_SHOWN]:
                lines.append(f"  - {detail}")
    return "\n".join(lines) + "\n"


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Single-command pre-PR author preflight CLI orchestrating proof-length, "
            "frontier-lint, duplication, external-module opacity, repo hygiene, and PR metadata "
            "checks."
        )
    )
    parser.add_argument(
        "--base",
        default="origin/main",
        help="comparison base git ref (default: origin/main)",
    )
    parser.add_argument(
        "--pr-body",
        default=None,
        metavar="FILE",
        help="optional PR description Markdown file ('-' for stdin) for strict metadata checks",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit machine-readable JSON report to stdout",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="treat advisory warnings (WARN) as blocking failures (exit 1)",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help=(
            "skip checks requiring compiled Lean outputs "
            "(`frontier_lint`, `parallel_defs`, probes)"
        ),
    )
    parser.add_argument(
        "--check-imports",
        action="store_true",
        help="compile a temporary external `module` import probe for flagged opaque public defs",
    )
    parser.add_argument(
        "--no-color",
        action="store_true",
        help="disable ANSI terminal colors in summary output",
    )
    parser.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=DEFAULT_JOBS,
        help=f"parallel worker threads for subprocess checks (default: {DEFAULT_JOBS})",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=DEFAULT_SUBPROCESS_TIMEOUT_S,
        metavar="SECONDS",
        help=f"per-check subprocess timeout in seconds (default: {DEFAULT_SUBPROCESS_TIMEOUT_S})",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository checkout root (default: checkout containing this script)",
    )
    return parser


def _prepare_pr_body_file(spec: str | None) -> tuple[Path | None, Path | None]:
    """Return `(usable_path, temp_file_to_unlink)` for `--pr-body`."""
    if spec is None:
        return None, None
    if spec == "-":
        try:
            content = sys.stdin.read()
        except (OSError, UnicodeDecodeError) as exc:
            raise PreflightError(f"cannot read --pr-body from stdin: {exc}") from exc
        with tempfile.NamedTemporaryFile(
            "w", prefix="preflight-pr-body-", suffix=".md", encoding="utf-8", delete=False
        ) as fh:
            fh.write(content)
            tmp_path = Path(fh.name)
        return tmp_path, tmp_path
    path = Path(spec)
    if not path.is_file():
        raise PreflightError(f"--pr-body file not found: {spec}")
    try:
        path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise PreflightError(f"cannot read --pr-body {spec!r}: {exc}") from exc
    return path.resolve(), None


def run_preflight(
    root: Path,
    *,
    base_ref: str = "origin/main",
    pr_body_path: Path | None = None,
    skip_lean: bool = False,
    check_imports: bool = False,
    jobs: int = DEFAULT_JOBS,
    timeout: int = DEFAULT_SUBPROCESS_TIMEOUT_S,
) -> tuple[DiffInfo, list[CheckResult]]:
    """Execute all configured preflight checks and return `(diff_info, results)`."""
    diff = collect_diff_info(root, base_ref)

    def _run_opacity_group() -> list[CheckResult]:
        opacity_res, opacity_findings = run_module_opacity_check(root, diff)
        out = [opacity_res]
        if check_imports:
            out.append(
                run_module_import_probe(
                    root,
                    opacity_findings,
                    skip_lean=skip_lean,
                    timeout=min(timeout, PROBE_TIMEOUT_S),
                )
            )
        return out

    groups: list[tuple[str, Any]] = [
        ("proof-lengths", lambda: [run_proof_lengths(root, diff.merge_base, timeout=timeout)]),
        (
            "frontier-lint",
            lambda: run_frontier_lint_checks(
                root, diff.merge_base, skip_lean=skip_lean, timeout=timeout
            ),
        ),
        (
            "duplication",
            lambda: run_duplication_checks(
                root, diff.merge_base, skip_lean=skip_lean, timeout=timeout
            ),
        ),
        ("module-opacity", _run_opacity_group),
        (
            "hygiene-metadata",
            lambda: run_hygiene_and_metadata_checks(
                root, diff, pr_body_path=pr_body_path, timeout=timeout
            ),
        ),
        ("entries-split", lambda: [check_entries_split_advisory(diff)]),
    ]

    workers = max(1, min(jobs, len(groups)))
    if workers == 1:
        results: list[CheckResult] = []
        for _, fn in groups:
            results.extend(fn())
        return diff, results

    by_group: dict[str, list[CheckResult]] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(fn): key for key, fn in groups}
        for fut in as_completed(futures):
            by_group[futures[fut]] = fut.result()
    results = []
    for key, _ in groups:
        results.extend(by_group[key])
    return diff, results


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    if args.timeout < 1:
        parser.error("--timeout must be at least 1")

    root = args.root.resolve()
    t_start = time.monotonic()
    temp_body: Path | None = None
    try:
        body_path, temp_body = _prepare_pr_body_file(args.pr_body)
        diff, results = run_preflight(
            root,
            base_ref=args.base,
            pr_body_path=body_path,
            skip_lean=args.skip_lean,
            check_imports=args.check_imports,
            jobs=args.jobs,
            timeout=args.timeout,
        )
        elapsed = time.monotonic() - t_start
        if args.json:
            payload = build_json_payload(
                diff,
                results,
                strict=args.strict,
                skip_lean=args.skip_lean,
                check_imports=args.check_imports,
                elapsed_s=elapsed,
            )
            sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
        else:
            use_color = (
                sys.stdout.isatty()
                and not args.no_color
                and not os.environ.get("NO_COLOR")
            )
            sys.stdout.write(
                render_terminal_report(
                    diff,
                    results,
                    strict=args.strict,
                    skip_lean=args.skip_lean,
                    elapsed_s=elapsed,
                    use_color=use_color,
                )
            )
        return 0 if evaluate_passed(results, strict=args.strict) else 1
    except PreflightError as exc:
        print(f"preflight_pr: error: {exc}", file=sys.stderr)
        return 2
    finally:
        if temp_body is not None:
            temp_body.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
