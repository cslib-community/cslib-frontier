#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fast pre-push preflight gate catching common mechanical `REQUEST_CHANGES` traps.

Usage:
  python3 scripts/pr_preflight.py [--base origin/main] [--title "feat(Area): ..."] \\
      [--body-file pr_body.md] [--jobs 4] [--require-noreply] [--json]

Run BEFORE `git push` / `gh pr create` to verify:
1. Branch sanity & title/body-vs-diff coherence: non-empty diff since `--base`, clean working
   tree advisory, and verification that the scope/files/symbols advertised in `--title` and
   `--body-file` are actually touched by the branch diff (catching mis-pushed branches immediately).
2. `Quality pass:` (`Q1`–`Q5`) completeness on `--body-file` via `scripts/check_quality_pass.py`.
3. Scope coherence & stacked-chain limits: flags unrelated top-level `CslibFrontier/` areas with
   no shared imports in changed files, validates `Depends-on:` syntax (`scripts/queue_depends.py`),
   and checks stacked-chain depth (`<= 3` layers per `policy/review.md#stacked-chains`).
4. Parallel chained fast repository checks (`check_hygiene.py`, `check_root_namespaces.py`,
   `check_changed_files.py --source-only`, `check_encoding_readability.py`,
   `check_foundations_layering.py`, `check_hub_impact.py`, `proof_lengths.py`,
   `results_registry.py --from-source`, `check_bib_sources.py --check`, and
   `check_operator_manual.py` when `manual/` files change).
5. Author/committer identity hygiene and zero leftover merge conflict markers or forbidden Lean
   constructs (`sorry`, `admit`, `native_decide`, custom `axiom`, `opaque` in `CslibFrontier/`).

Exit codes: 0 when all blocking checks pass, 1 when any blocking check fails, 2 on usage/git error.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import check_hub_impact as chi  # noqa: E402
import check_quality_pass as cqp  # noqa: E402
from proof_lengths import masks  # noqa: E402
import queue_depends as qd  # noqa: E402

SCHEMA_VERSION = 1
DEFAULT_MAX_STACK_DEPTH = 3
LARGE_FILE_COUNT_WARN = 30
LARGE_LEAN_ADD_LINES_WARN = 3000
MAX_UNSQUASHED_COMMITS_WARN = 20

# Generic conventional-commit scopes that do not name a specific directory or Lean module path.
GENERIC_SCOPES = frozenset({
    "all", "build", "chore", "ci", "deps", "bump", "doc", "docs", "infra",
    "lib", "library", "meta", "misc", "policy", "refactor", "repo", "style",
    "test", "tests", "workflow", "workflows",
})

# Short directory aliases commonly used as conventional scopes.
SCOPE_PATH_ALIASES: dict[str, tuple[str, ...]] = {
    "scripts": ("scripts/",),
    "manual": ("manual/",),
    "tools": ("tools/",),
    "guide": ("guide/",),
    "results": ("CslibFrontierResults/", "results/"),
    "registry": ("CslibFrontierResults/",),
    "docbuild": ("docbuild/",),
}

# Well-known boilerplate or validation tool filenames excluded from body-vs-diff file checks
# unless the PR itself modifies `scripts/`.
BOILERPLATE_FILES = frozenset({
    "AGENTS.md", "CONTRIBUTING.md", "README.md", "ROADMAP.md",
    "review.md", "taste.md", "statements.md", "workflow.md", "build-and-files.md",
    "check_hygiene.py", "check_root_namespaces.py", "check_changed_files.py",
    "check_encoding_readability.py", "check_foundations_layering.py",
    "check_hub_impact.py", "check_bib_sources.py", "check_operator_manual.py",
    "check_quality_pass.py", "check_docs.py", "check_restack.py",
    "check_reduction_witnesses.py", "check_security_premises.py",
    "check_hardness_assumptions.py", "proof_lengths.py", "results_registry.py",
    "parallel_defs.py", "proof_copies.py", "frontier_lint.py", "queue_pr.py",
    "quick_check.py", "full_check.py", "check.sh", "Axioms.lean",
})

# Common keywords, tactics, axioms, and built-in types excluded from body symbol-vs-diff checks.
IGNORED_SYMBOLS = frozenset({
    # Lean keywords & tactics
    "abbrev", "alias", "axiom", "by", "class", "def", "deriving", "do", "else", "end",
    "example", "export", "extends", "fun", "have", "if", "import", "in", "inductive",
    "instance", "lemma", "let", "match", "module", "mutual", "namespace", "noncomputable",
    "open", "opaque", "private", "protected", "public", "section", "show", "sorry",
    "structure", "suffices", "then", "theorem", "universe", "variable", "where", "with",
    "simp", "simp_all", "simp_rw", "dsimp", "grind", "omega", "linarith", "nlinarith",
    "norm_num", "ring", "ring_nf", "aesop", "decide", "native_decide", "fun_prop",
    "gcongr", "positivity", "tauto", "exact", "apply", "rfl", "trivial", "cases",
    "induction", "rintro", "obtain", "rcases", "constructor", "ext", "congr", "rw",
    "split_ifs", "push_neg", "push_cast", "norm_cast", "field_simp", "fin_cases",
    "interval_cases", "by_cases", "by_contra", "set_option", "maxHeartbeats", "maxRecDepth",
    "autoImplicit", "expose", "reducible", "semireducible", "irreducible",
    "enc_structure", "enc_inductive", "dec_structure", "dec_inductive", "port_equiv",
    # Standard axioms & core types
    "propext", "Classical.choice", "Quot.sound", "sorryAx",
    "Type", "Prop", "Sort", "Nat", "Int", "Rat", "Real", "NNReal", "ENNReal", "Bool",
    "Char", "String", "Unit", "True", "False", "List", "Array", "Option", "Fin", "Set",
    "Finset", "Fintype", "PMF", "ProbComp", "OracleComp", "Subtype", "Sigma", "Prod",
    "Sum", "Equiv", "Function", "Decidable", "DecidableEq", "Inhabited", "Nonempty",
    "Path", "Json", "Expr", "Name", "Level", "ModuleData", "ConstantInfo",
    # Common tooling/workflow identifiers
    "lake", "lean", "mk_all", "lint", "lint-style", "checkInitImports", "runLinter",
    "CslibFrontier", "CslibFrontierTests", "CslibFrontierResults", "Cslib", "Mathlib",
    "Batteries", "Std", "Init", "Lean", "HEAD", "main", "origin",
})

CONVENTIONAL_TITLE_RE = re.compile(
    r"^(?P<type>[a-zA-Z]+)(?:\((?P<scope>[^)]+)\))?!?:\s*(?P<subject>.+)$"
)
BACKTICK_SPAN_RE = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)", re.S)
REPO_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_./-])"
    r"((?:CslibFrontier(?:Tests|Results)?|scripts|manual|tools|guide|docbuild|\.github)/"
    r"[A-Za-z0-9_./-]+\.(?:lean|py|sh|md|json|yml|yaml|toml|bib))"
    r"(?![A-Za-z0-9_/-])"
)
BASENAME_FILE_RE = re.compile(r"^[A-Za-z0-9_.-]+\.(?:lean|py|sh|bib)$")
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
HYPOTHESIS_RE = re.compile(r"^h(?:[a-z]{0,2}[A-Z0-9_']|[a-z]{0,3})$|^this$")
BOILERPLATE_HEADING_RE = re.compile(
    r"^#{1,6}\s+(?:Validation|AI assistance|Limitations|Testing|Checklist)\b",
    re.I | re.M,
)
QUALITY_PASS_HEADING_RE = re.compile(
    r"^(?:#{1,6}\s+)?(?:\*\*|`)?Quality\s+pass(?:\s*\([^)]*\))?:?(?:\*\*|`)?\s*$",
    re.I | re.M,
)

EMAIL_RE = re.compile(r"^[^@\s<>]+@[^@\s<>]+\.[^@\s<>]+$")
DISALLOWED_EMAIL_DOMAINS = (
    "localhost",
    ".local",
    ".internal",
    ".invalid",
    ".corp.",
    "example.com",
    "example.org",
    "example.net",
)

CONFLICT_OPEN_RE = re.compile(r"^<{7}(?: |$)")
CONFLICT_CLOSE_RE = re.compile(r"^>{7}(?: |$)")
CONFLICT_BASE_RE = re.compile(r"^\|{7}(?: |$)")
CONFLICT_MID_RE = re.compile(r"^={7}$")
CODE_SUFFIXES = frozenset({
    ".lean", ".py", ".sh", ".toml", ".json", ".yml", ".yaml", ".bib", ".js", ".ts", ".cjs",
})

FORBIDDEN_LEAN_TOKEN_RE = re.compile(r"\b(sorry|admit|native_decide)\b")
CUSTOM_AXIOM_LINE_RE = re.compile(
    r"^\s*(?:@\[(?:[^\[\]\n]|\[[^\[\]\n]*\])*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|scoped|local)\s+)*axiom\b"
)
OPAQUE_LINE_RE = re.compile(
    r"^\s*(?:@\[(?:[^\[\]\n]|\[[^\[\]\n]*\])*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|scoped|local)\s+)*opaque\b"
)


class PreflightError(Exception):
    """Operational error (invalid arguments, unreadable files, or broken git state)."""


@dataclass(frozen=True)
class CheckResult:
    """Structured outcome of a single preflight check."""

    name: str
    status: str  # PASS, WARN, FAIL, SKIP
    duration_s: float
    summary: str
    details: tuple[str, ...] = ()
    advisory: bool = False

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class CommitInfo:
    """Git commit metadata for commits since the comparison base."""

    sha: str
    author_name: str
    author_email: str
    committer_name: str
    committer_email: str
    subject: str


@dataclass(frozen=True)
class DiffSnapshot:
    """Changed files, commit list, and diff text for the branch under preflight."""

    base_ref: str
    merge_base: str
    head_ref: str | None
    branch: str
    is_dirty: bool
    commits: tuple[CommitInfo, ...]
    added: tuple[str, ...]
    modified: tuple[str, ...]
    deleted: tuple[str, ...]
    untracked: tuple[str, ...]
    diff_text: str

    @property
    def all_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified) | set(self.deleted)))

    @property
    def present_changed(self) -> tuple[str, ...]:
        return tuple(sorted(set(self.added) | set(self.modified)))


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
    )


def resolve_merge_base(root: Path, base_ref: str, head_ref: str = "HEAD") -> str:
    res = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if res.returncode != 0:
        raise PreflightError(f"cannot resolve base ref {base_ref!r}: {res.stderr.strip()}")
    base_sha = res.stdout.strip()
    hres = _git(root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}")
    if hres.returncode != 0:
        raise PreflightError(f"cannot resolve head ref {head_ref!r}: {hres.stderr.strip()}")
    mb = _git(root, "merge-base", base_sha, hres.stdout.strip())
    return mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha


def collect_diff_snapshot(
    root: Path, base_ref: str, *, head_ref: str | None = None
) -> DiffSnapshot:
    """Gather commits, changed files, working-tree status, and unified diff against `base_ref`."""
    target_head = head_ref or "HEAD"
    mb = resolve_merge_base(root, base_ref, target_head)

    br = _git(root, "symbolic-ref", "--short", "-q", "HEAD")
    branch = br.stdout.strip() if br.returncode == 0 and br.stdout.strip() else "(detached)"

    status_proc = _git(root, "status", "--porcelain")
    is_dirty = bool(status_proc.stdout.strip()) if head_ref is None else False

    log_proc = _git(
        root,
        "log",
        "--format=%H%x1f%an%x1f%ae%x1f%cn%x1f%ce%x1f%s%x1e",
        f"{mb}..{target_head}",
    )
    if log_proc.returncode != 0:
        raise PreflightError(f"git log failed: {log_proc.stderr.strip()}")
    commits: list[CommitInfo] = []
    for raw_rec in log_proc.stdout.split("\x1e"):
        rec = raw_rec.strip("\r\n")
        if not rec:
            continue
        parts = rec.split("\x1f")
        if len(parts) == 6:
            commits.append(CommitInfo(*parts))

    ns_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", mb]
    if head_ref is not None:
        ns_args.append(head_ref)
    ns_args.append("--")
    ns_proc = _git(root, *ns_args)
    if ns_proc.returncode != 0:
        raise PreflightError(f"git diff --name-status failed: {ns_proc.stderr.strip()}")
    fields = ns_proc.stdout.split("\0")
    added: set[str] = set()
    modified: set[str] = set()
    deleted: set[str] = set()
    for st, rel in zip(fields[0::2], fields[1::2]):
        if not rel:
            continue
        if st == "A":
            added.add(rel)
        elif st == "D":
            deleted.add(rel)
        elif st in ("M", "T"):
            modified.add(rel)

    untracked: set[str] = set()
    if head_ref is None:
        u_proc = _git(root, "ls-files", "--others", "--exclude-standard", "-z")
        if u_proc.returncode == 0:
            for rel in u_proc.stdout.split("\0"):
                if rel:
                    untracked.add(rel)
                    added.add(rel)

    diff_args = ["diff", "--no-ext-diff", "--no-renames", "-U0", mb]
    if head_ref is not None:
        diff_args.append(head_ref)
    diff_args.append("--")
    diff_proc = _git(root, *diff_args)
    if diff_proc.returncode != 0:
        raise PreflightError(f"git diff failed: {diff_proc.stderr.strip()}")

    return DiffSnapshot(
        base_ref=base_ref,
        merge_base=mb,
        head_ref=head_ref,
        branch=branch,
        is_dirty=is_dirty,
        commits=tuple(commits),
        added=tuple(sorted(added)),
        modified=tuple(sorted(modified)),
        deleted=tuple(sorted(deleted)),
        untracked=tuple(sorted(untracked)),
        diff_text=diff_proc.stdout,
    )


def _searchable_diff_corpus(root: Path, snap: DiffSnapshot) -> str:
    """Build combined searchable text from changed file paths, unified diff, and untracked files."""
    parts = ["\n".join(snap.all_changed), snap.diff_text]
    for rel in snap.untracked:
        p = root / rel
        if p.is_file():
            try:
                parts.append(p.read_text(encoding="utf-8", errors="replace"))
            except OSError:
                pass
    return "\n".join(parts)


# --- Check 1: Branch sanity & title/body-vs-diff alignment --------------------------------------


def check_branch_sanity(snap: DiffSnapshot, *, require_clean: bool = False) -> CheckResult:
    t0 = time.monotonic()
    details: list[str] = []
    if not snap.all_changed:
        return CheckResult(
            name="branch-sanity",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"empty diff against `{snap.base_ref}` ({snap.merge_base[:10]})",
            details=("No files added, modified, or deleted relative to base.",),
        )

    status = "PASS"
    if snap.branch in ("main", "master") and snap.head_ref is None:
        status = "FAIL" if require_clean else "WARN"
        details.append(f"Working directly on `{snap.branch}`; create a feature branch before pushing.")
    if snap.is_dirty:
        status = "FAIL" if require_clean else "WARN"
        details.append(
            "Uncommitted working-tree changes present; commit or clean before `git push`."
        )
    if not snap.commits and snap.head_ref is None:
        details.append("0 commits ahead of base (changes exist only in working tree).")
    summary = (
        f"{len(snap.commits)} commit(s), {len(snap.all_changed)} file(s) "
        f"(+{len(snap.added)} ~{len(snap.modified)} -{len(snap.deleted)}) on `{snap.branch}`"
    )
    return CheckResult(
        name="branch-sanity",
        status=status,
        duration_s=time.monotonic() - t0,
        summary=summary,
        details=tuple(details),
    )


def _extract_scope_tokens(scope: str) -> list[str]:
    raw = re.split(r"[/,:\s]+", scope.strip())
    return [tok for tok in raw if tok and tok.lower() not in GENERIC_SCOPES and len(tok) >= 2]


def _token_matches_paths(token: str, paths: tuple[str, ...]) -> bool:
    low = token.lower()
    aliases = SCOPE_PATH_ALIASES.get(low)
    if aliases:
        return any(p.startswith(aliases) for p in paths)
    return any(low in p.lower() for p in paths)


def _extract_backtick_tokens(text: str) -> list[str]:
    tokens: list[str] = []
    for match in BACKTICK_SPAN_RE.finditer(text):
        tok = match.group(2).strip()
        if tok and "\n" not in tok and " " not in tok:
            tokens.append(tok)
    return tokens


def _is_candidate_symbol(token: str) -> bool:
    if token in IGNORED_SYMBOLS or token.startswith("-"):
        return False
    if "/" in token or BASENAME_FILE_RE.fullmatch(token):
        return False
    if not IDENT_RE.fullmatch(token):
        return False
    if HYPOTHESIS_RE.fullmatch(token):
        return False
    if token.isupper() and len(token) <= 6:
        return False
    # Ignore short bare lowercase prose/variable words without underscore or dot.
    if token.islower() and "_" not in token and "." not in token:
        return False
    if len(token) <= 2:
        return False
    return True


def _symbol_in_corpus(symbol: str, corpus: str, paths_blob: str) -> bool:
    if symbol in corpus or symbol in paths_blob:
        return True
    if "." in symbol:
        tail = symbol.rsplit(".", 1)[-1]
        if len(tail) >= 3 and re.search(rf"(?<![A-Za-z0-9_]){re.escape(tail)}(?![A-Za-z0-9_])", corpus):
            return True
    return False


def check_title_alignment(
    title: str | None, snap: DiffSnapshot, corpus: str
) -> CheckResult:
    t0 = time.monotonic()
    if not title or not title.strip():
        return CheckResult(
            name="title-diff-alignment",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no --title provided",
        )
    paths = snap.all_changed
    paths_blob = "\n".join(paths)
    corpus_low = corpus.lower()
    details: list[str] = []
    scope_mismatch = False
    m = CONVENTIONAL_TITLE_RE.match(title.strip())
    scope_tokens: list[str] = []
    if m and m.group("scope"):
        scope_tokens = _extract_scope_tokens(m.group("scope"))
        if scope_tokens:
            matched_path = [t for t in scope_tokens if _token_matches_paths(t, paths)]
            matched_diff = [t for t in scope_tokens if t.lower() in corpus_low]
            if not matched_path and not matched_diff:
                scope_mismatch = True
                details.append(
                    f"Title scope `({m.group('scope')})` matches 0 changed files or diff lines "
                    f"(changed: {', '.join(paths[:5])})."
                )

    title_syms = [t for t in dict.fromkeys(_extract_backtick_tokens(title)) if _is_candidate_symbol(t)]
    missing_syms = [s for s in title_syms if not _symbol_in_corpus(s, corpus, paths_blob)]
    if missing_syms:
        details.append(
            "Title symbol(s) not touched in diff: " + ", ".join(f"`{s}`" for s in missing_syms)
        )

    if scope_mismatch or (len(title_syms) >= 2 and len(missing_syms) == len(title_syms)):
        return CheckResult(
            name="title-diff-alignment",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary="PR title does not match branch diff (possible wrong branch)",
            details=tuple(details),
        )
    if missing_syms:
        return CheckResult(
            name="title-diff-alignment",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=f"{len(missing_syms)} backticked title symbol(s) not found in diff",
            details=tuple(details),
        )
    return CheckResult(
        name="title-diff-alignment",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary="PR title aligns with branch diff",
    )


def _strip_boilerplate_sections(body: str) -> str:
    """Remove fenced code, comments, `Quality pass:`, and `## Validation`/`## AI assistance`."""
    cleaned = cqp.strip_fences_and_comments(body)
    cut_positions: list[int] = []
    for pat in (BOILERPLATE_HEADING_RE, QUALITY_PASS_HEADING_RE):
        match = pat.search(cleaned)
        if match:
            cut_positions.append(match.start())
    if cut_positions:
        cleaned = cleaned[: min(cut_positions)]
    return cleaned


def _file_matches_changed(ref: str, changed: tuple[str, ...]) -> bool:
    if ref in changed:
        return True
    if "/" not in ref:
        return any(Path(p).name == ref for p in changed)
    return any(p == ref or p.endswith("/" + ref) for p in changed)


def check_body_alignment(
    body_text: str | None, snap: DiffSnapshot, corpus: str
) -> CheckResult:
    t0 = time.monotonic()
    if body_text is None:
        return CheckResult(
            name="body-diff-alignment",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="no --body-file provided",
        )
    prose = _strip_boilerplate_sections(body_text)
    changed = snap.all_changed
    paths_blob = "\n".join(changed)
    touches_scripts = any(p.startswith("scripts/") for p in changed)

    ref_files: list[str] = []
    for match in REPO_PATH_RE.finditer(prose):
        path = match.group(1)
        if Path(path).name in BOILERPLATE_FILES and not touches_scripts:
            continue
        if path not in ref_files:
            ref_files.append(path)

    ref_symbols: list[str] = []
    for tok in dict.fromkeys(_extract_backtick_tokens(prose)):
        if BASENAME_FILE_RE.fullmatch(tok):
            if tok in BOILERPLATE_FILES and not touches_scripts:
                continue
            if tok not in ref_files:
                ref_files.append(tok)
        elif _is_candidate_symbol(tok):
            ref_symbols.append(tok)

    missing_files = [f for f in ref_files if not _file_matches_changed(f, changed)]
    unreferenced_missing_files = [
        f
        for f in missing_files
        if f not in corpus and Path(f).name not in corpus and Path(f).stem not in corpus
    ]
    matched_files = len(ref_files) - len(missing_files)

    missing_syms = [s for s in ref_symbols if not _symbol_in_corpus(s, corpus, paths_blob)]
    matched_syms = len(ref_symbols) - len(missing_syms)

    details: list[str] = []
    report_missing_files = missing_files if matched_files == 0 else unreferenced_missing_files
    if report_missing_files:
        sample = ", ".join(f"`{f}`" for f in report_missing_files[:8])
        extra = (
            f" (+{len(report_missing_files) - 8} more)"
            if len(report_missing_files) > 8
            else ""
        )
        details.append(f"Body-referenced file(s) absent from diff: {sample}{extra}")
    if missing_syms:
        sample = ", ".join(f"`{s}`" for s in missing_syms[:10])
        extra = f" (+{len(missing_syms) - 10} more)" if len(missing_syms) > 10 else ""
        details.append(f"Body-referenced symbol(s) absent from diff: {sample}{extra}")

    zero_file_overlap = len(ref_files) >= 2 and matched_files == 0
    zero_sym_overlap = len(ref_symbols) >= 3 and matched_syms == 0
    if zero_file_overlap or zero_sym_overlap:
        return CheckResult(
            name="body-diff-alignment",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=(
                f"PR body does not match branch diff ({matched_files}/{len(ref_files)} files, "
                f"{matched_syms}/{len(ref_symbols)} symbols touched)"
            ),
            details=tuple(details),
        )

    high_missing_syms = (
        len(ref_symbols) >= 3 and (len(missing_syms) / len(ref_symbols)) > 0.6
    )
    if (len(ref_files) >= 1 and matched_files == 0) or unreferenced_missing_files or high_missing_syms:
        return CheckResult(
            name="body-diff-alignment",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary=(
                f"{matched_files}/{len(ref_files)} referenced files and "
                f"{matched_syms}/{len(ref_symbols)} symbols appear in diff"
            ),
            details=tuple(details),
        )

    return CheckResult(
        name="body-diff-alignment",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=(
            f"{matched_files}/{len(ref_files)} referenced files and "
            f"{matched_syms}/{len(ref_symbols)} symbols verified in diff"
        ),
    )


# --- Check 2: Quality pass (Q1–Q5) --------------------------------------------------------------


def check_quality_pass_gate(
    body_text: str | None, snap: DiffSnapshot, *, require_body: bool = False
) -> CheckResult:
    t0 = time.monotonic()
    is_lib = any(cqp.is_library_path(p) for p in snap.all_changed)
    if body_text is None:
        if is_lib:
            return CheckResult(
                name="quality-pass",
                status="FAIL" if require_body else "WARN",
                duration_s=time.monotonic() - t0,
                summary="library PR without --body-file (Q1–Q5 not checked)",
                details=(
                    "Pass `--body-file <path>` to verify `Quality pass:` (Q1–Q5) before opening PR.",
                ),
            )
        return CheckResult(
            name="quality-pass",
            status="SKIP",
            duration_s=time.monotonic() - t0,
            summary="non-library PR and no --body-file provided",
        )

    report = cqp.check_body(body_text)
    if not is_lib and report.missing_block and not report.format_advisory:
        return CheckResult(
            name="quality-pass",
            status="PASS",
            duration_s=time.monotonic() - t0,
            summary="non-library PR (`Quality pass:` optional)",
        )

    details: list[str] = []
    if report.missing_block:
        details.append("Missing standalone `Quality pass:` block (`Q1`–`Q5`).")
    if report.format_advisory:
        details.append(
            "Non-template `Quality pass` layout detected; use standalone `Quality pass:` with "
            "`- Q1`..`- Q5` list lines."
        )
    if report.missing_items:
        details.append("Missing items: " + ", ".join(report.missing_items))
    if report.placeholder_items:
        details.append("Empty/placeholder items: " + ", ".join(report.placeholder_items))
    if report.missing_status_items:
        details.append(
            "Missing leading status tag (`changed`/`checked`/`declined`/`n/a`) on: "
            + ", ".join(report.missing_status_items)
        )

    if report.has_findings:
        return CheckResult(
            name="quality-pass",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary="incomplete or placeholder `Quality pass:` (Q1–Q5)",
            details=tuple(details),
        )
    if report.format_advisory or report.missing_status_items:
        return CheckResult(
            name="quality-pass",
            status="WARN",
            duration_s=time.monotonic() - t0,
            summary="Q1–Q5 present with formatting/status-tag advisory",
            details=tuple(details),
        )
    return CheckResult(
        name="quality-pass",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary="Q1–Q5 complete with template status tags",
    )


# --- Check 3: Scope coherence & stacked-chain limits --------------------------------------------


def _top_library_area(path: str) -> str | None:
    if not path.startswith("CslibFrontier/") or not path.endswith(".lean"):
        return None
    parts = Path(path).parts
    if len(parts) < 3:
        return None
    return parts[1]


def _connected_area_components(
    root: Path, snap: DiffSnapshot, areas: set[str]
) -> list[list[str]]:
    adj: dict[str, set[str]] = {area: set() for area in areas}
    for rel in snap.present_changed:
        src_area = _top_library_area(rel)
        if src_area is None:
            continue
        p = root / rel
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        _, imports = chi.scan_local_imports_text(text)
        for imp in imports:
            parts = imp.module.split(".")
            if len(parts) >= 2 and parts[0] == "CslibFrontier" and parts[1] in areas:
                dst_area = parts[1]
                if dst_area != src_area:
                    adj[src_area].add(dst_area)
                    adj[dst_area].add(src_area)

    visited: set[str] = set()
    components: list[list[str]] = []
    for area in sorted(areas):
        if area in visited:
            continue
        comp: list[str] = []
        queue: deque[str] = deque([area])
        visited.add(area)
        while queue:
            cur = queue.popleft()
            comp.append(cur)
            for nxt in sorted(adj[cur]):
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)
        components.append(sorted(comp))
    return components


def _count_added_lean_lines(diff_text: str, root: Path, untracked: tuple[str, ...]) -> int:
    total = 0
    in_lean = False
    for line in diff_text.splitlines():
        if line.startswith("+++ b/"):
            in_lean = line[6:].endswith(".lean")
        elif in_lean and line.startswith("+") and not line.startswith("+++"):
            total += 1
    for rel in untracked:
        if rel.endswith(".lean") and (root / rel).is_file():
            try:
                total += len((root / rel).read_text(encoding="utf-8", errors="replace").splitlines())
            except OSError:
                pass
    return total


def check_scope_coherence(
    root: Path,
    snap: DiffSnapshot,
    body_text: str | None,
    *,
    strict_scope: bool = False,
    stack_depth: int | None = None,
    max_stack_depth: int = DEFAULT_MAX_STACK_DEPTH,
) -> CheckResult:
    t0 = time.monotonic()
    details: list[str] = []
    has_fail = False
    has_warn = False

    areas = {a for p in snap.all_changed if (a := _top_library_area(p)) is not None}
    if len(areas) >= 2:
        components = _connected_area_components(root, snap, areas)
        if len(components) >= 2:
            groups = ", ".join("[" + "/".join(c) + "]" for c in components)
            details.append(
                f"Touches {len(areas)} unrelated top-level `CslibFrontier/` areas with no "
                f"shared imports across changed files: {groups} — consider splitting into "
                "focused PRs."
            )
            if strict_scope:
                has_fail = True
            else:
                has_warn = True

    if body_text is not None:
        declared = qd.parse(body_text)
        if declared.malformed:
            has_fail = True
            for bad in declared.malformed:
                details.append(f"Malformed `Depends-on:` line (rejected by queue_pr.py): {bad!r}")
        if len(declared.numbers) > max_stack_depth:
            details.append(
                f"PR declares {len(declared.numbers)} `Depends-on:` entries "
                f"(cap is {max_stack_depth} stacked layers per policy/review.md#stacked-chains)."
            )
            if strict_scope:
                has_fail = True
            else:
                has_warn = True

    if stack_depth is not None and stack_depth > max_stack_depth:
        has_fail = True
        details.append(
            f"Stacked chain depth {stack_depth} exceeds maximum {max_stack_depth} open layers "
            "(policy/review.md#stacked-chains)."
        )

    if len(snap.commits) > MAX_UNSQUASHED_COMMITS_WARN:
        has_warn = True
        details.append(
            f"{len(snap.commits)} commits since `{snap.base_ref}` — consider squashing noisy WIP commits."
        )

    non_agg = [
        p for p in snap.all_changed if p not in ("CslibFrontier.lean", "CslibFrontierResults.lean")
    ]
    if len(non_agg) > LARGE_FILE_COUNT_WARN:
        has_warn = True
        details.append(
            f"Large change surface: {len(non_agg)} non-aggregate files touched "
            f"(threshold {LARGE_FILE_COUNT_WARN})."
        )
    added_lean = _count_added_lean_lines(snap.diff_text, root, snap.untracked)
    if added_lean > LARGE_LEAN_ADD_LINES_WARN:
        has_warn = True
        details.append(
            f"Large Lean addition: +{added_lean} lines (threshold {LARGE_LEAN_ADD_LINES_WARN})."
        )

    status = "FAIL" if has_fail else ("WARN" if has_warn else "PASS")
    area_note = (
        f"{len(areas)} library area(s)" if areas else "non-library scope"
    )
    summary = (
        f"{area_note}, {len(non_agg)} file(s), +{added_lean} Lean line(s)"
        if status == "PASS"
        else details[0]
    )
    return CheckResult(
        name="scope-coherence",
        status=status,
        duration_s=time.monotonic() - t0,
        summary=summary,
        details=tuple(details),
    )


# --- Check 5: Identity hygiene & forbidden/conflict markers -------------------------------------


def _validate_identity(
    label: str, name: str, email: str, *, require_noreply: bool
) -> list[str]:
    issues: list[str] = []
    if not name.strip():
        issues.append(f"{label}: empty name")
    em = email.strip()
    em_low = em.lower()
    if not EMAIL_RE.fullmatch(em):
        issues.append(f"{label}: invalid email `{em}`")
        return issues
    local, domain = em_low.split("@", 1)
    if local == "root" or any(
        domain == d or domain.endswith(d) or d in domain for d in DISALLOWED_EMAIL_DOMAINS
    ):
        issues.append(f"{label}: local/placeholder/internal email `{em}`")
    if require_noreply and not domain.endswith("users.noreply.github.com"):
        issues.append(f"{label}: email `{em}` is not a `@users.noreply.github.com` noreply address")
    return issues


def check_identity_hygiene(
    root: Path, snap: DiffSnapshot, *, require_noreply: bool = False
) -> CheckResult:
    t0 = time.monotonic()
    issues: list[str] = []
    seen_identities: set[tuple[str, str, str]] = set()
    for commit in snap.commits:
        short = commit.sha[:10]
        for role, name, email in (
            ("author", commit.author_name, commit.author_email),
            ("committer", commit.committer_name, commit.committer_email),
        ):
            key = (role, name, email)
            if key in seen_identities:
                continue
            seen_identities.add(key)
            issues.extend(
                _validate_identity(f"commit {short} {role}", name, email, require_noreply=require_noreply)
            )
    if not snap.commits or snap.is_dirty:
        cfg_name = _git(root, "config", "user.name").stdout.strip()
        cfg_email = _git(root, "config", "user.email").stdout.strip()
        issues.extend(
            _validate_identity("git config user", cfg_name, cfg_email, require_noreply=require_noreply)
        )

    if issues:
        return CheckResult(
            name="identity-hygiene",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(issues)} git identity issue(s)",
            details=tuple(issues),
        )
    checked = len(snap.commits)
    detail_label = (
        f"verified {checked} commit(s)"
        if checked > 0
        else "verified git config user identity"
    )
    return CheckResult(
        name="identity-hygiene",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=detail_label + (" (noreply enforced)" if require_noreply else ""),
    )


def _added_line_numbers_by_file(diff_text: str) -> dict[str, set[int]]:
    """Map each modified/added file path to the 1-based line numbers added in `diff_text`."""
    added: dict[str, set[int]] = defaultdict(set)
    cur_file: str | None = None
    cur_line = 0
    hunk_re = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@")
    for line in diff_text.splitlines():
        if line.startswith("+++ b/"):
            cur_file = line[6:]
            cur_line = 0
        elif line.startswith("+++ /dev/null"):
            cur_file = None
        elif cur_file is not None and line.startswith("@@ "):
            hm = hunk_re.match(line)
            if hm:
                cur_line = int(hm.group(1))
        elif cur_file is not None and cur_line > 0:
            if line.startswith("+") and not line.startswith("+++"):
                added[cur_file].add(cur_line)
                cur_line += 1
            elif not line.startswith("-") and not line.startswith("\\"):
                cur_line += 1
    return added


def check_conflict_and_forbidden_markers(root: Path, snap: DiffSnapshot) -> CheckResult:
    t0 = time.monotonic()
    findings: list[str] = []
    added_lines = _added_line_numbers_by_file(snap.diff_text)
    for rel in snap.untracked:
        p = root / rel
        if p.is_file():
            try:
                count = len(p.read_text(encoding="utf-8", errors="replace").splitlines())
                added_lines[rel] = set(range(1, count + 1))
            except OSError:
                pass

    for rel in snap.present_changed:
        p = root / rel
        if not p.is_file():
            continue
        try:
            text = p.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        lines = text.splitlines()
        line_set = added_lines.get(rel, set())
        has_open_marker = any(CONFLICT_OPEN_RE.match(ln) for ln in lines)
        is_code = Path(rel).suffix.lower() in CODE_SUFFIXES

        for lineno, ln in enumerate(lines, 1):
            if lineno not in line_set:
                continue
            if (
                CONFLICT_OPEN_RE.match(ln)
                or CONFLICT_CLOSE_RE.match(ln)
                or CONFLICT_BASE_RE.match(ln)
                or (CONFLICT_MID_RE.match(ln) and (is_code or has_open_marker))
            ):
                findings.append(f"{rel}:{lineno}: leftover merge conflict marker")

        # Forbidden Lean constructs in added lines of library and test Lean files.
        is_lib_lean = rel.startswith("CslibFrontier/") and rel.endswith(".lean")
        is_test_lean = rel.startswith("CslibFrontierTests/") and rel.endswith(".lean")
        if (is_lib_lean or is_test_lean) and line_set:
            masked, _ = masks(text)
            for lineno, masked_ln in enumerate(masked.splitlines(), 1):
                if lineno not in line_set:
                    continue
                for m in FORBIDDEN_LEAN_TOKEN_RE.finditer(masked_ln):
                    findings.append(f"{rel}:{lineno}: forbidden `{m.group(1)}`")
                if CUSTOM_AXIOM_LINE_RE.match(masked_ln):
                    findings.append(f"{rel}:{lineno}: forbidden custom `axiom` declaration")
                if is_lib_lean and OPAQUE_LINE_RE.match(masked_ln):
                    findings.append(
                        f"{rel}:{lineno}: forbidden `opaque` declaration in `CslibFrontier/`"
                    )

    if findings:
        return CheckResult(
            name="conflict-and-forbidden-markers",
            status="FAIL",
            duration_s=time.monotonic() - t0,
            summary=f"{len(findings)} conflict/forbidden marker violation(s)",
            details=tuple(findings[:25]),
        )
    return CheckResult(
        name="conflict-and-forbidden-markers",
        status="PASS",
        duration_s=time.monotonic() - t0,
        summary=f"clean across {len(snap.present_changed)} added/modified file(s)",
    )


# --- Check 4: Parallel chained repository checks ------------------------------------------------


@dataclass(frozen=True)
class RepoCheckSpec:
    name: str
    cmd: tuple[str, ...]
    advisory: bool = False


def plan_repo_checks(
    root: Path,
    snap: DiffSnapshot,
    *,
    all_checks: bool = False,
) -> list[RepoCheckSpec]:
    """Select fast repository checks applicable to `snap` (or all with `all_checks=True`)."""
    changed = snap.all_changed
    present = snap.present_changed
    py = sys.executable

    changed_lean_lib = [p for p in changed if p.startswith("CslibFrontier/") and p.endswith(".lean")]
    present_lean_hygiene = [
        p
        for p in present
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
        and (root / p).is_file()
    ]
    added_lean_hygiene = [
        p
        for p in snap.added
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
    ]
    changed_lean_any = [
        p
        for p in changed
        if (p.startswith("CslibFrontier/") or p.startswith("CslibFrontierTests/"))
        and p.endswith(".lean")
    ]
    changed_foundations = [
        p for p in changed if p.startswith("CslibFrontier/Foundations/") and p.endswith(".lean")
    ]
    changed_results = [p for p in changed if p.startswith("CslibFrontierResults/")]
    changed_bib = any(p in ("references.bib", "manual/sources.md") for p in changed)
    changed_manual = any(p.startswith("manual/") for p in changed)
    changed_enc_base = "scripts/encoding_readability_baseline.json" in changed
    changed_metadata = any(
        p in ("AGENTS.md", "ROADMAP.md", "references.bib")
        or p.startswith("roadmap/")
        or p.endswith("/AGENTS.md")
        for p in changed
    )

    specs: list[RepoCheckSpec] = []

    def add(name: str, script: str, args: list[str], *, advisory: bool = False) -> None:
        script_path = root / "scripts" / script
        if script_path.is_file():
            specs.append(
                RepoCheckSpec(
                    name=name,
                    cmd=(py, "-B", str(script_path), *args),
                    advisory=advisory,
                )
            )

    if present_lean_hygiene:
        add("hygiene-changed", "check_hygiene.py", ["--check-simp", *present_lean_hygiene])
    if all_checks or changed_metadata:
        add("hygiene-metadata", "check_hygiene.py", ["--check-metadata"])
    if all_checks or added_lean_hygiene:
        add(
            "hygiene-added-lines",
            "check_hygiene.py",
            ["--added-only", "--base", snap.base_ref, "--max-lines", "2000", "--lines-only"],
        )
    if all_checks or changed_lean_lib:
        add("root-namespaces", "check_root_namespaces.py", ["--base", snap.base_ref])
    if all_checks or changed_lean_any:
        add(
            "changed-files",
            "check_changed_files.py",
            ["--base", snap.base_ref, "--source-only"],
        )
    if all_checks or changed_lean_lib or changed_enc_base:
        add(
            "encoding-readability",
            "check_encoding_readability.py",
            ["--base", snap.base_ref],
        )
    if all_checks or changed_foundations:
        add(
            "foundations-layering",
            "check_foundations_layering.py",
            ["--base", snap.base_ref],
        )
    if all_checks or changed_lean_lib:
        add("hub-impact", "check_hub_impact.py", ["--base", snap.base_ref], advisory=True)
    if all_checks or changed_lean_any:
        add("proof-lengths", "proof_lengths.py", ["--base", snap.base_ref], advisory=True)
    if all_checks or changed_results or changed_bib or changed_lean_lib:
        add("results-registry", "results_registry.py", ["--from-source"])
    if all_checks or changed_bib or changed_results or changed_lean_lib:
        add("bib-sources", "check_bib_sources.py", ["--check"])
    if all_checks or changed_manual:
        add("operator-manual", "check_operator_manual.py", [])

    return specs


def _advisory_has_findings(name: str, output: str) -> bool:
    low = output.lower()
    if name == "hub-impact":
        return not (
            "no modified library modules exceed" in low
            and "cross-topic heavy-leaf" not in low
        )
    if name == "proof-lengths":
        has_zero_long = "0 added or lengthened proofs over" in low
        has_extra_notice = any(
            k in low
            for k in (
                "semicolon-packing notice",
                "single-use private proof-split",
                "long unnamed example",
                "compression-pass target",
            )
        )
        return (not has_zero_long) or has_extra_notice
    return False


def _first_meaningful_line(stdout: str, stderr: str) -> str:
    stripped_out = stdout.strip()
    if not stderr.strip() and stripped_out.startswith("{"):
        try:
            obj = json.loads(stripped_out)
            if isinstance(obj, dict) and "status" in obj:
                extra = ""
                if "manual_documents" in obj:
                    extra = f" ({obj['manual_documents']} manual documents)"
                return f"{obj['status']}{extra}"
        except json.JSONDecodeError:
            pass
    for stream in (stderr, stdout):
        for raw in stream.splitlines():
            s = raw.strip()
            if not s or s in ("{", "}") or s.startswith("### "):
                continue
            return s[:140]
    return "ok"


def _run_repo_check(root: Path, spec: RepoCheckSpec) -> CheckResult:
    t0 = time.monotonic()
    proc = subprocess.run(
        spec.cmd,
        cwd=root,
        capture_output=True,
        text=True,
    )
    dt = time.monotonic() - t0
    combined = (proc.stdout + ("\n" + proc.stderr if proc.stderr else "")).strip()
    detail_lines = tuple(line for line in combined.splitlines()[:20] if line.strip())
    if proc.returncode != 0:
        return CheckResult(
            name=spec.name,
            status="FAIL",
            duration_s=dt,
            summary=_first_meaningful_line(proc.stdout, proc.stderr),
            details=detail_lines,
            advisory=spec.advisory,
        )
    if spec.advisory and _advisory_has_findings(spec.name, combined):
        return CheckResult(
            name=spec.name,
            status="WARN",
            duration_s=dt,
            summary=f"advisory notice: {_first_meaningful_line(proc.stdout, '')}",
            details=detail_lines,
            advisory=True,
        )
    return CheckResult(
        name=spec.name,
        status="PASS",
        duration_s=dt,
        summary=_first_meaningful_line(proc.stdout, ""),
        advisory=spec.advisory,
    )


def run_repo_checks(
    root: Path, specs: list[RepoCheckSpec], *, jobs: int = 4
) -> list[CheckResult]:
    if not specs:
        return []
    workers = max(1, min(jobs, len(specs)))
    by_name: dict[str, CheckResult] = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(_run_repo_check, root, spec): spec.name for spec in specs}
        for fut in as_completed(futures):
            res = fut.result()
            by_name[res.name] = res
    return [by_name[spec.name] for spec in specs]


# --- Formatting & CLI ---------------------------------------------------------------------------


def _escape_cell(text: str, max_len: int = 110) -> str:
    compact = " ".join(text.split())
    if len(compact) > max_len:
        compact = compact[: max_len - 1] + "…"
    return compact.replace("|", "\\|")


def render_markdown(
    snap: DiffSnapshot, results: list[CheckResult], elapsed_s: float
) -> str:
    passed = all(r.status != "FAIL" for r in results)
    verdict = "PASS" if passed else "FAIL"
    counts = {
        k: sum(1 for r in results if r.status == k)
        for k in ("PASS", "WARN", "FAIL", "SKIP")
    }
    lines = [
        f"### PR Preflight Check: **{verdict}** ({elapsed_s:.2f}s)",
        "",
        f"- **Branch:** `{snap.branch}` against `{snap.base_ref}` (`{snap.merge_base[:10]}`)",
        f"- **Diff:** {len(snap.commits)} commit(s), {len(snap.all_changed)} file(s) "
        f"(+{len(snap.added)} ~{len(snap.modified)} -{len(snap.deleted)})",
        f"- **Summary:** {counts['PASS']} pass, {counts['WARN']} warn, "
        f"{counts['FAIL']} fail, {counts['SKIP']} skip",
        "",
        "| Check | Status | Time | Summary |",
        "|---|---|---|---|",
    ]
    for r in results:
        lines.append(
            f"| `{r.name}` | **{r.status}** | {r.duration_s:.2f}s | {_escape_cell(r.summary)} |"
        )

    flagged = [r for r in results if r.status in ("FAIL", "WARN") and r.details]
    if flagged:
        lines.extend(["", "#### Findings", ""])
        for r in flagged:
            lines.append(f"- **`{r.name}` ({r.status}):**")
            for item in r.details[:12]:
                lines.append(f"  - {item}")
            if len(r.details) > 12:
                lines.append(f"  - … +{len(r.details) - 12} more line(s)")

    return "\n".join(lines) + "\n"


def render_json_payload(
    snap: DiffSnapshot, results: list[CheckResult], elapsed_s: float
) -> dict[str, Any]:
    passed = all(r.status != "FAIL" for r in results)
    return {
        "schema_version": SCHEMA_VERSION,
        "passed": passed,
        "elapsed_s": round(elapsed_s, 3),
        "base": snap.base_ref,
        "merge_base": snap.merge_base,
        "branch": snap.branch,
        "is_dirty": snap.is_dirty,
        "commit_count": len(snap.commits),
        "changed_files": {
            "added": list(snap.added),
            "modified": list(snap.modified),
            "deleted": list(snap.deleted),
        },
        "counts": {
            "pass": sum(1 for r in results if r.status == "PASS"),
            "warn": sum(1 for r in results if r.status == "WARN"),
            "fail": sum(1 for r in results if r.status == "FAIL"),
            "skip": sum(1 for r in results if r.status == "SKIP"),
        },
        "checks": [r.to_dict() for r in results],
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Fast pre-push preflight gate catching common mechanical REQUEST_CHANGES traps."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="repository root checkout (default: checkout containing this script)",
    )
    parser.add_argument(
        "--base",
        default="origin/main",
        help="comparison base ref (default: origin/main)",
    )
    parser.add_argument(
        "--head",
        default=None,
        help="optional committed ref to inspect instead of the working tree",
    )
    parser.add_argument(
        "--title",
        default=None,
        help="planned PR title to check against the diff (e.g. 'feat(Crypto/McEliece): ...')",
    )
    parser.add_argument(
        "--body-file",
        default=None,
        help="path to planned PR description Markdown file ('-' for stdin)",
    )
    parser.add_argument(
        "-j",
        "--jobs",
        type=int,
        default=4,
        help="parallel worker threads for chained repository checks (default: 4)",
    )
    parser.add_argument(
        "--require-clean",
        action="store_true",
        help="fail (instead of warn) on uncommitted working-tree changes or committing on main",
    )
    parser.add_argument(
        "--require-body",
        action="store_true",
        help="fail if --body-file is omitted on a library PR",
    )
    parser.add_argument(
        "--require-noreply",
        action="store_true",
        help="require commit author/committer emails to use @users.noreply.github.com",
    )
    parser.add_argument(
        "--strict-scope",
        action="store_true",
        help="fail (instead of warn) when touching unrelated top-level CslibFrontier/ areas",
    )
    parser.add_argument(
        "--stack-depth",
        type=int,
        default=None,
        help="declared open stacked-PR layer depth (fails if > --max-stack-depth)",
    )
    parser.add_argument(
        "--max-stack-depth",
        type=int,
        default=DEFAULT_MAX_STACK_DEPTH,
        help=f"maximum allowed open stacked layers (default: {DEFAULT_MAX_STACK_DEPTH})",
    )
    checks_group = parser.add_mutually_exclusive_group()
    checks_group.add_argument(
        "--skip-repo-checks",
        action="store_true",
        help="skip chained repository subprocess checks (run only local git/body/marker checks)",
    )
    checks_group.add_argument(
        "--all-repo-checks",
        action="store_true",
        help="run all chained repository checks regardless of which directories changed",
    )
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument("--markdown", action="store_true", help="emit Markdown summary table (default)")
    fmt.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="write rendered report to FILE in addition to stdout",
    )
    return parser


def _read_body_file(spec: str | None) -> str | None:
    if spec is None:
        return None
    if spec == "-":
        return sys.stdin.read()
    path = Path(spec)
    try:
        return path.read_text(encoding="utf-8")
    except OSError as exc:
        raise PreflightError(f"cannot read --body-file {spec!r}: {exc}") from exc


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    root = args.root.resolve()
    t_start = time.monotonic()

    try:
        body_text = _read_body_file(args.body_file)
        snap = collect_diff_snapshot(root, args.base, head_ref=args.head)
        corpus = _searchable_diff_corpus(root, snap)

        results: list[CheckResult] = [
            check_branch_sanity(snap, require_clean=args.require_clean),
            check_title_alignment(args.title, snap, corpus),
            check_body_alignment(body_text, snap, corpus),
            check_quality_pass_gate(body_text, snap, require_body=args.require_body),
            check_scope_coherence(
                root,
                snap,
                body_text,
                strict_scope=args.strict_scope,
                stack_depth=args.stack_depth,
                max_stack_depth=args.max_stack_depth,
            ),
            check_identity_hygiene(root, snap, require_noreply=args.require_noreply),
            check_conflict_and_forbidden_markers(root, snap),
        ]

        if not args.skip_repo_checks and snap.all_changed:
            specs = plan_repo_checks(root, snap, all_checks=args.all_repo_checks)
            results.extend(run_repo_checks(root, specs, jobs=args.jobs))

        elapsed = time.monotonic() - t_start
        rendered = (
            json.dumps(render_json_payload(snap, results, elapsed), indent=2, sort_keys=True) + "\n"
            if args.json
            else render_markdown(snap, results, elapsed)
        )
        if args.output is not None:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(rendered, encoding="utf-8")
        sys.stdout.write(rendered)
        return 0 if all(r.status != "FAIL" for r in results) else 1
    except PreflightError as exc:
        print(f"pr_preflight: error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
