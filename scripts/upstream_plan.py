#!/usr/bin/env python3
"""DAG-aware upstream readiness and PR-batch planner for cslib and Mathlib.

Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger

Scans `CslibFrontier/` without invoking Lean, recording each module's `-- upstream:`
marker classification, `public import` vs. private `import` edges, external `Cslib.*`
and `Mathlib.*` imports, line count, public declaration count, `references.bib`
citations, and readiness warnings (baseline entries, in-flight/vendored blockers,
docstring issue references, and `Cslib.*` dependencies in Mathlib candidates).

Subcommands:
    summary          Whole-repository marker census, blocker impact, and top batches (default)
    leaves           Modules with zero non-`Init`, non-`merged` `CslibFrontier.*` dependencies
    batches          Minimal downward-closed reviewable PR slices within file/line budgets
    slice            Ordered transitive `CslibFrontier.*` closure for target module(s)
    prepare-mathlib  Inspect or export Mathlib candidate module(s) with destination/import checks
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
import json
import os
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB = "CslibFrontier"
INIT_MODULE = f"{LIB}.Init"
UPSTREAM_LIB = "Cslib"
UPSTREAM_INIT = f"{UPSTREAM_LIB}.Init"
MATHLIB_LIB = "Mathlib"

# Single-pass Lean token scanner matching `proof_lengths.py` / `check_hygiene.py`.
CHAR_LITERAL_RE = re.compile(
    r"(?<![\w'!?])'(?:\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'"
)
NORMAL_SPECIAL_RE = re.compile(r"--|/-|(?<![\w'!?])'|\"|(?<![\w'!?.])r#*\"")
COMMENT_SPECIAL_RE = re.compile(r"/-|-/")
STRING_SPECIAL_RE = re.compile(r'[\\"]')

MARKER_RE = re.compile(r"^--\s*upstream:\s*(?P<status>.*?)\s*$")
VENDORED_NOTE_RE = re.compile(r"^--\s*vendored:(?:\s|$)")
COMMENT_BODY_RE = re.compile(r"^--\s?(?P<body>.*?)\s*$")
AUTHORS_RE = re.compile(r"^[ \t]*Authors:\s*(?P<authors>.+?)(?:\n[ \t]*\n|\Z)", re.M | re.S)
TITLE_RE = re.compile(r"^#\s+(?P<title>.+?)\s*$", re.M)

SUBMITTED_RE = re.compile(
    r"^submitted\s+#(?P<pr>\d+)(?:\s+@(?P<sha>[0-9a-f]{7,40}))?(?:\s+(?P<note>.*))?$"
)
VENDORED_RE = re.compile(
    r"^(?:vendored|subset of)\s+(?:(?P<owner>[\w.-]+):)?(?P<branch>[\w.-]+(?:/[\w.-]+)*)"
    r"(?:\s+@(?P<sha>[0-9a-f]{7,40}))?(?:\s+(?P<note>.*))?$"
)
MERGED_RE = re.compile(r"^merged(?:\s+@(?P<sha>[0-9a-f]{7,40}))?(?:\s+(?P<note>.*))?$")
LOCAL_ONLY_RE = re.compile(r"^local-only(?:\s*\((?P<paren>.*)\)|\s+(?P<rest>.*))?$")

CORE_CANDIDATE_RE = re.compile(r"^\(\s*(?P<repo>Lean(?:\s+core)?|Batteries)\b[,:\s]*(?P<rest>.*)$")
MATHLIB_MARKER_RE = re.compile(
    r"^(?:\(\s*Mathlib\b|\(\s*to\s+Mathlib\b|\([^)]*\bintended\s+for\s+Mathlib\b|"
    r"\([^)]*\bto\s+Mathlib,)"
)
SPLIT_BACKTICK_MATHLIB_RE = re.compile(
    r"`(Mathlib/[A-Za-z0-9_.'/]+/)`\s+`([A-Za-z0-9_.'/]+(?:\.lean)?)`"
)
MATHLIB_SLASH_PATH_RE = re.compile(r"Mathlib/[A-Za-z0-9_.'/]+")
MATHLIB_DOT_PATH_RE = re.compile(r"\bMathlib(?:\.[A-Z][A-Za-z0-9_']*)+")
MATHLIB_SHORT_PREFIX_RE = re.compile(
    r"^\(\s*Mathlib(?:[,:\s]+(?:next\s+to|beside|with|in|into|for))?\s+"
    r"`?(?P<rel>[A-Z][A-Za-z0-9_']*(?:/[A-Z][A-Za-z0-9_']*)+(?:\.lean|/)?)`?"
)
CSLIB_SLASH_PATH_RE = re.compile(r"Cslib/[A-Za-z0-9_.'/]+")
CORE_SLASH_PATH_RE = re.compile(r"(?:Init|Std|Lean|Batteries)/[A-Za-z0-9_.'/]+")
CORE_DOT_PATH_RE = re.compile(r"\b(?:Init|Std|Lean|Batteries)(?:\.[A-Z][A-Za-z0-9_']*)+")
ADDITION_HINT_RE = re.compile(
    r"\b(?:additions?\s+to|next\s+to|beside|with|in|into|belong\s+in)\b", re.I
)
NEW_FILE_HINT_RE = re.compile(r"\bnew\s+file\b", re.I)
CSLIB_WORD_RE = re.compile(r"\bcslib\b", re.I)
CSLIB_CODE_REF_RE = re.compile(r"\bCslib\b")
MODULE_REF_RE = re.compile(r"`CslibFrontier(?P<rest>(?:\.[A-Z][A-Za-z0-9_']*)+)`")

# Bibliography & docstring citations (matching `scripts/check_hygiene.py`).
BIB_KEY_RE = re.compile(r"^@\w+\s*\{\s*([^,\s]+)\s*,", re.M)
DOC_FENCE_RE = re.compile(
    r"^[ \t]*(?P<fence>`{3,}|~{3,})[^\n]*\n.*?(?:\n[ \t]*(?P=fence)[ \t]*(?=\n|$)|\Z)",
    re.M | re.S,
)
DOC_BLOCKQUOTE_RE = re.compile(r"^[ \t]*>.*$", re.M)
DOC_INLINE_RE = re.compile(
    r"(?P<escape>\\.)"
    r"|(?P<math>\$\$[\s\S]+?\$\$|\$[^$\n]+?\$)"
    r"|(?P<link>(?<!!)\[(?P<link_text>(?:`+[^`\n]*`+|\\.|[^\[\]`\\])*)\]\(\s*"
    r"(?P<link_target><[^>\s]+>|[^)\s\"']+)"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)\n]*\)))?\s*\))"
    r"|(?P<code_fence>`+)(?P<code>(?:(?!\n[ \t]*\n)[\s\S])+?)(?<!`)(?P=code_fence)(?!`)"
)
DOC_BRACKET_RE = re.compile(r"(?<![\w\\!])\[([^\[\]]*)\](?!\()")
CITATION_SEGMENT_RE = re.compile(r"[^;,]+")
CITATION_KEY_RE = re.compile(r"[A-Za-z]+[0-9]{2,4}[A-Za-z]*")

# Docstring local issue references (`#1234` or `` `#1234` ``), avoiding external PR refs and `#6`.
STANDALONE_CODE_ISSUE_RE = re.compile(r"^\s*#(?P<num>\d{3,5})\s*$")
BARE_ISSUE_RE = re.compile(r"(?<![&\w/`\\])#(?P<num>\d{3,5})\b")
EXTERNAL_ISSUE_PREFIX_RE = re.compile(
    r"(?:cslib|mathlib4?|lean4?|batteries)(?:\s+(?:PR|issue|pull\s+request))?\s*$", re.I
)
EXTERNAL_REPO_URL_RE = re.compile(
    r"github\.com/(?:leanprover(?:-community)?/[\w.-]+)/(?:pull|issues)/\d+", re.I
)
FRONTIER_ISSUE_URL_RE = re.compile(
    r"github\.com/cslib-community/cslib-frontier/(?:issues|pull)/(?P<num>\d+)", re.I
)
OPEN_GAP_CONTEXT_RE = re.compile(
    r"\b(?:remains?\s+open|stays?\s+open|open\s+(?:in|under)|tracked\s+(?:in|under|separately|by)|"
    r"not\s+(?:yet\s+)?(?:formalized|certified|proved|proven)|blocked\s+on|stand-in|"
    r"deferred\s+to|uncharged|left\s+to)\b",
    re.I,
)

# Top-level scope & declaration scanning on masked code.
TOP_STATEMENT_RE = re.compile(
    r"^(?:@\[(?:[^\]\n]|\[[^\]\n]*\])*\]\s*)*"
    r"(?P<mods>(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped|local|meta)\s+)*)"
    r"(?P<kw>theorem|lemma|def|abbrev|opaque|axiom|constant|instance|structure|class|"
    r"inductive|irreducible_def|alias|section|namespace|mutual|end)\b"
    r"(?:[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_'.!?]*))?",
    re.M,
)
DECL_KEYWORDS = frozenset({
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "constant",
    "instance",
    "structure",
    "class",
    "inductive",
    "irreducible_def",
    "alias",
})

MARKER_KIND_ORDER = (
    "cslib-candidate",
    "cslib-annotated",
    "mathlib-candidate",
    "core-candidate",
    "submitted",
    "vendored",
    "merged",
    "local-only",
    "missing",
    "unknown",
)


@dataclass(frozen=True)
class HeaderImport:
    module: str
    is_public: bool
    is_meta: bool
    is_all: bool
    mod_start: int
    mod_end: int
    stmt_start: int
    stmt_end: int


@dataclass(frozen=True)
class MarkerSpan:
    status: str
    line_start: int
    span_end: int


@dataclass(frozen=True)
class MarkerInfo:
    kind: str
    raw: str
    note: str | None = None
    pr: int | None = None
    owner: str | None = None
    branch: str | None = None
    sha: str | None = None
    target_dest: str | None = None
    all_dests: tuple[str, ...] = ()
    dest_kind: str | None = None
    target_area: str | None = None
    is_addition: bool = False
    split_target: bool = False

    @property
    def group_label(self) -> str | None:
        if self.kind == "submitted" and self.pr is not None:
            return f"#{self.pr}"
        if self.kind == "vendored" and self.owner and self.branch:
            return f"{self.owner}:{self.branch}"
        return None


@dataclass(frozen=True)
class ModuleRecord:
    module: str
    path: str
    area: str
    loc: int
    has_module_kw: bool
    marker: MarkerInfo
    secondary_markers: tuple[MarkerInfo, ...]
    has_vendored_note: bool
    title: str | None
    authors: str | None
    public_decls: int
    imports_init: bool
    local_public_imports: tuple[str, ...]
    local_private_imports: tuple[str, ...]
    cslib_imports: tuple[str, ...]
    mathlib_imports: tuple[str, ...]
    other_imports: tuple[str, ...]
    uses_cslib_namespace: bool
    citations: tuple[str, ...]
    issue_refs: tuple[int, ...]
    open_gap_refs: tuple[int, ...]
    warnings: tuple[str, ...]

    @property
    def local_imports(self) -> tuple[str, ...]:
        seen: dict[str, None] = {}
        for mod in self.local_public_imports:
            seen[mod] = None
        for mod in self.local_private_imports:
            seen[mod] = None
        return tuple(seen)

    @property
    def cslib_non_init_imports(self) -> tuple[str, ...]:
        return tuple(m for m in self.cslib_imports if m != UPSTREAM_INIT)


@dataclass(frozen=True)
class BatchPlan:
    batch_id: str
    target: str
    kind: str
    area: str
    destination_hint: str | None
    modules: tuple[str, ...]
    file_count: int
    total_loc: int
    public_decls: int
    direct_unblocks: int
    transitive_fanout: int
    unblocks_per_100_loc: float
    fanout_per_100_loc: float
    citations: tuple[str, ...]
    cslib_non_init_imports: tuple[str, ...]
    warnings: tuple[str, ...]

    @property
    def clean(self) -> bool:
        return not self.warnings


class CycleError(ValueError):
    """Raised when a requested dependency slice or export contains a local import cycle."""


def unwrap_outer_parens(text: str) -> str:
    text = text.strip()
    if text.startswith("(") and text.endswith(")"):
        depth = 0
        for idx, ch in enumerate(text):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(text) - 1:
                    return text
        if depth == 0:
            return text[1:-1].strip()
    return text


def _clean_path_token(tok: str) -> str:
    return tok.rstrip(".,;:)'\"")


def _mathlib_area_of(dest: str | None, note: str | None) -> str:
    if dest:
        parts = [p for p in dest.removesuffix(".lean").split("/") if p]
        if len(parts) >= 3:
            return f"{parts[0]}/{parts[1]}/{parts[2]}"
        if len(parts) >= 2:
            return f"{parts[0]}/{parts[1]}"
        return parts[0]
    if note:
        stripped = re.sub(r"^Mathlib\b[,:\s]*", "", note).strip()
        if stripped:
            return "Mathlib (topic hint)"
    return "Mathlib (unspecified)"


def parse_marker(raw: str) -> MarkerInfo:
    """Classify a normalized `-- upstream:` marker status string."""
    status = " ".join(raw.split())
    if not status:
        return MarkerInfo(kind="missing", raw="")
    if status == "candidate":
        return MarkerInfo(kind="cslib-candidate", raw=status)
    if m := SUBMITTED_RE.match(status):
        return MarkerInfo(
            kind="submitted",
            raw=status,
            note=m.group("note") or None,
            pr=int(m.group("pr")),
            sha=m.group("sha"),
        )
    if m := VENDORED_RE.match(status):
        branch = m.group("branch")
        owner = m.group("owner") or branch.split("/")[0]
        return MarkerInfo(
            kind="vendored",
            raw=status,
            note=m.group("note") or None,
            owner=owner,
            branch=branch,
            sha=m.group("sha"),
        )
    if m := MERGED_RE.match(status):
        return MarkerInfo(
            kind="merged",
            raw=status,
            note=m.group("note") or None,
            sha=m.group("sha"),
        )
    if m := LOCAL_ONLY_RE.match(status):
        note = (m.group("paren") or m.group("rest") or "").strip() or None
        return MarkerInfo(kind="local-only", raw=status, note=note)
    if status.startswith("candidate ") or status.startswith("candidate("):
        rest = status[len("candidate"):].strip()
        inner = unwrap_outer_parens(rest)

        if cm := CORE_CANDIDATE_RE.match(rest):
            repo_raw = cm.group("repo")
            repo = "Batteries" if repo_raw.startswith("Batteries") else "Lean"
            dests = [_clean_path_token(p) for p in CORE_SLASH_PATH_RE.findall(inner)]
            if not dests:
                dests = [p.replace(".", "/") + ".lean" for p in CORE_DOT_PATH_RE.findall(inner)]
            dest = dests[0] if dests else None
            return MarkerInfo(
                kind="core-candidate",
                raw=status,
                note=inner,
                target_dest=dest,
                all_dests=tuple(dict.fromkeys(dests)),
                dest_kind="file" if dest and dest.endswith(".lean") else "area",
                target_area=repo,
                is_addition=bool(ADDITION_HINT_RE.search(inner)),
            )

        if MATHLIB_MARKER_RE.match(rest):
            normalized = SPLIT_BACKTICK_MATHLIB_RE.sub(r"`\1\2`", inner)
            raw_paths = [_clean_path_token(p) for p in MATHLIB_SLASH_PATH_RE.findall(normalized)]
            if not raw_paths:
                for dot in MATHLIB_DOT_PATH_RE.findall(normalized):
                    raw_paths.append(dot.replace(".", "/") + ".lean")
            if not raw_paths:
                if sm := MATHLIB_SHORT_PREFIX_RE.match(SPLIT_BACKTICK_MATHLIB_RE.sub(r"`\1\2`", rest)):
                    raw_paths.append("Mathlib/" + _clean_path_token(sm.group("rel")))
            # Filter out bare `Mathlib/` with no subpath only when a richer path exists.
            dests = list(dict.fromkeys(p for p in raw_paths if p != "Mathlib/"))
            dest = dests[0] if dests else None
            # Check whether text has an addition hint that isn't purely "after ... instead of".
            has_addition = bool(ADDITION_HINT_RE.search(normalized)) or len(dests) > 1
            has_new_file = bool(NEW_FILE_HINT_RE.search(normalized))
            if dest is None:
                hint = re.sub(r"^Mathlib\b[,:\s]*", "", normalized).strip()
                dest_kind = "topic" if hint and hint != normalized else (
                    "topic" if hint and hint.lower() != "mathlib" else "unspecified"
                )
            elif dest.endswith(".lean"):
                if has_new_file and len(dests) == 1:
                    dest_kind = "new-file"
                elif has_addition:
                    dest_kind = "existing-or-beside"
                else:
                    dest_kind = "file"
            elif dest.endswith("/"):
                dest_kind = "directory"
            else:
                dest_kind = "module-or-area"

            split_target = bool(CSLIB_WORD_RE.search(normalized))
            return MarkerInfo(
                kind="mathlib-candidate",
                raw=status,
                note=inner,
                target_dest=dest,
                all_dests=tuple(dests),
                dest_kind=dest_kind,
                target_area=_mathlib_area_of(dest, normalized),
                is_addition=has_addition and not has_new_file,
                split_target=split_target,
            )

        # Annotated cslib candidate (addition to existing `Cslib/...`, coordination note, etc.).
        cslib_paths = [_clean_path_token(p) for p in CSLIB_SLASH_PATH_RE.findall(inner)]
        dest = cslib_paths[0] if cslib_paths else None
        is_add = bool(ADDITION_HINT_RE.search(inner))
        return MarkerInfo(
            kind="cslib-annotated",
            raw=status,
            note=inner,
            target_dest=dest,
            all_dests=tuple(dict.fromkeys(cslib_paths)),
            dest_kind="addition" if is_add else "annotated",
            target_area="Cslib",
            is_addition=is_add,
        )

    return MarkerInfo(kind="unknown", raw=status)


def load_bibliography(root: pathlib.Path) -> tuple[frozenset[str], dict[str, str]]:
    """Return `(keys, key_to_entry_block)` from `references.bib` if present."""
    bib_path = root / "references.bib"
    if not bib_path.is_file():
        return frozenset(), {}
    text = bib_path.read_text(encoding="utf-8")
    matches = list(BIB_KEY_RE.finditer(text))
    if not matches:
        return frozenset(), {}
    entries: dict[str, str] = {}
    for idx, match in enumerate(matches):
        key = match.group(1)
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        entries[key] = text[match.start():end].rstrip()
    return frozenset(entries), entries


def format_bib_entries(keys: list[str] | tuple[str, ...], bib_entries: dict[str, str]) -> str:
    """Format requested `references.bib` entries in case-insensitive key order."""
    blocks = [
        bib_entries[key]
        for key in sorted(dict.fromkeys(keys), key=lambda k: (k.casefold(), k))
        if key in bib_entries
    ]
    return ("\n\n".join(blocks) + "\n") if blocks else ""


def load_baselines(root: pathlib.Path) -> dict[str, list[str]]:
    """Map relative Lean path -> deterministic baseline warning tags."""
    scripts_dir = root / "scripts"
    by_path: dict[str, list[str]] = defaultdict(list)

    def read_json(name: str) -> Any:
        path = scripts_dir / name
        if not path.is_file():
            return None
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return None

    proj = read_json("projection_chains_baseline.json")
    if isinstance(proj, dict):
        for rel, count in sorted(proj.items()):
            if isinstance(rel, str) and (not isinstance(count, int) or count > 0):
                suffix = f"({count})" if isinstance(count, int) else ""
                by_path[rel].append(f"baseline:projection_chains{suffix}")

    enc = read_json("encoding_readability_baseline.json")
    if isinstance(enc, dict):
        for rel, val in sorted(enc.items()):
            if isinstance(rel, str) and val:
                by_path[rel].append("baseline:encoding_readability")

    tidy = read_json("tidy_surface_baseline.json")
    if isinstance(tidy, dict):
        for rel, count in sorted(tidy.items()):
            if isinstance(rel, str) and (not isinstance(count, int) or count > 0):
                suffix = f"({count})" if isinstance(count, int) else ""
                by_path[rel].append(f"baseline:tidy_surface{suffix}")

    sec = read_json("security_premises_baseline.json")
    if isinstance(sec, dict):
        sec_counts: Counter[str] = Counter()
        for entry in sec.values():
            if isinstance(entry, dict) and isinstance(entry.get("module"), str):
                sec_counts[entry["module"]] += 1
        for rel, count in sorted(sec_counts.items()):
            by_path[rel].append(f"baseline:security_premises({count})")

    red = read_json("reduction_witnesses_baseline.json")
    if isinstance(red, dict):
        gap_counts: Counter[str] = Counter()
        other_counts: Counter[str] = Counter()
        for entry in red.values():
            if isinstance(entry, dict) and isinstance(entry.get("module"), str):
                if entry.get("kind") == "gap":
                    gap_counts[entry["module"]] += 1
                else:
                    other_counts[entry["module"]] += 1
        for rel in sorted(set(gap_counts) | set(other_counts)):
            if gap_counts[rel]:
                by_path[rel].append(f"baseline:reduction_witnesses_gap({gap_counts[rel]})")
            elif other_counts[rel]:
                by_path[rel].append(f"baseline:reduction_witnesses({other_counts[rel]})")

    return dict(by_path)


def _blank_preserving_newlines(match: re.Match[str]) -> str:
    seg = match.group(0)
    nl = seg.count("\n")
    return (" " + "\n" * nl + " ") if nl else (" " * len(seg))


FAST_DOC_DIGIT_RE = re.compile(r"\d")


def scan_docstring(
    doc: str, bib_keys: frozenset[str], yearless_bib_keys: frozenset[str] = frozenset()
) -> tuple[set[str], set[int], set[int]]:
    """Extract `(citation_keys, issue_refs, open_gap_refs)` from one docstring body."""
    has_bracket = "[" in doc
    has_hash = "#" in doc
    if not has_bracket and not has_hash:
        return set(), set(), set()
    has_digit = bool(FAST_DOC_DIGIT_RE.search(doc))
    has_yearless = bool(
        has_bracket and yearless_bib_keys and any(k in doc for k in yearless_bib_keys)
    )
    if not has_digit and not has_yearless:
        return set(), set(), set()
    need_cites = has_bracket and (has_digit or has_yearless)
    need_issues = has_hash and has_digit or ("github.com/cslib-community" in doc)
    if not need_cites and not need_issues:
        return set(), set(), set()

    masked = doc
    if "```" in masked or "~~~" in masked:
        masked = DOC_FENCE_RE.sub(_blank_preserving_newlines, masked)
    if ">" in masked:
        masked = DOC_BLOCKQUOTE_RE.sub(_blank_preserving_newlines, masked)

    issue_positions: list[tuple[int, int]] = []
    if "`" in masked or "$" in masked or "\\" in masked or "](" in masked:
        def replace_inline(m: re.Match[str]) -> str:
            if need_issues:
                code_body = m.group("code")
                if code_body is not None:
                    if cm := STANDALONE_CODE_ISSUE_RE.match(code_body):
                        prefix = masked[max(0, m.start() - 40):m.start()]
                        if not EXTERNAL_ISSUE_PREFIX_RE.search(prefix):
                            issue_positions.append((m.start(), int(cm.group("num"))))
                else:
                    target = m.group("link_target")
                    if target is not None:
                        raw_target = target.strip("<>")
                        if fm := FRONTIER_ISSUE_URL_RE.search(raw_target):
                            issue_positions.append((m.start(), int(fm.group("num"))))
                        elif not EXTERNAL_REPO_URL_RE.search(raw_target):
                            link_text = m.group("link_text") or ""
                            for bm in BARE_ISSUE_RE.finditer(link_text):
                                issue_positions.append((m.start(), int(bm.group("num"))))
            return _blank_preserving_newlines(m)

        masked = DOC_INLINE_RE.sub(replace_inline, masked)

    citations: set[str] = set()
    if need_cites:
        for bracket in DOC_BRACKET_RE.finditer(masked):
            for segment in CITATION_SEGMENT_RE.finditer(bracket.group(1)):
                key = segment.group(0).strip()
                if not key:
                    continue
                if bib_keys:
                    if key in bib_keys:
                        citations.add(key)
                elif CITATION_KEY_RE.fullmatch(key):
                    citations.add(key)

    if need_issues:
        for bm in BARE_ISSUE_RE.finditer(masked):
            prefix = masked[max(0, bm.start() - 40):bm.start()]
            if EXTERNAL_ISSUE_PREFIX_RE.search(prefix):
                continue
            issue_positions.append((bm.start(), int(bm.group("num"))))

    issues: set[int] = set()
    open_gaps: set[int] = set()
    if issue_positions:
        for pos, num in issue_positions:
            issues.add(num)
            win_start = max(0, pos - 90)
            win_end = min(len(doc), pos + 60)
            # Clip to the enclosing sentence / paragraph so neighbouring issues don't bleed.
            for sep in ("\n\n", ". ", ".\n"):
                s_idx = doc.rfind(sep, win_start, pos)
                if s_idx >= 0:
                    win_start = max(win_start, s_idx + len(sep))
                e_idx = doc.find(sep, pos, win_end)
                if e_idx >= 0:
                    win_end = min(win_end, e_idx)
            if OPEN_GAP_CONTEXT_RE.search(doc[win_start:win_end]):
                open_gaps.add(num)

    return citations, issues, open_gaps


def parse_header_imports(text: str) -> tuple[bool, list[HeaderImport]]:
    """Lex a Lean file header, returning `(has_module_kw, imports)` with exact byte offsets."""
    n = len(text)
    pos = 0

    def skip_trivia(idx: int) -> tuple[int, bool]:
        """Return `(next_idx, hit_docstring)`."""
        while idx < n:
            ch = text[idx]
            if ch in (" ", "\t", "\r", "\n"):
                idx += 1
                continue
            if ch == "-" and idx + 1 < n and text[idx + 1] == "-":
                nl = text.find("\n", idx + 2)
                return (n, False) if nl < 0 else skip_trivia(nl + 1)
            if ch == "/" and idx + 1 < n and text[idx + 1] == "-":
                if text.startswith(("/-!", "/--"), idx) and not text.startswith("/---", idx):
                    return idx, True
                depth = 1
                idx += 2
                while idx < n and depth > 0:
                    m = COMMENT_SPECIAL_RE.search(text, idx)
                    if not m:
                        return n, False
                    depth += 1 if m[0] == "/-" else -1
                    idx = m.end()
                continue
            break
        return idx, False

    def read_token(idx: int) -> tuple[str | None, int, int]:
        idx, hit_doc = skip_trivia(idx)
        if hit_doc or idx >= n:
            return None, idx, idx
        start = idx
        while idx < n and not text[idx].isspace() and not text.startswith(("--", "/-"), idx):
            idx += 1
        return text[start:idx], start, idx

    has_module = False
    tok, start, end = read_token(pos)
    if tok == "module":
        has_module = True
        pos = end
        tok, start, end = read_token(pos)
    if tok == "prelude":
        pos = end
        tok, start, end = read_token(pos)

    imports: list[HeaderImport] = []
    while tok is not None:
        stmt_start = start
        is_public = False
        is_meta = False
        is_all = False
        cur_tok, cur_end = tok, end
        if cur_tok == "public":
            is_public = True
            cur_tok, _, cur_end = read_token(cur_end)
        if cur_tok == "meta":
            is_meta = True
            cur_tok, _, cur_end = read_token(cur_end)
        if cur_tok != "import":
            break
        nxt_tok, nxt_start, nxt_end = read_token(cur_end)
        if nxt_tok == "all":
            is_all = True
            nxt_tok, nxt_start, nxt_end = read_token(nxt_end)
        if nxt_tok is None:
            break
        imports.append(
            HeaderImport(
                module=nxt_tok,
                is_public=is_public,
                is_meta=is_meta,
                is_all=is_all,
                mod_start=nxt_start,
                mod_end=nxt_end,
                stmt_start=stmt_start,
                stmt_end=nxt_end,
            )
        )
        pos = nxt_end
        tok, start, end = read_token(pos)
    return has_module, imports


def lex_comments_and_code(
    text: str,
) -> tuple[list[MarkerSpan], bool, str | None, list[tuple[bool, str]], str]:
    """Single-pass lexer returning `(markers, has_vendored_note, authors, docstrings, code)`.

    `markers` joins wrapped parenthetical continuation `-- ...` comment lines onto the marker
    and records the full `(line_start, span_end)` range (including trailing newline when present).
    `code` preserves newlines and masks comments, strings, raw strings, and character literals.
    """
    n = len(text)
    line_comments: list[tuple[int, int]] = []
    docstrings: list[tuple[bool, str]] = []
    authors: str | None = None
    saw_first_block = False
    code_parts: list[str] = []
    pos = 0

    def append_masked(start: int, end: int) -> None:
        chunk = text[start:end]
        nl_count = chunk.count("\n")
        if nl_count == 0:
            code_parts.append(" " * (end - start))
        else:
            code_parts.append("\n" * nl_count)

    while pos < n:
        match = NORMAL_SPECIAL_RE.search(text, pos)
        if not match:
            code_parts.append(text[pos:])
            break
        j = match.start()
        if j > pos:
            code_parts.append(text[pos:j])
        tok = match[0]
        if tok == "--":
            nl = text.find("\n", j + 2)
            end = n if nl < 0 else nl
            line_comments.append((j, end))
            code_parts.append(" ")
            pos = end
        elif tok == "/-":
            is_mod_doc = text.startswith("/-!", j)
            is_decl_doc = text.startswith("/--", j) and not text.startswith("/---", j)
            depth = 1
            k = j + 2
            close_start = n
            while k < n and depth > 0:
                cm = COMMENT_SPECIAL_RE.search(text, k)
                if not cm:
                    k = n
                    break
                if cm[0] == "/-":
                    depth += 1
                else:
                    depth -= 1
                    if depth == 0:
                        close_start = cm.start()
                k = cm.end()
            if not saw_first_block and not is_mod_doc and not is_decl_doc and j < 64:
                saw_first_block = True
                block_body = text[j + 2:close_start]
                if am := AUTHORS_RE.search(block_body):
                    authors = " ".join(am.group("authors").split())
            if is_mod_doc or is_decl_doc:
                docstrings.append((is_mod_doc, text[j + 3:close_start]))
            append_masked(j, k)
            pos = k
        elif tok == "'":
            lit = CHAR_LITERAL_RE.match(text, j)
            if lit:
                append_masked(j, lit.end())
                pos = lit.end()
            else:
                code_parts.append("'")
                pos = j + 1
        elif tok == '"':
            k = j + 1
            while k < n:
                sm = STRING_SPECIAL_RE.search(text, k)
                if not sm:
                    k = n
                    break
                if text[sm.start()] == "\\":
                    k = min(n, sm.start() + 2)
                else:
                    k = sm.end()
                    break
            append_masked(j, k)
            pos = k
        else:
            # Raw string literal `r#*"..."#*`.
            close = '"' + tok[1:-1]
            end_idx = text.find(close, match.end())
            k = n if end_idx < 0 else end_idx + len(close)
            append_masked(j, k)
            pos = k

    markers: list[MarkerSpan] = []
    has_vendored_note = False
    idx = 0
    num_lc = len(line_comments)
    while idx < num_lc:
        c_start, c_end = line_comments[idx]
        line_start = text.rfind("\n", 0, c_start) + 1
        standalone = not text[line_start:c_start].strip()
        comment_text = text[c_start:c_end]
        if standalone:
            if VENDORED_NOTE_RE.match(comment_text):
                has_vendored_note = True
            elif mm := MARKER_RE.fullmatch(comment_text):
                status = mm.group("status")
                span_end = c_end + (1 if c_end < n and text[c_end] == "\n" else 0)
                # Join immediately following standalone `-- ...` lines while parens are open.
                while status.count("(") > status.count(")") and idx + 1 < num_lc:
                    next_start, next_end = line_comments[idx + 1]
                    next_line_start = text.rfind("\n", 0, next_start) + 1
                    if next_line_start != span_end or text[next_line_start:next_start].strip():
                        break
                    next_comment = text[next_start:next_end]
                    if MARKER_RE.fullmatch(next_comment) or VENDORED_NOTE_RE.match(next_comment):
                        break
                    bm = COMMENT_BODY_RE.fullmatch(next_comment)
                    if not bm:
                        break
                    cont = bm.group("body")
                    status = f"{status} {cont}".strip()
                    span_end = next_end + (1 if next_end < n and text[next_end] == "\n" else 0)
                    idx += 1
                markers.append(MarkerSpan(status=status, line_start=line_start, span_end=span_end))
        idx += 1

    return markers, has_vendored_note, authors, docstrings, "".join(code_parts)


def count_public_decls(code: str, has_module_kw: bool) -> int:
    """Count top-level public declarations respecting Lean 4 `module` section scoping."""
    default_pub = not has_module_kw
    # Stack of `(kind, segment_name, is_public)`.
    stack: list[tuple[str, str, bool]] = []
    count = 0

    for m in TOP_STATEMENT_RE.finditer(code):
        mods = m.group("mods").split()
        kw = m.group("kw")
        name = m.group("name")
        cur_pub = stack[-1][2] if stack else default_pub
        explicit_pub = "public" in mods
        explicit_priv = "private" in mods

        if kw in ("section", "namespace"):
            sec_pub = False if explicit_priv else (True if explicit_pub else cur_pub)
            if name:
                for seg in name.split("."):
                    stack.append((kw, seg, sec_pub))
            else:
                stack.append((kw, "", sec_pub))
        elif kw == "mutual":
            sec_pub = False if explicit_priv else (True if explicit_pub else cur_pub)
            stack.append(("mutual", "", sec_pub))
        elif kw == "end":
            if name:
                for seg in reversed(name.split(".")):
                    if stack and stack[-1][1] == seg:
                        stack.pop()
                    else:
                        # Recover cleanly if a nested header had an unusual name.
                        for pos in range(len(stack) - 1, -1, -1):
                            if stack[pos][1] == seg:
                                del stack[pos:]
                                break
            elif stack:
                stack.pop()
        elif kw in DECL_KEYWORDS:
            if not explicit_priv and (explicit_pub or cur_pub):
                count += 1
    return count


def module_area(rel_path: pathlib.Path) -> str:
    """Return a concise 1- or 2-level area label under `CslibFrontier/`."""
    parts = rel_path.with_suffix("").parts[1:]
    if len(parts) >= 3:
        return f"{parts[0]}/{parts[1]}"
    if len(parts) == 2:
        return parts[0]
    return "(root)"


def normalize_area_prefix(area: str) -> str:
    """Normalize `--area` (path or dotted module prefix) to a dotted `CslibFrontier.*` prefix."""
    cleaned = area.strip().strip("/").removesuffix(".lean").replace("/", ".")
    if not cleaned:
        return LIB
    if cleaned == LIB or cleaned.startswith(LIB + "."):
        return cleaned
    return f"{LIB}.{cleaned}"


def matches_area(module: str, area_prefix: str | None) -> bool:
    if not area_prefix or area_prefix == LIB:
        return True
    return module == area_prefix or module.startswith(area_prefix + ".")


def resolve_mathlib_destination(
    rec: ModuleRecord,
    override_dest: str | None = None,
    mathlib_root: pathlib.Path | None = None,
) -> tuple[str | None, str, bool]:
    """Return `(rel_dest_path, status, collides)` for a Mathlib candidate.

    `status` is one of:
      * `new-file`: explicitly marked as a new file, or verified absent from `mathlib_root`
      * `target-file`: names a `Mathlib/.../*.lean` path (existence unchecked without `--mathlib`)
      * `existing-file`: destination `.lean` file already exists in `mathlib_root`
      * `addition`: marker indicates additions to / placement beside an existing file
      * `multi-file`: marker names multiple destination `.lean` files
      * `directory-proposal`: marker gave a directory; filename proposed from local stem
      * `needs-destination`: marker gave only a topic hint or bare `Mathlib`
    """
    if override_dest:
        cleaned = override_dest.strip().lstrip("/")
        if cleaned.startswith("Mathlib.") and "/" not in cleaned:
            cleaned = cleaned.replace(".", "/") + ".lean"
        if not cleaned.endswith(".lean"):
            cleaned += ".lean"
        if not cleaned.startswith("Mathlib/"):
            cleaned = f"Mathlib/{cleaned}"
        collides = False
        if mathlib_root is not None:
            dest_path = mathlib_root / cleaned
            collides = dest_path.exists() or dest_path.is_symlink()
        return cleaned, ("existing-file" if collides else "new-file"), collides

    info = rec.marker
    if len(info.all_dests) > 1 and sum(d.endswith(".lean") for d in info.all_dests) > 1:
        dest = info.target_dest
        collides = bool(
            dest and mathlib_root is not None
            and ((mathlib_root / dest).exists() or (mathlib_root / dest).is_symlink())
        )
        return dest, "multi-file", collides

    dest = info.target_dest
    if not dest:
        return None, "needs-destination", False

    stem = pathlib.Path(rec.path).name
    if dest.endswith("/"):
        proposed = f"{dest}{stem}"
        collides = bool(
            mathlib_root is not None
            and ((mathlib_root / proposed).exists() or (mathlib_root / proposed).is_symlink())
        )
        return proposed, ("existing-file" if collides else "directory-proposal"), collides

    if dest.endswith(".lean"):
        collides = bool(
            mathlib_root is not None
            and ((mathlib_root / dest).exists() or (mathlib_root / dest).is_symlink())
        )
        if collides:
            return dest, "existing-file", True
        if info.dest_kind == "existing-or-beside":
            return dest, "addition", False
        if info.dest_kind == "new-file" or mathlib_root is not None:
            return dest, "new-file", False
        return dest, "target-file", False

    # `module-or-area`, e.g. `Mathlib/GroupTheory/Perm/Cycle` or `Mathlib/Data/List`.
    candidate_file = f"{dest}.lean"
    if mathlib_root is not None:
        file_path = mathlib_root / candidate_file
        dir_path = mathlib_root / dest
        if file_path.exists() or file_path.is_symlink():
            return candidate_file, "existing-file", True
        if dir_path.is_dir():
            proposed = f"{dest}/{stem}"
            collides = (mathlib_root / proposed).exists() or (mathlib_root / proposed).is_symlink()
            return proposed, ("existing-file" if collides else "directory-proposal"), collides
    if info.is_addition:
        return candidate_file, "addition", False
    return f"{dest}/{stem}", "directory-proposal", False


def scan_file(
    path: pathlib.Path,
    root: pathlib.Path,
    bib_keys: frozenset[str],
    baseline_warnings: dict[str, list[str]],
    yearless_bib_keys: frozenset[str] = frozenset(),
) -> ModuleRecord:
    rel = path.relative_to(root)
    rel_str = rel.as_posix()
    mod = ".".join(rel.with_suffix("").parts)
    text = path.read_text(encoding="utf-8")
    loc = text.count("\n") + (1 if text and not text.endswith("\n") else 0)

    has_module, header_imports = parse_header_imports(text)
    marker_spans, has_vendored_note, authors, docstrings, code = lex_comments_and_code(text)

    primary = parse_marker(marker_spans[0].status) if marker_spans else MarkerInfo("missing", "")
    secondary = tuple(parse_marker(sp.status) for sp in marker_spans[1:])

    title: str | None = None
    citations: set[str] = set()
    issues: set[int] = set()
    open_gaps: set[int] = set()
    for is_mod_doc, body in docstrings:
        if is_mod_doc and title is None:
            if tm := TITLE_RE.search(body):
                title = tm.group("title")
        c_keys, d_issues, d_gaps = scan_docstring(body, bib_keys, yearless_bib_keys)
        citations.update(c_keys)
        issues.update(d_issues)
        open_gaps.update(d_gaps)

    imports_init = False
    local_pub: list[str] = []
    local_priv: list[str] = []
    cslib_imp: list[str] = []
    mathlib_imp: list[str] = []
    other_imp: list[str] = []
    for imp in header_imports:
        target = imp.module
        if target == INIT_MODULE:
            imports_init = True
        elif target == LIB or target.startswith(LIB + "."):
            if imp.is_public or not has_module:
                local_pub.append(target)
            else:
                local_priv.append(target)
        elif target == UPSTREAM_LIB or target.startswith(UPSTREAM_LIB + "."):
            cslib_imp.append(target)
        elif target == MATHLIB_LIB or target.startswith(MATHLIB_LIB + "."):
            mathlib_imp.append(target)
        else:
            other_imp.append(target)

    # Check non-header code for `Cslib` namespace/identifier references on Mathlib candidates.
    uses_cslib_ns = False
    if primary.kind == "mathlib-candidate":
        header_end = header_imports[-1].stmt_end if header_imports else 0
        # Approximate body slice on masked code (strip header import lines).
        body_start_line = text.count("\n", 0, header_end)
        body_lines = code.splitlines()[body_start_line + (1 if header_imports else 0):]
        body_code = "\n".join(body_lines)
        uses_cslib_ns = bool(CSLIB_CODE_REF_RE.search(body_code))

    pub_decls = count_public_decls(code, has_module)
    base_warns = list(baseline_warnings.get(rel_str, ()))

    return ModuleRecord(
        module=mod,
        path=rel_str,
        area=module_area(rel),
        loc=loc,
        has_module_kw=has_module,
        marker=primary,
        secondary_markers=secondary,
        has_vendored_note=has_vendored_note,
        title=title,
        authors=authors,
        public_decls=pub_decls,
        imports_init=imports_init,
        local_public_imports=tuple(dict.fromkeys(local_pub)),
        local_private_imports=tuple(dict.fromkeys(local_priv)),
        cslib_imports=tuple(dict.fromkeys(cslib_imp)),
        mathlib_imports=tuple(dict.fromkeys(mathlib_imp)),
        other_imports=tuple(dict.fromkeys(other_imp)),
        uses_cslib_namespace=uses_cslib_ns,
        citations=tuple(sorted(citations, key=lambda k: (k.casefold(), k))),
        issue_refs=tuple(sorted(issues)),
        open_gap_refs=tuple(sorted(open_gaps)),
        warnings=tuple(base_warns),
    )


class UpstreamGraph:
    """Indexed repository-wide upstream dependency graph with bitset closure queries."""

    def __init__(
        self,
        root: pathlib.Path,
        modules: dict[str, ModuleRecord],
        bib_entries: dict[str, str],
        cslib_root: pathlib.Path | None = None,
        mathlib_root: pathlib.Path | None = None,
    ) -> None:
        self.root = root
        self.bib_entries = bib_entries
        self.cslib_root = cslib_root
        self.mathlib_root = mathlib_root

        # Active local edges exclude `CslibFrontier.Init` and `merged` shims.
        self.active_deps: dict[str, tuple[str, ...]] = {}
        self.merged_deps: dict[str, tuple[str, ...]] = {}
        self.missing_local_deps: dict[str, tuple[str, ...]] = {}
        self.direct_importers: dict[str, list[str]] = defaultdict(list)
        self.public_importers: dict[str, list[str]] = defaultdict(list)
        self.private_importers: dict[str, list[str]] = defaultdict(list)

        sorted_names = sorted(modules)
        self_loop_mods: set[str] = set()
        for name in sorted_names:
            rec = modules[name]
            act: list[str] = []
            mrg: list[str] = []
            miss: list[str] = []
            pub_set = set(rec.local_public_imports)
            for dep in rec.local_imports:
                if dep == INIT_MODULE:
                    continue
                if dep == name:
                    self_loop_mods.add(name)
                    continue
                dep_rec = modules.get(dep)
                if dep_rec is None:
                    miss.append(dep)
                    continue
                if dep_rec.marker.kind == "merged":
                    mrg.append(dep)
                    continue
                act.append(dep)
                self.direct_importers[dep].append(name)
                if dep in pub_set:
                    self.public_importers[dep].append(name)
                else:
                    self.private_importers[dep].append(name)
            self.active_deps[name] = tuple(act)
            self.merged_deps[name] = tuple(mrg)
            self.missing_local_deps[name] = tuple(miss)

        # Iterative Tarjan SCC for cycle detection + condensation topological order.
        sccs = self._compute_sccs(sorted_names)
        self.cycles: list[tuple[str, ...]] = []
        self.cyclic_modules: set[str] = set()
        for comp in sccs:
            if len(comp) > 1:
                ordered = tuple(sorted(comp))
                self.cycles.append(ordered)
                self.cyclic_modules.update(comp)
            elif comp[0] in self_loop_mods:
                self.cycles.append((comp[0],))
                self.cyclic_modules.add(comp[0])
        self.cycles.sort()

        # Finalize deterministic readiness warnings per module now that edges & cycles are known.
        enriched: dict[str, ModuleRecord] = {}
        for name in sorted_names:
            rec = modules[name]
            warns = list(rec.warnings)
            if name in self.cyclic_modules:
                warns.append("import-cycle")
            if self.missing_local_deps[name]:
                for miss in self.missing_local_deps[name]:
                    warns.append(f"missing-local-import:{miss}")

            sub_prs: list[str] = []
            vend_groups: list[str] = []
            local_only_deps: list[str] = []
            for dep in self.active_deps[name]:
                dm = modules[dep].marker
                if dm.kind == "submitted" and dm.group_label:
                    sub_prs.append(dm.group_label)
                elif dm.kind == "vendored" and dm.group_label:
                    vend_groups.append(dm.group_label)
                elif dm.kind == "local-only":
                    local_only_deps.append(dep)
            if sub_prs:
                warns.append("imports-submitted:" + ",".join(sorted(set(sub_prs))))
            if vend_groups:
                warns.append("imports-vendored:" + ",".join(sorted(set(vend_groups))))
            if local_only_deps:
                warns.append("imports-local-only:" + ",".join(sorted(set(local_only_deps))))

            if rec.secondary_markers and rec.marker.kind in (
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
                "core-candidate",
            ):
                sec_labels: list[str] = []
                for sm in rec.secondary_markers:
                    if sm.kind in ("submitted", "vendored"):
                        sec_labels.append(f"{sm.kind}:{sm.group_label or sm.kind}")
                if sec_labels:
                    warns.append("embedded-upstream-block:" + ",".join(sorted(set(sec_labels))))
            if rec.has_vendored_note and rec.marker.kind in (
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
            ):
                warns.append("vendored-note")

            if rec.open_gap_refs:
                refs = ",".join(f"#{n}" for n in rec.open_gap_refs)
                warns.append(f"docstring-open-gap:{refs}")
            other_issues = [n for n in rec.issue_refs if n not in set(rec.open_gap_refs)]
            if other_issues:
                refs = ",".join(f"#{n}" for n in other_issues)
                warns.append(f"docstring-issue-ref:{refs}")

            if rec.marker.kind == "mathlib-candidate":
                non_init = rec.cslib_non_init_imports
                if non_init:
                    warns.append("imports-cslib:" + ",".join(non_init))
                if rec.uses_cslib_namespace:
                    warns.append("cslib-namespace")
                if rec.marker.split_target:
                    warns.append("split-target")
                if (
                    len(rec.marker.all_dests) > 1
                    and sum(d.endswith(".lean") for d in rec.marker.all_dests) > 1
                ):
                    warns.append("multi-dest")
                if mathlib_root is not None:
                    _, _, collides = resolve_mathlib_destination(rec, mathlib_root=mathlib_root)
                    if collides:
                        warns.append("mathlib-dest-exists")
            elif rec.marker.kind == "cslib-annotated" and rec.marker.is_addition:
                warns.append("existing-file-addition")

            if cslib_root is not None and rec.marker.kind in ("cslib-candidate", "cslib-annotated"):
                rel_tail = pathlib.Path(rec.path).relative_to(LIB)
                dest = cslib_root / UPSTREAM_LIB / rel_tail
                if dest.exists() or dest.is_symlink():
                    warns.append("cslib-dest-exists")

            enriched[name] = replace(rec, warnings=tuple(warns))
        self.modules = enriched

        # Tarjan produces SCCs in dependency-first (reverse topological) order!
        self.topo_order: list[str] = []
        comp_of: dict[str, int] = {}
        for cid, comp in enumerate(sccs):
            for mod in sorted(comp):
                comp_of[mod] = cid
                self.topo_order.append(mod)

        self.index_of: dict[str, int] = {m: i for i, m in enumerate(self.topo_order)}
        n_mods = len(self.topo_order)
        self.dep_mask: list[int] = [0] * n_mods
        self.anc_mask: list[int] = [0] * n_mods
        self.desc_mask: list[int] = [0] * n_mods
        self.depth: dict[str, int] = {}

        # Forward DP over SCCs (dependencies always precede importers).
        for comp in sccs:
            comp_sorted = sorted(comp)
            comp_bits = 0
            for m in comp_sorted:
                comp_bits |= 1 << self.index_of[m]
            anc = comp_bits
            max_dep_depth = -1
            for m in comp_sorted:
                mi = self.index_of[m]
                dm = 0
                for d in self.active_deps[m]:
                    di = self.index_of[d]
                    dm |= 1 << di
                    anc |= self.anc_mask[di]
                    if comp_of[d] != comp_of[m]:
                        d_depth = self.depth[d]
                        if d_depth > max_dep_depth:
                            max_dep_depth = d_depth
                self.dep_mask[mi] = dm
            cur_depth = max_dep_depth + 1
            for m in comp_sorted:
                self.anc_mask[self.index_of[m]] = anc
                self.depth[m] = cur_depth

        # Reverse DP over SCCs for exact transitive downstream fan-out.
        for comp in reversed(sccs):
            comp_sorted = sorted(comp)
            comp_bits = 0
            for m in comp_sorted:
                comp_bits |= 1 << self.index_of[m]
            desc = comp_bits
            for m in comp_sorted:
                for w in self.direct_importers.get(m, ()):
                    desc |= self.desc_mask[self.index_of[w]]
            for m in comp_sorted:
                self.desc_mask[self.index_of[m]] = desc

        # Precompute kind bitmasks.
        self.kind_masks: dict[str, int] = defaultdict(int)
        for i, m in enumerate(self.topo_order):
            self.kind_masks[self.modules[m].marker.kind] |= 1 << i

        # Exclude `CslibFrontier.Init` itself from downstream unblock counts.
        self.init_mask = (1 << self.index_of[INIT_MODULE]) if INIT_MODULE in self.index_of else 0

    def _compute_sccs(self, nodes: list[str]) -> list[list[str]]:
        """Iterative Tarjan SCC over `self.active_deps`; returns SCCs dependency-first."""
        index_counter = 0
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        on_stack: set[str] = set()
        tarjan_stack: list[str] = []
        sccs: list[list[str]] = []

        for root_node in nodes:
            if root_node in indices:
                continue
            call_stack: list[tuple[str, int]] = [(root_node, 0)]
            indices[root_node] = lowlink[root_node] = index_counter
            index_counter += 1
            tarjan_stack.append(root_node)
            on_stack.add(root_node)

            while call_stack:
                v, edge_idx = call_stack[-1]
                deps = self.active_deps[v]
                if edge_idx < len(deps):
                    call_stack[-1] = (v, edge_idx + 1)
                    w = deps[edge_idx]
                    if w not in indices:
                        indices[w] = lowlink[w] = index_counter
                        index_counter += 1
                        tarjan_stack.append(w)
                        on_stack.add(w)
                        call_stack.append((w, 0))
                    elif w in on_stack:
                        if indices[w] < lowlink[v]:
                            lowlink[v] = indices[w]
                else:
                    call_stack.pop()
                    if call_stack:
                        parent = call_stack[-1][0]
                        if lowlink[v] < lowlink[parent]:
                            lowlink[parent] = lowlink[v]
                    if lowlink[v] == indices[v]:
                        comp: list[str] = []
                        while True:
                            w = tarjan_stack.pop()
                            on_stack.remove(w)
                            comp.append(w)
                            if w == v:
                                break
                        sccs.append(comp)
        return sccs

    def mask_to_modules(self, mask: int) -> list[str]:
        """Decode a bitset into modules ordered deterministically (dependencies first)."""
        out: list[str] = []
        bits = mask
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            out.append(self.topo_order[idx])
            bits ^= lsb
        return out

    def modules_to_mask(self, mods: list[str] | tuple[str, ...] | set[str]) -> int:
        mask = 0
        for m in mods:
            if m in self.index_of:
                mask |= 1 << self.index_of[m]
        return mask

    def sort_topologically(self, mods: list[str] | tuple[str, ...] | set[str]) -> list[str]:
        """Return `mods` in deterministic dependency-first topological order."""
        present = [m for m in mods if m in self.index_of]
        return sorted(present, key=lambda m: (self.depth[m], m))

    def transitive_fanout_of(self, mod: str) -> int:
        idx = self.index_of[mod]
        return (self.desc_mask[idx] & ~(1 << idx)).bit_count()

    def group_impact(self, group_mods: list[str] | tuple[str, ...] | set[str]) -> tuple[int, int, int]:
        """Return `(direct_importers, direct_unblocks, transitive_fanout)` outside `group_mods`."""
        valid = [m for m in group_mods if m in self.index_of]
        if not valid:
            return 0, 0, 0
        g_mask = self.modules_to_mask(valid)
        merged_ignore = g_mask
        boundary: set[str] = set()
        desc = 0
        for m in valid:
            desc |= self.desc_mask[self.index_of[m]]
            for w in self.direct_importers.get(m, ()):
                if not (g_mask & (1 << self.index_of[w])):
                    boundary.add(w)
        unblocks = sum(
            1 for w in boundary if (self.dep_mask[self.index_of[w]] & ~merged_ignore) == 0
        )
        fanout = (desc & ~g_mask).bit_count()
        return len(boundary), unblocks, fanout

    def is_downward_closed(
        self, mods: list[str] | tuple[str, ...] | set[str], allowed_external_mask: int = 0
    ) -> bool:
        m_mask = self.modules_to_mask(mods)
        permitted = m_mask | allowed_external_mask
        for m in mods:
            idx = self.index_of[m]
            if self.dep_mask[idx] & ~permitted:
                return False
        return True

    def find_cycle_in(self, mask: int) -> list[str] | None:
        """Return a concrete cycle path `A -> B -> ... -> A` within `mask`, if any."""
        for cyc in self.cycles:
            if any((mask & (1 << self.index_of[m])) for m in cyc):
                start = cyc[0]
                if len(cyc) == 1:
                    return [start, start]
                cyc_set = set(cyc)
                # BFS shortest cycle back to `start` inside `cyc_set`.
                queue: list[list[str]] = [[start]]
                visited = {start}
                while queue:
                    path = queue.pop(0)
                    last = path[-1]
                    for dep in self.active_deps[last]:
                        if dep == start:
                            return [*path, start]
                        if dep in cyc_set and dep not in visited:
                            visited.add(dep)
                            queue.append([*path, dep])
                return [*cyc, start]
        return None

    def eligible_kinds_for_target(
        self, target: str, include_annotated: bool = False
    ) -> frozenset[str]:
        if target == "cslib":
            return (
                frozenset({"cslib-candidate", "cslib-annotated"})
                if include_annotated
                else frozenset({"cslib-candidate"})
            )
        if target == "mathlib":
            return frozenset({"mathlib-candidate"})
        if target == "all":
            return frozenset({
                "cslib-candidate",
                "cslib-annotated",
                "mathlib-candidate",
                "core-candidate",
            })
        raise ValueError(f"unsupported target {target!r}")

    def compute_leaves(
        self,
        target: str = "all",
        area: str | None = None,
        clean_only: bool = False,
        include_annotated: bool = False,
        allow_submitted: bool = False,
        max_lines: int | None = None,
        sort_by: str = "leverage",
        top: int = 30,
    ) -> dict[str, Any]:
        """Find candidate modules with zero non-`Init`, non-`merged` local dependencies."""
        area_prefix = normalize_area_prefix(area) if area else None
        kinds = self.eligible_kinds_for_target(
            target, include_annotated=(include_annotated or target == "all")
        )
        allowed_ext = self.kind_masks["submitted"] if allow_submitted else 0

        leaf_mods: list[str] = []
        for mod in self.topo_order:
            rec = self.modules[mod]
            if rec.marker.kind not in kinds:
                continue
            if mod in self.cyclic_modules:
                continue
            if self.missing_local_deps[mod]:
                continue
            idx = self.index_of[mod]
            if (self.dep_mask[idx] & ~allowed_ext) != 0:
                continue
            leaf_mods.append(mod)

        # Compute set-level unblock mask across the full matching leaf frontier.
        frontier_mask = self.modules_to_mask(leaf_mods) | allowed_ext
        co_unblocked_mods: set[str] = set()
        co_unblock_credit: Counter[str] = Counter()
        for mod in self.topo_order:
            idx = self.index_of[mod]
            if frontier_mask & (1 << idx):
                continue
            dm = self.dep_mask[idx]
            if dm and (dm & ~frontier_mask) == 0:
                co_unblocked_mods.add(mod)
                for dep in self.active_deps[mod]:
                    if not (allowed_ext & (1 << self.index_of[dep])):
                        co_unblock_credit[dep] += 1

        entries: list[dict[str, Any]] = []
        for mod in leaf_mods:
            if not matches_area(mod, area_prefix):
                continue
            rec = self.modules[mod]
            if max_lines is not None and rec.loc > max_lines:
                continue
            if clean_only and rec.warnings:
                continue
            dir_imp, sole_unblocks, fanout = self.group_impact((mod,))
            entry: dict[str, Any] = {
                "module": rec.module,
                "path": rec.path,
                "area": rec.area,
                "kind": rec.marker.kind,
                "loc": rec.loc,
                "public_decls": rec.public_decls,
                "direct_unblocks": sole_unblocks,
                "frontier_co_unblocks": co_unblock_credit[mod],
                "direct_importers": dir_imp,
                "public_importers": len(self.public_importers.get(mod, ())),
                "private_importers": len(self.private_importers.get(mod, ())),
                "transitive_fanout": fanout,
                "unblocks_per_100_loc": round(100.0 * sole_unblocks / max(rec.loc, 1), 2),
                "fanout_per_100_loc": round(100.0 * fanout / max(rec.loc, 1), 2),
                "citations": list(rec.citations),
                "cslib_non_init_imports": list(rec.cslib_non_init_imports),
                "warnings": list(rec.warnings),
                "clean": not rec.warnings,
            }
            if rec.title:
                entry["title"] = rec.title
            if rec.marker.kind == "mathlib-candidate":
                dest, dest_status, _ = resolve_mathlib_destination(
                    rec, mathlib_root=self.mathlib_root
                )
                entry["mathlib_dest"] = dest
                entry["mathlib_dest_status"] = dest_status
                entry["mathlib_area"] = rec.marker.target_area
                if rec.marker.note:
                    entry["marker_note"] = rec.marker.note
            elif rec.marker.target_dest:
                entry["target_dest"] = rec.marker.target_dest
            entries.append(entry)

        if sort_by == "unblocks":
            entries.sort(
                key=lambda e: (
                    -e["direct_unblocks"],
                    -e["frontier_co_unblocks"],
                    -e["transitive_fanout"],
                    e["loc"],
                    e["module"],
                )
            )
        elif sort_by == "fanout":
            entries.sort(
                key=lambda e: (
                    -e["transitive_fanout"],
                    -e["direct_unblocks"],
                    e["loc"],
                    e["module"],
                )
            )
        elif sort_by == "loc":
            entries.sort(key=lambda e: (e["loc"], -e["direct_unblocks"], e["module"]))
        elif sort_by == "module":
            entries.sort(key=lambda e: e["module"])
        else:  # "leverage"
            entries.sort(
                key=lambda e: (
                    not e["clean"],
                    -e["unblocks_per_100_loc"],
                    -e["direct_unblocks"],
                    -e["fanout_per_100_loc"],
                    -e["transitive_fanout"],
                    e["loc"],
                    e["module"],
                )
            )

        total_matching = len(entries)
        clean_matching = sum(1 for e in entries if e["clean"])
        shown = entries[:top] if top > 0 else entries
        return {
            "target": target,
            "area": area_prefix,
            "allow_submitted": allow_submitted,
            "clean_only": clean_only,
            "total_leaves": total_matching,
            "clean_leaves": clean_matching,
            "warned_leaves": total_matching - clean_matching,
            "total_loc": sum(e["loc"] for e in entries),
            "frontier_direct_unblocks": len(co_unblocked_mods),
            "shown": len(shown),
            "leaves": shown,
        }

    def _build_batch(
        self,
        target: str,
        kind: str,
        mask: int,
        allowed_ext: int,
    ) -> BatchPlan:
        raw_mods = self.mask_to_modules(mask)
        ordered = tuple(self.sort_topologically(raw_mods))
        assert self.is_downward_closed(ordered, allowed_external_mask=allowed_ext)
        total_loc = sum(self.modules[m].loc for m in ordered)
        pub_decls = sum(self.modules[m].public_decls for m in ordered)
        _, unblocks, fanout = self.group_impact_with_base(mask, allowed_ext)

        cites: set[str] = set()
        cslib_ext: set[str] = set()
        warns: set[str] = set()
        areas: Counter[str] = Counter()
        dest_hints: list[str] = []
        for m in ordered:
            rec = self.modules[m]
            cites.update(rec.citations)
            cslib_ext.update(rec.cslib_non_init_imports)
            areas[rec.area] += 1
            for w in rec.warnings:
                warns.add(w)
            if target == "mathlib":
                dest, _, _ = resolve_mathlib_destination(rec, mathlib_root=self.mathlib_root)
                if dest:
                    dest_hints.append(dest)
            elif rec.marker.target_dest:
                dest_hints.append(rec.marker.target_dest)

        # Common module prefix label as stable batch identifier.
        split_parts = [m.split(".") for m in ordered]
        if len(ordered) == 1:
            batch_id = ordered[0]
        else:
            common: list[str] = []
            for segs in zip(*split_parts):
                if len(set(segs)) == 1:
                    common.append(segs[0])
                else:
                    break
            prefix = ".".join(common) if len(common) >= 2 else f"{LIB}.{areas.most_common(1)[0][0].replace('/', '.')}"
            batch_id = f"{prefix} ({len(ordered)} modules)"

        unique_dests = list(dict.fromkeys(dest_hints))
        if not unique_dests:
            dest_hint = None
        elif len(unique_dests) == 1:
            dest_hint = unique_dests[0]
        else:
            # Find common Mathlib directory prefix when multiple files share a directory.
            dir_parts = [d.split("/")[:-1] for d in unique_dests]
            common_dir: list[str] = []
            for segs in zip(*dir_parts):
                if len(set(segs)) == 1:
                    common_dir.append(segs[0])
                else:
                    break
            dest_hint = (
                "/".join(common_dir) + f"/ ({len(unique_dests)} targets)"
                if len(common_dir) >= 2
                else unique_dests[0] + f" (+{len(unique_dests) - 1})"
            )

        area_label = areas.most_common(1)[0][0]
        return BatchPlan(
            batch_id=batch_id,
            target=target,
            kind=kind,
            area=area_label,
            destination_hint=dest_hint,
            modules=ordered,
            file_count=len(ordered),
            total_loc=total_loc,
            public_decls=pub_decls,
            direct_unblocks=unblocks,
            transitive_fanout=fanout,
            unblocks_per_100_loc=round(100.0 * unblocks / max(total_loc, 1), 2),
            fanout_per_100_loc=round(100.0 * fanout / max(total_loc, 1), 2),
            citations=tuple(sorted(cites, key=lambda k: (k.casefold(), k))),
            cslib_non_init_imports=tuple(sorted(cslib_ext)),
            warnings=tuple(sorted(warns)),
        )

    def group_impact_with_base(self, g_mask: int, allowed_ext: int) -> tuple[int, int, int]:
        """Return `(direct_importers, direct_unblocks, transitive_fanout)` for bitmask `g_mask`."""
        permitted = g_mask | allowed_ext
        boundary: set[int] = set()
        desc = 0
        bits = g_mask
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            mod = self.topo_order[idx]
            desc |= self.desc_mask[idx]
            for w in self.direct_importers.get(mod, ()):
                wi = self.index_of[w]
                if not (permitted & (1 << wi)):
                    boundary.add(wi)
            bits ^= lsb
        unblocks = sum(1 for wi in boundary if (self.dep_mask[wi] & ~permitted) == 0)
        fanout = (desc & ~g_mask).bit_count()
        return len(boundary), unblocks, fanout

    def _cohesion_bucket(self, mod: str, target: str) -> str:
        rec = self.modules[mod]
        if target == "mathlib":
            if rec.marker.target_area and not rec.marker.target_area.startswith("Mathlib ("):
                return rec.marker.target_area
        parts = rec.path.removesuffix(".lean").split("/")[1:]
        if parts and parts[0] in ("Foundations", "Computability", "Algorithms") and len(parts) >= 4:
            return "/".join(parts[:3])
        if len(parts) >= 3:
            return "/".join(parts[:2])
        return parts[0] if parts else ""

    def _are_cohesive_deps(self, deps: list[str], target: str) -> bool:
        return len({self._cohesion_bucket(d, target) for d in deps}) == 1

    def _mask_loc(self, mask: int) -> int:
        total = 0
        bits = mask
        while bits:
            lsb = bits & -bits
            idx = lsb.bit_length() - 1
            total += self.modules[self.topo_order[idx]].loc
            bits ^= lsb
        return total

    def compute_batches(
        self,
        target: str = "cslib",
        max_files: int = 6,
        max_lines: int = 1200,
        min_files: int = 1,
        area: str | None = None,
        top: int = 20,
        clean_only: bool = False,
        include_annotated: bool = False,
        allow_submitted: bool = False,
        allow_overlap: bool = False,
    ) -> dict[str, Any]:
        """Generate and rank downward-closed reviewable PR slices within `(max_files, max_lines)`."""
        if max_files < 1 or max_lines < 1:
            raise ValueError("max_files and max_lines must be positive integers")

        area_prefix = normalize_area_prefix(area) if area else None
        kinds = self.eligible_kinds_for_target(target, include_annotated=include_annotated)
        allowed_ext = self.kind_masks["submitted"] if allow_submitted else 0

        eligible_mask = 0
        for mod in self.topo_order:
            rec = self.modules[mod]
            if rec.marker.kind not in kinds:
                continue
            if mod in self.cyclic_modules or self.missing_local_deps[mod]:
                continue
            if clean_only and rec.warnings:
                continue
            eligible_mask |= 1 << self.index_of[mod]

        permitted_closure = eligible_mask | allowed_ext

        # Modules whose entire transitive active closure is eligible and fits the budget.
        feasible_closures: dict[str, tuple[int, int, int]] = {}  # mod -> (mask, files, loc)
        for mod in self.topo_order:
            idx = self.index_of[mod]
            if not (eligible_mask & (1 << idx)):
                continue
            c_mask = self.anc_mask[idx] & ~allowed_ext
            if (self.anc_mask[idx] & ~permitted_closure) != 0:
                continue
            f_cnt = c_mask.bit_count()
            if f_cnt > max_files:
                continue
            loc = self._mask_loc(c_mask)
            if loc > max_lines:
                continue
            feasible_closures[mod] = (c_mask, f_cnt, loc)

        candidates: dict[int, str] = {}  # mask -> kind label

        def register(mask: int, kind_label: str) -> None:
            if mask == 0 or mask in candidates:
                return
            f_cnt = mask.bit_count()
            if f_cnt < min_files or f_cnt > max_files:
                return
            if self._mask_loc(mask) > max_lines:
                return
            if area_prefix and area_prefix != LIB:
                mods = self.mask_to_modules(mask)
                if not any(matches_area(m, area_prefix) for m in mods):
                    return
            candidates[mask] = kind_label

        # 1. Single-target minimal closures (leaves and multi-file chains/diamonds).
        for mod, (c_mask, f_cnt, _) in feasible_closures.items():
            if area_prefix and not matches_area(mod, area_prefix):
                continue
            register(c_mask, "leaf" if f_cnt == 1 else "closure")

        # 2. Cohesive directory / Mathlib-destination subtree closures.
        dir_groups: dict[str, list[str]] = defaultdict(list)
        for mod in feasible_closures:
            if area_prefix and not matches_area(mod, area_prefix):
                continue
            parent_dir = str(pathlib.Path(self.modules[mod].path).parent)
            dir_groups[parent_dir].append(mod)
            if target == "mathlib":
                mi = self.modules[mod].marker
                if mi.target_dest:
                    key = (
                        mi.target_dest
                        if mi.target_dest.endswith((".lean", "/"))
                        else str(pathlib.Path(mi.target_dest).parent)
                    )
                    dir_groups[f"dest:{key}"].append(mod)

        for group_key, group_mods in sorted(dir_groups.items()):
            if len(group_mods) < 2:
                continue
            # Prefer clean modules first when packing a directory slice so one warned file
            # doesn't taint an otherwise clean subtree batch.
            clean_group = [m for m in group_mods if not self.modules[m].warnings]
            subgroups = [group_mods]
            if 2 <= len(clean_group) < len(group_mods):
                subgroups.insert(0, clean_group)
            label = "mathlib-dest-group" if group_key.startswith("dest:") else "subtree"
            for sub in subgroups:
                full_mask = 0
                for m in sub:
                    full_mask |= feasible_closures[m][0]
                if full_mask.bit_count() <= max_files and self._mask_loc(full_mask) <= max_lines:
                    register(full_mask, label)
                else:
                    # Greedy topological packing within `(max_files, max_lines)`.
                    ordered_sub = sorted(
                        sub,
                        key=lambda m: (
                            self.depth[m],
                            -self.transitive_fanout_of(m),
                            self.modules[m].loc,
                            m,
                        ),
                    )
                    cur_mask = 0
                    cur_loc = 0
                    for m in ordered_sub:
                        add_mask = feasible_closures[m][0]
                        union = cur_mask | add_mask
                        if union == cur_mask or union.bit_count() > max_files:
                            continue
                        added_loc = self._mask_loc(union & ~cur_mask)
                        if cur_loc + added_loc <= max_lines:
                            cur_mask = union
                            cur_loc += added_loc
                    if cur_mask.bit_count() >= 2:
                        register(cur_mask, label)

        # 3. Co-blocker closures: directly unblock downstream modules waiting on 2..max_files
        #    cohesive dependencies (same sub-area, and same destination area for Mathlib).
        if max_files >= 2:
            for w in self.topo_order:
                deps = [
                    d for d in self.active_deps[w] if not (allowed_ext & (1 << self.index_of[d]))
                ]
                if len(deps) < 2 or len(deps) > max_files:
                    continue
                if not all(d in feasible_closures for d in deps):
                    continue
                if area_prefix and not (
                    matches_area(w, area_prefix)
                    or any(matches_area(d, area_prefix) for d in deps)
                ):
                    continue
                if not self._are_cohesive_deps(deps, target):
                    continue
                union = 0
                ok = True
                for d in deps:
                    union |= feasible_closures[d][0]
                    if union.bit_count() > max_files:
                        ok = False
                        break
                if ok and self._mask_loc(union) <= max_lines:
                    register(union, "unblock-set")

        # Score and sort all candidate batches.
        scored: list[tuple[BatchPlan, int]] = [
            (self._build_batch(target, kind_lbl, mask, allowed_ext), mask)
            for mask, kind_lbl in candidates.items()
        ]
        scored.sort(
            key=lambda item: (
                not item[0].clean,
                -item[0].unblocks_per_100_loc,
                -item[0].direct_unblocks,
                -item[0].fanout_per_100_loc,
                -item[0].transitive_fanout,
                item[0].total_loc,
                item[0].modules[0],
                item[0].batch_id,
            )
        )

        if allow_overlap:
            selected = [b for b, _ in (scored[:top] if top > 0 else scored)]
        else:
            selected = []
            used_mask = 0
            for batch, b_mask in scored:
                if used_mask & b_mask:
                    continue
                selected.append(batch)
                used_mask |= b_mask
                if top > 0 and len(selected) >= top:
                    break

        return {
            "target": target,
            "area": area_prefix,
            "max_files": max_files,
            "max_lines": max_lines,
            "min_files": min_files,
            "clean_only": clean_only,
            "include_annotated": include_annotated,
            "allow_submitted": allow_submitted,
            "disjoint": not allow_overlap,
            "eligible_modules": eligible_mask.bit_count(),
            "budget_feasible_targets": len(feasible_closures),
            "candidate_batches": len(scored),
            "shown": len(selected),
            "batches": [batch_to_dict(b) for b in selected],
        }

    def compute_slice(
        self, target_modules: list[str], include_bib: bool = False
    ) -> dict[str, Any]:
        """Compute exact minimal ordered transitive `CslibFrontier.*` closure for targets."""
        normalized: list[str] = []
        missing: list[str] = []
        for raw in target_modules:
            mod = raw.strip().removesuffix(".lean").replace("/", ".")
            if mod not in self.modules:
                missing.append(raw)
            elif mod not in normalized:
                normalized.append(mod)
        if missing:
            raise ValueError(f"unknown module(s): {', '.join(missing)}")

        closure_mask = 0
        for mod in normalized:
            closure_mask |= self.anc_mask[self.index_of[mod]]
        # Drop `CslibFrontier.Init` unless explicitly requested as the sole target.
        if normalized != [INIT_MODULE]:
            closure_mask &= ~self.init_mask

        cycle = self.find_cycle_in(closure_mask)
        ordered = self.sort_topologically(self.mask_to_modules(closure_mask))

        # Depth within the slice itself (layer 0 = slice leaves).
        slice_set = set(ordered)
        slice_layer: dict[str, int] = {}
        for mod in ordered:
            deps_in = [d for d in self.active_deps[mod] if d in slice_set and d in slice_layer]
            slice_layer[mod] = (max((slice_layer[d] for d in deps_in), default=-1) + 1)

        by_kind: dict[str, list[str]] = defaultdict(list)
        merged_shims: set[str] = set()
        missing_imports: set[str] = set()
        cites: set[str] = set()
        cslib_ext: set[str] = set()
        mathlib_ext: set[str] = set()
        mod_entries: list[dict[str, Any]] = []

        for mod in ordered:
            rec = self.modules[mod]
            by_kind[rec.marker.kind].append(mod)
            merged_shims.update(self.merged_deps[mod])
            missing_imports.update(self.missing_local_deps[mod])
            cites.update(rec.citations)
            cslib_ext.update(rec.cslib_non_init_imports)
            mathlib_ext.update(rec.mathlib_imports)
            item: dict[str, Any] = {
                "module": mod,
                "path": rec.path,
                "layer": slice_layer[mod],
                "kind": rec.marker.kind,
                "marker": rec.marker.raw,
                "loc": rec.loc,
                "public_decls": rec.public_decls,
                "local_public_deps": [d for d in rec.local_public_imports if d in slice_set],
                "local_private_deps": [d for d in rec.local_private_imports if d in slice_set],
                "citations": list(rec.citations),
                "warnings": list(rec.warnings),
            }
            if rec.marker.kind == "mathlib-candidate":
                dest, dest_status, _ = resolve_mathlib_destination(
                    rec, mathlib_root=self.mathlib_root
                )
                item["mathlib_dest"] = dest
                item["mathlib_dest_status"] = dest_status
            elif rec.marker.target_dest:
                item["target_dest"] = rec.marker.target_dest
            mod_entries.append(item)

        submitted_groups: dict[str, list[str]] = defaultdict(list)
        vendored_groups: dict[str, list[str]] = defaultdict(list)
        for mod in by_kind.get("submitted", ()):
            lbl = self.modules[mod].marker.group_label or "submitted"
            submitted_groups[lbl].append(mod)
        for mod in by_kind.get("vendored", ()):
            lbl = self.modules[mod].marker.group_label or "vendored"
            vendored_groups[lbl].append(mod)

        non_cslib_blockers = (
            len(by_kind.get("vendored", ()))
            + len(by_kind.get("local-only", ()))
            + len(by_kind.get("missing", ()))
            + len(by_kind.get("unknown", ()))
            + len(missing_imports)
        )
        directly_exportable_cslib = (
            cycle is None
            and non_cslib_blockers == 0
            and not by_kind.get("mathlib-candidate")
            and not by_kind.get("core-candidate")
            and not by_kind.get("cslib-annotated")
            and bool(by_kind.get("cslib-candidate"))
        )
        pure_mathlib_slice = (
            cycle is None
            and set(by_kind.keys()) == {"mathlib-candidate"}
            and not missing_imports
        )

        sorted_cites = sorted(cites, key=lambda k: (k.casefold(), k))
        _, unblocks, fanout = self.group_impact(ordered)
        result: dict[str, Any] = {
            "targets": normalized,
            "total_modules": len(ordered),
            "total_loc": sum(self.modules[m].loc for m in ordered),
            "total_public_decls": sum(self.modules[m].public_decls for m in ordered),
            "max_layer": max(slice_layer.values(), default=0),
            "direct_unblocks": unblocks,
            "transitive_fanout": fanout,
            "cycle": cycle,
            "directly_exportable_cslib": directly_exportable_cslib,
            "pure_mathlib_slice": pure_mathlib_slice,
            "mathlib_cslib_import_free": pure_mathlib_slice and not cslib_ext,
            "breakdown": {
                "cslib_candidate": by_kind.get("cslib-candidate", []),
                "cslib_annotated": by_kind.get("cslib-annotated", []),
                "mathlib_candidate": by_kind.get("mathlib-candidate", []),
                "core_candidate": by_kind.get("core-candidate", []),
                "submitted": dict(sorted(submitted_groups.items())),
                "vendored": dict(sorted(vendored_groups.items())),
                "local_only": by_kind.get("local-only", []),
                "merged_shims": sorted(merged_shims),
                "missing_local_imports": sorted(missing_imports),
            },
            "cslib_non_init_imports": sorted(cslib_ext),
            "mathlib_imports_count": len(mathlib_ext),
            "citations": sorted_cites,
            "modules": mod_entries,
        }
        if directly_exportable_cslib:
            export_mods = by_kind["cslib-candidate"]
            result["suggested_command"] = (
                "python3 scripts/upstream.py --dry-run " + " ".join(export_mods)
            )
        elif pure_mathlib_slice:
            result["suggested_command"] = (
                "python3 scripts/upstream.py prepare-mathlib --dry-run " + " ".join(ordered)
            )
        if include_bib:
            result["bibtex"] = format_bib_entries(sorted_cites, self.bib_entries)
        return result

    def _combined_fanout_with_blocks(
        self, primary_mods: list[str], block_mods: list[str]
    ) -> int:
        """Count modules outside `primary_mods` reached from `primary_mods ∪ block_mods`."""
        p_mask = self.modules_to_mask(primary_mods)
        desc = 0
        for m in primary_mods:
            desc |= self.desc_mask[self.index_of[m]]
        for m in block_mods:
            desc |= self.desc_mask[self.index_of[m]]
        return (desc & ~p_mask).bit_count()

    def in_flight_impact(self) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
        """Compute downstream impact for every `submitted` PR and `vendored` branch group."""
        sub_primary: dict[int, list[str]] = defaultdict(list)
        sub_blocks: dict[int, list[str]] = defaultdict(list)
        sub_shas: dict[int, set[str]] = defaultdict(set)

        vend_primary: dict[tuple[str, str], list[str]] = defaultdict(list)
        vend_blocks: dict[tuple[str, str], list[str]] = defaultdict(list)
        vend_shas: dict[tuple[str, str], set[str]] = defaultdict(set)

        for mod in self.topo_order:
            rec = self.modules[mod]
            pm = rec.marker
            if pm.kind == "submitted" and pm.pr is not None:
                sub_primary[pm.pr].append(mod)
                if pm.sha:
                    sub_shas[pm.pr].add(pm.sha)
            elif pm.kind == "vendored" and pm.owner and pm.branch:
                key = (pm.owner, pm.branch)
                vend_primary[key].append(mod)
                if pm.sha:
                    vend_shas[key].add(pm.sha)
            for sm in rec.secondary_markers:
                if sm.kind == "submitted" and sm.pr is not None:
                    if mod not in sub_primary[sm.pr] and mod not in sub_blocks[sm.pr]:
                        sub_blocks[sm.pr].append(mod)
                    if sm.sha:
                        sub_shas[sm.pr].add(sm.sha)
                elif sm.kind == "vendored" and sm.owner and sm.branch:
                    key = (sm.owner, sm.branch)
                    if mod not in vend_primary[key] and mod not in vend_blocks[key]:
                        vend_blocks[key].append(mod)
                    if sm.sha:
                        vend_shas[key].add(sm.sha)

        submitted_rows: list[dict[str, Any]] = []
        for pr in sorted(set(sub_primary) | set(sub_blocks)):
            prim = sorted(sub_primary.get(pr, ()))
            blks = sorted(sub_blocks.get(pr, ()))
            dir_imp, unblocks, fanout = self.group_impact(prim)
            combined_fanout = self._combined_fanout_with_blocks(prim, blks)
            submitted_rows.append({
                "pr": pr,
                "label": f"#{pr}",
                "shas": sorted(sub_shas.get(pr, ())),
                "module_count": len(prim),
                "block_module_count": len(blks),
                "loc": sum(self.modules[m].loc for m in prim),
                "direct_importers": dir_imp,
                "direct_unblocks": unblocks,
                "transitive_downstream": fanout,
                "transitive_downstream_with_blocks": combined_fanout,
                "modules": prim,
                "block_modules": blks,
            })
        submitted_rows.sort(
            key=lambda r: (-r["transitive_downstream"], -r["transitive_downstream_with_blocks"], r["pr"])
        )

        vendored_rows: list[dict[str, Any]] = []
        for owner, branch in sorted(set(vend_primary) | set(vend_blocks)):
            key = (owner, branch)
            prim = sorted(vend_primary.get(key, ()))
            blks = sorted(vend_blocks.get(key, ()))
            dir_imp, unblocks, fanout = self.group_impact(prim)
            combined_fanout = self._combined_fanout_with_blocks(prim, blks)
            vendored_rows.append({
                "owner": owner,
                "branch": branch,
                "label": f"{owner}:{branch}",
                "shas": sorted(vend_shas.get(key, ())),
                "module_count": len(prim),
                "block_module_count": len(blks),
                "loc": sum(self.modules[m].loc for m in prim),
                "direct_importers": dir_imp,
                "direct_unblocks": unblocks,
                "transitive_downstream": fanout,
                "transitive_downstream_with_blocks": combined_fanout,
                "modules": prim,
                "block_modules": blks,
            })
        vendored_rows.sort(
            key=lambda r: (-r["transitive_downstream"], -r["module_count"], r["label"])
        )
        return submitted_rows, vendored_rows

    def compute_summary(
        self,
        top: int = 10,
        max_files: int = 6,
        max_lines: int = 1200,
    ) -> dict[str, Any]:
        """Compute full repository marker census, blocker taxonomy, and top PR batches."""
        census: dict[str, dict[str, int]] = {}
        for kind in MARKER_KIND_ORDER:
            mask = self.kind_masks.get(kind, 0)
            if mask == 0 and kind in ("missing", "unknown"):
                continue
            mods = self.mask_to_modules(mask)
            census[kind] = {
                "modules": len(mods),
                "loc": sum(self.modules[m].loc for m in mods),
                "public_decls": sum(self.modules[m].public_decls for m in mods),
            }

        vend_mask = self.kind_masks.get("vendored", 0)
        sub_mask = self.kind_masks.get("submitted", 0)
        ml_mask = self.kind_masks.get("mathlib-candidate", 0)
        ann_mask = self.kind_masks.get("cslib-annotated", 0)
        core_mask = self.kind_masks.get("core-candidate", 0)
        cslib_mask = self.kind_masks.get("cslib-candidate", 0)

        # Classify candidate readiness across the DAG.
        cslib_ready_leaves = 0
        cslib_clean_leaves = 0
        cslib_pure_closure = 0
        cslib_stackable_on_submitted = 0
        cslib_blocked_vendored = 0
        cslib_blocked_submitted = 0
        cslib_blocked_mathlib = 0
        cslib_blocked_annotated = 0

        ml_ready_leaves = 0
        ml_clean_leaves = 0
        ml_cslib_free_leaves = 0
        ml_pure_closure = 0
        ml_pure_cslib_free_closure = 0
        ml_imports_cslib_direct = 0
        ml_blocked_vendored = 0
        ml_blocked_cslib_local = 0
        ml_dest_status_counts: Counter[str] = Counter()

        area_stats: dict[str, dict[str, int]] = defaultdict(
            lambda: {
                "modules": 0,
                "loc": 0,
                "cslib_leaves": 0,
                "mathlib_candidates": 0,
                "mathlib_leaves": 0,
                "pure_cslib_closure": 0,
                "blocked_by_vendored": 0,
            }
        )

        # Precompute which Mathlib candidates have a non-Init Cslib import directly.
        ml_has_cslib_mask = 0
        for mod in self.topo_order:
            rec = self.modules[mod]
            if rec.marker.kind == "mathlib-candidate" and rec.cslib_non_init_imports:
                ml_has_cslib_mask |= 1 << self.index_of[mod]

        for mod in self.topo_order:
            rec = self.modules[mod]
            idx = self.index_of[mod]
            anc_other = self.anc_mask[idx] & ~(1 << idx)
            dm = self.dep_mask[idx]
            top_area = rec.path.split("/")[1] if rec.path.count("/") >= 2 else "(root)"
            ast = area_stats[top_area]
            ast["modules"] += 1
            ast["loc"] += rec.loc

            if rec.marker.kind == "cslib-candidate":
                is_leaf = dm == 0 and mod not in self.cyclic_modules
                if is_leaf:
                    cslib_ready_leaves += 1
                    ast["cslib_leaves"] += 1
                    if not rec.warnings:
                        cslib_clean_leaves += 1
                if (anc_other & ~cslib_mask) == 0 and mod not in self.cyclic_modules:
                    cslib_pure_closure += 1
                    ast["pure_cslib_closure"] += 1
                elif (anc_other & ~(cslib_mask | sub_mask)) == 0 and mod not in self.cyclic_modules:
                    cslib_stackable_on_submitted += 1
                if anc_other & vend_mask:
                    cslib_blocked_vendored += 1
                    ast["blocked_by_vendored"] += 1
                if anc_other & sub_mask:
                    cslib_blocked_submitted += 1
                if anc_other & ml_mask:
                    cslib_blocked_mathlib += 1
                if anc_other & ann_mask:
                    cslib_blocked_annotated += 1
            elif rec.marker.kind == "mathlib-candidate":
                ast["mathlib_candidates"] += 1
                _, d_status, _ = resolve_mathlib_destination(rec, mathlib_root=self.mathlib_root)
                ml_dest_status_counts[d_status] += 1
                if rec.cslib_non_init_imports:
                    ml_imports_cslib_direct += 1
                is_leaf = dm == 0 and mod not in self.cyclic_modules
                if is_leaf:
                    ml_ready_leaves += 1
                    ast["mathlib_leaves"] += 1
                    if not rec.cslib_non_init_imports:
                        ml_cslib_free_leaves += 1
                    if not rec.warnings:
                        ml_clean_leaves += 1
                if (anc_other & ~ml_mask) == 0 and mod not in self.cyclic_modules:
                    ml_pure_closure += 1
                    if (self.anc_mask[idx] & ml_has_cslib_mask) == 0:
                        ml_pure_cslib_free_closure += 1
                if anc_other & vend_mask:
                    ml_blocked_vendored += 1
                    ast["blocked_by_vendored"] += 1
                if anc_other & (cslib_mask | ann_mask | core_mask):
                    ml_blocked_cslib_local += 1
            else:
                if anc_other & vend_mask:
                    ast["blocked_by_vendored"] += 1

        # All non-vendored modules transitively importing any vendored module.
        all_blocked_by_vendored = sum(
            1
            for i in range(len(self.topo_order))
            if not (vend_mask & (1 << i)) and (self.anc_mask[i] & vend_mask)
        )
        all_blocked_by_submitted = sum(
            1
            for i in range(len(self.topo_order))
            if not (sub_mask & (1 << i)) and (self.anc_mask[i] & sub_mask)
        )

        submitted_impact, vendored_impact = self.in_flight_impact()
        cslib_batches = self.compute_batches(
            target="cslib", max_files=max_files, max_lines=max_lines, top=top
        )
        mathlib_batches = self.compute_batches(
            target="mathlib", max_files=max_files, max_lines=max_lines, top=top
        )

        ordered_areas = [
            {"area": area_name, **stats}
            for area_name, stats in sorted(
                area_stats.items(), key=lambda kv: (-kv[1]["modules"], kv[0])
            )
            if area_name != "(root)"
        ]

        return {
            "total_modules": len(self.topo_order),
            "total_loc": sum(r.loc for r in self.modules.values()),
            "total_public_decls": sum(r.public_decls for r in self.modules.values()),
            "bibliography_keys": len(self.bib_entries),
            "cycles": [list(c) for c in self.cycles],
            "marker_census": census,
            "readiness": {
                "cslib": {
                    "candidates": census["cslib-candidate"]["modules"],
                    "annotated_candidates": census["cslib-annotated"]["modules"],
                    "ready_leaves": cslib_ready_leaves,
                    "clean_leaves": cslib_clean_leaves,
                    "pure_candidate_closure": cslib_pure_closure,
                    "stackable_on_submitted_only": cslib_stackable_on_submitted,
                    "blocked_by_vendored": cslib_blocked_vendored,
                    "blocked_by_submitted": cslib_blocked_submitted,
                    "blocked_by_mathlib_candidate": cslib_blocked_mathlib,
                    "blocked_by_cslib_annotated": cslib_blocked_annotated,
                },
                "mathlib": {
                    "candidates": census["mathlib-candidate"]["modules"],
                    "ready_leaves": ml_ready_leaves,
                    "cslib_import_free_leaves": ml_cslib_free_leaves,
                    "clean_leaves": ml_clean_leaves,
                    "pure_mathlib_closure": ml_pure_closure,
                    "pure_mathlib_and_cslib_free_closure": ml_pure_cslib_free_closure,
                    "directly_imports_non_init_cslib": ml_imports_cslib_direct,
                    "blocked_by_local_cslib_module": ml_blocked_cslib_local,
                    "blocked_by_vendored": ml_blocked_vendored,
                    "destination_breakdown": dict(sorted(ml_dest_status_counts.items())),
                },
                "all_non_vendored_blocked_by_vendored": all_blocked_by_vendored,
                "all_non_submitted_blocked_by_submitted": all_blocked_by_submitted,
            },
            "submitted_prs": submitted_impact,
            "vendored_branches": vendored_impact,
            "areas": ordered_areas,
            "top_cslib_batches": cslib_batches["batches"],
            "top_mathlib_batches": mathlib_batches["batches"],
        }


def batch_to_dict(batch: BatchPlan) -> dict[str, Any]:
    data: dict[str, Any] = {
        "batch_id": batch.batch_id,
        "target": batch.target,
        "kind": batch.kind,
        "area": batch.area,
        "file_count": batch.file_count,
        "total_loc": batch.total_loc,
        "public_decls": batch.public_decls,
        "direct_unblocks": batch.direct_unblocks,
        "transitive_fanout": batch.transitive_fanout,
        "unblocks_per_100_loc": batch.unblocks_per_100_loc,
        "fanout_per_100_loc": batch.fanout_per_100_loc,
        "clean": batch.clean,
        "citations": list(batch.citations),
        "warnings": list(batch.warnings),
        "modules": list(batch.modules),
    }
    if batch.destination_hint:
        data["destination_hint"] = batch.destination_hint
    if batch.target == "mathlib":
        data["cslib_non_init_imports"] = list(batch.cslib_non_init_imports)
    return data


_WORKER_STATE: tuple[
    pathlib.Path, frozenset[str], frozenset[str], dict[str, list[str]]
] | None = None


def _init_scan_worker(
    root: pathlib.Path,
    bib_keys: frozenset[str],
    yearless_bib_keys: frozenset[str],
    baseline_warnings: dict[str, list[str]],
) -> None:
    global _WORKER_STATE
    _WORKER_STATE = (root, bib_keys, yearless_bib_keys, baseline_warnings)


def _scan_batch_worker(batch: list[pathlib.Path]) -> list[ModuleRecord]:
    assert _WORKER_STATE is not None
    root, bib_keys, yearless_bib_keys, baseline_warnings = _WORKER_STATE
    return [scan_file(p, root, bib_keys, baseline_warnings, yearless_bib_keys) for p in batch]


PARALLEL_FILE_THRESHOLD = 256
MAX_SCAN_WORKERS = 16


def scan_repository(
    root: pathlib.Path = ROOT,
    cslib_root: pathlib.Path | None = None,
    mathlib_root: pathlib.Path | None = None,
    workers: int | None = None,
) -> UpstreamGraph:
    """Scan all `.lean` modules under `<root>/CslibFrontier` and build an `UpstreamGraph`."""
    lib_dir = root / LIB
    if not lib_dir.is_dir():
        raise FileNotFoundError(f"{lib_dir} does not exist")
    bib_keys, bib_entries = load_bibliography(root)
    yearless_bib_keys = frozenset(k for k in bib_keys if not FAST_DOC_DIGIT_RE.search(k))
    baseline_warnings = load_baselines(root)

    paths = [p for p in sorted(lib_dir.rglob("*.lean")) if not p.is_symlink()]
    if workers is None:
        n_workers = (
            min(os.cpu_count() or 1, MAX_SCAN_WORKERS)
            if len(paths) >= PARALLEL_FILE_THRESHOLD
            else 1
        )
    else:
        n_workers = max(1, workers)

    modules: dict[str, ModuleRecord] = {}
    if n_workers > 1:
        chunk_size = max(64, (len(paths) + n_workers * 4 - 1) // (n_workers * 4))
        chunks = [paths[i:i + chunk_size] for i in range(0, len(paths), chunk_size)]
        try:
            with ProcessPoolExecutor(
                max_workers=n_workers,
                initializer=_init_scan_worker,
                initargs=(root, bib_keys, yearless_bib_keys, baseline_warnings),
            ) as pool:
                for recs in pool.map(_scan_batch_worker, chunks):
                    for rec in recs:
                        modules[rec.module] = rec
        except (OSError, PermissionError):
            modules.clear()

    if not modules and paths:
        for path in paths:
            rec = scan_file(path, root, bib_keys, baseline_warnings, yearless_bib_keys)
            modules[rec.module] = rec

    return UpstreamGraph(
        root=root,
        modules=modules,
        bib_entries=bib_entries,
        cslib_root=cslib_root,
        mathlib_root=mathlib_root,
    )


def _line_delete_span(text: str, stmt_start: int, stmt_end: int) -> tuple[int, int]:
    """Return byte span to delete an import statement, trimming full line when standalone."""
    line_start = text.rfind("\n", 0, stmt_start) + 1
    nl = text.find("\n", stmt_end)
    line_end = len(text) if nl < 0 else nl
    before = text[line_start:stmt_start].strip()
    after = text[stmt_end:line_end].strip()
    if not before and (not after or after.startswith("--")):
        return line_start, (line_end + 1 if nl >= 0 else line_end)
    end = stmt_end
    while end < line_end and text[end] == " ":
        end += 1
    return stmt_start, end


def suggest_mathlib_title(dest_rel: str | None, module: str, title: str | None) -> str:
    """Suggest a Mathlib-conventional PR title `feat(Area/Sub): description`."""
    if dest_rel and dest_rel.startswith("Mathlib/"):
        scope_parts = dest_rel.removeprefix("Mathlib/").removesuffix(".lean").split("/")
        scope = "/".join(scope_parts[:3]) if len(scope_parts) > 3 else "/".join(scope_parts)
    else:
        parts = module.split(".")[1:]
        scope = "/".join(parts[-2:]) if len(parts) >= 2 else parts[-1]
    fallback = module.split(".")[-1]
    desc = (title or fallback).rstrip(".")
    if len(desc) > 1 and desc[1].islower():
        desc = desc[0].lower() + desc[1:]
    return f"feat({scope}): {desc}"


def rewrite_for_mathlib(
    text: str,
    local_module_map: dict[str, str],
) -> tuple[str, list[str], list[str], list[str]]:
    """Rewrite a `CslibFrontier` module for Mathlib export.

    * Preserves the copyright/`Authors:` header, `module` keyword, and `public import` modifiers.
    * Drops `public import CslibFrontier.Init` and `public import Cslib.Init`.
    * Rewrites local `CslibFrontier.*` imports present in `local_module_map` to their mapped
      `Mathlib.*` module names, and rewrites matching backticked module references in comments.
    * Drops standalone `-- upstream:` marker comments (including wrapped continuation lines).
    * Returns `(rewritten_text, unmapped_local_imports, cslib_non_init_imports, dropped_inits)`.
    """
    _, header_imports = parse_header_imports(text)
    marker_spans, _, _, _, _ = lex_comments_and_code(text)

    edits: list[tuple[int, int, str]] = []
    unmapped_local: list[str] = []
    cslib_blockers: list[str] = []
    dropped_inits: list[str] = []

    for imp in header_imports:
        target = imp.module
        if target in (INIT_MODULE, UPSTREAM_INIT):
            dropped_inits.append(target)
            d_start, d_end = _line_delete_span(text, imp.stmt_start, imp.stmt_end)
            edits.append((d_start, d_end, ""))
        elif target == LIB or target.startswith(LIB + "."):
            mapped = local_module_map.get(target)
            if mapped:
                edits.append((imp.mod_start, imp.mod_end, mapped))
            else:
                unmapped_local.append(target)
        elif target == UPSTREAM_LIB or target.startswith(UPSTREAM_LIB + "."):
            cslib_blockers.append(target)

    # Remove standalone `-- upstream:` marker spans and rewrite mapped backticked refs in comments.
    for sp in marker_spans:
        edits.append((sp.line_start, sp.span_end, ""))

    # Rewrite backticked references to mapped modules inside comments only (never strings/code).
    if local_module_map:
        from upstream import comment_spans  # noqa: PLC0415

        marker_ranges = [(sp.line_start, sp.span_end) for sp in marker_spans]
        sub_ref = lambda rm: (  # noqa: E731
            f"`{local_module_map[LIB + rm.group('rest')]}`"
            if (LIB + rm.group("rest")) in local_module_map
            else rm.group(0)
        )
        for c_start, c_end in comment_spans(text):
            if any(a <= c_start < b for a, b in marker_ranges):
                continue
            seg = text[c_start:c_end]
            new_seg = MODULE_REF_RE.sub(sub_ref, seg)
            if new_seg != seg:
                edits.append((c_start, c_end, new_seg))

    # Collapse redundant triple newlines created by dropping `CslibFrontier.Init` cleanly.
    out = text
    for start, end, repl in sorted(edits, key=lambda e: (e[0], e[1]), reverse=True):
        out = out[:start] + repl + out[end:]
    out = re.sub(r"\n{3,}", "\n\n", out)
    if not out.endswith("\n"):
        out += "\n"
    return (
        out,
        list(dict.fromkeys(unmapped_local)),
        list(dict.fromkeys(cslib_blockers)),
        list(dict.fromkeys(dropped_inits)),
    )


def prepare_mathlib_slice(
    graph: UpstreamGraph,
    modules: list[str],
    mathlib_root: pathlib.Path | None = None,
    out_dir: pathlib.Path | None = None,
    dest_override: str | None = None,
    expand_closure: bool = False,
    dry_run: bool = False,
    allow_cslib_imports: bool = False,
    force: bool = False,
) -> tuple[int, dict[str, Any]]:
    """Inspect and optionally write Mathlib candidate module(s).

    Returns `(exit_code, report_dict)`. Nothing is written on any blocking error or when
    `dry_run=True` (or when neither `mathlib_root` nor `out_dir` is given).
    """
    if dest_override and len(modules) != 1:
        raise ValueError("--dest may only be used when preparing a single module")
    if mathlib_root is not None:
        if not ((mathlib_root / "Mathlib").is_dir() or (mathlib_root / "lakefile.lean").is_file()
                or (mathlib_root / "lakefile.toml").is_file()):
            raise ValueError(f"{mathlib_root} is not a Mathlib checkout")

    normalized: list[str] = []
    for raw in modules:
        mod = raw.strip().removesuffix(".lean").replace("/", ".")
        if mod not in graph.modules:
            raise ValueError(f"unknown module {raw!r}")
        if mod not in normalized:
            normalized.append(mod)

    if expand_closure:
        mask = 0
        for mod in normalized:
            mask |= graph.anc_mask[graph.index_of[mod]]
        mask &= ~graph.init_mask
        cyc = graph.find_cycle_in(mask)
        if cyc:
            raise CycleError(f"import cycle in slice: {' -> '.join(cyc)}")
        ordered = graph.sort_topologically(graph.mask_to_modules(mask))
    else:
        req_mask = graph.modules_to_mask(normalized)
        cyc = graph.find_cycle_in(req_mask)
        if cyc:
            raise CycleError(f"import cycle in slice: {' -> '.join(cyc)}")
        ordered = graph.sort_topologically(normalized)

    write_base = out_dir if out_dir is not None else mathlib_root
    wants_write = (write_base is not None) and (not dry_run)

    # First pass: resolve Mathlib destination paths & build module rewrite map.
    resolved: dict[str, tuple[str | None, str, bool]] = {}
    local_mod_map: dict[str, str] = {}
    dest_owners: dict[str, list[str]] = defaultdict(list)
    for mod in ordered:
        rec = graph.modules[mod]
        ov = dest_override if (dest_override and len(ordered) == 1) else None
        dest_rel, status, collides = resolve_mathlib_destination(
            rec, override_dest=ov, mathlib_root=mathlib_root
        )
        if out_dir is not None and dest_rel:
            out_path = out_dir / dest_rel
            if out_path.exists() or out_path.is_symlink():
                collides = True
        resolved[mod] = (dest_rel, status, collides)
        if dest_rel and status in ("new-file", "target-file", "directory-proposal"):
            local_mod_map[mod] = dest_rel.removesuffix(".lean").replace("/", ".")
            dest_owners[dest_rel].append(mod)

    items: list[dict[str, Any]] = []
    rewritten_payloads: list[tuple[pathlib.Path, str]] = []
    errors: list[str] = []
    all_cites: set[str] = set()
    all_cslib_blockers: set[str] = set()
    ordered_set = set(ordered)

    for mod in ordered:
        rec = graph.modules[mod]
        dest_rel, dest_status, collides = resolved[mod]
        src_path = graph.root / rec.path
        src_text = src_path.read_text(encoding="utf-8")
        new_text, unmapped_local, cslib_blockers, dropped_inits = rewrite_for_mathlib(
            src_text, local_mod_map
        )

        mod_blockers: list[str] = []
        if rec.marker.kind != "mathlib-candidate" and not force:
            mod_blockers.append(
                f"upstream marker is {rec.marker.kind!r} ({rec.marker.raw!r}), not mathlib-candidate"
            )
        if not rec.has_module_kw:
            mod_blockers.append("missing `module` header keyword")
        if not rec.authors:
            mod_blockers.append("missing `Authors:` header line")
        if cslib_blockers:
            all_cslib_blockers.update(cslib_blockers)
            if not (allow_cslib_imports and (dry_run or out_dir is not None)):
                mod_blockers.append(
                    f"imports non-Init Cslib module(s): {', '.join(cslib_blockers)} "
                    "(eliminate before upstreaming to Mathlib)"
                )
        for dep in graph.active_deps[mod]:
            if dep not in ordered_set:
                dep_kind = graph.modules[dep].marker.kind
                mod_blockers.append(
                    f"imports local module {dep} ({dep_kind}); include it or use --closure"
                )
        for dep in unmapped_local:
            if dep in ordered_set:
                mod_blockers.append(
                    f"imports {dep} whose Mathlib destination is not a single new file"
                )
        if dest_status == "needs-destination":
            mod_blockers.append(
                "marker does not name a Mathlib file path; specify --dest Mathlib/<Path>.lean"
            )
        elif dest_status == "multi-file":
            mod_blockers.append(
                f"marker splits declarations across multiple files: {', '.join(rec.marker.all_dests)}"
            )
        elif dest_status == "addition":
            mod_blockers.append(
                f"marker indicates additions to/beside existing file `{dest_rel}`; integrate manually"
            )
        elif collides:
            target_file = (write_base / dest_rel) if (write_base and dest_rel) else dest_rel
            mod_blockers.append(
                f"refusing to overwrite existing destination {target_file}; integrate manually"
            )
        elif dest_rel and len(dest_owners.get(dest_rel, ())) > 1:
            mod_blockers.append(
                f"multiple modules map to the same destination `{dest_rel}`"
            )

        if mod_blockers:
            for b in mod_blockers:
                errors.append(f"{mod}: {b}")

        all_cites.update(rec.citations)
        dest_full = str(write_base / dest_rel) if (write_base and dest_rel) else dest_rel
        if write_base is not None and dest_rel and not mod_blockers:
            rewritten_payloads.append((write_base / dest_rel, new_text))

        items.append({
            "module": mod,
            "path": rec.path,
            "marker": rec.marker.raw,
            "authors": rec.authors,
            "has_module_kw": rec.has_module_kw,
            "loc": rec.loc,
            "public_decls": rec.public_decls,
            "suggested_dest": dest_rel,
            "resolved_path": dest_full,
            "dest_status": dest_status,
            "all_marker_dests": list(rec.marker.all_dests),
            "suggested_pr_title": suggest_mathlib_title(dest_rel, mod, rec.title),
            "dropped_init_imports": dropped_inits,
            "cslib_non_init_imports": cslib_blockers,
            "uses_cslib_namespace": rec.uses_cslib_namespace,
            "mathlib_imports": list(rec.mathlib_imports),
            "local_public_imports": [d for d in rec.local_public_imports if d != INIT_MODULE],
            "local_private_imports": list(rec.local_private_imports),
            "citations": list(rec.citations),
            "warnings": list(rec.warnings),
            "blockers": mod_blockers,
            "export_ready": not mod_blockers,
        })

    written_files: list[str] = []
    exit_code = 0
    if wants_write:
        if errors:
            exit_code = 1
        else:
            for dest_path, content in rewritten_payloads:
                dest_path.parent.mkdir(parents=True, exist_ok=True)
                dest_path.write_text(content, encoding="utf-8")
                written_files.append(str(dest_path))
    elif write_base is not None and errors:
        # `--mathlib` or `--out-dir` with `--dry-run` mirrors `upstream.py`: non-zero on blockers.
        exit_code = 1

    sorted_cites = sorted(all_cites, key=lambda k: (k.casefold(), k))
    bibtex = format_bib_entries(sorted_cites, graph.bib_entries)
    report: dict[str, Any] = {
        "mode": "dry-run" if dry_run or write_base is None else "export",
        "total_modules": len(items),
        "export_ready_count": sum(1 for it in items if it["export_ready"]),
        "cslib_non_init_imports": sorted(all_cslib_blockers),
        "citations": sorted_cites,
        "bibtex": bibtex,
        "written_files": written_files,
        "errors": errors,
        "modules": items,
    }
    return exit_code, report


# ---------------------------------------------------------------------------
# Human-readable & Markdown formatters
# ---------------------------------------------------------------------------


def _short_mod(mod: str) -> str:
    return mod.removeprefix(LIB + ".")


def _fmt_list(items: list[str], limit: int = 3) -> str:
    if not items:
        return "-"
    if len(items) <= limit:
        return ", ".join(items)
    return ", ".join(items[:limit]) + f" (+{len(items) - limit})"


def format_summary_markdown(data: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# Upstream Readiness Summary")
    lines.append("")
    lines.append(
        f"Scanned **{data['total_modules']:,}** modules (**{data['total_loc']:,}** LOC, "
        f"**{data['total_public_decls']:,}** public declarations, "
        f"**{data['bibliography_keys']:,}** `references.bib` entries)."
    )
    if data["cycles"]:
        lines.append(f"\n**Warning:** {len(data['cycles'])} local import cycle(s) detected.")
    lines.append("")
    lines.append("## Marker Census")
    lines.append("")
    lines.append("| Marker class | Modules | Share | LOC | Public decls |")
    lines.append("|---|---:|---:|---:|---:|")
    total = max(data["total_modules"], 1)
    for kind, row in data["marker_census"].items():
        pct = 100.0 * row["modules"] / total
        lines.append(
            f"| `{kind}` | {row['modules']:,} | {pct:.2f}% | {row['loc']:,} | {row['public_decls']:,} |"
        )

    cs = data["readiness"]["cslib"]
    ml = data["readiness"]["mathlib"]
    lines.append("")
    lines.append("## DAG Readiness")
    lines.append("")
    lines.append(
        f"- **cslib candidates ({cs['candidates']:,}):** "
        f"**{cs['ready_leaves']:,}** zero-dep leaves (**{cs['clean_leaves']:,}** warning-free), "
        f"**{cs['pure_candidate_closure']:,}** closed purely over `cslib-candidate` deps, "
        f"**{cs['stackable_on_submitted_only']:,}** additional stackable on `submitted` PRs, "
        f"**{cs['blocked_by_vendored']:,}** blocked by `vendored`, "
        f"**{cs['blocked_by_mathlib_candidate']:,}** depending on a `mathlib-candidate`, "
        f"**{cs['blocked_by_cslib_annotated']:,}** depending on a `cslib-annotated` module."
    )
    dest_bd = ", ".join(f"`{k}`: {v}" for k, v in ml["destination_breakdown"].items())
    lines.append(
        f"- **Mathlib candidates ({ml['candidates']:,}):** "
        f"**{ml['ready_leaves']:,}** zero-local-dep leaves "
        f"(**{ml['cslib_import_free_leaves']:,}** free of non-`Init` `Cslib.*` imports, "
        f"**{ml['clean_leaves']:,}** completely warning-free), "
        f"**{ml['pure_mathlib_and_cslib_free_closure']:,}** in pure Mathlib & `Cslib`-free closures, "
        f"**{ml['directly_imports_non_init_cslib']:,}** directly importing non-`Init` `Cslib.*`, "
        f"**{ml['blocked_by_local_cslib_module']:,}** depending on local `cslib` modules "
        f"({dest_bd})."
    )

    if data["submitted_prs"]:
        lines.append("")
        lines.append("## In-Flight `submitted` PR Impact")
        lines.append("")
        lines.append("| Upstream PR | Modules | Block copies | LOC | Direct unblocks | Transitive downstream |")
        lines.append("|---|---:|---:|---:|---:|---:|")
        for r in data["submitted_prs"]:
            lines.append(
                f"| `{r['label']}` | {r['module_count']} | {r['block_module_count']} | "
                f"{r['loc']:,} | {r['direct_unblocks']:,} | {r['transitive_downstream']:,} "
                f"({r['transitive_downstream_with_blocks']:,} w/ blocks) |"
            )

    if data["vendored_branches"]:
        lines.append("")
        lines.append("## `vendored` Branch Blocker Impact")
        lines.append("")
        lines.append("| Branch | Modules | Block copies | LOC | Direct unblocks | Transitive downstream |")
        lines.append("|---|---:|---:|---:|---:|---:|")
        for r in data["vendored_branches"]:
            lines.append(
                f"| `{r['label']}` | {r['module_count']} | {r['block_module_count']} | "
                f"{r['loc']:,} | {r['direct_unblocks']:,} | {r['transitive_downstream']:,} |"
            )

    if data["areas"]:
        lines.append("")
        lines.append("## Breakdown by Top-Level Area")
        lines.append("")
        lines.append(
            "| Area | Modules | cslib leaves | Pure cslib closure | Mathlib (leaves) | Vendored-blocked |"
        )
        lines.append("|---|---:|---:|---:|---:|---:|")
        for a in data["areas"]:
            lines.append(
                f"| `{a['area']}` | {a['modules']:,} | {a['cslib_leaves']:,} | "
                f"{a['pure_cslib_closure']:,} | {a['mathlib_candidates']:,} ({a['mathlib_leaves']:,}) | "
                f"{a['blocked_by_vendored']:,} |"
            )

    if data["top_cslib_batches"]:
        lines.append("")
        lines.append("## Top Disjoint `cslib` PR Batches")
        lines.append("")
        lines.extend(_batches_table_md(data["top_cslib_batches"], target="cslib"))

    if data["top_mathlib_batches"]:
        lines.append("")
        lines.append("## Top Disjoint `Mathlib` PR Batches")
        lines.append("")
        lines.extend(_batches_table_md(data["top_mathlib_batches"], target="mathlib"))

    return "\n".join(lines) + "\n"


def _batches_table_md(batches: list[dict[str, Any]], target: str) -> list[str]:
    lines: list[str] = []
    if target == "mathlib":
        lines.append(
            "| # | Batch | Files | LOC | Unblocks | Fan-out | Unb/100L | Suggested destination | Bib | Warnings |"
        )
        lines.append("|---:|---|---:|---:|---:|---:|---:|---|---|---|")
        for idx, b in enumerate(batches, 1):
            dest = f"`{b['destination_hint']}`" if b.get("destination_hint") else "-"
            lines.append(
                f"| {idx} | `{_short_mod(b['batch_id'])}` | {b['file_count']} | {b['total_loc']:,} | "
                f"{b['direct_unblocks']} | {b['transitive_fanout']:,} | {b['unblocks_per_100_loc']:.2f} | "
                f"{dest} | {_fmt_list(b['citations'], 2)} | {_fmt_list(b['warnings'], 2)} |"
            )
    else:
        lines.append(
            "| # | Batch | Kind | Files | LOC | Unblocks | Fan-out | Unb/100L | Bib | Warnings |"
        )
        lines.append("|---:|---|---|---:|---:|---:|---:|---:|---|---|")
        for idx, b in enumerate(batches, 1):
            lines.append(
                f"| {idx} | `{_short_mod(b['batch_id'])}` | {b['kind']} | {b['file_count']} | "
                f"{b['total_loc']:,} | {b['direct_unblocks']} | {b['transitive_fanout']:,} | "
                f"{b['unblocks_per_100_loc']:.2f} | {_fmt_list(b['citations'], 2)} | "
                f"{_fmt_list(b['warnings'], 2)} |"
            )
    return lines


def format_leaves_markdown(data: dict[str, Any], as_markdown: bool) -> str:
    lines: list[str] = []
    header = (
        f"Ready leaves (target={data['target']}): {data['total_leaves']:,} total "
        f"({data['clean_leaves']:,} clean, {data['warned_leaves']:,} with warnings), "
        f"{data['total_loc']:,} LOC; full leaf frontier directly unblocks "
        f"{data['frontier_direct_unblocks']:,} downstream module(s). Showing {data['shown']}."
    )
    if as_markdown:
        lines.append(f"# Upstream Leaf Modules (`{data['target']}`)\n")
        lines.append(header + "\n")
        lines.append(
            "| # | Module | Kind | LOC | Unblocks (co) | Fan-out | Target / Bib | Warnings |"
        )
        lines.append("|---:|---|---|---:|---:|---:|---|---|")
        for idx, e in enumerate(data["leaves"], 1):
            meta_parts: list[str] = []
            if e.get("mathlib_dest"):
                meta_parts.append(f"`{e['mathlib_dest']}`")
            elif e.get("target_dest"):
                meta_parts.append(f"`{e['target_dest']}`")
            if e["citations"]:
                meta_parts.append("bib: " + _fmt_list(e["citations"], 2))
            meta = "; ".join(meta_parts) if meta_parts else "-"
            lines.append(
                f"| {idx} | `{_short_mod(e['module'])}` | `{e['kind']}` | {e['loc']} | "
                f"{e['direct_unblocks']} ({e['frontier_co_unblocks']}) | "
                f"{e['transitive_fanout']:,} | {meta} | {_fmt_list(e['warnings'], 2)} |"
            )
    else:
        lines.append(header)
        for idx, e in enumerate(data["leaves"], 1):
            extra = ""
            if e.get("mathlib_dest"):
                extra += f" -> {e['mathlib_dest']} [{e['mathlib_dest_status']}]"
            elif e.get("target_dest"):
                extra += f" -> {e['target_dest']}"
            if e["citations"]:
                extra += f" bib=[{','.join(e['citations'])}]"
            if e["warnings"]:
                extra += f" warn=[{'; '.join(e['warnings'])}]"
            lines.append(
                f"{idx:3d}. {e['module']} ({e['kind']}, {e['loc']}L, "
                f"unblocks={e['direct_unblocks']}, co={e['frontier_co_unblocks']}, "
                f"fanout={e['transitive_fanout']}){extra}"
            )
    return "\n".join(lines) + "\n"


def format_batches_output(data: dict[str, Any], as_markdown: bool) -> str:
    lines: list[str] = []
    mode = "disjoint" if data["disjoint"] else "overlapping"
    header = (
        f"Upstream PR batches (target={data['target']}, <= {data['max_files']} files, "
        f"<= {data['max_lines']} LOC, {mode}): {data['candidate_batches']:,} candidate batches "
        f"from {data['budget_feasible_targets']:,}/{data['eligible_modules']:,} eligible modules. "
        f"Showing {data['shown']}."
    )
    if as_markdown:
        lines.append(f"# Ranked `{data['target']}` Upstream PR Batches\n")
        lines.append(header + "\n")
        lines.extend(_batches_table_md(data["batches"], target=data["target"]))
        if data["batches"]:
            lines.append("\n## Batch Module Lists (Topological Order)\n")
            for idx, b in enumerate(data["batches"], 1):
                mods_str = ", ".join(f"`{m}`" for m in b["modules"])
                lines.append(f"{idx}. **{b['batch_id']}** ({b['total_loc']} LOC): {mods_str}")
    else:
        lines.append(header)
        for idx, b in enumerate(data["batches"], 1):
            dest = f" dest={b['destination_hint']}" if b.get("destination_hint") else ""
            bib = f" bib=[{','.join(b['citations'])}]" if b["citations"] else ""
            warn = f" warn=[{'; '.join(b['warnings'])}]" if b["warnings"] else ""
            lines.append(
                f"{idx:3d}. {b['batch_id']} [{b['kind']}] "
                f"{b['file_count']}f/{b['total_loc']}L decls={b['public_decls']} "
                f"unblocks={b['direct_unblocks']} ({b['unblocks_per_100_loc']:.2f}/100L) "
                f"fanout={b['transitive_fanout']}{dest}{bib}{warn}"
            )
            for m in b["modules"]:
                lines.append(f"       - {m}")
    return "\n".join(lines) + "\n"


def format_slice_output(data: dict[str, Any], as_markdown: bool) -> str:
    lines: list[str] = []
    targets = ", ".join(data["targets"])
    bd = data["breakdown"]
    if as_markdown:
        lines.append(f"# Dependency Slice: `{targets}`\n")
        lines.append(
            f"- **Closure:** **{data['total_modules']}** module(s), **{data['total_loc']:,}** LOC, "
            f"**{data['total_public_decls']:,}** public declarations, depth **{data['max_layer']}** "
            f"(direct unblocks: {data['direct_unblocks']}, downstream fan-out: {data['transitive_fanout']:,})."
        )
    else:
        lines.append(
            f"Slice for {targets}: {data['total_modules']} module(s), {data['total_loc']:,} LOC, "
            f"{data['total_public_decls']:,} public decls, max layer {data['max_layer']} "
            f"(unblocks={data['direct_unblocks']}, fanout={data['transitive_fanout']})"
        )
    if data["cycle"]:
        lines.append(f"CYCLE DETECTED: {' -> '.join(data['cycle'])}")
    lines.append(
        "Breakdown: "
        f"cslib-candidate={len(bd['cslib_candidate'])}, "
        f"cslib-annotated={len(bd['cslib_annotated'])}, "
        f"mathlib-candidate={len(bd['mathlib_candidate'])}, "
        f"core-candidate={len(bd['core_candidate'])}, "
        f"submitted={sum(len(v) for v in bd['submitted'].values())}, "
        f"vendored={sum(len(v) for v in bd['vendored'].values())}, "
        f"local-only={len(bd['local_only'])}"
    )
    if bd["submitted"]:
        sub_s = ", ".join(f"{k} ({len(v)})" for k, v in bd["submitted"].items())
        lines.append(f"Submitted PR deps: {sub_s}")
    if bd["vendored"]:
        vend_s = ", ".join(f"{k} ({len(v)})" for k, v in bd["vendored"].items())
        lines.append(f"Vendored branch blockers: {vend_s}")
    if bd["merged_shims"]:
        lines.append(f"Merged shims (ignored): {', '.join(bd['merged_shims'])}")
    if data["cslib_non_init_imports"]:
        lines.append(f"External Cslib imports: {', '.join(data['cslib_non_init_imports'])}")
    if data["citations"]:
        lines.append(f"Required references.bib keys ({len(data['citations'])}): {', '.join(data['citations'])}")
    if data.get("suggested_command"):
        lines.append(f"Suggested command: {data['suggested_command']}")

    lines.append("")
    if as_markdown:
        lines.append("| Layer | Module | Kind | LOC | Local deps (pub/priv) | Warnings |")
        lines.append("|---:|---|---|---:|---|---|")
        for m in data["modules"]:
            dep_str = f"{len(m['local_public_deps'])}/{len(m['local_private_deps'])}"
            lines.append(
                f"| L{m['layer']} | `{_short_mod(m['module'])}` | `{m['kind']}` | {m['loc']} | "
                f"{dep_str} | {_fmt_list(m['warnings'], 2)} |"
            )
    else:
        for m in data["modules"]:
            dest = ""
            if m.get("mathlib_dest"):
                dest = f" -> {m['mathlib_dest']}"
            elif m.get("target_dest"):
                dest = f" -> {m['target_dest']}"
            warn = f" warn=[{'; '.join(m['warnings'])}]" if m["warnings"] else ""
            lines.append(
                f"  [L{m['layer']}] {m['module']} ({m['kind']}, {m['loc']}L, "
                f"pub_deps={len(m['local_public_deps'])}, priv_deps={len(m['local_private_deps'])})"
                f"{dest}{warn}"
            )
    if data.get("bibtex"):
        lines.append("\n--- references.bib ---\n" + data["bibtex"].rstrip())
    return "\n".join(lines) + "\n"


def format_prepare_mathlib_output(data: dict[str, Any], as_markdown: bool) -> str:
    lines: list[str] = []
    if as_markdown:
        lines.append(
            f"# Mathlib Export Inspection ({data['export_ready_count']}/{data['total_modules']} ready)\n"
        )
        lines.append("| Module | Suggested destination | Status | Cslib blockers | Bib | Authors |")
        lines.append("|---|---|---|---|---|---|")
        for it in data["modules"]:
            dest = f"`{it['suggested_dest']}`" if it["suggested_dest"] else "(unspecified)"
            lines.append(
                f"| `{_short_mod(it['module'])}` | {dest} | `{it['dest_status']}` | "
                f"{_fmt_list(it['cslib_non_init_imports'], 2)} | {_fmt_list(it['citations'], 2)} | "
                f"{it['authors'] or '-'} |"
            )
        if data["errors"]:
            lines.append("\n## Blockers\n")
            for err in data["errors"]:
                lines.append(f"- {err}")
    else:
        for it in data["modules"]:
            dest_disp = it["resolved_path"] or "(no destination path in marker)"
            lines.append(f"{it['module']}")
            lines.append(f"  -> {dest_disp} [{it['dest_status']}]")
            lines.append(f"  suggested PR title: {it['suggested_pr_title']}")
            lines.append(f"  authors: {it['authors'] or '(missing)'}")
            lines.append(
                f"  module hygiene: module={it['has_module_kw']}, "
                f"dropped={','.join(it['dropped_init_imports']) or 'none'}, "
                f"mathlib_imports={len(it['mathlib_imports'])}"
            )
            if it["cslib_non_init_imports"]:
                lines.append(
                    f"  cslib import blockers: {', '.join(it['cslib_non_init_imports'])}"
                )
            if it["uses_cslib_namespace"]:
                lines.append("  note: references `Cslib` namespace/identifiers in module body")
            if it["citations"]:
                lines.append(f"  references.bib keys: {', '.join(it['citations'])}")
            for b in it["blockers"]:
                lines.append(f"  blocker: {b}")
        if data["written_files"]:
            lines.append(f"wrote {len(data['written_files'])} file(s) for Mathlib.")
            lines.append("next: run `lake build` and Mathlib's style/declaration linters in the target checkout.")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------


def _add_common_flags(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--cslib", help="optional path to a cslib checkout for collision checks")
    parser.add_argument("--mathlib", help="optional path to a mathlib4 checkout for collision checks")
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument("--json", action="store_true", help="emit deterministic JSON")
    fmt.add_argument("--markdown", action="store_true", help="emit GitHub-flavored Markdown")


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    sub = ap.add_subparsers(dest="command")

    p_sum = sub.add_parser("summary", help="repository census, blocker impact, and top PR batches")
    p_sum.add_argument("--top", type=int, default=10, help="batches per target (default: 10)")
    p_sum.add_argument("--max-files", type=int, default=6, help="max files per batch (default: 6)")
    p_sum.add_argument("--max-lines", type=int, default=1200, help="max LOC per batch (default: 1200)")
    _add_common_flags(p_sum)

    p_leaves = sub.add_parser("leaves", help="modules with zero non-Init, non-merged local deps")
    p_leaves.add_argument("--target", choices=("cslib", "mathlib", "all"), default="all")
    p_leaves.add_argument("--area", help="filter to module/path prefix (e.g. Foundations/Data)")
    p_leaves.add_argument("--top", type=int, default=30, help="max rows to display (0 = all)")
    p_leaves.add_argument("--max-lines", type=int, help="optional upper LOC bound per leaf")
    p_leaves.add_argument("--clean-only", action="store_true", help="exclude leaves with warnings")
    p_leaves.add_argument(
        "--include-annotated",
        action="store_true",
        help="include `cslib-annotated` modules when --target cslib",
    )
    p_leaves.add_argument(
        "--allow-submitted",
        action="store_true",
        help="treat `submitted` PR modules as already available upstream",
    )
    p_leaves.add_argument(
        "--sort",
        choices=("leverage", "unblocks", "fanout", "loc", "module"),
        default="leverage",
    )
    _add_common_flags(p_leaves)

    p_batch = sub.add_parser("batches", help="minimal downward-closed PR slices within budget")
    p_batch.add_argument("--target", choices=("cslib", "mathlib"), default="cslib")
    p_batch.add_argument("--max-files", type=int, default=6, help="max files per batch (default: 6)")
    p_batch.add_argument("--max-lines", type=int, default=1200, help="max LOC per batch (default: 1200)")
    p_batch.add_argument("--min-files", type=int, default=1, help="min files per batch (default: 1)")
    p_batch.add_argument("--area", help="filter to module/path prefix (e.g. Computability/Circuit)")
    p_batch.add_argument("--top", type=int, default=20, help="max batches to return (0 = all)")
    p_batch.add_argument("--clean-only", action="store_true", help="only warning-free batches")
    p_batch.add_argument(
        "--include-annotated",
        action="store_true",
        help="allow `cslib-annotated` modules in cslib batches",
    )
    p_batch.add_argument(
        "--allow-submitted",
        action="store_true",
        help="allow batches resting on `submitted` PR copies",
    )
    p_batch.add_argument(
        "--allow-overlap",
        action="store_true",
        help="include overlapping batches instead of selecting a disjoint PR packing",
    )
    _add_common_flags(p_batch)

    p_slice = sub.add_parser("slice", help="exact transitive local dependency closure for module(s)")
    p_slice.add_argument("modules", nargs="+", help="target CslibFrontier.<Path> module(s)")
    p_slice.add_argument(
        "--emit-bib",
        metavar="PATH",
        help="write required references.bib entries to PATH (use `-` to append to output)",
    )
    _add_common_flags(p_slice)

    p_ml = sub.add_parser(
        "prepare-mathlib",
        help="inspect or export annotated Mathlib candidate module(s)",
    )
    p_ml.add_argument("modules", nargs="+", help="CslibFrontier.<Path> Mathlib candidate module(s)")
    p_ml.add_argument("--out-dir", help="staging directory for exported Mathlib file(s)")
    p_ml.add_argument("--dest", help="explicit Mathlib/<Path>.lean destination (single module only)")
    p_ml.add_argument(
        "--closure",
        action="store_true",
        help="automatically include transitive `CslibFrontier.*` dependencies",
    )
    p_ml.add_argument("--dry-run", action="store_true", help="inspect/preview without writing files")
    p_ml.add_argument(
        "--allow-cslib-imports",
        action="store_true",
        help="with --out-dir or --dry-run, allow staging files that still import Cslib.*",
    )
    p_ml.add_argument(
        "--force",
        action="store_true",
        help="allow preparing modules not marked `candidate (Mathlib, ...)`",
    )
    p_ml.add_argument(
        "--emit-bib",
        metavar="PATH",
        help="write extracted references.bib entries to PATH (use `-` for stdout)",
    )
    _add_common_flags(p_ml)

    return ap


SUBCOMMANDS = frozenset({"summary", "leaves", "batches", "slice", "prepare-mathlib"})


def _write_bib_output(path_arg: str, bibtex: str, emit_to_stdout: bool) -> None:
    if path_arg == "-":
        if emit_to_stdout and bibtex:
            sys.stdout.write(bibtex)
        return
    out_path = pathlib.Path(path_arg)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(bibtex, encoding="utf-8")


def main(argv: list[str] | None = None, root: pathlib.Path = ROOT) -> int:
    raw_args = list(sys.argv[1:] if argv is None else argv)
    # Default to `summary` when invoked without an explicit subcommand (e.g. `--json`).
    if not raw_args or (
        raw_args[0] not in SUBCOMMANDS and raw_args[0] not in ("-h", "--help")
    ):
        raw_args = ["summary", *raw_args]

    parser = build_parser()
    args = parser.parse_args(raw_args)

    cslib_root = pathlib.Path(args.cslib).resolve() if getattr(args, "cslib", None) else None
    mathlib_root = pathlib.Path(args.mathlib).resolve() if getattr(args, "mathlib", None) else None

    try:
        graph = scan_repository(root=root, cslib_root=cslib_root, mathlib_root=mathlib_root)

        if args.command == "summary":
            data = graph.compute_summary(
                top=args.top, max_files=args.max_files, max_lines=args.max_lines
            )
            if args.json:
                print(json.dumps(data, indent=2, sort_keys=False))
            else:
                sys.stdout.write(format_summary_markdown(data))
            return 0

        if args.command == "leaves":
            data = graph.compute_leaves(
                target=args.target,
                area=args.area,
                clean_only=args.clean_only,
                include_annotated=args.include_annotated,
                allow_submitted=args.allow_submitted,
                max_lines=args.max_lines,
                sort_by=args.sort,
                top=args.top,
            )
            if args.json:
                print(json.dumps(data, indent=2, sort_keys=False))
            else:
                sys.stdout.write(format_leaves_markdown(data, as_markdown=args.markdown))
            return 0

        if args.command == "batches":
            data = graph.compute_batches(
                target=args.target,
                max_files=args.max_files,
                max_lines=args.max_lines,
                min_files=args.min_files,
                area=args.area,
                top=args.top,
                clean_only=args.clean_only,
                include_annotated=args.include_annotated,
                allow_submitted=args.allow_submitted,
                allow_overlap=args.allow_overlap,
            )
            if args.json:
                print(json.dumps(data, indent=2, sort_keys=False))
            else:
                sys.stdout.write(format_batches_output(data, as_markdown=args.markdown))
            return 0

        if args.command == "slice":
            inline_bib = args.emit_bib == "-"
            data = graph.compute_slice(
                args.modules, include_bib=bool(args.emit_bib)
            )
            if args.emit_bib and not inline_bib:
                _write_bib_output(args.emit_bib, data.get("bibtex", ""), emit_to_stdout=False)
            if args.json:
                print(json.dumps(data, indent=2, sort_keys=False))
            else:
                if not inline_bib:
                    data = {k: v for k, v in data.items() if k != "bibtex"}
                sys.stdout.write(format_slice_output(data, as_markdown=args.markdown))
            return 1 if data["cycle"] else 0

        if args.command == "prepare-mathlib":
            out_dir = pathlib.Path(args.out_dir).resolve() if args.out_dir else None
            code, data = prepare_mathlib_slice(
                graph,
                args.modules,
                mathlib_root=mathlib_root,
                out_dir=out_dir,
                dest_override=args.dest,
                expand_closure=args.closure,
                dry_run=args.dry_run,
                allow_cslib_imports=args.allow_cslib_imports,
                force=args.force,
            )
            if args.emit_bib and args.emit_bib != "-" and (code == 0 or args.dry_run):
                _write_bib_output(args.emit_bib, data["bibtex"], emit_to_stdout=False)
            if args.json:
                print(json.dumps(data, indent=2, sort_keys=False))
            else:
                sys.stdout.write(format_prepare_mathlib_output(data, as_markdown=args.markdown))
                if args.emit_bib == "-" and data["bibtex"]:
                    sys.stdout.write("\n--- references.bib ---\n" + data["bibtex"])
                if code != 0 and data["errors"]:
                    print(
                        f"error: refusing Mathlib export ({len(data['errors'])} blocker(s))",
                        file=sys.stderr,
                    )
            return code
    except (ValueError, FileNotFoundError, CycleError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
