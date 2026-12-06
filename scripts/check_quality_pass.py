#!/usr/bin/env python3
"""Advisory check for `Quality pass:` (`Q1`–`Q5`) in post-#10911 library PR descriptions.

Usage: python3 scripts/check_quality_pass.py (--pr N | --file PATH | --event PATH)
           [--base REF] [--root DIR] [--created-at ISO] [--cutoff ISO]
           [--github] [--strict]

Under `policy/review.md` (`#review-cycle`), library pull requests (touching at least one `.lean`
module under `CslibFrontier/`, excluding `CslibFrontier.lean`-only aggregate edits) opened after
PR #10911 landed `.github/pull_request_template.md`'s `Quality pass:` block carry answers for
`Q1`–`Q5`, with optional template status words (`changed`, `checked`, `declined`, or `n/a`).

Only `pull_request.body` at workflow run time is inspected (`pull_request` triggers default to
`opened`, `synchronize`, and `reopened`, not description edits or comments). A newer `Quality pass:`
edit in the PR description or a later comment by the PR author also satisfies `policy/review.md`.

Pre-cutoff PRs and non-library PRs emit nothing and exit 0. Otherwise the tool is strictly advisory
and exits 0 by default; `--strict` exits 1 on a missing `Quality pass:` block, missing `Q1`–`Q5`
items, or empty/placeholder items (missing template status words remain a gentle advisory note).
With `--github`, non-clean runs append a Markdown section to `$GITHUB_STEP_SUMMARY` and print a
`::notice` annotation.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TITLE = "Quality pass notice"
ITEMS = ("Q1", "Q2", "Q3", "Q4", "Q5")
STATUS_TAGS = ("changed", "checked", "declined", "n/a")

# PR #10911 (`b7b7fcefdb9d5fc858ca3af7f61165fb152d33ea`) introduced `Quality pass:` in
# `.github/pull_request_template.md`. Its merge-queue commit timestamp (`%cI`) is
# `2026-12-04T14:46:17Z`, and GitHub merged it to `main` (`mergedAt`) at `2026-12-04T14:55:22Z`.
# Use `mergedAt` (strictly-after `>`) so PRs opened while #10911 was still building in the merge
# queue (e.g. #11001 at `2026-12-04T14:54:55Z`) are treated as pre-cutoff per `policy/review.md`.
TEMPLATE_CUTOFF = "2026-12-04T14:55:22Z"

_MASK_RE = re.compile(
    r"^ {0,3}(?P<bt>`{3,})[^`\n]*\n.*?(?:^ {0,3}(?P=bt)`*[ \t]*(?:\n|\Z)|\Z)"
    r"|^ {0,3}(?P<tl>~{3,})[^\n]*\n.*?(?:^ {0,3}(?P=tl)~*[ \t]*(?:\n|\Z)|\Z)"
    r"|(?P<code>(?<!`)(?P<ct>`+)(?!`)[^\n]*?(?<!`)(?P=ct)(?!`))"
    r"|<!--.*?-->",
    re.M | re.S,
)
_HEADER_RE = re.compile(
    r"^ {0,3}(?:#{1,6}[ \t]+)?[*_`]*quality[ \t]+pass"
    r"(?:"
    r"[*_`]*:?[*_`]*[ \t]*\([^)\n]{1,40}\)"
    r"|(?:[*_`]*[ \t]*[:—–\-][*_`]*[ \t]*|[*_`]*[ \t]+)[*_`]*q1[*_`]*[ \t]*[–—\-][ \t]*[*_`]*q5"
    r")?[*_`]*:?[*_`]*[ \t]*$",
    re.I,
)
_HEADING_RE = re.compile(r"^ {0,3}(#{1,6})(?:[ \t]+|$)")
_HR_RE = re.compile(r"^ {0,3}(?:(?:-[ \t]*){3,}|(?:\*[ \t]*){3,}|(?:_[ \t]*){3,})$")
_SETEXT_RE = re.compile(r"^ {0,3}(?:=+|-+)[ \t]*$")
_ANY_BULLET_RE = re.compile(r"^(?P<bullet> {0,3}(?:[-*+]|\d{1,9}[.)])[ \t]+)")
_ITEM_RE = re.compile(
    r"^(?:"
    r"(?P<bullet> {0,3}(?:[-*+]|\d{1,9}[.)])[ \t]+)(?:\[[ xX]\][ \t]+)?"
    r"| {0,3}(?P<hashes>#{1,6})[ \t]+"
    r"|"
    r")[*_`]*(?P<tag>Q[1-5])\b[*_`]*(?P<rest>.*)$",
    re.I,
)
_RANGE_INTRO_RE = re.compile(r"^[ \t]*[–—\-][ \t]*[*_`]*q[2-5]\b", re.I)
_CLOSING_EMPH_RE = re.compile(r"^[*_`]+(?=\s|\Z)")
_SPACED_DASH_RE = re.compile(r"[ \t]+[—–-][*_`]*(?:[ \t]+|(?=\n|\Z))")
_LEAD_BULLET_RE = re.compile(r"^(?:[-*+]|\d{1,9}[.)])[ \t]+(?:\[[ xX]\][ \t]+)?")
_STATUS_BOUNDARY = r"(?:(?=\s|[/.,:;!?—–\-)\]}>\"'`*_])|\Z)"
_STATUS_RE = re.compile(rf"^(?:changed|checked|declined|n/a){_STATUS_BOUNDARY}", re.I)
_STATUS_JOIN_RE = re.compile(
    r"^[ \t*_`\])}>\"']*(?:/|,|&|\band\b)[ \t*_`\[(<\"']*",
    re.I,
)
_STATUS_TAIL_SEP_RE = re.compile(r"^[\s*_`\])}>\"'.,:;!?—–\-/]*")
_INFORMAL_STATUS_RE = re.compile(
    rf"^(?:pass|passed|cleaned|clean|done|skipped|ok){_STATUS_BOUNDARY}",
    re.I,
)
_ANGLE_PLACEHOLDER_RE = re.compile(r"^<(?!https?://)[^<>\n]+>$", re.I)
_DECOR_CHARS = " \t\r\n*_`[]()<>\"'.,:;!?~—–-…/"
_STATUS_LEAD_CHARS = " \t\r\n*_`[(<\"'…."
_PLACEHOLDER_WORDS = frozenset({
    "todo", "tbd", "tba", "fixme", "xxx", "pending", "placeholder", "wip",
    "fill in", "fill-in", "none yet",
})
_LABEL_WORDS = frozenset({
    "reuse", "shipped", "tactics", "tactic", "combinators", "combinator",
    "hypotheses", "hypothesis", "generality", "boundary", "boundaries", "values",
    "proof", "structure", "symmetry", "length", "imports", "import",
    "public", "surface", "interface", "api", "callers", "caller", "faithfulness",
    "and", "or", "scope", "placement", "hygiene", "status",
})


@dataclass(frozen=True)
class Report:
    """Result of checking one PR description's `Quality pass:` block."""

    missing_block: bool
    missing_items: tuple[str, ...]
    placeholder_items: tuple[str, ...]
    missing_status_items: tuple[str, ...]

    @property
    def has_findings(self) -> bool:
        return self.missing_block or bool(self.missing_items) or bool(self.placeholder_items)

    @property
    def needs_notice(self) -> bool:
        return self.has_findings or bool(self.missing_status_items)


def parse_timestamp(raw: str) -> datetime:
    """Parse an ISO-8601 timestamp (accepting trailing `Z` or offset) into aware UTC `datetime`."""
    text = raw.strip()
    if text.endswith(("Z", "z")):
        text = text[:-1] + "+00:00"
    dt = datetime.fromisoformat(text)
    if dt.tzinfo is None:
        return dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def is_post_cutoff(created_at: str, cutoff: str = TEMPLATE_CUTOFF) -> bool:
    """True when `created_at` is strictly after `cutoff` (`#10911` landing time)."""
    return parse_timestamp(created_at) > parse_timestamp(cutoff)


def is_library_path(path: str) -> bool:
    """True when `path` is a `.lean` module under `CslibFrontier/` (excludes root aggregate)."""
    return path.startswith("CslibFrontier/") and path.endswith(".lean")


def changed_library_files(root: Path, base: str) -> list[str]:
    """Return sorted `CslibFrontier/**/*.lean` paths added, modified, or deleted vs `base`."""
    resolved = subprocess.run(
        ["git", "merge-base", base, "HEAD"],
        cwd=root, text=True, capture_output=True, check=False,
    )
    cmp_base = resolved.stdout.strip() if resolved.returncode == 0 and resolved.stdout.strip() else base
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", cmp_base, "HEAD", "--",
         "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    return sorted(p for p in diff.stdout.split("\0") if is_library_path(p))


def strip_fences_and_comments(text: str) -> str:
    """Remove fenced code blocks and HTML comments outside fences/inline code spans."""
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")

    def _replace(match: re.Match[str]) -> str:
        if match.group("code") is not None:
            return match.group(0)
        if match.group("bt") or match.group("tl") or "\n" in match.group(0):
            return "\n"
        return ""

    return _MASK_RE.sub(_replace, normalized)


def _skip_code_span(text: str, start: int, *, multiline: bool = True) -> int | None:
    """If `text[start]` opens a CommonMark backtick code span, return its end index."""
    limit = len(text)
    if not multiline:
        nl = text.find("\n", start)
        if nl != -1:
            limit = nl
    end_open = start
    while end_open < limit and text[end_open] == "`":
        end_open += 1
    width = end_open - start
    if width == 0:
        return None
    pos = end_open
    while pos < limit:
        idx = text.find("`", pos, limit)
        if idx == -1:
            return None
        end_close = idx
        while end_close < limit and text[end_close] == "`":
            end_close += 1
        if end_close - idx == width:
            return end_close
        pos = end_close
    return None


def _strip_balanced_parens(text: str) -> str:
    """Strip parenthesized substrings, respecting backtick spans and nested parentheses."""
    out: list[str] = []
    depth = 0
    i, n = 0, len(text)
    while i < n:
        if text[i] == "`":
            end = _skip_code_span(text, i)
            if end is not None:
                if depth == 0:
                    out.append(text[i:end])
                i = end
                continue
        if text[i] == "(":
            depth += 1
        elif text[i] == ")" and depth > 0:
            depth -= 1
        elif depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def _is_bare_label(text: str, *, allow_paren_only: bool = True) -> bool:
    """True when `text` contains only template-style heading words (no answer body)."""
    core = _strip_balanced_parens(text)
    words = [w for w in re.split(r"[\s&/,.;:!?*_`—–\-…]+", core.lower()) if w]
    if not words:
        if allow_paren_only:
            return True
        inner = [w for w in re.split(r"[\s&/,.;:!?*_`()—–\-…]+", text.lower()) if w]
        return not inner or all(w in _LABEL_WORDS for w in inner)
    return all(w in _LABEL_WORDS for w in words)


def _scan_label_split(text: str, *, require_bare_label: bool) -> str:
    """Strip a leading prompt label, following labels or parentheticals wrapped across lines."""
    while True:
        depth = 0
        i, n = 0, len(text)
        continued = False
        while i < n:
            ch = text[i]
            if ch == "`":
                end = _skip_code_span(text, i, multiline=(depth > 0))
                if end is not None:
                    i = end
                    continue
            if ch == "\n" and depth == 0:
                head, tail = text[:i], text[i + 1:]
                is_label_head = _is_bare_label(head, allow_paren_only=False)
                if require_bare_label and not is_label_head:
                    return text
                if is_label_head and not _STATUS_RE.match(tail.lstrip(_STATUS_LEAD_CHARS)):
                    text = tail
                    require_bare_label = True
                    continued = True
                    break
                return tail
            if ch == "(":
                depth += 1
            elif ch == ")" and depth > 0:
                depth -= 1
            elif depth == 0:
                if ch == ":" and text[i + 1:i + 2] != "=" and text[i + 1:i + 3] != "//":
                    if not require_bare_label or _is_bare_label(text[:i]):
                        return _CLOSING_EMPH_RE.sub("", text[i + 1:]).lstrip(" \t\n")
                dash = _SPACED_DASH_RE.match(text, i)
                if dash:
                    if not require_bare_label or _is_bare_label(text[:i]):
                        return _CLOSING_EMPH_RE.sub("", text[dash.end():]).lstrip(" \t\n")
                if ch == "." and _is_bare_label(text[:i]):
                    after = _CLOSING_EMPH_RE.sub("", text[i + 1:])
                    if after and after[0] in " \t\n" and after.strip():
                        return after.lstrip(" \t\n")
            i += 1
        if not continued:
            if depth == 0 and _is_bare_label(text, allow_paren_only=False):
                return ""
            return text


def _column_width(text: str) -> int:
    """Return column width of `text` with tabs expanded to 4-column stops."""
    width = 0
    for ch in text:
        width += 4 - (width % 4) if ch == "\t" else 1
    return width


def _indent_width(line: str) -> int:
    """Return leading indentation width of `line` (tabs expanded to 4-column stops)."""
    end = 0
    while end < len(line) and line[end] in " \t":
        end += 1
    return _column_width(line[:end])


def _bullet_content_indent(bullet: str) -> int:
    """Return CommonMark content column for a list item marker and its trailing whitespace."""
    marker_end = _column_width(bullet.rstrip(" \t"))
    total = _column_width(bullet)
    return marker_end + 1 if total - marker_end >= 5 else total


def _strip_leading_status(answer: str, pattern: re.Pattern[str]) -> str | None:
    """If `answer` starts with status tag(s) matching `pattern`, return the trailing payload."""
    text = _LEAD_BULLET_RE.sub("", answer.lstrip()).lstrip(_STATUS_LEAD_CHARS)
    match = pattern.match(text)
    if match is None:
        return None
    rest = text[match.end():]
    while True:
        join = _STATUS_JOIN_RE.match(rest)
        if join is None:
            break
        tail = rest[join.end():]
        nxt = pattern.match(tail)
        if nxt is None:
            break
        rest = tail[nxt.end():]
    return _STATUS_TAIL_SEP_RE.sub("", rest)


def _is_bare_placeholder(text: str) -> bool:
    """True when `text` is empty, punctuation/angle-bracket only, or a bare placeholder token."""
    trimmed = text.strip().strip("*_`")
    if _ANGLE_PLACEHOLDER_RE.match(trimmed):
        return True
    stripped = text.strip().strip(_DECOR_CHARS)
    if not stripped:
        return True
    normalized = re.sub(r"\s+", " ", stripped).lower()
    return normalized in _PLACEHOLDER_WORDS


def is_placeholder(answer: str) -> bool:
    """True when `answer` (or the payload after a leading status tag) is empty or placeholder."""
    if _is_bare_placeholder(answer):
        return True
    for pattern in (_STATUS_RE, _INFORMAL_STATUS_RE):
        payload = _strip_leading_status(answer, pattern)
        if payload is not None:
            return _is_bare_placeholder(payload)
    return False


def has_status_tag(answer: str) -> bool:
    """True when `answer` starts with one of the template status words (`STATUS_TAGS`)."""
    return _strip_leading_status(answer, _STATUS_RE) is not None


def _find_header_indices(lines: list[str]) -> list[int]:
    """Return line indices of top-level `Quality pass:` headers (skipping nested list content)."""
    headers: list[int] = []
    list_cont_indent: int | None = None
    saw_blank = False

    for idx, line in enumerate(lines):
        if not line.strip():
            saw_blank = True
            continue
        if list_cont_indent is not None:
            if _indent_width(line) >= list_cont_indent:
                saw_blank = False
                continue
            ends_list = saw_blank or bool(
                _HEADER_RE.match(line)
                or _HEADING_RE.match(line)
                or _HR_RE.match(line)
                or _SETEXT_RE.match(line)
                or _ANY_BULLET_RE.match(line)
            )
            if not ends_list:
                continue
            list_cont_indent = None
        if _HEADER_RE.match(line):
            headers.append(idx)
        elif not _HR_RE.match(line):
            bullet = _ANY_BULLET_RE.match(line)
            if bullet:
                list_cont_indent = _bullet_content_indent(bullet.group("bullet"))
        saw_blank = False
    return headers


def _extract_block_items(
    lines: list[str], start: int, *, header_is_atx: bool = False
) -> dict[str, tuple[str, list[str]]]:
    """Collect raw `(first_line_rest, continuation_lines)` per `Q1`–`Q5` in one block."""
    raw: dict[str, tuple[str, list[str]]] = {}
    current_tag: str | None = None
    list_cont_indent: int | None = None
    item_heading_level: int | None = None
    saw_blank = False
    saw_prose = False

    for offset, line in enumerate(lines[start:]):
        if not line.strip():
            saw_blank = True
            saw_prose = False
            continue
        if offset == 0 and not header_is_atx and _SETEXT_RE.match(line):
            continue
        item_match = _ITEM_RE.match(line)
        if (
            item_match
            and not item_match.group("bullet")
            and not item_match.group("hashes")
            and _RANGE_INTRO_RE.match(item_match.group("rest"))
        ):
            item_match = None
        if item_match:
            tag = item_match.group("tag").upper()
            rest = item_match.group("rest")
            if tag not in raw:
                raw[tag] = (rest, [])
            else:
                prev_rest, prev_cont = raw[tag]
                if is_placeholder(_combine_answer(prev_rest, prev_cont)):
                    raw[tag] = (rest, [])
                else:
                    raw[tag] = (prev_rest, [*prev_cont, rest])
            current_tag = tag
            bullet = item_match.group("bullet")
            hashes = item_match.group("hashes")
            list_cont_indent = _bullet_content_indent(bullet) if bullet else None
            item_heading_level = len(hashes) if hashes else None
            saw_blank = False
            saw_prose = False
            continue
        indent = _indent_width(line)
        is_list_cont = (
            current_tag is not None
            and list_cont_indent is not None
            and indent >= list_cont_indent
        )
        if is_list_cont and (
            _HEADER_RE.match(line)
            or _HEADING_RE.match(line)
            or _HR_RE.match(line)
            or _SETEXT_RE.match(line)
        ):
            raw[current_tag][1].append(line)
            saw_blank = False
            saw_prose = False
            continue
        if _HEADER_RE.match(line) or _HR_RE.match(line) or (
            saw_prose and _SETEXT_RE.match(line)
        ):
            break
        heading = _HEADING_RE.match(line)
        if heading:
            if item_heading_level is not None and len(heading.group(1)) > item_heading_level:
                if current_tag is not None:
                    raw[current_tag][1].append(line)
                saw_blank = False
                saw_prose = False
                continue
            break
        if current_tag is not None:
            indented = is_list_cont if list_cont_indent is not None else indent >= 2
            if not saw_blank or indented:
                raw[current_tag][1].append(line)
                saw_blank = False
                saw_prose = False
            else:
                current_tag = None
                list_cont_indent = None
                saw_blank = False
                saw_prose = indent < 4
        else:
            saw_blank = False
            saw_prose = indent < 4
    return raw


def _combine_answer(rest: str, continuation: list[str]) -> str:
    """Extract and join the answer body after a `Q1`–`Q5` tag's prompt label."""
    cont_lines = [ln.strip() for ln in continuation if ln.strip()]
    s = rest.lstrip(" \t")
    if not s:
        return "\n".join(cont_lines)
    require_bare_label = False
    if s[0] in ":—–-.":
        s = _CLOSING_EMPH_RE.sub("", s[1:]).lstrip(" \t")
        if not s:
            return "\n".join(cont_lines)
        require_bare_label = True
    full = "\n".join((s, *cont_lines)) if cont_lines else s
    if _STATUS_RE.match(s.lstrip(_STATUS_LEAD_CHARS)):
        return full
    return _scan_label_split(full, require_bare_label=require_bare_label)


def check_body(body: str) -> Report:
    """Inspect a Markdown PR description for its newest `Quality pass:` (`Q1`–`Q5`) block."""
    cleaned = strip_fences_and_comments(body)
    lines = cleaned.splitlines()
    headers = _find_header_indices(lines)
    if not headers:
        return Report(True, ITEMS, (), ())

    header_idx = headers[-1]
    raw_items = _extract_block_items(
        lines, header_idx + 1, header_is_atx=bool(_HEADING_RE.match(lines[header_idx]))
    )
    missing: list[str] = []
    placeholders: list[str] = []
    missing_status: list[str] = []

    for tag in ITEMS:
        if tag not in raw_items:
            missing.append(tag)
            continue
        answer = _combine_answer(*raw_items[tag])
        if is_placeholder(answer):
            placeholders.append(tag)
        elif not has_status_tag(answer):
            missing_status.append(tag)

    return Report(False, tuple(missing), tuple(placeholders), tuple(missing_status))


def format_markdown(report: Report) -> str:
    """Render an advisory Markdown summary for a non-clean `Report`."""
    lines = [f"### {TITLE} (advisory)", ""]
    if report.missing_block:
        lines.append(
            "No `Quality pass:` (`Q1`–`Q5`) block was found in the PR description "
            "for this post-`#10911` library PR."
        )
    else:
        if report.missing_items:
            joined = ", ".join(f"`{t}`" for t in report.missing_items)
            lines.append(f"- Missing items: {joined}.")
        if report.placeholder_items:
            joined = ", ".join(f"`{t}`" for t in report.placeholder_items)
            lines.append(f"- Empty or placeholder items: {joined}.")
        if report.missing_status_items:
            joined = ", ".join(f"`{t}`" for t in report.missing_status_items)
            tags = "`, `".join(STATUS_TAGS)
            lines.append(
                f"- Template status tag (`{tags}`) not found at the start of: {joined} "
                "(gentle reminder per `.github/pull_request_template.md`)."
            )
    lines += [
        "",
        "Only the PR description (`pull_request.body`) at this workflow run was checked "
        "(`pull_request` triggers default to `opened`, `synchronize`, and `reopened`, not "
        "description edits or comments). A newer `Quality pass:` edit in the description or "
        "a later `Quality pass:` comment by the PR author satisfies `policy/review.md` "
        "(`#review-cycle`). See `.github/pull_request_template.md` and "
        "`scripts/check_quality_pass.py`.",
    ]
    return "\n".join(lines) + "\n"


def format_notice_line(report: Report) -> str:
    """Format a single-line GitHub Actions `::notice` message."""
    parts: list[str] = []
    if report.missing_block:
        parts.append("No `Quality pass:` (Q1–Q5) block found in PR description")
    else:
        if report.missing_items:
            parts.append("missing " + ", ".join(report.missing_items))
        if report.placeholder_items:
            parts.append("empty/placeholder " + ", ".join(report.placeholder_items))
        if report.missing_status_items:
            parts.append("no leading template status tag on "
                         + ", ".join(report.missing_status_items))
    detail = "; ".join(parts)
    caveat = ("Advisory only (checked PR description only; a newer description edit or author "
              "comment satisfies policy/review.md). See the job summary.")
    return f"{detail}. {caveat}"


def escape(text: str) -> str:
    return text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def _load_input(args: argparse.Namespace, root: Path) -> tuple[str, str | None, bool]:
    """Return `(body, created_at, is_library)` for the selected CLI source."""
    if args.pr is not None:
        result = subprocess.run(
            ["gh", "pr", "view", str(args.pr), "--json", "createdAt,body,files"],
            cwd=root, capture_output=True, text=True,
        )
        if result.returncode != 0:
            raise SystemExit(f"gh pr view {args.pr} failed: {result.stderr.strip()}")
        data = json.loads(result.stdout)
        body = data.get("body") or ""
        created_at = args.created_at if args.created_at is not None else data.get("createdAt")
        files = [f.get("path", "") for f in (data.get("files") or []) if isinstance(f, dict)]
        return body, created_at, any(is_library_path(p) for p in files)

    if args.event is not None:
        event = json.loads(Path(args.event).read_text(encoding="utf-8"))
        pr = event.get("pull_request") or {}
        body = pr.get("body") or ""
        created_at = args.created_at if args.created_at is not None else pr.get("created_at")
        base = args.base or "origin/main"
        is_lib = bool(changed_library_files(root, base))
        return body, created_at, is_lib

    body = sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8")
    is_lib = bool(changed_library_files(root, args.base)) if args.base else True
    return body, args.created_at, is_lib


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--pr", type=int, help="check this pull request (uses `gh`)")
    source.add_argument("--file", help="check this Markdown file (`-` for standard input)")
    source.add_argument("--event",
                        help="check the GitHub `pull_request` event payload at this path")
    parser.add_argument("--base", help="base ref for library diff (`--event` defaults to "
                        "origin/main; omitted with `--file` skips the diff gate)")
    parser.add_argument("--root", type=Path, default=root,
                        help="repository root (default: this script's checkout)")
    parser.add_argument("--created-at", help="override PR creation timestamp (ISO-8601 UTC)")
    parser.add_argument("--cutoff", default=TEMPLATE_CUTOFF,
                        help=f"ISO-8601 UTC cutoff for #10911 (default: {TEMPLATE_CUTOFF})")
    parser.add_argument("--github", action="store_true",
                        help="write Markdown summary to $GITHUB_STEP_SUMMARY and emit ::notice")
    parser.add_argument("--strict", action="store_true",
                        help="exit 1 when the block or any Q1–Q5 item is missing or placeholder")
    args = parser.parse_args(argv)
    resolved_root = args.root.resolve()

    try:
        body, created_at, is_lib = _load_input(args, resolved_root)
    except (subprocess.SubprocessError, OSError, json.JSONDecodeError) as error:
        if args.strict:
            raise SystemExit(f"Quality pass check failed to load input: {error}") from error
        print(f"Quality pass check skipped: {error}")
        return 0

    if not is_lib:
        return 0

    if created_at:
        try:
            if not is_post_cutoff(created_at, args.cutoff):
                return 0
        except ValueError as error:
            if args.strict:
                raise SystemExit(f"Invalid timestamp: {error}") from error
            print(f"Quality pass check skipped: invalid timestamp ({error})")
            return 0

    report = check_body(body)
    if not report.needs_notice:
        print("Quality pass: Q1–Q5 present with template status tags.")
        return 0

    text = format_markdown(report)
    print(text, end="")
    if args.github:
        print(f"::notice title={TITLE}::{escape(format_notice_line(report))}")
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with Path(summary).open("a", encoding="utf-8") as handle:
                handle.write("\n" + text)
    return 1 if args.strict and report.has_findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
