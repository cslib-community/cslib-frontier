#!/usr/bin/env python3
"""Advisory check for `Quality pass:` (`Q1`–`Q5`) in post-#10911 library PR descriptions.

Usage: python3 scripts/check_quality_pass.py (--pr N | --file PATH | --event PATH)
           [--base REF] [--root DIR] [--created-at ISO] [--cutoff ISO] [--github] [--strict]

Recognized PR template grammar (linear `O(n)` scan; general Markdown is out of scope):
- Preprocessing strips fenced code blocks (``` / ~~~, 0–3 leading spaces) and closed `<!-- -->`.
- Header: column-0 standalone line (case-insensitive, optional trailing spaces/tabs): plain
  `Quality pass:` (or wrapped in `**` / `` ` ``; `:` required outside headings unless the next
  non-blank line is a `Q1`–`Q5` list item), or ATX heading (`#`–`######` + space/tab) with
  optional trailing `:`. The last recognized header wins.
- Items: column-0 `-` or `*` list lines (with optional task-list checkbox `[ ]`/`[x]`/`[X]`) for
  `Q1`–`Q5` (case-insensitive, optional `**` / `` ` ``), skipping range lines (`- Q1–Q5: ...`).
  Optional template labels (`Reuse (...):`, `Proofs —`, `(Reuse):`) are stripped. If a tag
  repeats, the last occurrence wins.
- Wrapped answers: indented non-blank lines (`  ` / `\\t`) attach across blank lines (including
  sub-bullets and indented headings like `  #### Details`); unindented non-bullet lines attach
  without a blank line. Blocks end at a column-0 ATX heading, thematic break (`---`/`***`/`___`),
  or unindented prose after a blank line once any `Q1`–`Q5` list line has been seen.
- Placeholders: empty text, ellipses/punctuation, stripped comments, bare labels, `<...>` (except
  `http(s)://`), `TODO`/`TBD`/etc., and status tags with empty/placeholder payloads.
- Other layouts (mentions of `Quality pass` or >=2 distinct `Q1`–`Q5` tags outside this form:
  `Quality pass: Q1–Q5`, inline prose, tables, `### Q1` headings, non-list blocks) get a
  non-blocking format advisory. `policy/review.md`'s author-review requirement still applies to
  every accepted format.

Inspects only the `pull_request.body` event snapshot (`opened`/`synchronize`/`reopened`). It can miss
a complete, current pass supplied later in a description edit or author comment. Pre-cutoff
(`#10911`) and non-library PRs emit nothing and exit 0. Default exit is 0; `--strict` reports a missing block or item,
or a placeholder, with exit 1.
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
# PR #10911 (`b7b7fcefdb9d5fc858ca3af7f61165fb152d33ea`) GitHub `mergedAt` (strict `>`).
TEMPLATE_CUTOFF = "2026-12-04T14:55:22Z"

_PLAIN_HDRS = frozenset({
    "quality pass:", "**quality pass:**", "**quality pass**:", "`quality pass:`", "`quality pass`:",
})
_COLONLESS_PLAIN_HDRS = frozenset({"quality pass", "**quality pass**", "`quality pass`"})
_ATX_HDRS = _PLAIN_HDRS | _COLONLESS_PLAIN_HDRS
_ATX_RE = re.compile(r"#{1,6}(?:[ \t]+|$)")
_BULLET_RE = re.compile(r"[-*][ \t]+")
_ITEM_RE = re.compile(
    r"[-*][ \t]+(?:\[[ xX]\][ \t]+)?(?:\*\*|`)?(?P<tag>Q[1-5])\b(?:\*\*|`)?(?P<rest>.*)",
    re.I,
)
_RANGE_RE = re.compile(r"[ \t]*[–—\-][ \t]*(?:\*\*|`)?Q[2-5]\b", re.I)
_DELIM_RE = re.compile(
    r"[()\n]|:(?!=|//)(?:[*_`]+(?=[ \t\n]|\Z))?"
    r"|(?<=[ \t])[—–-][*_`]*(?=[ \t\n]|\Z)|\.[*_`]*(?=[ \t\n])"
)
_LABEL_TOK_RE = re.compile(r"[()]|[^\s&/,.;:!?`—–\-…()]+")
_OTHER_QP_RE = re.compile(r"\bquality[ \t]+pass\b", re.I)
_Q_TAG_RE = re.compile(r"\bQ[1-5]\b")
_BOUND = r"(?:(?=\s|[/.,:;!?—–\-)\]}>\"'`*]|_+(?!\w))|\Z)"
_STATUS_RE = re.compile(rf"(?:changed|checked|declined|n/a){_BOUND}", re.I)
_INFORMAL_RE = re.compile(rf"(?:pass|passed|cleaned|clean|done|skipped|ok){_BOUND}", re.I)
_JOIN_RE = re.compile(r"[ \t*_`\])}>\"']*(?:/|,|&|\band\b)[ \t*_`\[(<\"']*", re.I)
_TAIL_RE = re.compile(r"[\s*_`\])}>\"'.,:;!?—–\-/]*(?:\[[ xX]\][ \t]+)?")
_LEAD_BULLET_RE = re.compile(r"(?:[-*+]|\d{1,9}[.)])[ \t]+(?:\[[ xX]\][ \t]+)?")
_LEAD_PUNCT_RE = re.compile(r"[:—–\-.](?:[*_`]+(?=[ \t\n]|\Z))?")
_ANGLE_RE = re.compile(r"<(?!https?://)[^<>\n]+>\Z", re.I)
_PLACEHOLDER_PREFIX_RE = re.compile(
    r"(?:todo|tbd|tba|fixme|xxx)[*_]*(?:(?=\s|[:,.;!?—–)\]}])|\Z)", re.I
)
_DECOR = " \t\r\n*_`[]()<>\"'.,:;!?~—–-…/"
_STATUS_LEAD = " \t\r\n*_`[(<\"'…."
_PLACEHOLDERS = frozenset({
    "todo", "tbd", "tba", "fixme", "xxx", "pending", "placeholder", "wip",
    "fill in", "fill-in", "none yet",
})
_LABELS = frozenset({
    "reuse", "shipped", "tactics", "tactic", "combinators", "combinator",
    "hypotheses", "hypothesis", "generality", "boundary", "boundaries", "values", "checks",
    "proof", "proofs", "structure", "symmetry", "length", "imports", "import",
    "public", "surface", "interface", "api", "callers", "caller", "faithfulness", "assumptions",
    "and", "or", "scope", "placement", "hygiene", "status",
})


@dataclass(frozen=True)
class Report:
    """Result of checking one PR description's `Quality pass:` block."""

    missing_block: bool
    format_advisory: bool
    missing_items: tuple[str, ...]
    placeholder_items: tuple[str, ...]
    missing_status_items: tuple[str, ...]

    @property
    def has_findings(self) -> bool:
        return self.missing_block or bool(self.missing_items) or bool(self.placeholder_items)

    @property
    def needs_notice(self) -> bool:
        return self.has_findings or self.format_advisory or bool(self.missing_status_items)


def parse_timestamp(raw: str) -> datetime:
    t = raw.strip()
    dt = datetime.fromisoformat(t[:-1] + "+00:00" if t.endswith(("Z", "z")) else t)
    return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)


def is_post_cutoff(created_at: str, cutoff: str = TEMPLATE_CUTOFF) -> bool:
    return parse_timestamp(created_at) > parse_timestamp(cutoff)


def is_library_path(path: str) -> bool:
    return path.startswith("CslibFrontier/") and path.endswith(".lean")


def changed_library_files(root: Path, base: str) -> list[str]:
    mb = subprocess.run(["git", "merge-base", base, "HEAD"],
                        cwd=root, text=True, capture_output=True, check=False)
    ref = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base
    diff = subprocess.run(
        ["git", "diff", "--no-renames", "--name-only", "-z", ref, "HEAD", "--", "CslibFrontier/"],
        cwd=root, text=True, capture_output=True, check=True,
    )
    return sorted(p for p in diff.stdout.split("\0") if is_library_path(p))


def _fence_marker(line: str) -> tuple[str, int, str] | None:
    """If `line` starts with a CommonMark fence marker (0–3 leading spaces, >=3 `` ` `` or `~`),
    return `(char, width, tail)`, else `None`."""
    marker = line.lstrip(" ")
    if len(line) - len(marker) <= 3 and marker[:1] in ("`", "~"):
        ch = marker[0]
        tail = marker.lstrip(ch)
        width = len(marker) - len(tail)
        if width >= 3:
            return ch, width, tail
    return None


def strip_fences_and_comments(text: str) -> str:
    """Strip fenced code blocks and closed HTML comments in linear time."""
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    n = len(text)
    last_raw_close = text.rfind("-->")
    # Monotonic watermarks guaranteeing linear O(n) total lookahead on unclosed `<!--` markers:
    # `no_unfenced_from` marks where no unfenced `-->` exists at/after; `no_block_until` marks
    # a contiguous block-comment span already proven to have no valid closing `-->`.
    no_unfenced_from = n
    no_block_until = -1

    def find_close(start: int, line_start: int, line_end: int) -> int | None:
        nonlocal no_unfenced_from, no_block_until
        if start + 4 > last_raw_close:
            return None
        same_line = text.find("-->", start + 4, line_end)
        if same_line != -1:
            return same_line
        lead = text[line_start:start]
        block_comment = len(lead) <= 3 and not lead.strip(" ")
        if block_comment and start < no_block_until:
            return None
        if not block_comment and line_end + 1 >= no_unfenced_from:
            return None

        cur = line_end + 1
        saw_blank = False
        first_blank = n
        inner_fence: tuple[str, int] | None = None
        while cur < n:
            if (saw_blank or not block_comment) and inner_fence is None \
                    and cur >= no_unfenced_from:
                break
            nl = text.find("\n", cur)
            end = n if nl == -1 else nl
            line = text[cur:end]
            if inner_fence is None:
                if not line.strip():
                    if not saw_blank:
                        saw_blank = True
                        first_blank = cur
                elif (fm := _fence_marker(line)) is not None \
                        and (fm[0] == "~" or "`" not in fm[2]):
                    inner_fence = (fm[0], fm[1])
                elif (idx := line.find("-->")) != -1:
                    return cur + idx
            else:
                fm = _fence_marker(line)
                if fm is not None and fm[0] == inner_fence[0] and fm[1] >= inner_fence[1] \
                        and not fm[2].strip(" \t"):
                    inner_fence = None
                elif block_comment and not saw_blank:
                    if not line.strip():
                        saw_blank = True
                        first_blank = cur
                    elif (idx := line.find("-->")) != -1 and line.find("<!--", 0, idx) == -1:
                        return cur + idx
            cur = end + 1

        if block_comment:
            no_block_until = max(no_block_until, first_blank)
            no_unfenced_from = min(no_unfenced_from, first_blank)
        else:
            no_unfenced_from = min(no_unfenced_from, line_end + 1)
        return None

    out: list[str] = []
    fence: tuple[str, int] | None = None
    pos = 0
    line_start = 0
    line_end = -1
    while pos < n:
        # Keep the line boundary when skipping multiple comments on the same line.
        if pos > line_end:
            line_start = pos
            line_end = text.find("\n", pos)
            if line_end == -1:
                line_end = n
        in_fence = fence is not None
        if pos == 0 or text[pos - 1] == "\n":
            if (fm := _fence_marker(text[pos:line_end])) is not None:
                ch, width, tail = fm
                if fence is None:
                    if ch == "~" or "`" not in tail:
                        fence = (ch, width)
                elif ch == fence[0] and width >= fence[1] and not tail.strip(" \t"):
                    fence = None
        if in_fence or fence is not None:
            out.append(text[line_end:line_end + 1])
        else:
            start = text.find("<!--", pos, line_end)
            if start != -1:
                end = find_close(start, line_start, line_end)
                if end is not None:
                    out.append(text[pos:start])
                    if text.find("\n", start, end) != -1:
                        out.append("\n")
                    pos = end + 3
                    continue
            out.append(text[pos:line_end + 1])
        pos = line_end + 1
    return "".join(out)


def _match_q_item(line: str) -> re.Match[str] | None:
    item = _ITEM_RE.match(line)
    if item is not None and _RANGE_RE.match(item.group("rest")) is None:
        return item
    return None


def _is_header(line: str, *, allow_colonless_plain: bool = False) -> bool:
    if not line or line[0] in " \t":
        return False
    s = line.rstrip(" \t")
    if (atx := _ATX_RE.match(s)) is not None:
        tail = s[atx.end():]
        return len(tail) <= 24 and tail.lower() in _ATX_HDRS
    if len(s) > 24:
        return False
    low = s.lower()
    return low in _PLAIN_HDRS or (allow_colonless_plain and low in _COLONLESS_PLAIN_HDRS)


def _is_hr(line: str) -> bool:
    return (bool(line) and line[0] in "-*_" and line.count(line[0]) >= 3
            and not line.strip(line[0] + " \t"))


def _is_bare_label(text: str, *, allow_paren_only: bool = False) -> bool:
    depth, saw_outer, inner_ok = 0, False, True
    for m in _LABEL_TOK_RE.finditer(text):
        tok = m.group(0)
        if tok == "(":
            depth += 1
        elif tok == ")":
            depth = max(0, depth - 1)
        elif word := tok.strip("*_").lower():
            if not depth:
                if word not in _LABELS:
                    return False
                saw_outer = True
            elif inner_ok:
                inner_ok = word in _LABELS
    return saw_outer or allow_paren_only or inner_ok


def _strip_label(text: str, *, allow_paren_colon: bool) -> str:
    start = depth = 0
    for m in _DELIM_RE.finditer(text):
        tok, pos = m.group(0), m.start()
        if tok == "(":
            depth += 1
        elif tok == ")":
            depth = max(0, depth - 1)
        elif depth:
            continue
        elif tok == "\n":
            if not _is_bare_label(text[start:pos]):
                return text[start:]
            start = pos + 1
            eol = text.find("\n", start)
            nxt = text[start:] if eol == -1 else text[start:eol]
            if _STATUS_RE.match(nxt.lstrip(_STATUS_LEAD)):
                return text[start:]
            allow_paren_colon = True
        else:
            after = text[m.end():].lstrip(" \t\n")
            if tok[0] == "." and not after:
                break
            allow_paren = tok[0] == ":" and allow_paren_colon
            if _is_bare_label(text[start:pos], allow_paren_only=allow_paren):
                return after
            return text[start:]
    tail = text[start:]
    return "" if depth == 0 and _is_bare_label(tail) else tail


def _combine_answer(rest: str, continuation: list[str]) -> str:
    cont = [ln.strip() for ln in continuation if ln.strip()]
    s = rest.lstrip(" \t")
    lead = _LEAD_PUNCT_RE.match(s)
    if lead:
        s = s[lead.end():].lstrip(" \t")
    full = "\n".join((s, *cont)) if s and cont else (s or "\n".join(cont))
    if _is_bare_placeholder(full):
        return ""
    if _STATUS_RE.match((s or cont[0]).lstrip(_STATUS_LEAD)):
        return full
    return _strip_label(full, allow_paren_colon=lead is None)


def _strip_status_from(text: str, pos: int, pattern: re.Pattern[str]) -> int | None:
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if (bul := _LEAD_BULLET_RE.match(text, pos)) is not None:
        pos = bul.end()
    while pos < n and text[pos] in _STATUS_LEAD:
        pos += 1
    if (m := pattern.match(text, pos)) is None:
        return None
    pos = m.end()
    while (j := _JOIN_RE.match(text, pos)) and (nxt := pattern.match(text, j.end())):
        pos = nxt.end()
    sep = _TAIL_RE.match(text, pos)
    return sep.end() if sep else pos


def _strip_status(answer: str, pattern: re.Pattern[str]) -> str | None:
    end = _strip_status_from(answer, 0, pattern)
    return None if end is None else answer[end:]


def _is_bare_placeholder(text: str) -> bool:
    stripped = text.strip()
    if (bul := _LEAD_BULLET_RE.match(stripped)) is not None:
        stripped = stripped[bul.end():].strip()
    trimmed = stripped.strip("*_`")
    if _ANGLE_RE.match(trimmed.strip("().,:;!?")):
        return True
    s = trimmed.strip(_DECOR)
    if not s or (len(s) <= 32 and " ".join(s.split()).lower() in _PLACEHOLDERS):
        return True
    # Check placeholder prefixes without unwrapping inline backtick code spans (e.g. `` `TODO` ``).
    pref = stripped.lstrip(" \t\r\n*_([\"'")
    return _PLACEHOLDER_PREFIX_RE.match(pref) is not None


def is_placeholder(answer: str) -> bool:
    """True when `answer` (or payload after leading status/informal tags) is empty or placeholder."""
    if _is_bare_placeholder(answer):
        return True
    pos, matched = 0, False
    while True:
        nxt = None
        for pat in (_STATUS_RE, _INFORMAL_RE):
            if (end := _strip_status_from(answer, pos, pat)) is not None and end > pos:
                nxt = end
                break
        if nxt is None:
            break
        pos, matched = nxt, True
    return _is_bare_placeholder(answer[pos:]) if matched else False


def has_status_tag(answer: str) -> bool:
    """True when `answer` starts with a template status word (`STATUS_TAGS`)."""
    return _strip_status(answer, _STATUS_RE) is not None


def _extract_items(lines: list[str], start: int) -> tuple[dict[str, tuple[str, list[str]]], bool]:
    raw: dict[str, tuple[str, list[str]]] = {}
    cur: list[str] | None = None
    saw_blank = other = False
    for line in lines[start:]:
        if not line.strip():
            saw_blank = True
        elif _is_header(line) or _is_hr(line):
            break
        elif _ATX_RE.match(line):
            other = other or (not raw and bool(_Q_TAG_RE.search(line.upper())))
            break
        elif (item := _match_q_item(line)) is not None:
            cur, saw_blank = [], False
            raw[item.group("tag").upper()] = (item.group("rest"), cur)
        elif line.startswith(("  ", "\t")):
            if cur is not None:
                cur.append(line)
            else:
                other = other or not _is_bare_placeholder(line)
            saw_blank = False
        elif _BULLET_RE.match(line):
            cur, saw_blank = None, False
            other = other or (not raw and not _is_bare_placeholder(line))
        elif cur is not None and not saw_blank:
            cur.append(line)
        elif raw:
            break
        else:
            other, saw_blank = other or not _is_bare_placeholder(line), False
    return raw, other


def _has_other_layout(cleaned: str) -> bool:
    if _OTHER_QP_RE.search(cleaned):
        return True
    seen: set[str] = set()
    for m in _Q_TAG_RE.finditer(cleaned):
        seen.add(m.group(0))
        if len(seen) >= 2:
            return True
    return False


def check_body(body: str) -> Report:
    """Inspect a Markdown PR description for its newest standalone `Quality pass:` block."""
    cleaned = strip_fences_and_comments(body)
    lines = cleaned.splitlines()
    next_nonblank_item = False
    last_hdr: int | None = None
    for i in range(len(lines) - 1, -1, -1):
        if _is_header(lines[i], allow_colonless_plain=next_nonblank_item):
            last_hdr = i
            break
        if lines[i].strip():
            next_nonblank_item = _match_q_item(lines[i]) is not None
    if last_hdr is None:
        return (Report(False, True, (), (), ()) if _has_other_layout(cleaned)
                else Report(True, False, ITEMS, (), ()))
    raw, other = _extract_items(lines, last_hdr + 1)
    if not raw and other:
        return Report(False, True, (), (), ())
    missing, placeholders, missing_status = [], [], []
    for tag in ITEMS:
        if tag not in raw:
            missing.append(tag)
        elif is_placeholder(ans := _combine_answer(*raw[tag])):
            placeholders.append(tag)
        elif not has_status_tag(ans):
            missing_status.append(tag)
    return Report(False, False, tuple(missing), tuple(placeholders), tuple(missing_status))


def format_markdown(report: Report) -> str:
    """Render an advisory Markdown summary for a non-clean `Report`."""
    tags = "`, `".join(STATUS_TAGS)
    lines = [f"### {TITLE} (advisory)", ""]
    if report.missing_block:
        lines.append("No `Quality pass:` (`Q1`–`Q5`) block was found in the PR description "
                     "for this post-`#10911` library PR.")
    elif report.format_advisory:
        lines += [
            "Format advisory: this PR description mentions `Quality pass` / `Q1`–`Q5` in a layout "
            "outside the recognized PR template form, so item-level checks were skipped (review "
            "manually).", "",
            "Recognized form: a column-0 standalone `Quality pass:` line (or colonless "
            "`Quality pass` directly followed by a `Q1`–`Q5` list line, or ATX `#`–`######` "
            "`Quality pass[:]` heading, optionally wrapped in `**` or `` ` ``), followed by "
            "column-0 `- Q1`–`- Q5` (or `* Q1`–`* Q5`) list lines, wrapped continuation lines, "
            f"and leading status tags (`{tags}`).",
        ]
    else:
        for label, items in (("Missing items", report.missing_items),
                             ("Empty or placeholder items", report.placeholder_items)):
            if items:
                lines.append(f"- {label}: " + ", ".join(f"`{t}`" for t in items) + ".")
        if report.missing_status_items:
            joined = ", ".join(f"`{t}`" for t in report.missing_status_items)
            lines.append(f"- Template status tag (`{tags}`) not found at the start of: {joined} "
                         "(gentle reminder per `.github/pull_request_template.md`).")
    lines += [
        "", "The repository's author-review requirement (`policy/review.md`, `#review-cycle`) "
        "still applies to every accepted format (reviewers judge non-template layouts directly). "
        "Only `pull_request.body` at this workflow run was checked (`pull_request` triggers "
        "default to `opened`, `synchronize`, and `reopened`, not description edits or comments); "
        "the snapshot can miss a complete, current `Quality pass:` supplied by the PR author "
        "in a newer edit or comment. See `.github/pull_request_template.md` and "
        "`scripts/check_quality_pass.py`.",
    ]
    return "\n".join(lines) + "\n"


def format_notice_line(report: Report) -> str:
    """Format a single-line GitHub Actions `::notice` message."""
    if report.missing_block:
        detail = "No `Quality pass:` (Q1–Q5) block found in PR description"
    elif report.format_advisory:
        detail = ("Non-template `Quality pass` layout detected (item checks skipped; "
                  "use standalone `Quality pass:` with `- Q1`..`- Q5` list lines)")
    else:
        parts = [f"{lbl} {', '.join(xs)}" for lbl, xs in (
            ("missing", report.missing_items),
            ("empty/placeholder", report.placeholder_items),
            ("no leading template status tag on", report.missing_status_items),
        ) if xs]
        detail = "; ".join(parts)
    return (f"{detail}. Advisory only (author-review requirement in policy/review.md applies to "
            "every accepted format; the description snapshot can miss a complete, current "
            "Quality pass supplied by the author in an edit or comment). See the job summary.")


def escape(text: str) -> str:
    return text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def _load_input(args: argparse.Namespace, root: Path) -> tuple[str, str | None, bool]:
    if args.pr is not None:
        res = subprocess.run(["gh", "pr", "view", str(args.pr), "--json", "createdAt,body,files"],
                             cwd=root, capture_output=True, text=True, check=True)
        data = json.loads(res.stdout)
        files = [f.get("path", "") for f in (data.get("files") or []) if isinstance(f, dict)]
        return (data.get("body") or "",
                args.created_at if args.created_at is not None else data.get("createdAt"),
                any(is_library_path(p) for p in files))
    if args.event is not None:
        pr = json.loads(Path(args.event).read_text(encoding="utf-8")).get("pull_request") or {}
        return (pr.get("body") or "",
                args.created_at if args.created_at is not None else pr.get("created_at"),
                bool(changed_library_files(root, args.base or "origin/main")))
    body = sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8")
    return body, args.created_at, (bool(changed_library_files(root, args.base))
                                   if args.base else True)


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--pr", type=int, help="check this pull request (uses `gh`)")
    src.add_argument("--file", help="check this Markdown file (`-` for standard input)")
    src.add_argument("--event", help="check the GitHub `pull_request` event JSON at this path")
    p.add_argument("--base", help="base ref for library diff (`--event` defaults to origin/main)")
    p.add_argument("--root", type=Path, default=root, help="repository root")
    p.add_argument("--created-at", help="override PR creation timestamp (ISO-8601 UTC)")
    p.add_argument("--cutoff", default=TEMPLATE_CUTOFF, help=f"cutoff (default: {TEMPLATE_CUTOFF})")
    p.add_argument("--github", action="store_true", help="emit ::notice and $GITHUB_STEP_SUMMARY")
    p.add_argument("--strict", action="store_true",
                   help="exit 1 only on missing block/item or placeholder "
                        "(format advisories and missing status tags exit 0)")
    args = p.parse_args(argv)
    try:
        body, created_at, is_lib = _load_input(args, args.root.resolve())
        if not is_lib or (created_at and not is_post_cutoff(created_at, args.cutoff)):
            return 0
    except (subprocess.SubprocessError, OSError, UnicodeDecodeError, ValueError) as err:
        if args.strict:
            raise SystemExit(f"Quality pass check failed: {err}") from err
        print(f"Quality pass check skipped: {err}")
        return 0
    report = check_body(body)
    if not report.needs_notice:
        print("Quality pass: Q1–Q5 present with template status tags.")
        return 0
    text = format_markdown(report)
    print(text, end="")
    if args.github:
        print(f"::notice title={TITLE}::{escape(format_notice_line(report))}")
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(summary).open("a", encoding="utf-8") as handle:
                handle.write("\n" + text)
    return 1 if args.strict and report.has_findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
