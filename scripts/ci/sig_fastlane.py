#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Fail-closed `SigSnapshot` (#17900) CI refactor fast-lane for `CslibFrontier/` PRs.

When a `main`-targeting pull request with an exact base build handoff modifies only existing
`CslibFrontier/**/*.lean` files and restricts every source edit to proof bodies (or attribute-free
`private theorem`/`private lemma` helpers) without touching declarations, binder names, imports,
attributes, syntax/macros, or modules imported via `import all`, this orchestrator:

1. `prepare`: verifies file-level eligibility, rejects any changed module targeted by `import all`
   anywhere in `CslibFrontier/`, `CslibFrontierResults/`, or `CslibFrontierTests/`, runs the
   fail-closed syntactic gate (auditing both base and head blocks, tracking anchor slots and
   multiplicities for private helpers, and closing every unchecked surface documented in
   `scripts/check_sig_unchanged.py`), verifies base `.olean` presence, and captures the pre-build
   kernel signature snapshot (`sig-before.json`) before `lake build` overwrites changed outputs.
   Always fails closed to `eligible=false` (exit 0) on any disqualification or error.
2. `build`: compiles only the changed library modules with `--wfail --iofail` plus the lightweight
   CI helper executables present in `lakefile.toml` and `@mathlib/lint-style`, avoiding redundant
   recompilation of unchanged downstream clients.
3. `certify`: captures the post-build snapshot once via `scripts/check_sig_unchanged.py`, verifies
   `compare_snapshots(..., strict_axioms=True)` AND exact axiom-set equality (`before.axioms ==
   after.axioms`, protecting exact `#guard_msgs in #print axioms` tests against axiom shrinking as
   well as expansion). When certified, sets `certified=true` and writes a machine-verified
   Signature-Lock Attestation into `lean-advisory-notices.md` and `$GITHUB_STEP_SUMMARY`. On any
   mismatch or error, fails closed to `certified=false` (exit 0) so CI automatically runs the
   normal full `lake build` step immediately afterward.
4. `lint`: runs `batteries/runLinter --no-build` directly over the certified changed modules via
   `scripts/quick_check.py`'s memory-bounded runner.

`merge_group`, `push`, and `workflow_dispatch` never invoke this fast-lane and always run the full
build.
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
import tempfile
import tomllib
from typing import Sequence

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_sig_unchanged as csu  # noqa: E402
import lean_source  # noqa: E402
import quick_check  # noqa: E402

MAX_FASTLANE_MODULES = 64
HELPER_EXES = ("mk_all", "checkInitImports", "frontier_lint")
HELPER_MATHLIB_TARGET = "@mathlib/lint-style"
IMPORT_ALL_SCAN_DIRS = ("CslibFrontier", "CslibFrontierResults", "CslibFrontierTests")
IMPORT_ALL_SCAN_FILES = ("CslibFrontier.lean", "CslibFrontierResults.lean", "CslibFrontierTests.lean")

_THEOREM_LEAD_RE = re.compile(
    r"^(?P<mods>(?:(?:public|private|protected|noncomputable|nonrec)\s+)*)"
    r"(?P<kw>theorem|lemma)\s+(?P<name>[^\s:(\[{⟨⦃]+)"
)
_CODEC_ALTS = "|".join(re.escape(k) for k in sorted(lean_source.CODEC_COMMANDS))
# Qualified-capable kernel/axiom bypasses: lookbehind intentionally excludes `.` so
# `Lean.ofReduceBool`, `Lean.trustCompiler`, and `_root_.sorryAx` are caught as well.
_FORBIDDEN_QUALIFIED_ALT = (
    r"(?<![A-Za-z0-9_'!?])(?:sorryAx|ofReduceBool|trustCompiler|native_decide)(?![A-Za-z0-9_'!?])"
)
# Unqualified Lean/Mathlib environment-mutating commands and declarations.
_FORBIDDEN_UNQUALIFIED_ALT = (
    r"(?<![A-Za-z0-9_'!?.])(?:"
    r"sorry|admit|attribute|set_option|implemented_by|extern|"
    r"axiom|constant|macro|macro_rules|syntax|elab|elab_rules|notation|notation3|"
    r"infix|infixl|infixr|prefix|postfix|"
    r"(?:builtin_)?d?simproc(?:_decl)?|"
    r"register_[A-Za-z0-9_]+|declare_[A-Za-z0-9_]+|"
    r"grind_pattern|add_aesop_rules|add_tactic_doc|recommended_spelling|localized|"
    r"simps_projections|initialize_simps_projections|"
    r"builtin_initialize|initialize|"
    r"def|abbrev|irreducible_def|structure|class|inductive|coinductive|instance|opaque|"
    r"theorem|lemma|example|where|deriving|alias|add_decl_doc|"
    r"import|export|namespace|section|end|variable|universe|mutual|local|scoped|"
    r"open|include|omit|seal|unseal|run_cmd|run_meta|meta|"
    + _CODEC_ALTS
    + r")(?![A-Za-z0-9_'!?])"
)
_FORBIDDEN_BODY_RE = re.compile(
    r"@\[|#[A-Za-z_]|(?:^|\n)[ \t]*#(?!\[)|"
    r"(?<![A-Za-z0-9_'!?.])gen_injective_theorems%(?![A-Za-z0-9_'!?%])|"
    + _FORBIDDEN_QUALIFIED_ALT
    + r"|"
    + _FORBIDDEN_UNQUALIFIED_ALT
)
_EXTRA_INDENTED_CMD_RE = re.compile(
    r"^(?:grind_pattern|add_aesop_rules|add_tactic_doc|recommended_spelling|localized|"
    r"(?:builtin_)?d?simproc(?:_decl)?|gen_injective_theorems%|"
    r"register_[A-Za-z0-9_]+|declare_[A-Za-z0-9_]+|"
    r"coinductive|simps_projections|initialize_simps_projections|"
    r"where|run_meta|meta|notation3|import|local|scoped)(?![A-Za-z0-9_'!?])"
)
_MOD_WORD_RE = re.compile(r"\b(public|private|protected|noncomputable|nonrec)\b")
_IMPORT_ALL_BYTE_PREFILTER_RE = re.compile(
    rb"\bimport\b[^\n]*\ball\b|\bimport[ \t]*(?:/-|--|\r?\n)"
)
_IMPORT_ALL_SYNTAX_RE = re.compile(
    r"(?<![A-Za-z0-9_'!?.])import\s+all\s+([^\s]+)"
)
_HEADER_UNSAFE_WORDS = ("let", "let_fun", "letI", "have", "haveI", "fun", "by", "do")
_RAW_STR_START_RE = re.compile(r'(?<![\w\'!?.])r#*"')


@dataclass(frozen=True)
class CommandBlock:
    """One top-level Lean command block (with masked `code` and `syntax`)."""

    start_line: int
    end_line: int
    code: str
    syntax: str
    kind: str  # "theorem" or "other"
    is_private: bool = False
    has_attr: bool = False
    name: str = ""
    header_code: str = ""
    body_syntax: str = ""
    header_rest_syntax: str = ""


def _string_line_info(code: str) -> tuple[set[int], dict[int, int]]:
    """Scan comment-masked `code` and return `(open_at_eol_lines, last_str_col_by_line)`.

    `open_at_eol_lines` contains 0-based line indices where a string or raw-string literal is
    still open at the line break (so empty lines and trailing spaces on that line are semantic).
    `last_str_col_by_line` records the highest column index belonging to any string literal on
    each line so trailing comment-masked whitespace after the closing quote can still be stripped.
    """
    open_at_eol: set[int] = set()
    last_str_col: dict[int, int] = {}
    i, n = 0, len(code)
    line_idx = 0
    col = 0
    in_str = False
    raw_close: str | None = None

    while i < n:
        ch = code[i]
        if raw_close is not None:
            if ch == "\n":
                open_at_eol.add(line_idx)
                line_idx += 1
                col = 0
                i += 1
                continue
            if code.startswith(raw_close, i):
                last_str_col[line_idx] = col + len(raw_close) - 1
                col += len(raw_close)
                i += len(raw_close)
                raw_close = None
                continue
            last_str_col[line_idx] = col
            col += 1
            i += 1
            continue
        if in_str:
            if ch == "\n":
                open_at_eol.add(line_idx)
                line_idx += 1
                col = 0
                i += 1
                continue
            if ch == "\\" and i + 1 < n:
                if code[i + 1] == "\n":
                    last_str_col[line_idx] = col
                    open_at_eol.add(line_idx)
                    line_idx += 1
                    col = 0
                    i += 2
                else:
                    last_str_col[line_idx] = col + 1
                    col += 2
                    i += 2
                continue
            last_str_col[line_idx] = col
            if ch == '"':
                in_str = False
            col += 1
            i += 1
            continue
        if ch == "\n":
            line_idx += 1
            col = 0
            i += 1
            continue
        if ch == "'":
            m_char = lean_source.CHAR_LITERAL.match(code, i)
            if m_char:
                span = m_char.end() - i
                last_str_col[line_idx] = col + span - 1
                col += span
                i = m_char.end()
                continue
        if ch == "r":
            m_raw = _RAW_STR_START_RE.match(code, i)
            if m_raw:
                tok = m_raw.group(0)
                raw_close = '"' + tok[1:-1]
                last_str_col[line_idx] = col + len(tok) - 1
                col += len(tok)
                i = m_raw.end()
                continue
        if ch == '"':
            in_str = True
            last_str_col[line_idx] = col
            col += 1
            i += 1
            continue
        col += 1
        i += 1

    return open_at_eol, last_str_col


def _normalize_code(code: str, syntax: str | None = None) -> str:
    """Drop empty lines and trailing whitespace outside string literals on comment-masked code."""
    if syntax is None or code == syntax:
        return "\n".join(ln.rstrip() for ln in code.splitlines() if ln.strip())

    open_at_eol, last_str_col = _string_line_info(code)
    out: list[str] = []
    for idx, ln in enumerate(code.splitlines()):
        if idx in open_at_eol:
            # Newline is inside a multiline string literal: preserve verbatim (even if blank).
            out.append(ln)
            continue
        if idx in last_str_col:
            cut = last_str_col[idx] + 1
            out.append(ln[:cut] + ln[cut:].rstrip())
            continue
        if ln.strip():
            out.append(ln.rstrip())
    return "\n".join(out)


def _is_word_at(text: str, pos: int, word: str) -> bool:
    end = pos + len(word)
    if not text.startswith(word, pos):
        return False
    if pos > 0 and (text[pos - 1].isalnum() or text[pos - 1] in "_.'"):
        return False
    if end < len(text) and (text[end].isalnum() or text[end] in "_.'"):
        return False
    return True


def _consume_leading_attrs(text: str) -> tuple[int, bool]:
    """Advance past leading whitespace and balanced `@[...]` blocks; return `(offset, saw_attr)`."""
    i, n = 0, len(text)
    saw_attr = False
    while i < n:
        while i < n and text[i] in " \t\r\n":
            i += 1
        if not text.startswith("@[", i):
            break
        saw_attr = True
        depth = 1
        i += 2
        while i < n and depth > 0:
            if text[i] == "[":
                depth += 1
            elif text[i] == "]":
                depth -= 1
            i += 1
        if depth != 0:
            return -1, True
    while i < n and text[i] in " \t\r\n":
        i += 1
    return i, saw_attr


def _is_standalone_attr_block(lines: Sequence[str], start: int) -> int:
    """If `lines[start]` begins a standalone `@[...]` block, return its last line index; else -1."""
    s = lines[start].lstrip()
    if not s.startswith("@["):
        return -1
    depth = 0
    j = start
    while j < len(lines):
        ln = lines[j]
        k = ln.find("@[") if j == start else 0
        while k < len(ln):
            if depth == 0:
                while k < len(ln) and ln[k] in " \t":
                    k += 1
                if k >= len(ln):
                    break
                if ln.startswith("@[", k):
                    depth = 1
                    k += 2
                    continue
                return -1  # Inline attribute followed by declaration tokens on the same line.
            if ln[k] == "[":
                depth += 1
            elif ln[k] == "]":
                depth -= 1
            k += 1
        if depth == 0:
            return j
        j += 1
    return -1


def _looks_like_eq_arm(syntax: str, pipe_pos: int) -> bool:
    """True when `|` at `pipe_pos` in masked `syntax` opens a top-level `| pat => rhs` arm."""
    n = len(syntax)
    if pipe_pos >= n or syntax[pipe_pos] != "|":
        return False
    if syntax.startswith("||", pipe_pos) or syntax.startswith("|>", pipe_pos):
        return False
    paren = brack = brace = angle = sbrace = 0
    k = pipe_pos + 1
    while k < n:
        ch = syntax[k]
        if ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "[":
            brack += 1
        elif ch == "]":
            brack = max(0, brack - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            angle = max(0, angle - 1)
        elif ch == "⦃":
            sbrace += 1
        elif ch == "⦄":
            sbrace = max(0, sbrace - 1)
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0 and sbrace == 0:
            if syntax.startswith("=>", k):
                return True
            if syntax.startswith(":=", k):
                return False
        k += 1
    return False


def _find_theorem_body_split(syntax: str, search_from: int) -> int:
    """Find offset of top-level `:=` or first equation-compiler `|` arm in masked `syntax`."""
    n = len(syntax)
    paren = brack = brace = angle = sbrace = 0
    saw_top_match = False
    i = search_from
    while i < n:
        ch = syntax[i]
        if ch == "(":
            paren += 1
        elif ch == ")":
            if paren == 0:
                return -1
            paren -= 1
        elif ch == "[":
            brack += 1
        elif ch == "]":
            if brack == 0:
                return -1
            brack -= 1
        elif ch == "{":
            brace += 1
        elif ch == "}":
            if brace == 0:
                return -1
            brace -= 1
        elif ch == "⟨":
            angle += 1
        elif ch == "⟩":
            if angle == 0:
                return -1
            angle -= 1
        elif ch == "⦃":
            sbrace += 1
        elif ch == "⦄":
            if sbrace == 0:
                return -1
            sbrace -= 1
        elif paren == 0 and brack == 0 and brace == 0 and angle == 0 and sbrace == 0:
            if ch == "λ" and (i == 0 or not (syntax[i - 1].isalnum() or syntax[i - 1] in "_.'")):
                # Top-level lambda pattern match inside a theorem type complicates splitting.
                return -1
            for kw in _HEADER_UNSAFE_WORDS:
                if _is_word_at(syntax, i, kw):
                    # Top-level `let`/`have`/`fun`/`by`/`do` inside a theorem type can contain
                    # `:=` or `| =>` before the theorem's proof body; fail closed.
                    return -1
            if _is_word_at(syntax, i, "match"):
                saw_top_match = True
            if syntax.startswith(":=", i) and (i == 0 or syntax[i - 1] in " \t\r\n)]}⟩⦄"):
                return i
            if ch == "\n" and not saw_top_match:
                p = i + 1
                while p < n and syntax[p] in " \t":
                    p += 1
                if p < n and syntax[p] == "|" and _looks_like_eq_arm(syntax, p):
                    return p
        i += 1
    return -1


def _classify_block(start_line: int, end_line: int, code: str, syntax: str) -> CommandBlock:
    """Classify one column-0 command block into `theorem` (with header/body split) or `other`."""
    offset, has_attr = _consume_leading_attrs(syntax)
    if offset < 0:
        return CommandBlock(start_line, end_line, code, syntax, "other")
    m = _THEOREM_LEAD_RE.match(syntax[offset:])
    if not m:
        return CommandBlock(start_line, end_line, code, syntax, "other")
    mods = set(_MOD_WORD_RE.findall(m.group("mods")))
    name = m.group("name")
    header_rest_start = offset + m.end()
    split_pos = _find_theorem_body_split(syntax, header_rest_start)
    if split_pos < 0:
        return CommandBlock(start_line, end_line, code, syntax, "other", name=name)
    return CommandBlock(
        start_line=start_line,
        end_line=end_line,
        code=code,
        syntax=syntax,
        kind="theorem",
        is_private=("private" in mods),
        has_attr=has_attr,
        name=name,
        header_code=_normalize_code(code[:split_pos], syntax[:split_pos]),
        body_syntax=syntax[split_pos:],
        header_rest_syntax=syntax[header_rest_start:split_pos],
    )


def split_top_level_commands(
    text: str,
    *,
    masked: tuple[str, str] | None = None,
) -> list[CommandBlock]:
    """Partition Lean source into non-empty top-level blocks using `lean_source.masks`."""
    code, syntax = lean_source.masks(text) if masked is None else masked
    code_lines = code.splitlines()
    syntax_lines = syntax.splitlines()
    n = len(syntax_lines)

    starts: list[int] = []
    i = 0
    while i < n:
        ln = syntax_lines[i]
        if not ln.strip():
            i += 1
            continue
        if ln[0] not in (" ", "\t"):
            starts.append(i)
            # Attach contiguous leading standalone `@[...]` blocks to the following decl line.
            attr_end = _is_standalone_attr_block(syntax_lines, i)
            if attr_end >= i:
                j = attr_end + 1
                while j < n:
                    if not syntax_lines[j].strip():
                        j += 1
                        continue
                    if syntax_lines[j][0] not in (" ", "\t"):
                        next_attr = _is_standalone_attr_block(syntax_lines, j)
                        if next_attr >= j:
                            j = next_attr + 1
                            continue
                        # Fold this declaration line into the same command block.
                        i = j + 1
                        break
                    # Indented line after standalone `@[...]`: advance past the attribute block
                    # so the outer loop always makes strict forward progress.
                    i = j
                    break
                else:
                    i = j
                continue
        i += 1

    blocks: list[CommandBlock] = []
    # Never silently drop indented preamble lines before the first column-0 command.
    first_start = starts[0] if starts else n
    if first_start > 0:
        pre_code = "\n".join(code_lines[:first_start])
        if pre_code.strip():
            pre_syntax = "\n".join(syntax_lines[:first_start])
            blocks.append(CommandBlock(1, first_start, pre_code, pre_syntax, "other"))

    for idx, st in enumerate(starts):
        end = starts[idx + 1] if idx + 1 < len(starts) else n
        b_code = "\n".join(code_lines[st:end])
        b_syntax = "\n".join(syntax_lines[st:end])
        if not b_code.strip():
            continue
        blocks.append(_classify_block(st + 1, end, b_code, b_syntax))
    return blocks


def _is_removable_private_helper(block: CommandBlock) -> bool:
    return block.kind == "theorem" and block.is_private and not block.has_attr


def _find_indented_command(text: str) -> str | None:
    """Return the first line in `text` whose stripped prefix starts a Lean top-level command."""
    for raw_ln in text.splitlines():
        stripped = raw_ln.lstrip(" \t")
        if not stripped:
            continue
        if stripped.startswith("#") and not stripped.startswith("#["):
            return stripped.split(None, 1)[0]
        if lean_source.COMMAND.match(stripped) or _EXTRA_INDENTED_CMD_RE.match(stripped):
            return stripped.split(None, 1)[0]
    return None


def _check_safe_theorem_body(
    block: CommandBlock,
    rel_path: str,
    *,
    role: str = "head",
) -> str | None:
    """Verify a theorem proof body (base or head) contains no forbidden commands or axioms."""
    bad = _FORBIDDEN_BODY_RE.search(block.body_syntax)
    if bad:
        return (
            f"{rel_path}:{block.start_line} ({role}): forbidden token {bad.group(0)!r} in "
            f"theorem/lemma {block.name!r} proof body"
        )
    cmd_tok = _find_indented_command(block.body_syntax)
    if cmd_tok:
        return (
            f"{rel_path}:{block.start_line} ({role}): top-level command {cmd_tok!r} inside "
            f"theorem/lemma {block.name!r} proof body"
        )
    if block.is_private:
        bad_hdr = _FORBIDDEN_BODY_RE.search(block.header_rest_syntax)
        if bad_hdr:
            return (
                f"{rel_path}:{block.start_line} ({role}): forbidden token {bad_hdr.group(0)!r} in "
                f"private theorem/lemma {block.name!r} header"
            )
        hdr_cmd = _find_indented_command(block.header_rest_syntax)
        if hdr_cmd:
            return (
                f"{rel_path}:{block.start_line} ({role}): top-level command {hdr_cmd!r} inside "
                f"private theorem/lemma {block.name!r} header"
            )
    return None


def _partition_anchors_and_private(
    blocks: Sequence[CommandBlock],
) -> tuple[list[CommandBlock], list[tuple[int, CommandBlock]]]:
    """Split `blocks` into anchor blocks and `(anchor_slot, private_block)` pairs."""
    anchors: list[CommandBlock] = []
    privates: list[tuple[int, CommandBlock]] = []
    for block in blocks:
        if _is_removable_private_helper(block):
            privates.append((len(anchors), block))
        else:
            anchors.append(block)
    return anchors, privates


def audit_lean_source_change_details(
    before_text: str,
    after_text: str,
    rel_path: str = "<source>",
) -> tuple[bool, str, bool]:
    """Fail-closed syntactic gate closing all `UNCHECKED_SURFACES` of `check_sig_unchanged.py`.

    Returns `(ok, detail, has_added_or_modified_private_helpers)`.
    """
    try:
        before_masked = lean_source.masks(before_text)
        after_masked = lean_source.masks(after_text)
    except ValueError as exc:
        return False, f"{rel_path}: Lean comment/string scan failed ({exc})", False

    if _normalize_code(*before_masked) == _normalize_code(*after_masked):
        return True, "comments/whitespace only", False

    before_blocks = split_top_level_commands(before_text, masked=before_masked)
    after_blocks = split_top_level_commands(after_text, masked=after_masked)

    # Separate anchor blocks (everything except attribute-free `private theorem`/`lemma` helpers).
    # All anchor blocks must align 1-to-1 in exact order so namespace/section/variable/open scoping
    # around every declaration is guaranteed unchanged.
    before_anchors, before_priv = _partition_anchors_and_private(before_blocks)
    after_anchors, after_priv = _partition_anchors_and_private(after_blocks)

    if len(before_anchors) != len(after_anchors):
        return False, (
            f"{rel_path}: top-level non-private command count changed "
            f"({len(before_anchors)} -> {len(after_anchors)})"
        ), False

    for bb, ab in zip(before_anchors, after_anchors):
        if _normalize_code(bb.code, bb.syntax) == _normalize_code(ab.code, ab.syntax):
            continue
        if bb.kind != "theorem" or ab.kind != "theorem":
            return False, (
                f"{rel_path}:{ab.start_line}: non-theorem top-level command modified "
                f"(base line {bb.start_line}, head line {ab.start_line})"
            ), False
        if bb.header_code != ab.header_code:
            return False, (
                f"{rel_path}:{ab.start_line}: theorem/lemma header or attribute changed "
                f"({bb.name!r} vs {ab.name!r})"
            ), False
        # Audit BOTH base (`bb`) and head (`ab`) so deleting an indented top-level command
        # (`attribute`, `grind_pattern`, `run_cmd`, etc.) from `before` cannot slip through.
        err = _check_safe_theorem_body(bb, rel_path, role="base")
        if err:
            return False, err, False
        err = _check_safe_theorem_body(ab, rel_path, role="head")
        if err:
            return False, err, False

    # Compare private helpers by `(anchor_slot, normalized_code)` multiset so relocating across
    # `namespace`/`section`/`open` boundaries or deduplicating identical copies is always audited.
    before_priv_keys = [(slot, _normalize_code(b.code, b.syntax)) for slot, b in before_priv]
    after_priv_keys = [(slot, _normalize_code(b.code, b.syntax)) for slot, b in after_priv]
    before_counts = Counter(before_priv_keys)
    after_counts = Counter(after_priv_keys)

    deleted_or_moved_keys = set((before_counts - after_counts).keys())
    for key, (_, bb) in zip(before_priv_keys, before_priv):
        if key not in deleted_or_moved_keys:
            continue
        err = _check_safe_theorem_body(bb, rel_path, role="base")
        if err:
            return False, err, False

    added_or_moved_keys = set((after_counts - before_counts).keys())
    has_private_add_or_mod = bool(added_or_moved_keys)
    for key, (_, ab) in zip(after_priv_keys, after_priv):
        if key not in added_or_moved_keys:
            continue
        err = _check_safe_theorem_body(ab, rel_path, role="head")
        if err:
            return False, err, False

    return True, "proof-only refactor", has_private_add_or_mod


def audit_lean_source_change(
    before_text: str,
    after_text: str,
    rel_path: str = "<source>",
) -> tuple[bool, str]:
    """Fail-closed syntactic gate returning `(ok, detail)`."""
    ok, detail, _ = audit_lean_source_change_details(before_text, after_text, rel_path)
    return ok, detail


def find_import_all_clients(root: Path, modules: Sequence[str]) -> tuple[list[tuple[str, str]], str | None]:
    """Scan repo Lean sources for `import all <mod>` targeting any module in `modules`.

    Returns `(hits, error)` where `hits` is a sorted list of `(rel_path, target_module)` pairs and
    `error` is non-None on any I/O or comment-masking failure (fail closed).
    """
    target_set = set(modules)
    if not target_set:
        return [], None

    candidate_paths: list[Path] = []
    for rel_file in IMPORT_ALL_SCAN_FILES:
        p = root / rel_file
        if p.is_file():
            candidate_paths.append(p)
    for rel_dir in IMPORT_ALL_SCAN_DIRS:
        d = root / rel_dir
        if not d.is_dir():
            continue
        try:
            candidate_paths.extend(sorted(d.rglob("*.lean")))
        except OSError as exc:
            return [], f"failed to scan {rel_dir}/ for 'import all' clients: {exc}"

    hits: list[tuple[str, str]] = []
    for p in candidate_paths:
        rel = p.relative_to(root).as_posix()
        try:
            raw = p.read_bytes()
        except OSError as exc:
            return [], f"cannot read {rel} while checking 'import all' clients: {exc}"
        if not _IMPORT_ALL_BYTE_PREFILTER_RE.search(raw):
            continue
        text = raw.decode("utf-8", errors="replace")
        try:
            _, syntax = lean_source.masks(text)
        except ValueError as exc:
            return [], f"cannot mask {rel} while checking 'import all' clients: {exc}"
        for m in _IMPORT_ALL_SYNTAX_RE.finditer(syntax):
            imported = m.group(1).replace("«", "").replace("»", "")
            if imported in target_set:
                hits.append((rel, imported))
    hits.sort()
    return hits, None


def _git_output(root: Path, *args: str) -> bytes:
    proc = subprocess.run(
        ["git", *args],
        cwd=root,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def discover_eligible_files(
    root: Path,
    base: str,
    *,
    max_modules: int = MAX_FASTLANE_MODULES,
) -> tuple[list[str], list[str], str | None]:
    """Return `(rel_paths, modules, reject_reason)` for `git diff BASE HEAD`."""
    try:
        raw = _git_output(root, "diff", "--name-status", "--no-renames", "-z", base, "HEAD", "--")
    except (OSError, subprocess.CalledProcessError) as exc:
        return [], [], f"git diff failed against {base!r}: {exc}"

    parts = [os.fsdecode(tok) for tok in raw.split(b"\0") if tok]
    if not parts:
        return [], [], "no changed files relative to base"
    if len(parts) % 2 != 0:
        return [], [], "unexpected git diff --name-status output"

    rel_paths: list[str] = []
    modules: list[str] = []
    for idx in range(0, len(parts), 2):
        status, rel = parts[idx], parts[idx + 1]
        if status != "M":
            return [], [], f"non-modification change {status} {rel!r} requires full build"
        if not rel.startswith("CslibFrontier/") or not rel.endswith(".lean"):
            return [], [], f"changed path outside CslibFrontier/**/*.lean ({rel!r}) requires full build"
        mod = rel.removesuffix(".lean").replace("/", ".")
        try:
            csu.validate_module_name(mod, strict=True)
        except csu.CertifierError as exc:
            return [], [], f"invalid module name for {rel!r}: {exc}"
        rel_paths.append(rel)
        modules.append(mod)

    if len(modules) > max_modules:
        return [], [], f"{len(modules)} changed modules exceed fast-lane cap ({max_modules})"
    return rel_paths, modules, None


def _base_oleans_present(lib_dir: Path, modules: Sequence[str]) -> str | None:
    """Verify every target module has an existing base `.olean` under `lib_dir`."""
    for mod in modules:
        olean = lib_dir / Path(*mod.split(".")).with_suffix(".olean")
        if not olean.is_file():
            return f"missing base .olean for {mod} at {olean}"
    return None


def _write_github_output(path: Path | None, values: dict[str, str]) -> None:
    if path is None:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        for key, val in values.items():
            clean = str(val).replace("\r", " ").replace("\n", " ")
            fh.write(f"{key}={clean}\n")


def _has_mathlib_package(root: Path) -> bool:
    if (root / ".lake/packages/mathlib").is_dir():
        return True
    manifest = root / "lake-manifest.json"
    if manifest.is_file():
        try:
            data = json.loads(manifest.read_text(encoding="utf-8"))
            return any(
                isinstance(pkg, dict) and pkg.get("name") == "mathlib"
                for pkg in data.get("packages", ())
            )
        except (OSError, ValueError):
            return False
    return False


def helper_build_targets(root: Path) -> list[str]:
    """Return CI helper executable targets present in `lakefile.toml` plus `@mathlib/lint-style`."""
    targets: list[str] = []
    lakefile = root / "lakefile.toml"
    if lakefile.is_file():
        try:
            cfg = tomllib.loads(lakefile.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            cfg = {}
        exes = {
            exe.get("name")
            for exe in cfg.get("lean_exe", [])
            if isinstance(exe, dict) and isinstance(exe.get("name"), str)
        }
        for name in HELPER_EXES:
            if name in exes:
                targets.append(f"@/{name}")
    if _has_mathlib_package(root):
        targets.append(HELPER_MATHLIB_TARGET)
    return targets


def _find_axiom_set_changes(before: csu.Snapshot, after: csu.Snapshot) -> list[str]:
    """Return human-readable diffs for any shared public decl whose axiom set expanded or shrank."""
    before_ax = {(d.module, d.name): d.axioms for d in before.declarations}
    after_ax = {(d.module, d.name): d.axioms for d in after.declarations}
    diffs: list[str] = []
    for key in sorted(before_ax.keys() & after_ax.keys()):
        if before_ax[key] != after_ax[key]:
            mod, name = key
            diffs.append(f"{mod}.{name}: {list(before_ax[key])} -> {list(after_ax[key])}")
    return diffs


def render_attestation_markdown(report: dict, modules: Sequence[str]) -> str:
    """Render a concise machine-verified Signature-Lock Attestation for reviewers."""
    counts = report.get("counts") or {}
    decl_count = int(counts.get("after", 0))
    unchanged_count = int(counts.get("unchanged", 0))
    lines = [
        "### Signature-Lock Attestation (`SigSnapshot` CI Refactor Fast-Lane)",
        "",
        f"**Status:** **CERTIFIED** (`0` public signature, exposed body, export alias, "
        f"module-attribute, or axiom deltas across **{len(modules)}** module(s), "
        f"**{unchanged_count}/{decl_count}** unchanged public declaration(s); exact axiom match).",
        "",
        "- **Syntactic & `import all` pre-build gate:** verified modified-only "
        "`CslibFrontier/**/*.lean` diff with zero `import all` importers, confined to existing "
        "`theorem`/`lemma` proof bodies (exact header/attribute/binder preservation) and "
        "attribute-free `private theorem`/`private lemma` helpers with zero "
        "import/syntax/def/attribute/grind_pattern/simproc/run_cmd/axiom/sorry changes in base "
        "or head.",
        "- **Kernel post-build gate:** `scripts/check_sig_unchanged.py` certified bit-identical "
        "canonical kernel types, exposed body hashes, visibility/reducibility/instance/structure "
        "metadata, exports, and exact transitive standard axiom sets (no expansion or reduction).",
        "- **CI scope:** PR build skipped redundant downstream client recompilation (and runs "
        "`parallel_defs.py --theorems` whenever private helpers were added/modified/moved); "
        "`merge_group` still runs the full `lake build --wfail --iofail --fail-fast` validation "
        "before landing.",
        "",
        "Certified modules:",
    ]
    for mod in modules[:20]:
        lines.append(f"- `{mod}`")
    if len(modules) > 20:
        lines.append(f"- … (+{len(modules) - 20} more)")
    lines.append("")
    return "\n".join(lines)


def cmd_prepare(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir if args.lib_dir is not None else root / ".lake/build/lib/lean").resolve()

    def _reject(reason: str) -> int:
        print(f"SigSnapshot fast-lane skipped (full build will run): {reason}", flush=True)
        _write_github_output(
            args.github_output,
            {"eligible": "false", "has_private_changes": "false", "reason": reason},
        )
        return 0

    rel_paths, modules, reason = discover_eligible_files(
        root, args.base, max_modules=args.max_modules
    )
    if reason is not None:
        return _reject(reason)

    # Check for any `import all` client before certifying a partial build.
    import_all_hits, scan_err = find_import_all_clients(root, modules)
    if scan_err is not None:
        return _reject(scan_err)
    if import_all_hits:
        sample = ", ".join(f"{src} -> {mod}" for src, mod in import_all_hits[:3])
        return _reject(
            f"changed module(s) imported via 'import all' ({len(import_all_hits)} edge(s): {sample})"
        )

    any_private_add_or_mod = False
    for rel in rel_paths:
        try:
            before_bytes = _git_output(root, "show", f"{args.base}:{rel}")
            head_bytes = _git_output(root, "show", f"HEAD:{rel}")
            work_bytes = (root / rel).read_bytes()
        except (OSError, subprocess.CalledProcessError) as exc:
            return _reject(f"cannot read base/head source for {rel}: {exc}")
        if work_bytes != head_bytes:
            return _reject(f"uncommitted working-tree edits in {rel} diverge from HEAD")
        before_text = before_bytes.decode("utf-8", errors="replace")
        after_text = head_bytes.decode("utf-8", errors="replace")
        ok, detail, has_priv = audit_lean_source_change_details(before_text, after_text, rel)
        if not ok:
            return _reject(detail)
        if has_priv:
            any_private_add_or_mod = True

    missing_err = _base_oleans_present(lib_dir, modules)
    if missing_err is not None:
        return _reject(missing_err)

    snap_cmd = [
        sys.executable, "-B", str(root / "scripts/check_sig_unchanged.py"),
        "--root", str(root),
        "--snapshot-out", str(args.snapshot_out),
        "--lib-dir", str(lib_dir),
        "--no-build-check",
        "--modules", *modules,
    ]
    if args.no_lake:
        snap_cmd.append("--no-lake")
    try:
        proc = subprocess.run(snap_cmd, cwd=root, capture_output=True, text=True)
    except OSError as exc:
        return _reject(f"base SigSnapshot invocation failed: {exc}")
    if proc.returncode != 0:
        err = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
        return _reject(f"base SigSnapshot capture failed: {err[0]}")

    try:
        args.modules_file.parent.mkdir(parents=True, exist_ok=True)
        args.modules_file.write_text("\n".join(modules) + "\n", encoding="utf-8")
    except OSError as exc:
        return _reject(f"cannot write modules file {args.modules_file}: {exc}")
    print(
        f"SigSnapshot fast-lane eligible: {len(modules)} module(s) snapshotted to {args.snapshot_out}",
        flush=True,
    )
    _write_github_output(
        args.github_output,
        {
            "eligible": "true",
            "module_count": str(len(modules)),
            "has_private_changes": "true" if any_private_add_or_mod else "false",
        },
    )
    return 0


def _read_modules_file(path: Path) -> list[str]:
    mods = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    return [csu.validate_module_name(m, strict=True) for m in mods]


def cmd_build(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    modules = _read_modules_file(args.modules_file)
    if not modules:
        print("SigSnapshot fast-lane build: empty modules file", file=sys.stderr)
        return 2
    targets = [*modules, *helper_build_targets(root)]
    cmd = ["lake", "build", "--wfail", "--iofail", *targets]
    print(f"SigSnapshot fast-lane build: {' '.join(cmd)}", flush=True)
    return subprocess.run(cmd, cwd=root).returncode


def cmd_certify(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir if args.lib_dir is not None else root / ".lake/build/lib/lean").resolve()

    def _fallback(reason: str) -> int:
        print(
            f"SigSnapshot fast-lane fell back to full lake build: {reason}",
            flush=True,
        )
        _write_github_output(args.github_output, {"certified": "false", "reason": reason})
        return 0

    try:
        modules = _read_modules_file(args.modules_file)
    except (OSError, csu.CertifierError) as exc:
        return _fallback(f"invalid modules file: {exc}")
    if not modules or not args.before_snapshot.is_file():
        return _fallback("missing modules list or pre-build snapshot")

    try:
        before_snap = csu.load_snapshot_file(args.before_snapshot)
    except (OSError, csu.CertifierError, ValueError) as exc:
        return _fallback(f"cannot load pre-build snapshot: {exc}")

    with tempfile.TemporaryDirectory(prefix="sig-fastlane-after-") as tmpdir:
        after_snap_path = Path(tmpdir) / "sig-after.json"
        snap_cmd = [
            sys.executable, "-B", str(root / "scripts/check_sig_unchanged.py"),
            "--root", str(root),
            "--snapshot-out", str(after_snap_path),
            "--lib-dir", str(lib_dir),
            "--no-build-check",
            "--modules", *modules,
        ]
        if args.no_lake:
            snap_cmd.append("--no-lake")
        try:
            proc = subprocess.run(snap_cmd, cwd=root, capture_output=True, text=True)
        except OSError as exc:
            return _fallback(f"post-build SigSnapshot invocation failed: {exc}")
        if proc.returncode != 0:
            tail = (proc.stderr or proc.stdout).strip().splitlines()[-1:] or [f"exit {proc.returncode}"]
            return _fallback(f"post-build SigSnapshot capture failed: {tail[0]}")
        try:
            after_snap = csu.load_snapshot_file(after_snap_path)
            report = csu.compare_snapshots(
                before_snap,
                after_snap,
                strict_axioms=True,
                build_check="skipped (--no-build-check)",
            )
        except (OSError, csu.CertifierError, ValueError) as exc:
            return _fallback(f"SigSnapshot comparison failed: {exc}")

    report_dict = report.to_dict()
    if not report.certified:
        counts = report_dict.get("counts") or {}
        nonzero = [
            f"{k}={v}"
            for k, v in counts.items()
            if k not in ("before", "after", "unchanged", "added_allowed",
                         "added_exports_allowed", "added_module_attrs_allowed")
            and isinstance(v, int) and v > 0
        ]
        detail = ", ".join(nonzero) if nonzero else "public surface changed"
        return _fallback(f"SigSnapshot did not certify unchanged public surface: {detail}")

    # Exact axiom-set check: reject axiom reduction too so exact `#guard_msgs in #print axioms`
    # tests in `CslibFrontierTests/` are never bypassed on PR CI and surprised in `merge_group`.
    axiom_diffs = _find_axiom_set_changes(before_snap, after_snap)
    if axiom_diffs:
        return _fallback(
            f"exact axiom set changed ({len(axiom_diffs)} decl(s): {'; '.join(axiom_diffs[:3])})"
        )

    attestation = render_attestation_markdown(report_dict, modules)
    try:
        if args.summary_file is not None:
            args.summary_file.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_file.open("a", encoding="utf-8") as fh:
                fh.write(attestation + "\n")
        step_summary = args.step_summary
        if step_summary is None and os.environ.get("GITHUB_STEP_SUMMARY"):
            step_summary = Path(os.environ["GITHUB_STEP_SUMMARY"])
        if step_summary is not None:
            step_summary.parent.mkdir(parents=True, exist_ok=True)
            with step_summary.open("a", encoding="utf-8") as fh:
                fh.write(attestation + "\n")
    except OSError as exc:
        return _fallback(f"cannot write attestation summary: {exc}")

    print(attestation, flush=True)
    _write_github_output(args.github_output, {"certified": "true"})
    return 0


def cmd_lint(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    modules = _read_modules_file(args.modules_file)
    if not modules:
        return 0
    plan = quick_check.Plan(
        base="HEAD",
        targets=modules,
        checks=[],
        lint={mod: [mod] for mod in modules},
    )
    return quick_check.run_lint(root, plan)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_prep = sub.add_parser("prepare", help="check eligibility and snapshot base .olean signatures")
    p_prep.add_argument("--root", type=Path, default=ROOT)
    p_prep.add_argument("--base", required=True)
    p_prep.add_argument("--lib-dir", type=Path, default=None)
    p_prep.add_argument("--snapshot-out", type=Path, required=True)
    p_prep.add_argument("--modules-file", type=Path, required=True)
    p_prep.add_argument("--github-output", type=Path, default=None)
    p_prep.add_argument("--max-modules", type=int, default=MAX_FASTLANE_MODULES)
    p_prep.add_argument("--no-lake", action="store_true")
    p_prep.set_defaults(func=cmd_prepare)

    p_build = sub.add_parser("build", help="compile only the changed modules and lightweight CI tools")
    p_build.add_argument("--root", type=Path, default=ROOT)
    p_build.add_argument("--modules-file", type=Path, required=True)
    p_build.set_defaults(func=cmd_build)

    p_cert = sub.add_parser("certify", help="certify rebuilt .oleans against pre-build snapshot")
    p_cert.add_argument("--root", type=Path, default=ROOT)
    p_cert.add_argument("--before-snapshot", type=Path, required=True)
    p_cert.add_argument("--modules-file", type=Path, required=True)
    p_cert.add_argument("--lib-dir", type=Path, default=None)
    p_cert.add_argument("--summary-file", type=Path, default=None)
    p_cert.add_argument("--step-summary", type=Path, default=None)
    p_cert.add_argument("--github-output", type=Path, default=None)
    p_cert.add_argument("--no-lake", action="store_true")
    p_cert.set_defaults(func=cmd_certify)

    p_lint = sub.add_parser("lint", help="run Batteries runLinter directly over certified modules")
    p_lint.add_argument("--root", type=Path, default=ROOT)
    p_lint.add_argument("--modules-file", type=Path, required=True)
    p_lint.set_defaults(func=cmd_lint)

    return ap


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
