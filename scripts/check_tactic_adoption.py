#!/usr/bin/env python3
"""Advisory check for pre-landing tactic adoption and proof-hygiene anti-patterns.

Usage: python3 scripts/check_tactic_adoption.py [--base REF] [--ref REV] [--github] [--limit N]
       python3 scripts/check_tactic_adoption.py [--all | --report] [--ref REV] [--limit N]

Scans added or modified lines in `CslibFrontier/` (or the whole library with `--all` / `--report`)
using pure Python without invoking Lean. Comments and string literals are masked via
`proof_lengths.masks`, except for the docstring-prose check (`noncomputable-runtime-prose`).

Detected rules:
1.  `polytime-bypass`: >= 3 `ComputableInPolyTime.{comp,prod,fst,snd}` calls added in one file
    that does not import `CslibFrontier.Tactic.PolyTime` or `CslibFrontier.Tactic.RealizePPT`.
2.  `cast-linarith-bypass`: `exact_mod_cast` followed within 3 lines by `(n)linarith`, or
    `push_cast` immediately before `(n)linarith`.
3.  `pmf-bypass`: `PMF.bind_comm` paired with `congrArg (PMF.bind`, or `simp only` containing both
    `PMF.bind_bind` and `PMF.bind_map`.
4.  `finset-card-bypass`: >= 3 `Finset.card_*` uses in one proof closed by `omega`.
5.  `eqvgen-induction`: `induction ... with` block with `| rel`, `| refl`, `| symm`, `| trans`.
6.  `function-extend-handroll`: `if h : ∃ ..., ... = ... then ... h.choose`.
7.  `simplex-compact-handroll`: `isCompact_univ_pi` + `isCompact_Icc` + `of_isClosed_subset` in
    the same proof.
8.  `tactic-mode-def`: newly added `def ... := by` (excluding `instance`/`theorem`/`lemma`/`abbrev`).
9.  `added-import-all`: newly added `(public )?(meta )?import all <Mod>` in `CslibFrontier/`.
10. `noncomputable-runtime-prose`: newly added `noncomputable def` whose immediately preceding
    `/-- ... -/` docstring claims polynomial/running time without mentioning `query`/`oracle`/`step`.
11. `weakened-order-endpoint`: proof containing `have ... : (AntitoneOn|StrictAntiOn|MonotoneOn|StrictMonoOn)`
    whose theorem conclusion is a pointwise inequality (`≤`/`<`/`≥`/`>`) rather than the predicate.
12. `foundations-mono-type`: public declaration header in `CslibFrontier/Foundations/` with bare
    `(X : Type)` or `{X : Type}` instead of `Type*`.

Advisory only: always exits 0. With `--github`, writes the Markdown summary to
`$GITHUB_STEP_SUMMARY` and emits up to `--limit` `::notice` annotations.
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from proof_lengths import (  # noqa: E402
    DECL,
    MODIFIERS,
    command_starts,
    escape_github,
    masks,
    signature_end,
)

TITLE = "Tactic adoption and hygiene notice"
DEFAULT_LIMIT = 20

# --- Regexes ------------------------------------------------------------------------------------

_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
_DIFF_FILE_RE = re.compile(r"^diff --git a/(.+) b/(.+)$")

_POLYTIME_CALL_RE = re.compile(r"\bComputableInPolyTime\.(?:comp|prod|fst|snd)\b")
_POLYTIME_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?"
    r"CslibFrontier\.Tactic\.(?:PolyTime|RealizePPT)\b",
    re.M,
)

_EXACT_MOD_CAST_RE = re.compile(r"(?<![A-Za-z0-9_'])exact_mod_cast(?![A-Za-z0-9_'])")
_PUSH_CAST_RE = re.compile(r"(?<![A-Za-z0-9_'])push_cast(?![A-Za-z0-9_'])")
_LINARITH_RE = re.compile(r"(?<![A-Za-z0-9_'])(n?linarith)(?![A-Za-z0-9_'])")

_PMF_BIND_COMM_RE = re.compile(r"\bPMF\.bind_comm\b")
_PMF_CONGR_BIND_RE = re.compile(r"\bcongrArg\s*\(\s*PMF\.bind\b")
_SIMP_ONLY_RE = re.compile(r"(?<![A-Za-z0-9_'])simp\s+only\s*\[")
_PMF_BIND_BIND_RE = re.compile(r"\bPMF\.bind_bind\b")
_PMF_BIND_MAP_RE = re.compile(r"\bPMF\.bind_map\b")

_FINSET_CARD_RE = re.compile(r"\bFinset\.card_[A-Za-z0-9_']+")
_OMEGA_RE = re.compile(r"(?<![A-Za-z0-9_'])omega(?![A-Za-z0-9_'])")

_INDUCTION_RE = re.compile(r"(?<![A-Za-z0-9_'])induction(?![A-Za-z0-9_'])")
_WITH_RE = re.compile(r"(?<![A-Za-z0-9_'])with(?![A-Za-z0-9_'])")
_EQVGEN_BRANCHES = (
    re.compile(r"\|\s*rel(?![A-Za-z0-9_'])"),
    re.compile(r"\|\s*refl(?![A-Za-z0-9_'])"),
    re.compile(r"\|\s*symm(?![A-Za-z0-9_'])"),
    re.compile(r"\|\s*trans(?![A-Za-z0-9_'])"),
)

_FUNCTION_EXTEND_RE = re.compile(
    r"(?<![A-Za-z0-9_'])if\s+([A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)\s*:\s*∃(?![A-Za-z0-9_'])"
    r"(?:(?!\bthen\b|\bif\b)[\s\S]){0,240}?"
    r"(?<![:!<>≤≥=])=(?![=>])"
    r"(?:(?!\bthen\b|\bif\b)[\s\S]){0,240}?"
    r"\bthen\b"
    r"[\s\S]{0,240}?"
    r"(?:\b\1\.choose\b|\bClassical\.choose\s+\1\b)"
)

_ISCOMPACT_UNIV_PI_RE = re.compile(r"\bisCompact_univ_pi\b")
_ISCOMPACT_ICC_RE = re.compile(r"\bisCompact_Icc\b")
_OF_ISCLOSED_SUBSET_RE = re.compile(r"\bof_isClosed_subset\b")

_DEF_HEADER_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")def\s+((?:(?!\.\{)\S)+)",
    re.M,
)
_BY_PREFIX_RE = re.compile(r"^\s*by(?![A-Za-z0-9_'])")

_IMPORT_ALL_RE = re.compile(
    r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+all\s+([A-Za-z0-9_.]+)",
    re.M,
)

_RUNTIME_PROSE_RE = re.compile(
    r"\b(?:polynomial[\s-]+time|strongly[\s-]+polynomial|running[\s-]+time)\b",
    re.I,
)
_MODEL_QUALIFIER_RE = re.compile(r"\b(?:quer(?:y|ies)|oracles?|steps?)\b", re.I)

_ORDER_HAVE_RE = re.compile(
    r"(?<![A-Za-z0-9_'])haveI?(?![A-Za-z0-9_'])[^:=;\n]{0,80}:\s*"
    r"(AntitoneOn|StrictAntiOn|MonotoneOn|StrictMonoOn)(?![A-Za-z0-9_'])"
)
_ORDER_PRED_RE = re.compile(
    r"\b(?:AntitoneOn|StrictAntiOn|MonotoneOn|StrictMonoOn|Antitone|StrictAnti|Monotone|StrictMono)\b"
)
_INEQ_OP_RE = re.compile(r"≤|≥|<=|>=|(?<![-=<≤≥])<(?![-=>;])|(?<![-=<≤≥])>(?![-=>])")

_PUB_DECL_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|opaque)\s+((?:(?!\.\{)\S)+)",
    re.M,
)
_SCOPE_PUBLIC_RE = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*(" + MODIFIERS + r")(namespace|section|mutual|end)\b(?:[ \t]+([^\s«]+))?",
    re.M,
)
_MODULE_HEADER_RE = re.compile(r"^[ \t]*module(?![A-Za-z0-9_'])", re.M)
_MONO_TYPE_BINDER_RE = re.compile(
    r"[({⦃]\s*[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*(?:\s+[A-Za-z_α-ωΑ-Ω][\w'α-ωΑ-Ω]*)*"
    r"\s*:\s*Type(?![A-Za-z0-9_'.*])\s*[)}⦄]"
)

_OPEN_BRACKETS = "([{⟨⦃"
_CLOSE_BRACKETS = ")]}⟩⦄"

_POLYTIME_EXEMPT_PREFIXES = (
    "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/",
    "CslibFrontier/Tactic/",
)
_PMF_EXEMPT_FILES = frozenset({
    "CslibFrontier/Languages/Probabilistic/Norm.lean",
    "CslibFrontier/Languages/Probabilistic/Norm/Init.lean",
    "CslibFrontier/Tactic/PMFSwap.lean",
})


# --- Data types & helpers -----------------------------------------------------------------------

@dataclass(frozen=True)
class Finding:
    rule: str
    path: str
    line: int
    message: str


def _line_starts(text: str) -> list[int]:
    return [0] + [m.end() for m in re.finditer("\n", text)]


def _line_of(starts: list[int], offset: int) -> int:
    return bisect.bisect_right(starts, offset)


def _line_in_ranges(line: int, ranges: list[tuple[int, int]] | None) -> bool:
    if ranges is None:
        return True
    return any(a <= line <= b for a, b in ranges)


def _span_in_ranges(start_line: int, end_line: int, ranges: list[tuple[int, int]] | None) -> bool:
    if ranges is None:
        return True
    return any(a <= end_line and start_line <= b for a, b in ranges)


def _public_sections(syntax: str) -> list[tuple[int, bool]]:
    """Return `(offset, in_public_section)` checkpoints across `syntax`."""
    checkpoints: list[tuple[int, bool]] = [(0, False)]
    # Stack entries: True for `public [meta] section`, False for other scopes.
    scopes: list[bool] = []
    for m in _SCOPE_PUBLIC_RE.finditer(syntax):
        mods, kind, name = m[1], m[2], m[3]
        components = name.split(".") if name else [""]
        if kind == "end":
            del scopes[max(0, len(scopes) - len(components)):]
        elif kind == "section":
            is_pub = bool(re.search(r"\bpublic\b", mods))
            scopes.append(is_pub)
        else:
            scopes.extend([False] * len(components))
        checkpoints.append((m.start(), any(scopes)))
    return checkpoints


def _is_public_decl(
    mods: str, offset: int, has_module: bool, pub_sections: list[tuple[int, bool]]
) -> bool:
    if re.search(r"\bprivate\b", mods):
        return False
    if re.search(r"\bpublic\b", mods):
        return True
    if not has_module:
        return True
    idx = bisect.bisect_right(pub_sections, offset, key=lambda item: item[0]) - 1
    return pub_sections[idx][1]


def _extract_preceding_docstring(text: str, gap_start: int, cmd_start: int) -> tuple[str, int, int] | None:
    """Return `(doc_text, doc_start, doc_end)` for the `/-- ... -/` immediately preceding
    `cmd_start` inside `text[gap_start:cmd_start]`, or `None` if absent."""
    segment = text[gap_start:cmd_start]
    i = 0
    n = len(segment)
    last_doc: tuple[int, int] | None = None
    last_non_ws_comment_end = 0
    while i < n:
        if segment[i].isspace():
            i += 1
            continue
        if segment.startswith("--", i):
            nl = segment.find("\n", i)
            i = n if nl < 0 else nl + 1
            continue
        if segment.startswith("/-", i):
            start = i
            is_doc = segment.startswith("/--", i) and not segment.startswith("/---", i)
            depth = 1
            i += 2
            while i < n and depth > 0:
                if segment.startswith("/-", i):
                    depth += 1
                    i += 2
                elif segment.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if is_doc:
                last_doc = (start, i)
            else:
                # A non-doc block comment (e.g. `/-! ... -/`) after a docstring breaks attachment.
                last_doc = None
            continue
        # Any other non-whitespace token invalidates an earlier docstring.
        last_doc = None
        last_non_ws_comment_end = i + 1
        i += 1
    if last_doc is None or last_doc[0] < last_non_ws_comment_end:
        return None
    s, e = gap_start + last_doc[0], gap_start + last_doc[1]
    return text[s:e], s, e


def _binder_prefix(decl_syntax: str, after_name: int) -> str:
    """Return the binder region of a declaration before its top-level `:`, `:=`, or `where`."""
    depth = 0
    i = after_name
    n = len(decl_syntax)
    while i < n:
        ch = decl_syntax[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
            i += 1
            continue
        if ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == ":":
                return decl_syntax[after_name:i]
            if decl_syntax.startswith("where", i) and (
                i == 0 or not (decl_syntax[i - 1].isalnum() or decl_syntax[i - 1] in "_'")
            ) and (
                i + 5 == n or not (decl_syntax[i + 5].isalnum() or decl_syntax[i + 5] in "_'")
            ):
                return decl_syntax[after_name:i]
        i += 1
    return decl_syntax[after_name:]


def _conclusion_after_colon(stmt_syntax: str) -> str | None:
    """Return the theorem conclusion after its first top-level `:` (not `:=`)."""
    depth = 0
    i = 0
    n = len(stmt_syntax)
    while i < n:
        ch = stmt_syntax[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if i + 1 < n and stmt_syntax[i + 1] == "=":
                return None
            return stmt_syntax[i + 1:]
        i += 1
    return None


def _has_depth0_inequality(expr: str) -> bool:
    """Whether `expr` is a pointwise inequality (`≤`, `<`, `≥`, `>`) conclusion at bracket depth 0."""
    # Mask bracketed subexpressions so inequalities inside hypotheses/binders `(a < b)` are ignored.
    chars = list(expr)
    depth = 0
    for idx, ch in enumerate(chars):
        if ch in _OPEN_BRACKETS:
            depth += 1
            chars[idx] = " "
        elif ch in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            chars[idx] = " "
        elif depth > 0:
            chars[idx] = " "
    top = "".join(chars)
    # Only inspect the final consequent after any top-level `→` or `->` arrows, and strip leading
    # universal quantifiers `∀ ...,` while excluding existential/compound conclusions (`∃`, `∧`,
    # `∨`, `↔`, `=`).
    consequent = re.split(r"→|->", top)[-1].strip()
    if re.search(r"∃|\bExists\b|∧|∨|↔|(?<![:!<>≤≥=])=(?![=>])", consequent):
        return False
    return bool(_INEQ_OP_RE.search(consequent))


def _matching_bracket(text: str, open_idx: int) -> int | None:
    """Index of the closing `]` matching `[` at `open_idx`, or `None`."""
    depth = 0
    for idx in range(open_idx, len(text)):
        ch = text[idx]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return idx
    return None


# --- Scanner ------------------------------------------------------------------------------------

def scan_file(
    rel_path: str,
    text: str,
    changed_ranges: list[tuple[int, int]] | None = None,
) -> list[Finding]:
    """Scan one Lean file under `CslibFrontier/` for tactic-adoption and hygiene anti-patterns."""
    try:
        code, syntax = masks(text)
    except ValueError:
        return []

    findings: list[Finding] = []
    starts = _line_starts(text)
    boundaries = command_starts(syntax) + [len(syntax)]
    cmd_spans = list(zip(boundaries, boundaries[1:]))

    # 1. polytime-bypass
    if not rel_path.startswith(_POLYTIME_EXEMPT_PREFIXES) and not _POLYTIME_IMPORT_RE.search(syntax):
        poly_lines = [
            _line_of(starts, m.start())
            for m in _POLYTIME_CALL_RE.finditer(syntax)
            if _line_in_ranges(_line_of(starts, m.start()), changed_ranges)
        ]
        if len(poly_lines) >= 3:
            findings.append(Finding(
                rule="polytime-bypass",
                path=rel_path,
                line=poly_lines[0],
                message=(
                    f"{len(poly_lines)} manual `ComputableInPolyTime.{{comp,prod,fst,snd}}` calls "
                    "added without importing `CslibFrontier.Tactic.PolyTime` or "
                    "`CslibFrontier.Tactic.RealizePPT`; consider `polytime` / `realize_ppt`."
                ),
            ))

    # 9. added-import-all
    for m in _IMPORT_ALL_RE.finditer(syntax):
        line_no = _line_of(starts, m.start())
        if _line_in_ranges(line_no, changed_ranges):
            mod = m.group(1)
            findings.append(Finding(
                rule="added-import-all",
                path=rel_path,
                line=line_no,
                message=(
                    f"`import all {mod}` widens Lake rebuilds and exempts `{mod}` from "
                    "`check_dead_code.py`'s orphaned-private check; can the needed lemmas be "
                    "made `public` instead?"
                ),
            ))

    # Per-command checks (2, 3, 4, 5, 6, 7, 8, 10, 11, 12)
    check_cast_linarith = rel_path != "CslibFrontier/Tactic/LinarithCast.lean"
    check_pmf = rel_path not in _PMF_EXEMPT_FILES
    check_finset_card = rel_path != "CslibFrontier/Tactic/FinsetCard.lean"
    check_simplex = rel_path != "CslibFrontier/Foundations/Topology/NonnegSumCompact.lean"
    check_mono_type = rel_path.startswith("CslibFrontier/Foundations/")
    has_module = bool(_MODULE_HEADER_RE.search(syntax)) if check_mono_type else False
    pub_sections = _public_sections(syntax) if check_mono_type else []

    for cmd_start, cmd_end in cmd_spans:
        cmd_syntax = syntax[cmd_start:cmd_end]
        cmd_first_line = _line_of(starts, cmd_start)
        cmd_last_line = _line_of(starts, max(cmd_start, cmd_end - 1))
        cmd_touched = _span_in_ranges(cmd_first_line, cmd_last_line, changed_ranges)

        if cmd_touched:
            # 2. cast-linarith-bypass
            if check_cast_linarith and (
                "exact_mod_cast" in cmd_syntax or "push_cast" in cmd_syntax
            ) and "linarith" in cmd_syntax:
                cmd_lines = cmd_syntax.split("\n")
                nonblank: list[tuple[int, str]] = [
                    (cmd_first_line + idx, ln)
                    for idx, ln in enumerate(cmd_lines)
                    if ln.strip()
                ]
                used_triggers: set[int] = set()
                # Check exact_mod_cast followed within 3 lines by (n)linarith, or push_cast
                # immediately before (n)linarith.
                for nb_idx, (ln_no, ln_text) in enumerate(nonblank):
                    lin_m = _LINARITH_RE.search(ln_text)
                    if not lin_m:
                        continue
                    tactic_used = lin_m.group(1)
                    suggestion = "cast_nlinarith" if tactic_used == "nlinarith" else "cast_linarith"
                    # Same-line `push_cast ... linarith` or `exact_mod_cast ... linarith`
                    before_lin = ln_text[:lin_m.start()]
                    if _PUSH_CAST_RE.search(before_lin) and _line_in_ranges(ln_no, changed_ranges):
                        findings.append(Finding(
                            rule="cast-linarith-bypass",
                            path=rel_path,
                            line=ln_no,
                            message=(
                                f"`push_cast` immediately before `{tactic_used}`; consider "
                                f"`{suggestion}` from `CslibFrontier.Tactic.LinarithCast`."
                            ),
                        ))
                        used_triggers.add(ln_no)
                        continue
                    if _EXACT_MOD_CAST_RE.search(before_lin) and _line_in_ranges(ln_no, changed_ranges):
                        findings.append(Finding(
                            rule="cast-linarith-bypass",
                            path=rel_path,
                            line=ln_no,
                            message=(
                                f"`exact_mod_cast` immediately before `{tactic_used}`; consider "
                                f"`{suggestion}` from `CslibFrontier.Tactic.LinarithCast`."
                            ),
                        ))
                        used_triggers.add(ln_no)
                        continue
                    # Immediately preceding non-blank line has `push_cast` (not already paired)
                    if nb_idx > 0:
                        prev_no, prev_text = nonblank[nb_idx - 1]
                        if (
                            prev_no not in used_triggers
                            and _PUSH_CAST_RE.search(prev_text)
                            and not _LINARITH_RE.search(prev_text)
                            and (
                                _line_in_ranges(prev_no, changed_ranges)
                                or _line_in_ranges(ln_no, changed_ranges)
                            )
                        ):
                            findings.append(Finding(
                                rule="cast-linarith-bypass",
                                path=rel_path,
                                line=prev_no,
                                message=(
                                    f"`push_cast` immediately before `{tactic_used}` (line {ln_no}); "
                                    f"consider `{suggestion}` from `CslibFrontier.Tactic.LinarithCast`."
                                ),
                            ))
                            used_triggers.add(prev_no)
                            continue
                    # Any earlier line within 3 physical lines has `exact_mod_cast` (not already paired)
                    for back_no, back_text in reversed(nonblank[:nb_idx]):
                        if ln_no - back_no > 3:
                            break
                        if (
                            back_no not in used_triggers
                            and _EXACT_MOD_CAST_RE.search(back_text)
                            and (
                                _line_in_ranges(back_no, changed_ranges)
                                or _line_in_ranges(ln_no, changed_ranges)
                            )
                        ):
                            findings.append(Finding(
                                rule="cast-linarith-bypass",
                                path=rel_path,
                                line=back_no,
                                message=(
                                    f"`exact_mod_cast` followed within {ln_no - back_no} line(s) by "
                                    f"`{tactic_used}` (line {ln_no}); consider `{suggestion}` from "
                                    "`CslibFrontier.Tactic.LinarithCast`."
                                ),
                            ))
                            used_triggers.add(back_no)
                            break

            # 3. pmf-bypass
            if check_pmf and "PMF.bind" in cmd_syntax:
                comm_matches = list(_PMF_BIND_COMM_RE.finditer(cmd_syntax))
                congr_matches = list(_PMF_CONGR_BIND_RE.finditer(cmd_syntax))
                if comm_matches and congr_matches:
                    hit_lines = [
                        _line_of(starts, cmd_start + m.start())
                        for m in comm_matches + congr_matches
                    ]
                    if any(_line_in_ranges(ln, changed_ranges) for ln in hit_lines):
                        findings.append(Finding(
                            rule="pmf-bypass",
                            path=rel_path,
                            line=min(hit_lines),
                            message=(
                                "`PMF.bind_comm` paired with `congrArg (PMF.bind ...)` in one proof; "
                                "consider `pmf_swap` from `CslibFrontier.Tactic.PMFSwap`."
                            ),
                        ))
                for sm in _SIMP_ONLY_RE.finditer(cmd_syntax):
                    close_idx = _matching_bracket(cmd_syntax, sm.end() - 1)
                    if close_idx is None:
                        continue
                    inside = cmd_syntax[sm.end():close_idx]
                    if _PMF_BIND_BIND_RE.search(inside) and _PMF_BIND_MAP_RE.search(inside):
                        s_line = _line_of(starts, cmd_start + sm.start())
                        e_line = _line_of(starts, cmd_start + close_idx)
                        if _span_in_ranges(s_line, e_line, changed_ranges):
                            findings.append(Finding(
                                rule="pmf-bypass",
                                path=rel_path,
                                line=s_line,
                                message=(
                                    "`simp only` rewrites with both `PMF.bind_bind` and "
                                    "`PMF.bind_map`; consider `simp only [pmf_norm]` from "
                                    "`CslibFrontier.Languages.Probabilistic.Norm`."
                                ),
                            ))

            # 5. eqvgen-induction
            if "induction" in cmd_syntax and "trans" in cmd_syntax:
                ind_starts = [m.start() for m in _INDUCTION_RE.finditer(cmd_syntax)]
                for idx, i_pos in enumerate(ind_starts):
                    next_pos = ind_starts[idx + 1] if idx + 1 < len(ind_starts) else len(cmd_syntax)
                    seg = cmd_syntax[i_pos:next_pos]
                    wm = _WITH_RE.search(seg)
                    if not wm:
                        continue
                    after_with = seg[wm.end():]
                    branch_hits = [pat.search(after_with) for pat in _EQVGEN_BRANCHES]
                    if all(branch_hits):
                        ind_line = _line_of(starts, cmd_start + i_pos)
                        last_branch_end = max(m.end() for m in branch_hits if m is not None)
                        end_line = _line_of(starts, cmd_start + i_pos + wm.end() + last_branch_end)
                        if _span_in_ranges(ind_line, end_line, changed_ranges):
                            findings.append(Finding(
                                rule="eqvgen-induction",
                                path=rel_path,
                                line=ind_line,
                                message=(
                                    "`induction ... with` handles `| rel`, `| refl`, `| symm`, "
                                    "`| trans`; consider Mathlib's `Relation.eqvGen_le`, "
                                    "`Equivalence.eqvGen_iff`, or `Quot.eqvGen_sound`."
                                ),
                            ))

            # 6. function-extend-handroll
            if "∃" in cmd_syntax and "choose" in cmd_syntax:
                for fm in _FUNCTION_EXTEND_RE.finditer(cmd_syntax):
                    s_line = _line_of(starts, cmd_start + fm.start())
                    e_line = _line_of(starts, cmd_start + fm.end())
                    if _span_in_ranges(s_line, e_line, changed_ranges):
                        findings.append(Finding(
                            rule="function-extend-handroll",
                            path=rel_path,
                            line=s_line,
                            message=(
                                "Hand-rolled `if h : ∃ ..., ... = ... then ... h.choose`; "
                                "consider `Function.extend`."
                            ),
                        ))

            # 7. simplex-compact-handroll
            if check_simplex and "isCompact_univ_pi" in cmd_syntax:
                m1 = _ISCOMPACT_UNIV_PI_RE.search(cmd_syntax)
                m2 = _ISCOMPACT_ICC_RE.search(cmd_syntax)
                m3 = _OF_ISCLOSED_SUBSET_RE.search(cmd_syntax)
                if m1 and m2 and m3:
                    hit_lines = [
                        _line_of(starts, cmd_start + m.start()) for m in (m1, m2, m3)
                    ]
                    if any(_line_in_ranges(ln, changed_ranges) for ln in hit_lines):
                        findings.append(Finding(
                            rule="simplex-compact-handroll",
                            path=rel_path,
                            line=min(hit_lines),
                            message=(
                                "Manual `isCompact_univ_pi` + `isCompact_Icc` + `of_isClosed_subset` "
                                "compactness proof; consider "
                                "`CslibFrontier.Foundations.Topology.NonnegSumCompact` "
                                "(`isCompact_nonneg_sum_le` / `isCompact_nonneg_sum_eq_one`) or "
                                "`Convexity.StdSimplex`."
                            ),
                        ))

            # 4. finset-card-bypass & 11. weakened-order-endpoint (theorem/lemma bodies)
            decl_m = DECL.match(cmd_syntax)
            if decl_m:
                try:
                    stmt_end, body_off = signature_end(cmd_syntax)
                except ValueError:
                    stmt_end, body_off = None, None
                if stmt_end is not None and body_off is not None:
                    body_syntax = cmd_syntax[body_off:]
                    if check_finset_card and "Finset.card_" in body_syntax and "omega" in body_syntax:
                        card_hits = list(_FINSET_CARD_RE.finditer(body_syntax))
                        omega_hits = list(_OMEGA_RE.finditer(body_syntax))
                        if len(card_hits) >= 3 and omega_hits and any(
                            om.start() > card_hits[0].start() for om in omega_hits
                        ):
                            hit_lines = [
                                _line_of(starts, cmd_start + body_off + m.start())
                                for m in card_hits + omega_hits
                            ]
                            if any(_line_in_ranges(ln, changed_ranges) for ln in hit_lines):
                                findings.append(Finding(
                                    rule="finset-card-bypass",
                                    path=rel_path,
                                    line=_line_of(starts, cmd_start + body_off + card_hits[0].start()),
                                    message=(
                                        f"`{decl_m[2]}` uses {len(card_hits)} `Finset.card_*` "
                                        "lemmas with `omega`; consider `finset_card` from "
                                        "`CslibFrontier.Tactic.FinsetCard`."
                                    ),
                                ))

                    # 11. weakened-order-endpoint
                    order_hits = list(_ORDER_HAVE_RE.finditer(body_syntax))
                    if order_hits:
                        stmt_syntax = cmd_syntax[decl_m.end():stmt_end]
                        conclusion = _conclusion_after_colon(stmt_syntax)
                        if (
                            conclusion is not None
                            and not _ORDER_PRED_RE.search(conclusion)
                            and _has_depth0_inequality(conclusion)
                        ):
                            for om in order_hits:
                                h_line = _line_of(starts, cmd_start + body_off + om.start())
                                if _line_in_ranges(h_line, changed_ranges):
                                    pred = om.group(1)
                                    findings.append(Finding(
                                        rule="weakened-order-endpoint",
                                        path=rel_path,
                                        line=h_line,
                                        message=(
                                            f"`{decl_m[2]}` proves `have ... : {pred}` inside a "
                                            "theorem whose conclusion is a pointwise inequality; "
                                            f"consider stating `{pred}` directly as the endpoint."
                                        ),
                                    ))
                                    break

            # 8. tactic-mode-def & 10. noncomputable-runtime-prose
            def_m = _DEF_HEADER_RE.match(cmd_syntax)
            if def_m:
                mods, def_name = def_m[1], def_m[2]
                def_line = _line_of(starts, cmd_start + def_m.start(2))
                try:
                    sig_start, sig_end = signature_end(cmd_syntax)
                except ValueError:
                    sig_start, sig_end = None, None
                if sig_start is not None and sig_end is not None:
                    if cmd_syntax[sig_start:sig_end] == ":=" and _BY_PREFIX_RE.match(
                        cmd_syntax[sig_end:]
                    ):
                        assign_line = _line_of(starts, cmd_start + sig_start)
                        if _line_in_ranges(def_line, changed_ranges) or _line_in_ranges(
                            assign_line, changed_ranges
                        ):
                            findings.append(Finding(
                                rule="tactic-mode-def",
                                path=rel_path,
                                line=def_line,
                                message=(
                                    f"`def {def_name} ... := by` uses tactic mode; prefer a "
                                    "term-mode definition where possible (AGENTS.md, Proof hygiene)."
                                ),
                            ))

                if re.search(r"\bnoncomputable\b", mods):
                    gap_start = len(code[:cmd_start].rstrip())
                    doc = _extract_preceding_docstring(text, gap_start, cmd_start)
                    if doc is not None:
                        doc_text, doc_s, doc_e = doc
                        doc_s_line = _line_of(starts, doc_s)
                        doc_e_line = _line_of(starts, max(doc_s, doc_e - 1))
                        if (
                            _line_in_ranges(def_line, changed_ranges)
                            or _span_in_ranges(doc_s_line, doc_e_line, changed_ranges)
                        ):
                            prose_m = _RUNTIME_PROSE_RE.search(doc_text)
                            if prose_m and not _MODEL_QUALIFIER_RE.search(doc_text):
                                findings.append(Finding(
                                    rule="noncomputable-runtime-prose",
                                    path=rel_path,
                                    line=def_line,
                                    message=(
                                        f"`noncomputable def {def_name}` has a docstring claiming "
                                        f"`{prose_m.group(0)}` without qualifying a `query`, "
                                        "`oracle`, or `step` model; verify it does not overclaim "
                                        "running time."
                                    ),
                                ))

            # 12. foundations-mono-type
            if check_mono_type:
                pub_m = _PUB_DECL_RE.match(cmd_syntax)
                if pub_m:
                    mods, kind, decl_name = pub_m[1], pub_m[2], pub_m[3]
                    if _is_public_decl(mods, cmd_start, has_module, pub_sections):
                        binders = _binder_prefix(cmd_syntax, pub_m.end())
                        for tm in _MONO_TYPE_BINDER_RE.finditer(binders):
                            b_line = _line_of(starts, cmd_start + pub_m.end() + tm.start())
                            if _line_in_ranges(b_line, changed_ranges):
                                findings.append(Finding(
                                    rule="foundations-mono-type",
                                    path=rel_path,
                                    line=b_line,
                                    message=(
                                        f"Public `{kind} {decl_name}` in `Foundations/` binds "
                                        f"`{tm.group(0).strip()}` at universe `Type`; prefer "
                                        "`Type*` (or an explicit universe parameter)."
                                    ),
                                ))

    findings.sort(key=lambda f: (f.path, f.line, f.rule))
    return findings


# --- Git / source loading -----------------------------------------------------------------------

def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)


def _comparison_base(root: Path, base_ref: str, head_ref: str | None) -> str:
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{base_ref}^{{commit}}")
    if resolved.returncode:
        raise RuntimeError(f"cannot resolve comparison base {base_ref}: {resolved.stderr.strip()}")
    base_sha = resolved.stdout.strip()
    target = head_ref or "HEAD"
    mb = _git(root, "merge-base", base_sha, target)
    return mb.stdout.strip() or base_sha


def _parse_diff_added_ranges(diff_text: str) -> dict[str, list[tuple[int, int]]]:
    """Parse `git diff -U0` output into `{path: [(start, end), ...]}` of added/modified lines."""
    ranges_by_file: dict[str, list[tuple[int, int]]] = {}
    current: str | None = None
    for line in diff_text.splitlines():
        fm = _DIFF_FILE_RE.match(line)
        if fm:
            current = fm.group(2)
            continue
        if current is None:
            continue
        hm = _HUNK_RE.match(line)
        if hm:
            start = int(hm.group(1))
            count = 1 if hm.group(2) is None else int(hm.group(2))
            if count > 0:
                ranges_by_file.setdefault(current, []).append((start, start + count - 1))
    return ranges_by_file


def _batch_read_commit_files(root: Path, commit: str, paths: list[str]) -> dict[str, str]:
    """Read multiple files at `commit` in a single `git cat-file --batch` call."""
    if not paths:
        return {}
    stdin_bytes = "".join(f"{commit}:{p}\n" for p in paths).encode("utf-8")
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=root,
        input=stdin_bytes,
        capture_output=True,
        check=True,
    )
    out: dict[str, str] = {}
    buf = proc.stdout
    pos = 0
    for path in paths:
        nl = buf.index(b"\n", pos)
        header = buf[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        parts = header.split()
        if len(parts) >= 2 and parts[1] == "missing":
            continue
        size = int(parts[2])
        content = buf[pos:pos + size].decode("utf-8", errors="replace")
        pos += size + 1  # trailing newline after object payload
        out[path] = content
    return out


def load_targets(
    root: Path,
    *,
    base_ref: str,
    head_ref: str | None,
    scan_all: bool,
) -> list[tuple[str, str, list[tuple[int, int]] | None]]:
    """Return `[(rel_path, text, changed_ranges)]` for the files to scan."""
    if scan_all:
        if head_ref is not None:
            commit_proc = _git(root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}")
            if commit_proc.returncode:
                raise RuntimeError(f"cannot resolve ref {head_ref}: {commit_proc.stderr.strip()}")
            archive = subprocess.check_output(
                ["git", "archive", commit_proc.stdout.strip(), "--", "CslibFrontier"], cwd=root
            )
            items: list[tuple[str, str, list[tuple[int, int]] | None]] = []
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                for member in sorted(tar.getmembers(), key=lambda m: m.name):
                    if member.isfile() and member.name.endswith(".lean"):
                        extracted = tar.extractfile(member)
                        if extracted is not None:
                            items.append((member.name, extracted.read().decode("utf-8", errors="replace"), None))
            return items
        lib_dir = root / "CslibFrontier"
        if not lib_dir.is_dir():
            return []
        return [
            (str(p.relative_to(root).as_posix()), p.read_text(encoding="utf-8", errors="replace"), None)
            for p in sorted(lib_dir.rglob("*.lean"))
            if not p.is_symlink()
        ]

    head_commit: str | None = None
    if head_ref is not None:
        resolved_head = _git(root, "rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}")
        if resolved_head.returncode:
            raise RuntimeError(f"cannot resolve ref {head_ref}: {resolved_head.stderr.strip()}")
        head_commit = resolved_head.stdout.strip()
    base = _comparison_base(root, base_ref, head_commit)

    status_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base]
    if head_commit is not None:
        status_args.append(head_commit)
    status_args += ["--", "CslibFrontier/"]
    status_proc = _git(root, *status_args)
    if status_proc.returncode:
        raise RuntimeError(f"git diff --name-status failed: {status_proc.stderr.strip()}")
    tokens = [tok for tok in status_proc.stdout.split("\0") if tok]
    added_files: set[str] = set()
    modified_files: list[str] = []
    for st, path in zip(tokens[0::2], tokens[1::2]):
        if not (path.startswith("CslibFrontier/") and path.endswith(".lean")):
            continue
        if st == "A":
            added_files.add(path)
        elif st != "D":
            modified_files.append(path)

    # Include untracked `.lean` files when scanning the working tree.
    if head_commit is None:
        untracked = _git(root, "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier/")
        if untracked.returncode == 0:
            for path in untracked.stdout.split("\0"):
                if path.startswith("CslibFrontier/") and path.endswith(".lean"):
                    added_files.add(path)

    ranges_by_file: dict[str, list[tuple[int, int]]] = {}
    if modified_files:
        diff_args = ["diff", "--no-ext-diff", "--no-renames", "--no-color", "-U0", base]
        if head_commit is not None:
            diff_args.append(head_commit)
        diff_args += ["--", *modified_files]
        diff_proc = _git(root, *diff_args)
        if diff_proc.returncode:
            raise RuntimeError(f"git diff -U0 failed: {diff_proc.stderr.strip()}")
        ranges_by_file = _parse_diff_added_ranges(diff_proc.stdout)

    selected_paths = sorted(added_files | set(ranges_by_file))
    if not selected_paths:
        return []

    if head_commit is not None:
        contents = _batch_read_commit_files(root, head_commit, selected_paths)
    else:
        contents = {
            path: (root / path).read_text(encoding="utf-8", errors="replace")
            for path in selected_paths
            if (root / path).is_file()
        }

    targets: list[tuple[str, str, list[tuple[int, int]] | None]] = []
    for path in selected_paths:
        text = contents.get(path)
        if text is None:
            continue
        ranges = None if path in added_files else ranges_by_file.get(path, [])
        if ranges is not None and not ranges:
            continue
        targets.append((path, text, ranges))
    return targets


# --- Reporting ----------------------------------------------------------------------------------

def format_markdown(
    findings: list[Finding],
    files_scanned: int,
    limit: int,
    *,
    report_mode: bool = False,
) -> str:
    head = f"### {TITLE} (advisory)\n\n"
    if not findings:
        return head + f"No tactic-adoption or hygiene findings across {files_scanned} file(s) scanned.\n"

    counts = Counter(f.rule for f in findings)
    summary_parts = [f"`{rule}`: {n}" for rule, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
    shown = findings[:limit] if limit > 0 else []
    more = f" Showing first {limit}." if 0 < limit < len(findings) else ""
    lines = [
        head
        + f"{len(findings)} advisory finding(s) across {files_scanned} file(s) scanned"
        + f" ({', '.join(summary_parts)}).{more}\n"
    ]
    if report_mode:
        lines.append("| Rule | Count |")
        lines.append("|---|---|")
        for rule, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
            lines.append(f"| `{rule}` | {n} |")
        lines.append("")
    for f in shown:
        lines.append(f"- `{f.rule}` ({f.path}:{f.line}): {f.message}")
    return "\n".join(lines) + "\n"


def format_annotations(findings: list[Finding], limit: int) -> list[str]:
    if limit <= 0:
        return []
    return [
        f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
        f"title={escape_github(f'Tactic adoption ({f.rule})', prop=True)}::"
        f"{escape_github(f.message)}"
        for f in findings[:limit]
    ]


def _scan_target_worker(item: tuple[str, str, list[tuple[int, int]] | None]) -> list[Finding]:
    return scan_file(item[0], item[1], item[2])


def _scan_targets(
    targets: list[tuple[str, str, list[tuple[int, int]] | None]],
) -> list[Finding]:
    workers = min(8, max(1, os.cpu_count() or 1))
    if workers > 1 and len(targets) >= 256 and sys.platform.startswith("linux"):
        import multiprocessing
        try:
            ctx = multiprocessing.get_context("fork")
            findings: list[Finding] = []
            with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
                for chunk in pool.map(_scan_target_worker, targets, chunksize=32):
                    findings.extend(chunk)
            return findings
        except (OSError, PermissionError, RuntimeError):
            pass
    findings = []
    for rel_path, text, ranges in targets:
        findings.extend(scan_file(rel_path, text, ranges))
    return findings


def run(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    scan_all = args.all or args.report
    targets = load_targets(root, base_ref=args.base, head_ref=args.ref, scan_all=scan_all)
    if not targets:
        msg = f"### {TITLE} (advisory)\n\nNo `CslibFrontier/` file added or modified.\n"
        print(msg, end="")
        if args.github and os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(msg)
        return 0

    findings = _scan_targets(targets)

    report = format_markdown(findings, len(targets), args.limit, report_mode=args.report)
    print(report, end="")
    if args.github:
        for ann in format_annotations(findings, args.limit):
            print(ann)
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(report)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--base", default="origin/main",
        help="comparison ref; changes are taken from its merge base with HEAD/--ref (default origin/main)",
    )
    parser.add_argument(
        "--ref", default=None,
        help="inspect a committed revision instead of the working tree",
    )
    parser.add_argument(
        "--all", action="store_true",
        help="scan every Lean file under CslibFrontier/",
    )
    parser.add_argument(
        "--report", action="store_true",
        help="scan the whole library and include a per-rule summary table",
    )
    parser.add_argument(
        "--limit", type=int, default=DEFAULT_LIMIT,
        help=f"maximum findings listed and annotated (default {DEFAULT_LIMIT})",
    )
    parser.add_argument(
        "--github", action="store_true",
        help="write Markdown summary to $GITHUB_STEP_SUMMARY and emit ::notice annotations",
    )
    parser.add_argument(
        "--root", type=Path, default=ROOT,
        help="repository checkout to inspect (default: this repository)",
    )
    args = parser.parse_args(argv)
    try:
        return run(args)
    except (Exception, SystemExit) as error:  # advisory: never fail the caller
        if isinstance(error, SystemExit) and error.code == 0:
            return 0
        msg = f"### {TITLE} (advisory)\n\n{TITLE} skipped: the tool failed ({error}).\n"
        print(msg, end="")
        if args.github and os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(msg)
        return 0


if __name__ == "__main__":
    sys.exit(main())
