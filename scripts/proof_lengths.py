#!/usr/bin/env python3
"""Count handwritten theorem/lemma body lines in the library's Lean sources.

Usage: python3 scripts/proof_lengths.py [--ref REV] [--path PATH ...] [--json OUTPUT] [--top N]
       python3 scripts/proof_lengths.py --base REF [--ref REV] [--warn-over N] [--limit N] [--github]
       python3 scripts/proof_lengths.py --file-totals REF [--ref REV] [--path PATH ...] [--top N]

With `--base`, it lists only the proofs with more than `LONG_PROOF` lines that the change since
the merge base of REF adds, or lengthens by more than `LONG_GROWTH` lines; a proof moved or renamed
with the same body is not listed. Reviewers name these in the review record (policy/review.md,
"Review record"). Proofs over `--warn-over` (default `200`, `0` disables) that the change adds,
pushes over `--warn-over`, or lengthens by more than `LONG_GROWTH` lines are additionally
highlighted as compression-pass targets alongside per-file body-line deltas, and `--base` ignores
untracked working-tree files (`include_untracked=False`). The list is advisory: it always exits 0.
With `--github` it also writes the job summary and emits up to `--limit` (default `10`) `::warning`
annotations to stdout.

With `--path`, the scan is restricted to the named file(s) or directory prefix(es) under
`CslibFrontier/` (repeatable), skipping unrelated files for fast area triage. With `--file-totals`,
it reports before/after proof-body line totals per changed file (including untracked files in the
working tree) and the largest declaration-level deltas since the merge base of REF. A comparison
path must name a Lean file or directory on at least one side of the comparison.

This is a source-layout metric, not proof-term size or elaboration cost. Blank
lines, comments, statements, and the initial "by" are excluded. Term proofs are
included. Proofs inside definitions/instances and generated declarations are not.
The scanner relies on the project's unindented top-level command convention;
unrecognized theorem bodies cause an error rather than being silently omitted.

The command and statement scanner here is shared with the hygiene checks and other
source-reading tools.
"""

from __future__ import annotations

import argparse
import bisect
import io
import json
import math
import os
import re
import statistics
import subprocess
import tarfile
from collections import defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
LONG_PROOF = 60  # policy/review.md, "Review record", item 4
LONG_GROWTH = 10
COMPRESSION_PASS_PROOF = 200  # policy/workflow.md, "Authoring and compressing long proofs"
DEFAULT_WARNING_LIMIT = 10
FILE_SUMMARY_LIMIT = 15
LARGE_FILE_DELTA = 100
LONG_TACTIC_DEF = 30
# Lean.Parser.charLitFnAux/quotedCharCoreFn: one character, or a supported escape.
# Apostrophes inside identifiers are primes, not the start of character literals.
CHAR_LITERAL = re.compile(r"(?<![\w'!?])'(?:\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})|[^\\'])'")
MODIFIERS = r"(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*"
DECL = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*" + MODIFIERS + r"(theorem|lemma)\s+((?:(?!\.\{)\S)+)", re.M  # without `.{u}`
)
DEF_OR_INST = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)*" + MODIFIERS + r"(def|instance)\b", re.M
)
_PRIORITY_OPT = re.compile(r"^\s*\(\s*priority\s*:=[^)\n]*\)")
_DECL_IDENT = re.compile(r"^\s*((?:(?!\.\{)[^\s:({\[⦃]+))")
_TACTIC_BY_PREFIX = re.compile(r"^\s*by(?![\w'!?])")
_PRIVATE_MOD = re.compile(r"\bprivate\b")
COMMAND = re.compile(
    r"^(?:@\[|#|" + MODIFIERS
    + r"(?:theorem|lemma|def|abbrev|opaque|axiom|constant|instance|structure|class|inductive|"
    r"example|namespace|section|end|open|universe|variable|include|omit|attribute|set_option|"
    r"syntax|macro|macro_rules|elab|elab_rules|notation|infixl|infixr|infix|prefix|postfix|"
    r"initialize|builtin_initialize|mutual|export|alias|irreducible_def|add_decl_doc|run_cmd|"
    r"deriving\s+instance)\b)", re.M
)
# `open Foo in`, `set_option … in` and `#guard_msgs in` prefix the command that follows.
COMMAND_PREFIX = re.compile(r"(?<![\w'.!?])in\Z")
# Tokens that decide where a theorem statement ends: brackets, `:=`, binders in the statement
# that take their own `:=`, `match … with`/`fun` alternatives, a `where` body and equation clauses.
STATEMENT_TOKEN = re.compile(
    r"(?P<open>[([{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?P<assign>:=)|(?P<bar>\|(?![|>]))"
    r"|(?<![\w'.!?])(?:(?P<binder>let|letI|have|haveI)|(?P<alternatives>match|fun(?=\s*\|))"
    r"|(?P<where>where)|(?P<with>with))(?![\w'!?])"
)
# The commands that open or close a scope, with the scope's name.
SCOPE = re.compile(r"^(?:@\[[^\]\n]*\]\s*)*" + MODIFIERS
                   + r"(namespace|section|mutual|end)\b(?:[ \t]+([^\s«]+))?", re.M)
# `let x ← e` in `do` notation binds without a `:=` of its own.
DO_BIND = re.compile(r"[^=←\n]*←")
# The last character of a complete term, after which a line starting with `|` may begin
# equation clauses rather than continue the statement (as in `:\n    |x| ≤ 1`).
TERM_END = "_'!?)]}⟩⦄|⊤⊥∅"
# What decides whether such a line is an equation clause (see `_starts_equations`).
CLAUSE_TOKEN = re.compile(r"(?P<open>[([{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?P<arrow>=>)|(?P<assign>:=)")
GROUPS = [
    ("Circuits: frontier", "Computability/Circuit/Frontier/"),
    ("Circuits: Boolean", "Computability/Circuit/Boolean/"),
    ("Circuits: monotone", "Computability/Circuit/Monotone/"),
    ("Circuits: arithmetic", "Computability/Circuit/Arithmetic/"),
    ("Circuits: shared infrastructure", "Computability/Circuit/"),
    ("Machines: universal interpreter", "Computability/Machines/Turing/MultiTape/Universal/"),
    ("Machines: complexity calculus", "Computability/Machines/Turing/MultiTape/Complexity/"),
    ("Machines: other", "Computability/Machines/"),
    ("Cook-Levin", "Computability/Complexity/CookLevin/"),
    ("Complexity classes and reductions", "Computability/Complexity/"),
    ("PCP", "Computability/PCP/"),
    ("Logspace derandomization", "Computability/LogSpaceDerandomization/"),
    ("Decision trees", "Computability/DecisionTree/"),
    ("Communication complexity", "Computability/Communication/"),
    ("Distributed computing", "Computability/Distributed/"),
    ("Polynomial-time computability", "Computability/PolyTime/"),
    ("Word RAM", "Computability/WordRAM/"),
    ("Query complexity", "Computability/QueryComplexity/"),
    ("MCSP", "Computability/MCSP/"),
    ("Wang tiles", "Computability/WangTile/"),
    ("Probabilistic computability", "Computability/Probabilistic/"),
    ("Computability: other", "Computability/"),
    ("Boolean analysis", "Foundations/BooleanAnalysis/"),
    ("Expanders", "Foundations/Combinatorics/Expander/"),
    ("Linear algebra", "Foundations/LinearAlgebra/"),
    ("Combinatorics: other", "Foundations/Combinatorics/"),
    ("Shared data structures", "Foundations/Data/"),
    ("Probability foundations", "Foundations/Probability/"),
    ("Geometry foundations", "Foundations/Geometry/"),
    ("Analysis foundations", "Foundations/Analysis/"),
    ("Quantum foundations", "Foundations/Quantum/"),
    ("Algebra foundations", "Foundations/Algebra/"),
    ("Foundations: other", "Foundations/"),
    ("Probability constructions", "Probability/"),
    ("Propositional logic", "Logics/Propositional/"),
    ("First/second-order logic", "Logics/"),
    ("Algorithms: Word RAM", "Algorithms/WordRAM/"),
    ("Algorithms: Lean", "Algorithms/Lean/"),
    ("Algorithms: other", "Algorithms/"),
    ("Data structures: dictionaries", "DataStructure/Dictionary/"),
    ("Data structures: other", "DataStructure/"),
    ("Cryptography", "Crypto/"),
    ("Game theory", "GameTheory/"),
    ("Machine learning", "MachineLearning/"),
    ("Languages", "Languages/"),
    ("Privacy", "Privacy/"),
    ("Tactics", "Tactic/"),
]


NORMAL_SPECIAL = re.compile(r"--|/-|['\"]|(?<![\w'!?.])r#*\"")
COMMENT_SPECIAL = re.compile(r"/-|-/")
STRING_SPECIAL = re.compile(r'[\\"]')


def masks(text: str) -> tuple[str, str]:
    """Preserve offsets and newlines while masking nested comments, then string, raw-string
    and character literals."""
    code, syntax = list(text), list(text)
    size = len(text)

    def blank(target: list[str], start: int, end: int) -> None:
        for j in range(start, end):
            if text[j] != "\n":
                target[j] = " "

    depth, quoted, i = 0, False, 0
    while i < size:
        if depth:
            match = COMMENT_SPECIAL.search(text, i)
            if not match:
                break
            blank(code, i, match.end())
            blank(syntax, i, match.end())
            depth += 1 if match[0] == "/-" else -1
            i = match.end()
        elif quoted:
            match = STRING_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            blank(syntax, i, j)
            if text[j] == "\\" and j + 1 < size:
                blank(syntax, j, j + 2)  # Keeps the newline of a string gap.
                i = j + 2
            else:
                syntax[j], quoted, i = " ", text[j] != '"', j + 1
        else:
            match = NORMAL_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            if match[0] == "--":
                end = text.find("\n", j)
                end = size if end < 0 else end
                code[j:end] = syntax[j:end] = [" "] * (end - j)
                i = end
            elif match[0] == "/-":
                code[j:j + 2] = syntax[j:j + 2] = [" ", " "]
                depth, i = 1, j + 2
            elif match[0] == "'":
                literal = CHAR_LITERAL.match(text, j)
                if literal:
                    blank(syntax, j, literal.end())
                i = literal.end() if literal else j + 1
            elif match[0] != '"':
                # A raw string `r#"…"#` ends at the first quote followed by as many hashes.
                close = '"' + match[0][1:-1]
                end = text.find(close, match.end())
                if end < 0:
                    raise ValueError("Unterminated comment or string")
                blank(syntax, j, end + len(close))
                i = end + len(close)
            else:
                syntax[j], quoted, i = " ", True, j + 1
    if depth or quoted:
        raise ValueError("Unterminated comment or string")
    return "".join(code), "".join(syntax)


def command_starts(syntax: str) -> list[int]:
    """Return the offsets of the top-level commands in masked source (see `masks`).

    A command begins at column 0 with a `COMMAND` keyword or attribute. Its attribute and
    modifier prefixes, and `… in` prefix commands, belong to the command they precede. Blank
    lines are not boundaries, and masked docstrings and comments never contain one.
    """
    starts, header_end = [], -1
    for match in COMMAND.finditer(syntax):
        start = match.start()
        if start <= header_end:
            continue
        header_end = start
        while syntax.startswith("@[", header_end):
            depth, header_end = 1, header_end + 2
            while header_end < len(syntax) and depth:
                depth += (syntax[header_end] == "[") - (syntax[header_end] == "]")
                header_end += 1
            while header_end < len(syntax) and syntax[header_end].isspace():
                header_end += 1
        if not starts or not COMMAND_PREFIX.search(syntax[starts[-1]:start].rstrip()):
            starts.append(start)
    return starts


def _starts_equations(statement: str, bar: int) -> bool:
    """Whether a `|` begins equation clauses `| pattern => …` rather than continuing the
    statement, as the absolute value in `Eq\n    |x| |x| := rfl` does.

    The `|` must start its line after a complete term, and its first alternative must reach
    `=>` before any `:=` outside brackets. Mathlib's `|a|` allows no space after the opening
    bar, so a clause-like line whose `|` is not followed by a space is rejected as ambiguous.
    """
    line = statement.rfind("\n", 0, bar) + 1
    before = statement[:line].rstrip()
    if statement[line:bar].strip() or not before or not (
            before[-1].isalnum() or before[-1] in TERM_END):
        return False
    depth = 0
    for token in CLAUSE_TOKEN.finditer(statement, bar + 1):
        if token.lastgroup == "open":
            depth += 1
        elif token.lastgroup == "close":
            depth = max(0, depth - 1)
        elif depth:
            continue
        elif token.lastgroup == "assign":
            return False
        elif statement[bar + 1:bar + 2].isspace():
            return True
        else:
            raise ValueError("Ambiguous `|` starting a statement line: write an absolute value "
                             "inside parentheses, or an equation clause as `| pattern => …`")
    return False


def signature_end(statement: str) -> tuple[int, int]:
    """Return where a theorem's statement ends and its body begins, in masked source.

    The body begins at the first `:=` outside brackets that does not complete a `let`, `letI`,
    `have` or `haveI` in the statement; at a `where` structure-instance body; or at a line that
    begins equation clauses `| pattern => …`. A `let x ← e` in `do` notation has no `:=`, and
    a `|` after `match … with` or `fun` begins one of its alternatives; a `|` in the
    discriminants, as in `match a || b with`, does not. Later alternatives may not start left
    of the first one, so a line that starts with `|` further left closes that `match`, and once
    every `match` is closed it may begin the theorem's equation clauses, as after
    `… = match acc with | some x => … | none => …`.
    """
    # One entry per open `match`/`fun`, innermost last: "with" until a `match` reaches its
    # `with`, then `None` until its first alternative, then that alternative's column.
    depth, pending, columns = 0, 0, []
    for token in STATEMENT_TOKEN.finditer(statement):
        kind, start = token.lastgroup, token.start()
        if kind == "open":
            depth += 1
        elif kind == "close":
            depth = max(0, depth - 1)
        elif depth:
            continue
        elif kind == "binder":
            pending += not DO_BIND.match(statement, token.end())
        elif kind == "assign":
            if not pending:
                return start, token.end()
            pending -= 1
        elif kind == "alternatives":
            columns.append("with" if token[0] == "match" else None)
        elif kind == "with":
            if columns and columns[-1] == "with":
                columns[-1] = None
        elif kind == "where":
            return start, token.end()
        elif kind == "bar":
            if columns and columns[-1] == "with":
                continue
            line = statement.rfind("\n", 0, start) + 1
            column = start - line
            if columns and columns[-1] is None:
                columns[-1] = column
                continue
            if not statement[line:start].strip():
                while columns and isinstance(columns[-1], int) and column < columns[-1]:
                    columns.pop()
            if not (pending or columns) and _starts_equations(statement, start):
                return start, start
    raise ValueError("Theorem has neither a top-level := body nor equation clauses")


def scope_prefixes(syntax: str) -> list[tuple[int, str]]:
    """The namespace prefix (`A.B.` or empty) in force after each offset where it may change."""
    prefixes: list[tuple[int, str]] = [(0, "")]
    scopes: list[str] = []  # one entry per open scope: a namespace component, or "" for a section
    for match in SCOPE.finditer(syntax):
        components = match[2].split(".") if match[2] else [""]
        if match[1] == "end":
            del scopes[max(0, len(scopes) - len(components)):]
        elif match[1] == "namespace":
            scopes += components
        else:
            scopes += [""] * len(components)
        prefixes.append((match.start(), "".join(scope + "." for scope in scopes if scope)))
    return prefixes


def scan(text: str, path: str) -> list[dict]:
    return [row for row, _ in scan_bodies(text, path)]


def scan_bodies(text: str, path: str) -> list[tuple[dict, str]]:
    """Each proof's row and its body without comments, blank lines and indentation."""
    code, syntax = masks(text)
    boundaries = command_starts(syntax) + [len(syntax)]
    upstream = re.search(r"^-- upstream: (\S+)", text, re.M)
    status = upstream[1] if upstream else "unmarked"
    relative = path.removeprefix("CslibFrontier/")
    group = next((name for name, prefix in GROUPS if relative.startswith(prefix)), "Other library modules")
    prefixes = scope_prefixes(syntax)
    rows = []
    for match in DECL.finditer(syntax):
        start = match.start()
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            offset = start + signature_end(syntax[start:end])[1]
        except ValueError as error:
            raise ValueError(f"{match[2]}: {error}") from error
        body = re.sub(r"^\s*by\b", "", code[offset:end], count=1)
        body_lines = [line.strip() for line in body.splitlines() if line.strip()]
        prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
        name = match[2]
        rows.append(({
            "full_name": name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name,
            "file": path, "line": text.count("\n", 0, start) + 1,
            "name": name, "kind": match[1], "status": status, "group": group,
            "body_lines": len(body_lines),
            "statement_lines": text.count("\n", start, offset) + 1,
        }, "\n".join(body_lines)))
    return rows


def _proof_deltas(old: dict[str, str], new: dict[str, str]) -> list[tuple[dict, int | None]]:
    """Changed or added proofs (excluding verbatim moved/renamed bodies) with their old length."""
    def declarations(sources: dict[str, str]) -> dict[tuple[str, str], tuple[dict, str]]:
        return {(path, row["full_name"]): (row, body) for path, text in sources.items()
                for row, body in scan_bodies(text, path)}

    before, after = declarations(old), declarations(new)
    bodies = {body for _, body in before.values()}
    removed, added = defaultdict(list), defaultdict(list)
    for key, entry in before.items():
        if key not in after:
            removed[key[1]].append(entry)
    for key, entry in after.items():
        if key not in before:
            added[key[1]].append(entry)

    def old_length(key: tuple[str, str]) -> int | None:
        if key in before:
            return before[key][0]["body_lines"]
        moved = removed[key[1]]
        return moved[0][0]["body_lines"] if len(moved) == len(added[key[1]]) == 1 else None

    return [(row, old_length(key)) for key, (row, body) in after.items() if body not in bodies]


def _select_long_proofs(
    deltas: list[tuple[dict, int | None]],
    threshold: int,
    *,
    include_crossings: bool = False,
) -> list[dict]:
    found = [
        row for row, length in deltas
        if row["body_lines"] > threshold
        and (
            length is None
            or row["body_lines"] > length + LONG_GROWTH
            or (include_crossings and length <= threshold)
        )
    ]
    return sorted(found, key=lambda row: (-row["body_lines"], row["file"], row["line"]))


def long_proofs(old: dict[str, str], new: dict[str, str]) -> list[dict]:
    """The long proofs that a change of these sources (text by path) adds or lengthens.

    A proof's old length is that of the declaration with the same path and full name, or, when there
    is none, of the only declaration with that full name that the change takes from another path."""
    return _select_long_proofs(_proof_deltas(old, new), LONG_PROOF)


def escape_github(text: str, prop: bool = False) -> str:
    """Escape a GitHub workflow command's message, or a property value when `prop`."""
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return text.replace(":", "%3A").replace(",", "%2C") if prop else text


def scan_tactic_defs(text: str, path: str) -> list[tuple[dict, str]]:
    """Each `def` or `instance` with a `:= by` tactic body and its stripped body text."""
    try:
        code, syntax = masks(text)
    except ValueError:
        return []
    boundaries = command_starts(syntax) + [len(syntax)]
    prefixes = scope_prefixes(syntax)
    seen_names: dict[str, int] = defaultdict(int)
    rows: list[tuple[dict, str]] = []
    for match in DEF_OR_INST.finditer(syntax):
        start = match.start()
        kind = match[1]
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        cmd_syntax = syntax[start:end]
        try:
            sig_start, sig_end = signature_end(cmd_syntax)
        except ValueError:
            continue
        if cmd_syntax[sig_start:sig_end] != ":=":
            continue
        if not _TACTIC_BY_PREFIX.match(cmd_syntax[sig_end:]):
            continue
        after_kw = cmd_syntax[match.end() - start:sig_start]
        if kind == "instance":
            prio = _PRIORITY_OPT.match(after_kw)
            if prio:
                after_kw = after_kw[prio.end():]
        ident_m = _DECL_IDENT.match(after_kw)
        raw_name = ident_m[1] if ident_m and ident_m[1] not in ("where", ":=") else None
        prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
        if raw_name is not None:
            base_full = raw_name.removeprefix("_root_.") if raw_name.startswith("_root_.") else prefix + raw_name
            display_name = raw_name
        else:
            collapsed = " ".join(after_kw.split())
            if len(collapsed) > 48:
                collapsed = collapsed[:45].rstrip() + "..."
            display_name = f"(anonymous {kind} {collapsed})" if collapsed else f"(anonymous {kind})"
            base_full = prefix + display_name
        seen_names[base_full] += 1
        full_name = base_full if seen_names[base_full] == 1 else f"{base_full} #{seen_names[base_full]}"
        body = re.sub(r"^\s*by\b", "", code[start + sig_end:end], count=1)
        body_lines = [line.strip() for line in body.splitlines() if line.strip()]
        rows.append(({
            "full_name": full_name,
            "file": path,
            "line": text.count("\n", 0, start) + 1,
            "name": display_name,
            "kind": kind,
            "body_lines": len(body_lines),
        }, "\n".join(body_lines)))
    return rows


def _tactic_def_deltas(old: dict[str, str], new: dict[str, str]) -> list[tuple[dict, int | None]]:
    """Changed or added `def`/`instance` `:= by` bodies with their old body-line length."""
    def declarations(sources: dict[str, str]) -> dict[tuple[str, str], tuple[dict, str]]:
        return {(path, row["full_name"]): (row, body) for path, text in sources.items()
                for row, body in scan_tactic_defs(text, path)}

    before, after = declarations(old), declarations(new)
    bodies = {body for _, body in before.values()}
    removed, added = defaultdict(list), defaultdict(list)
    for key, entry in before.items():
        if key not in after:
            removed[key[1]].append(entry)
    for key, entry in after.items():
        if key not in before:
            added[key[1]].append(entry)

    def old_length(key: tuple[str, str]) -> int | None:
        if key in before:
            return before[key][0]["body_lines"]
        moved = removed[key[1]]
        return moved[0][0]["body_lines"] if len(moved) == len(added[key[1]]) == 1 else None

    return [(row, old_length(key)) for key, (row, body) in after.items() if body not in bodies]


def _private_theorem_names(text: str) -> set[str]:
    """Full names of all `private theorem`/`private lemma` declarations in `text`."""
    try:
        _, syntax = masks(text)
    except ValueError:
        return set()
    prefixes = scope_prefixes(syntax)
    names: set[str] = set()
    for match in DECL.finditer(syntax):
        if not _PRIVATE_MOD.search(syntax[match.start():match.start(1)]):
            continue
        prefix = prefixes[bisect.bisect_right(prefixes, match.start(), key=lambda item: item[0]) - 1][1]
        name = match[2]
        full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
        names.add(full_name)
    return names


def single_use_private_helpers(old: dict[str, str], new: dict[str, str]) -> dict[str, list[dict]]:
    """Newly added `private theorem`/`private lemma` declarations referenced exactly once outside
    their own definition in their file."""
    out: dict[str, list[dict]] = {}
    for path, new_text in sorted(new.items()):
        try:
            _, syntax = masks(new_text)
        except ValueError:
            continue
        old_priv = _private_theorem_names(old[path]) if path in old else set()
        boundaries = command_starts(syntax) + [len(syntax)]
        prefixes = scope_prefixes(syntax)
        hits: list[dict] = []
        for match in DECL.finditer(syntax):
            start = match.start()
            if not _PRIVATE_MOD.search(syntax[start:match.start(1)]):
                continue
            prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
            name = match[2]
            full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
            if full_name in old_priv:
                continue
            end = boundaries[bisect.bisect_right(boundaries, match.end())]
            outside = syntax[:start] + "\n" + syntax[end:]
            leaf = name.rsplit(".", 1)[-1]
            if leaf.startswith("«") and leaf.endswith("»"):
                ref_pat = re.compile(re.escape(leaf))
            else:
                ref_pat = re.compile(rf"(?<![\w'!?]){re.escape(leaf)}(?![\w'!?])")
            if len(ref_pat.findall(outside)) == 1:
                hits.append({
                    "full_name": full_name,
                    "name": name,
                    "kind": match[1],
                    "line": new_text.count("\n", 0, start) + 1,
                })
        if hits:
            out[path] = hits
    return out


def report_changes(
    ref: str,
    github: bool,
    head_ref: str | None = None,
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
    limit: int = DEFAULT_WARNING_LIMIT,
) -> None:
    _, _, old, new = comparison_sources(ref, head_ref, [])
    deltas = _proof_deltas(old, new)
    rows = _select_long_proofs(deltas, LONG_PROOF)
    severe = _select_long_proofs(deltas, warn_over, include_crossings=True) if warn_over > 0 else []
    per_file, _ = file_totals(old, new)
    delta_by_file = {item["file"]: item for item in per_file}
    blocks: list[str] = []
    if severe:
        warn_lines = [
            f"### Compression-pass target (> {warn_over} lines, advisory)\n\n"
            f"{len(severe)} added or lengthened proofs over {warn_over} lines; run a post-green "
            "compression pass before review "
            "(policy/workflow.md, \"Authoring and compressing long proofs\").\n"
        ]
        for row in severe:
            info = delta_by_file.get(row["file"])
            ctx = (f" [file proof lines: {info['before_lines']} -> {info['after_lines']}, "
                   f"{info['delta']:+d}]" if info else "")
            warn_lines.append(
                f'- {row["body_lines"]} lines: `{row["full_name"]}` ({row["file"]}:{row["line"]}){ctx}'
            )
        blocks.append("\n".join(warn_lines))
    lines = [f"### Long-proof notice (advisory)\n\n{len(rows)} added or lengthened proofs over "
             f"{LONG_PROOF} lines. The review record's *Proofs* answer names each of them "
             "(policy/review.md, \"Review record\").\n"]
    lines += [f'- {row["body_lines"]} lines: `{row["full_name"]}` ({row["file"]}:{row["line"]})'
              for row in rows]
    blocks.append("\n".join(lines))

    growing = sorted(
        (item for item in per_file if item["delta"] > 0),
        key=lambda item: (-item["delta"], item["file"]),
    )
    single_use = single_use_private_helpers(old, new)
    total_single_use = sum(len(items) for items in single_use.values())
    long_tactic_defs = _select_long_proofs(
        _tactic_def_deltas(old, new), LONG_TACTIC_DEF, include_crossings=True
    )
    if growing or rows or long_tactic_defs or total_single_use:
        total_before = sum(item["before_lines"] for item in per_file)
        total_after = sum(item["after_lines"] for item in per_file)
        total_delta = total_after - total_before
        large_delta_files = [item for item in growing if item["delta"] > LARGE_FILE_DELTA]
        summary_lines = [
            "### Per-file proof-body summary (advisory)\n",
            f"Net proof-body lines across {len(per_file)} changed file(s): "
            f"{total_before} -> {total_after} ({total_delta:+d}); "
            f"{len(growing)} file(s) with net growth; "
            f"{total_single_use} newly added single-use `private theorem`/`private lemma` helper(s).",
        ]
        if large_delta_files and not rows:
            summary_lines.append(
                f"Note: {len(large_delta_files)} file(s) add > {LARGE_FILE_DELTA} net proof-body "
                f"lines despite 0 individual proofs > {LONG_PROOF} lines."
            )
        if growing:
            shown_growing = growing[:FILE_SUMMARY_LIMIT]
            summary_lines.append("")
            summary_lines.append(
                "| File | Proof lines (before -> after) | Delta | Single-use private helpers |"
            )
            summary_lines.append("|---|---|---|---|")
            for item in shown_growing:
                su_count = len(single_use.get(item["file"], ()))
                summary_lines.append(
                    f"| `{item['file']}` | {item['before_lines']} -> {item['after_lines']} "
                    f"| {item['delta']:+d} | {su_count} |"
                )
            if len(growing) > FILE_SUMMARY_LIMIT:
                summary_lines.append(
                    f"\nShowing top {FILE_SUMMARY_LIMIT} of {len(growing)} files with net growth."
                )
        shown_paths = {item["file"] for item in growing[:FILE_SUMMARY_LIMIT]}
        other_single_use = [
            (path, len(items)) for path, items in single_use.items() if path not in shown_paths
        ]
        if other_single_use:
            listed = ", ".join(f"`{path}` ({count})" for path, count in other_single_use[:FILE_SUMMARY_LIMIT])
            extra = (f" (+{len(other_single_use) - FILE_SUMMARY_LIMIT} more)"
                     if len(other_single_use) > FILE_SUMMARY_LIMIT else "")
            summary_lines.append(
                f"\nOther files with newly added single-use private helpers: {listed}{extra}."
            )
        if long_tactic_defs:
            summary_lines.append(
                f"\nLong tactic-mode `def`/`instance` bodies (> {LONG_TACTIC_DEF} lines, "
                "added or lengthened):\n"
            )
            summary_lines.append("| Declaration | Kind | Lines | Location |")
            summary_lines.append("|---|---|---|---|")
            for row in long_tactic_defs:
                summary_lines.append(
                    f"| `{row['full_name']}` | `{row['kind']}` | {row['body_lines']} "
                    f"| `{row['file']}:{row['line']}` |"
                )
        blocks.append("\n".join(summary_lines))

    report = "\n\n".join(blocks) + "\n"
    print(report, end="")
    if github and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)
    if github and limit > 0:
        for row in severe[:limit]:
            msg = (f"`{row['full_name']}` has {row['body_lines']} proof-body lines (> {warn_over}). "
                   "Run a post-green compression pass before review "
                   "(policy/workflow.md#authoring-and-compressing-long-proofs).")
            print(
                f"::warning file={escape_github(row['file'], prop=True)},line={row['line']},"
                f"title={escape_github(f'Long proof (>{warn_over} lines)', prop=True)}::"
                f"{escape_github(msg)}"
            )


def normalize_path_filters(raw_paths: list[str]) -> list[str]:
    """Normalize `--path` arguments to repository-relative paths under `CslibFrontier`."""
    filters: list[str] = []
    for raw in raw_paths:
        candidate = Path(raw)
        if candidate.is_absolute():
            try:
                rel = candidate.resolve().relative_to(ROOT.resolve())
            except ValueError as error:
                raise ValueError(f"path outside repository: {raw}") from error
        else:
            rel = Path(os.path.normpath(raw))
        posix = rel.as_posix().rstrip("/")
        if posix == "." or posix.startswith("..") or not (
                posix == "CslibFrontier" or posix.startswith("CslibFrontier/")):
            raise ValueError(f"path must lie under CslibFrontier/: {raw}")
        if posix not in filters:
            filters.append(posix)
    return filters


def matches_paths(rel_path: str, filters: list[str]) -> bool:
    """Whether a repository-relative path matches any `--path` filter (or all if empty)."""
    return not filters or any(rel_path == f or rel_path.startswith(f + "/") for f in filters)


def file_totals(old: dict[str, str], new: dict[str, str]) -> tuple[list[dict], list[dict]]:
    """Per-file and per-declaration proof-body line deltas between `old` and `new` sources."""
    per_file: list[dict] = []
    changed_decls: list[dict] = []
    for path in sorted(set(old) | set(new)):
        old_rows = scan(old[path], path) if path in old else []
        new_rows = scan(new[path], path) if path in new else []
        before_lines = sum(row["body_lines"] for row in old_rows)
        after_lines = sum(row["body_lines"] for row in new_rows)
        per_file.append({
            "file": path,
            "before_proofs": len(old_rows),
            "after_proofs": len(new_rows),
            "before_lines": before_lines,
            "after_lines": after_lines,
            "delta": after_lines - before_lines,
        })
        old_by_name: dict[str, int] = defaultdict(int)
        new_by_name: dict[str, int] = defaultdict(int)
        for row in old_rows:
            old_by_name[row["full_name"]] += row["body_lines"]
        for row in new_rows:
            new_by_name[row["full_name"]] += row["body_lines"]
        for name in sorted(set(old_by_name) | set(new_by_name)):
            before_n, after_n = old_by_name[name], new_by_name[name]
            if before_n != after_n:
                changed_decls.append({
                    "file": path,
                    "full_name": name,
                    "before_lines": before_n,
                    "after_lines": after_n,
                    "delta": after_n - before_n,
                })
    changed_decls.sort(key=lambda row: (-abs(row["delta"]), row["file"], row["full_name"]))
    return per_file, changed_decls


def comparison_path_exists(path: str, base: str, head: str | None) -> bool:
    """Accept existing directories and Lean files, including those added or removed."""
    revisions = (base, head) if head is not None else (base,)
    for revision in revisions:
        kind = subprocess.run(["git", "cat-file", "-t", f"{revision}:{path}"], cwd=ROOT,
                              capture_output=True, text=True).stdout.strip()
        if kind == "tree" or (kind == "blob" and path.endswith(".lean")):
            return True
    local = ROOT / path
    return head is None and (local.is_dir() or (local.is_file() and local.suffix == ".lean"))


def comparison_sources(
    base_ref: str, head_ref: str | None, filters: list[str], *, include_untracked: bool = False,
) -> tuple[str, str | None, dict[str, str], dict[str, str]]:
    """Return the comparison revisions and changed Lean sources on each side."""
    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True)

    target = head_ref or "HEAD"
    merge_base = subprocess.run(["git", "merge-base", base_ref, target], cwd=ROOT,
                                capture_output=True, text=True).stdout.strip()
    base = merge_base or git("rev-parse", "--verify", "--end-of-options",
                             base_ref + "^{commit}").strip()
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base]
    if head_ref:
        head_commit = git("rev-parse", "--verify", "--end-of-options",
                          head_ref + "^{commit}").strip()
        diff_args.append(head_commit)
    else:
        head_commit = None
    for path in filters:
        if not comparison_path_exists(path, base, head_commit):
            raise ValueError(f"no Lean file or directory at comparison path: {path}")
    diff_args += ["--", "CslibFrontier/"]
    changed = git(*diff_args).split("\0")
    files = [(status, path) for status, path in zip(changed[0::2], changed[1::2])
             if path.endswith(".lean") and matches_paths(path, filters)]
    old = {path: git("show", f"{base}:{path}") for status, path in files if status != "A"}
    if head_commit:
        new = {path: git("show", f"{head_commit}:{path}")
               for status, path in files if status != "D"}
    else:
        new = {path: (ROOT / path).read_text() for status, path in files if status != "D"}
    if head_commit is None and include_untracked:
        untracked = git("ls-files", "--others", "--exclude-standard", "-z", "--",
                        "CslibFrontier/").split("\0")
        for path in untracked:
            if path.endswith(".lean") and matches_paths(path, filters) and path not in new:
                new[path] = (ROOT / path).read_text()
    return base, head_commit, old, new


def report_file_totals(base_ref: str, head_ref: str | None, top: int, filters: list[str]) -> None:
    base, head_commit, old, new = comparison_sources(
        base_ref, head_ref, filters, include_untracked=True)
    source = f"commit {head_commit[:10]}" if head_commit else "working tree"
    per_file, changed_decls = file_totals(old, new)
    print(f"Proof-body lines vs {base[:10]} ({source})")
    if not per_file:
        print("No changed Lean files under CslibFrontier/.")
        return
    print("File\tProofs (before -> after)\tBody lines (before -> after)\tDelta")
    for row in per_file:
        print(f'{row["file"]}\t{row["before_proofs"]} -> {row["after_proofs"]}\t'
              f'{row["before_lines"]} -> {row["after_lines"]}\t{row["delta"]:+d}')
    tot_bp = sum(r["before_proofs"] for r in per_file)
    tot_ap = sum(r["after_proofs"] for r in per_file)
    tot_bl = sum(r["before_lines"] for r in per_file)
    tot_al = sum(r["after_lines"] for r in per_file)
    print(f"TOTAL\t{tot_bp} -> {tot_ap}\t{tot_bl} -> {tot_al}\t{tot_al - tot_bl:+d}")
    if changed_decls:
        print(f"\nChanged theorem bodies (top {min(top, len(changed_decls))} of "
              f"{len(changed_decls)} by |delta|)")
        for row in changed_decls[:top]:
            print(f'{row["delta"]:+5d} ({row["before_lines"]:4d} -> {row["after_lines"]:4d}) '
                  f'{row["full_name"]} ({row["file"]})')


def summarize(rows: list[dict]) -> dict:
    lengths = sorted(row["body_lines"] for row in rows)
    return {
        "proofs": len(rows), "body_lines": sum(lengths),
        "median": statistics.median(lengths) if lengths else 0,
        "p90": lengths[math.ceil(len(lengths) * .9) - 1] if lengths else 0,
        "max": max(lengths, default=0),
        "at_least_40": sum(n >= 40 for n in lengths),
    }


def self_check() -> None:
    sample = """
/- theorem bogus : True := by trivial /- nested -/ -/
@[simp] public theorem short (n : Nat := 1) : n = n := by
  -- := is not a second body
  rfl
private lemma term : True :=
  True.intro
def excluded : True := by trivial
theorem quoted : ("-- /- :=" = "-- /- :=") := by
  rfl
@[simp]
theorem separate_attribute : True := True.intro
theorem equations : ∀ n : Nat, n = n
  | 0 => rfl
  | n + 1 => rfl
theorem type_let (n : Nat) :
    let k := n + 1
    let j : Nat := k
    j = k := by
  rfl
@[expose] public def annotated : List Nat := []
@[simp] public lemma after_annotated : annotated = [] := rfl
@[expose] def multi_line : List Nat := [0]

lemma after_multi_line : multi_line = [0] := by
  rfl
theorem do_let : some 1 = do
    let n ← some 1
    let m := n
    return m := by
  rfl
theorem absolute (x : Int) :
    |x| ≤ |x| := by
  exact le_rfl
theorem absolute_argument (x : Int) : Eq
    |x| |x| := rfl
theorem or_patterns : ∀ n : Nat, n = n
  | 0 | 1 => rfl
  | _ => rfl
theorem match_statement (n : Nat) : ∀ o : Option Nat,
    o.getD n = match o with | some k => k | none => n
  | some _ => rfl
  | none => rfl
theorem match_lines : ∀ n : Nat, n = match n with
    | 0 => 0
    | k + 1 => k + 1 := by
  intro n; cases n <;> rfl
theorem nested_match (o p : Option Nat) :
    (o.bind fun _ => p).isSome =
      match o with
      | some _ =>
        match p with
        | some _ => true
        | none => false
      | none => false := by
  cases o <;> cases p <;> rfl
theorem bar_discriminant (a b : Bool) : (a || b) = match a || b with
    | true => true
    | false => false := by
  cases a <;> cases b <;> rfl
theorem match_discriminant (n : Nat) : 0 = match match n with | 0 => 0 | _ => 1 with
    | 0 => 0
    | _ => 0 := by
  cases n <;> rfl
theorem structure_body : Nonempty Nat where
  out := ⟨0⟩
theorem statement_have (i : Fin 3) :
    have := i.isLt
    (⟨i.val, by have := i.isLt; omega⟩ : Fin 3) = i := by
  rfl
set_option maxRecDepth 1000 in
theorem prefixed : True := by
  trivial
private meta def excluded_meta : Nat :=
  1 +
  2
public meta section
private meta partial def excluded_meta_partial : Nat :=
  3
end
theorem before_meta_section : True := True.intro
public meta section
meta def helper_meta : Nat := 0
end
universe u
end Sample
"""
    rows = scan(sample, "CslibFrontier/Sample.lean")
    assert [(r["name"], r["body_lines"]) for r in rows] == [
        ("short", 1), ("term", 1), ("quoted", 1), ("separate_attribute", 1), ("equations", 2),
        ("type_let", 1), ("after_annotated", 1), ("after_multi_line", 1), ("do_let", 1),
        ("absolute", 1), ("absolute_argument", 1), ("or_patterns", 2), ("match_statement", 2),
        ("match_lines", 1), ("nested_match", 1), ("bar_discriminant", 1),
        ("match_discriminant", 1), ("structure_body", 1), ("statement_have", 1), ("prefixed", 1),
        ("before_meta_section", 1)
    ]
    for row in rows[-3:]:
        assert row["name"] in sample.splitlines()[row["line"] - 1]


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", help="measure a committed revision instead of the working tree")
    parser.add_argument("--path", action="append", default=[],
                        help="restrict scan to a file or directory under CslibFrontier/ (repeatable)")
    parser.add_argument("--json", type=Path, help="write full per-declaration data")
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("--base", help="list only long proofs added or lengthened since this revision")
    parser.add_argument("--file-totals", metavar="REF",
                        help="report per-file and per-declaration body-line deltas since this revision")
    parser.add_argument("--github", action="store_true",
                        help="with --base, write the job summary and ::warning annotations")
    parser.add_argument(
        "--warn-over", type=int, default=None, metavar="N",
        help="with --base, highlight proofs over N lines as compression-pass targets "
             f"(0 disables, otherwise >= {LONG_PROOF}; default {COMPRESSION_PASS_PROOF})",
    )
    parser.add_argument(
        "--limit", type=int, default=None, metavar="N",
        help=f"with --base --github, emit at most N ::warning annotations (default {DEFAULT_WARNING_LIMIT})",
    )
    args = parser.parse_args(argv)
    self_check()
    if args.base and args.file_totals:
        parser.error("--base and --file-totals cannot be combined")
    if not args.base and (args.warn_over is not None or args.limit is not None):
        parser.error("--warn-over and --limit require --base")
    try:
        filters = normalize_path_filters(args.path)
    except ValueError as error:
        parser.error(str(error))
    if args.base:
        if filters:
            parser.error("--path cannot be combined with --base")
        warn_over = COMPRESSION_PASS_PROOF if args.warn_over is None else args.warn_over
        limit = DEFAULT_WARNING_LIMIT if args.limit is None else args.limit
        if warn_over != 0 and warn_over < LONG_PROOF:
            parser.error(f"--warn-over must be 0 or >= {LONG_PROOF}")
        if limit < 0:
            parser.error("--limit must be non-negative")
        report_changes(args.base, args.github, args.ref, warn_over=warn_over, limit=limit)
        return
    if args.file_totals:
        try:
            report_file_totals(args.file_totals, args.ref, args.top, filters)
        except ValueError as error:
            parser.error(str(error))
        return
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", (args.ref or "HEAD") + "^{commit}"],
        cwd=ROOT, text=True,
    ).strip()
    if args.ref:
        archive = subprocess.check_output(
            ["git", "archive", commit, "--", *(filters or ["CslibFrontier"])], cwd=ROOT
        )
        with tarfile.open(fileobj=io.BytesIO(archive)) as source:
            files = [
                (member.name, source.extractfile(member).read().decode())
                for member in source.getmembers()
                if member.isfile() and member.name.endswith(".lean")
                and matches_paths(member.name, filters)
            ]
    elif filters:
        selected: set[Path] = set()
        for rel in filters:
            target = ROOT / rel
            if target.is_file():
                if target.suffix != ".lean":
                    parser.error(f"not a Lean file: {rel}")
                selected.add(target)
            elif target.is_dir():
                selected.update(target.rglob("*.lean"))
            else:
                parser.error(f"path not found: {rel}")
        files = [(str(path.relative_to(ROOT)), path.read_text()) for path in sorted(selected)]
    else:
        files = [
            (str(path.relative_to(ROOT)), path.read_text())
            for path in sorted((ROOT / "CslibFrontier").rglob("*.lean"))
        ]
    rows = []
    for path, text in files:
        try:
            rows.extend(scan(text, path))
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
    groups, statuses = defaultdict(list), defaultdict(list)
    for row in rows:
        groups[row["group"]].append(row)
        statuses[row["status"]].append(row)
    report = {
        "head": commit, "source": "committed revision" if args.ref else "working tree",
        "files": len(files), "metric": __doc__,
        "total": summarize(rows),
        "groups": {k: summarize(v) for k, v in sorted(groups.items())},
        "statuses": {k: summarize(v) for k, v in sorted(statuses.items())},
        "declarations": rows,
    }
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(f'{report["source"]}, commit {commit}; {len(files)} source files')
    print("Development\tProofs\tBody lines\tMedian\tP90\tMax\t>=40")
    for name, data in sorted(report["groups"].items(), key=lambda item: -item[1]["body_lines"]):
        print(name, *data.values(), sep="\t")
    print("TOTAL", *report["total"].values(), sep="\t")
    print("\nUpstream status")
    for name, data in report["statuses"].items():
        print(name, *data.values(), sep="\t")
    print("\nLongest theorem bodies")
    for row in sorted(rows, key=lambda r: -r["body_lines"])[:args.top]:
        print(f'{row["body_lines"]:4} {row["file"]}:{row["line"]} {row["name"]}')


if __name__ == "__main__":
    main()
