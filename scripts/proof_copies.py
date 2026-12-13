#!/usr/bin/env python3
"""Advisory notice: proof blocks that repeat a block of another proof nearly verbatim.

Usage: python3 scripts/proof_copies.py [--base REF | --all] [--scope {repo,dir}]
           [--min-lines N] [--min-weight N] [--max-renamed N] [--local-max-renamed N]
           [--max-copies N] [--limit N] [--github] [--root DIR]

A second proof that needs an argument another proof already makes should use a shared lemma
rather than a copy of the argument (#3725). This tool points authors and reviewers at candidates:
the same multi-line tactic block in two theorem or lemma proofs of the library, in one file, in
the same directory or across directories. It reads only the sources and needs no build.

By default it examines the `CslibFrontier/` files changed since the merge base of REF (default
`origin/main`), as `scripts/parallel_defs.py` does, and compares their proofs with every proof in
`CslibFrontier/` (`--scope repo`, the default) or only the proofs in the same directory
(`--scope dir`). It reports a pair when at least one of its two blocks contains an added or
modified line, so a new copy of an old block is reported and untouched old repetition is not.
A renamed or moved file counts as added, so its old repetition is reported again. With `--all`
it examines the whole library, as an audit (under half a minute).

Each proof body becomes a list of logical lines: comments are dropped, whitespace is collapsed, a
line continues while a bracket is open, and leading `·` bullets and `by` are dropped. Local names
are replaced by a placeholder, so a copy whose hypotheses or bound variables are renamed still
matches. A local name is one that the theorem's binders or the quantifiers of its statement bind,
or that the proof binds with `intro`, `rintro`, `obtain`, `rcases … with`, `have`, `let`, `set`,
`fun`, `case`, `next`, a `| pattern =>` alternative and similar forms. Two lines are alike when
they have the same *shape*, which keeps punctuation, tactic names and keywords (`KEYWORDS`) and
abstracts every other name and numeral.

A block is a run of at least `--min-lines` (default 4) consecutive logical lines alike in two
proofs, extended across one line that differs. It is reported when

1. its alike lines differ in at most `--max-renamed` (default 2) pairs of names or numerals, such
   as `size` and `wireCount`, `Sum.inl` and `Sum.inr`, or `2` and `1`; two local names, or
   projections of them (`hp.pos` and `hq.pos`), are not such a pair. For pairs of proofs in the
   same file or same directory (including mirrored blocks within one proof), a local symmetry/twin
   pass allows up to `--local-max-renamed` (default 6, disabled with `0`; never below
   `--max-renamed`) renamed pairs so mirrored branches (`OrderDual`, `min`/`max`, `xLo`/`xHi`,
   `Smooth*`/`Binary*`, `P`/`Q`) are surfaced without loosening cross-directory matching;
2. at least 3 of them are substantive: they contain at least 2 names or numerals other than local
   names and Lean keywords/tactics (`_LEAN_KEYWORDS_AND_TACTICS`) and do not start with `simp`,
   `simpa`, `dsimp`, `norm_num` or a similar normalization tactic (`SIMP_LIKE`). The substantive
   lines carry at least `--min-weight` (default 15) such names in all (computed symmetrically as
   the minimum across both sides). Closers (`omega`, `rfl`, `exact h`), introductions, pure
   tactic scaffolding (`rcases`, `obtain`, `fun … => … ▸ rfl`) and `simp only` lists alone are
   thus never enough;
3. at least 3 of them have distinct shapes, so that a list of facts proved alike (`have hk : Fits
   w k := …`) is not a block.

A window of `--min-lines` lines that occurs in more than `--max-copies` (default 12) distinct
proofs of the comparison scope is common plumbing rather than a copy, and is not used as a seed
(constant single-shape windows are likewise never seeds). Once a non-common window seeds a
diagonal, the run extends across contiguous matching-shape lines so an interior repetitive run
inside a genuine copy is not severed. A block that meets a larger block of the same two proofs
shows the same lines at another alignment and is dropped. Each pair of proofs is reported once,
with its largest block; the text counts the others. The defaults
were calibrated against the repeated-machinery findings of the #3725 audit; the PR that added
this tool records the calibration. The detector compares text, not meaning: it does not see the
same argument written differently, repetition inside definitions and instances, or copied
definitions (see `scripts/parallel_defs.py`).

A candidate is not a finding. If both blocks make the same argument and a lemma would make both
proofs clearer, prove it once (private if it is plumbing) and use it in both; otherwise leave
them. The tool is advisory: it always exits 0, and it is not a count to drive down. With
`--github` it writes the candidates to the job summary (`$GITHUB_STEP_SUMMARY`) and as notice
annotations on the changed block. `--root DIR` examines another checkout, for calibration.
"""

from __future__ import annotations

import argparse
import bisect
import os
import re
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from parallel_defs import changed_ranges, escape  # noqa: E402
from proof_lengths import (  # noqa: E402
    CHAR_LITERAL,
    COMMENT_SPECIAL,
    DECL,
    NORMAL_SPECIAL,
    STRING_SPECIAL,
    command_starts,
    masks,
    signature_end,
)

_IDENT_PAT = r"«[^»\n]*»(?:\.[^\W\d][\w'!?]*)*|[^\W\d][\w'!?]*(?:\.(?:[^\W\d][\w'!?]*|\d+))*"
_NUM_PAT = r"\d+(?:\.\d+)?"
_META_PAT = r"\?[^\W\d][\w'!?]*|\?_"
_SYM_PAT = r":=|=>|<;>|<\|>|<\||\|>\.|\|>|::|\.\.|\S"
TOKEN = re.compile(
    rf"(?P<ident>{_IDENT_PAT})|(?P<num>{_NUM_PAT})|(?P<meta>{_META_PAT})|(?P<sym>{_SYM_PAT})")
# Non-capturing mirror of `TOKEN` for fast shape-only scanning of background files.
TOKEN_WORDS = re.compile(rf"{_IDENT_PAT}|{_NUM_PAT}|{_META_PAT}|{_SYM_PAT}")
_IDENT_START = re.compile(r"[^\W\d]").match
_NUM_START = re.compile(r"\d").match
OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
_OPEN_SET, _CLOSE_SET = frozenset(OPEN), frozenset(CLOSE)
# Tactic names and keywords: kept in a line's shape, never taken for local names.
KEYWORDS = frozenset("""
    by at with using only from fun λ do then else if match have haveI let letI show calc suffices
    this in generalizing to says obtain rcases rintro intro intros cases cases' induction
    induction' case next exact exacts apply refine refine' constructor use exists existsi left
    right rw rwa rewrite erw simp simp_all simpa dsimp simp_rw norm_num norm_cast push_cast
    exact_mod_cast field_simp ring ring_nf linarith nlinarith positivity omega decide rfl trivial
    aesop grind tauto assumption contradiction exfalso by_contra by_contra! by_cases split
    split_ifs ext funext congr gcongr convert unfold delta change set generalize specialize
    replace clear subst subst_vars rename_i filter_upwards choose peel lift wlog push_neg
    contrapose contrapose! fun_prop infer_instance first try repeat all_goals any_goals iterate
    focus classical symm trans abel bound fin_cases interval_cases nofun nomatch absurd conv lhs
    rhs arg enter ac_rfl apply_fun rel mono continuity measurability norm_num1 simp_arith
    termination_by decreasing_by
    """.split())
# Lean keywords and built-in tactics excluded from `line.weight`, so tactic scaffolding
# (`rcases`, `obtain`, `rfl`, `fun`, `have`, `rw`, ...) never counts as substantive domain weight.
_LEAN_KEYWORDS_AND_TACTICS = KEYWORDS | frozenset("""
    revert done sorry admit return where for unless forall on_goal pick_goal swap
    rotate_left rotate_right skip fail nth_rw nth_rewrite conv_lhs conv_rhs
    congr! simpa! simp_all! linarith! nlinarith! norm_num! choose! ring1
    zify qify rify linear_combination polyrith group module noncomm_ring
    ac_nf ac_change convert_to rename clear_value extract_lets split_ands itauto
    """.split())
# Names that a pattern can mention without binding them.
NOT_BINDERS = KEYWORDS | {"_", "rfl", "none", "some", "nil", "cons", "zero", "succ", "inl",
                          "inr", "true", "false", "unit", "mk", "intro", "refl"}
# Lines starting with these normalize the goal; they never make a block substantive.
SIMP_LIKE = frozenset({"simp", "simp_all", "simpa", "dsimp", "simp_rw", "norm_num", "field_simp",
                       "push_cast", "norm_cast", "simp_arith", "unfold", "delta"})
QUANTIFIERS = frozenset({"∀", "∃", "∃!", "fun", "λ", "∑", "∏", "⋃", "⋂", "⨆", "⨅"})
# What ends a quantifier's binders: `∀ x y,`, `fun x =>`, `∀ x ∈ s,`, `∑ i < n,`.
BINDERS_END = frozenset({",", "=>", "↦", "∈", "∉", "<", "≤", ">", "≥", "⊆", "≠", "|"})
# Forms whose names come before a `:=` or a type ascription.
DEFINING = frozenset({"have", "haveI", "let", "letI", "set", "obtain", "replace"})
# Forms whose name, if any, comes before a `:`.
NAMED_PROPOSITION = frozenset({"by_cases", "suffices"})
# Tactics followed by the names they bind.
INTRODUCING = frozenset({"intro", "intros", "rintro", "rename_i", "next", "ext", "funext",
                         "by_contra", "by_contra!", "choose", "choose!"})
MIN_LINE_WEIGHT = 2
MIN_SUBSTANTIVE = 3
MAX_GAP = 1
MIN_DISTINCT = 3
DEFAULT_LOCAL_MAX_RENAMED = 6
# Cap recorded spots per `(proof, window)` (keeping first/last halves) so periodic proofs with
# period >= 2 cannot trigger O(L^3) pair/diagonal blowup while retaining distinct-proof recall.
MAX_SPOTS_PER_PROOF = 4

ADVICE = ("These are candidates, not findings. If both blocks make the same argument and a "
          "lemma would make both proofs clearer, prove it once (private if it is plumbing) and "
          "use it in both; otherwise leave them. A block that only looks alike needs no "
          "change or explanation.")
TITLE = "Repeated-proof-block notice"


# --- Reading proofs -----------------------------------------------------------------------------

def tokens(text: str) -> list[tuple[str, str]]:
    """`(kind, text)` pairs: kind `ident`, `num`, `meta` (`?_`, `?x`) or `sym`."""
    return [(m.lastgroup, m.group()) for m in TOKEN.finditer(text)]


def region_end(toks: list[tuple[str, str]], start: int, stops: frozenset[str] | set[str]) -> int:
    """The index of the first token from `start` that is in `stops` outside brackets, or that
    closes a bracket opened before `start`."""
    depth = 0
    for k in range(start, len(toks)):
        text = toks[k][1]
        if text in OPEN:
            depth += 1
        elif text in CLOSE:
            depth -= 1
            if depth < 0:
                return k
        elif not depth and text in stops:
            return k
    return len(toks)


def has_colon(toks: list[tuple[str, str]]) -> bool:
    return region_end(toks, 0, {":"}) < len(toks)


def pattern_names(toks: list[tuple[str, str]], alternative: bool = False) -> set[str]:
    """The names a binder region binds: its plain identifiers, except type ascriptions (after a
    `:`, to the end of the bracket or region) and, in an alternative's pattern, a constructor
    applied to arguments (`succ` in `succ n ih`)."""
    names: set[str] = set()
    depth, skip = 0, None
    for k, (kind, text) in enumerate(toks):
        if text in OPEN:
            depth += 1
        elif text in CLOSE:
            if skip == depth:
                skip = None
            depth = max(0, depth - 1)
        elif skip is not None:
            continue
        elif text == ":":
            skip = depth or -1
        elif kind == "ident" and "." not in text and text not in NOT_BINDERS \
                and not (k and toks[k - 1][1] == "."):
            starts = not k or toks[k - 1][1] in OPEN or toks[k - 1][1] in (",", "|")
            following = toks[k + 1] if k + 1 < len(toks) else ("", "")
            if alternative and starts and (following[0] in ("ident", "num")
                                           or following[1] in ("⟨", "(")):
                continue
            names.add(text)
    return names


def quantified_names(toks: list[tuple[str, str]]) -> set[str]:
    """Names bound by the quantifiers, `fun`s and set-builders `{x | …}` in a term."""
    names: set[str] = set()
    for k, (_, text) in enumerate(toks):
        if text in QUANTIFIERS:
            names |= pattern_names(toks[k + 1:region_end(toks, k + 1, BINDERS_END)])
        elif text == "{":
            bar = region_end(toks, k + 1, {"|"})
            if bar < len(toks) and toks[bar][1] == "|" and bar - k <= 4:
                names |= pattern_names(toks[k + 1:bar])
    return names


def signature_names(signature: str) -> set[str]:
    """Names bound by a theorem's binders, before the colon of its statement, and by the
    quantifiers of the statement."""
    toks = tokens(signature)
    colon = region_end(toks, 0, {":"})
    names: set[str] = set()
    k = 0
    while k < colon:
        text = toks[k][1]
        if text in "({⦃[":
            end = region_end(toks, k + 1, set())
            group = toks[k + 1:end]
            if text in "{⦃" or has_colon(group):
                names |= pattern_names(group)
            k = end
        k += 1
    return names | quantified_names(toks[colon:])


def bound_names(line: list[tuple[str, str]]) -> set[str]:
    """Names that a logical line of a proof binds."""
    names = quantified_names(line)
    if line and line[0][1] == "|":
        names |= pattern_names(line[1:region_end(line, 1, {"=>"})], alternative=True)
    for k, (kind, text) in enumerate(line):
        if kind != "ident":
            continue
        if text == "with":
            stop = region_end(line, k + 1, {";", "<;>", ":=", "=>"})
            names |= pattern_names(line[k + 1:stop])
        elif text in DEFINING:
            names |= pattern_names(line[k + 1:region_end(line, k + 1,
                                                         {":=", ";", "<;>", "with", "from"})])
        elif text in NAMED_PROPOSITION:
            region = line[k + 1:region_end(line, k + 1, {":=", ";", "<;>", "with", "from", "by"})]
            if has_colon(region):
                names |= pattern_names(region)
        elif text == "generalize":
            end = region_end(line, k + 1,
                             {"at", ";", "<;>", ":=", "with", "from", "by", "generalize"})
            pos = k + 1
            while pos < end:
                comma = region_end(line, pos,
                                   {",", "at", ";", "<;>", ":=", "with", "from", "by", "generalize"})
                clause_end = min(comma, end)
                clause = line[pos:clause_end]
                if has_colon(clause):
                    names |= pattern_names(clause)
                eq_idx, depth = -1, 0
                for idx, (_, tok) in enumerate(clause):
                    if tok in OPEN:
                        depth += 1
                    elif tok in CLOSE:
                        depth = max(0, depth - 1)
                    elif depth == 0 and tok == "=":
                        eq_idx = idx
                if eq_idx != -1 and eq_idx + 1 < len(clause):
                    names |= pattern_names(clause[eq_idx + 1:])
                pos = clause_end + 1
        elif text == "case":
            names |= pattern_names(line[k + 2:region_end(line, k + 1, {"=>"})])
        elif text in INTRODUCING:
            names |= pattern_names(line[k + 1:region_end(line, k + 1,
                                                         {";", "<;>", "=>", "using", ":="})])
    return names


@dataclass
class Line:
    """A logical line of a proof: physical lines `start`..`end` (1-based)."""
    start: int
    end: int
    toks: list[tuple[str, str]]
    words: tuple[str, ...] = ()
    norm: tuple[str, ...] = ()
    shape: int = 0
    weight: int = 0
    substantive: bool = False


@dataclass
class Proof:
    path: str
    name: str
    line: int
    lines: list[Line] = field(default_factory=list)


def logical_lines(body: str, first_line: int) -> list[Line]:
    """The non-blank lines of a masked proof body; a line continues while a bracket is open or
    when the next line starts with `<;>`."""
    out: list[Line] = []
    depth = 0
    for offset, raw in enumerate(body.split("\n")):
        toks = tokens(raw)
        if not toks:
            continue
        number = first_line + offset
        if out and (depth > 0 or toks[0][1] == "<;>"):
            out[-1].toks += toks
            out[-1].end = number
        else:
            out.append(Line(number, number, toks))
        for _, text in toks:
            if text in OPEN:
                depth += 1
            elif text in CLOSE:
                depth = max(0, depth - 1)
    return out


def normalize(line: Line, local: set[str]) -> None:
    """Drop leading bullets and `by`, replace local names by `?` (keeping a projection: `?.le`),
    and compute the line's shape and weight."""
    toks = line.toks
    while toks and toks[0][1] in ("·", "by"):
        toks = toks[1:]
    norm, shape, weight = [], [], 0
    for kind, text in toks:
        if kind == "ident":
            head, dot, rest = text.partition(".")
            if head in local:
                norm.append("?" + dot + rest)
                shape.append("?")
                weight += bool(dot)
            else:
                norm.append(text)
                shape.append(text if text in KEYWORDS else "?")
                weight += text != "_" and text not in _LEAN_KEYWORDS_AND_TACTICS
        elif kind == "num":
            norm.append(text)
            shape.append("#")
            weight += 1
        else:
            norm.append(text)
            shape.append(text)
    line.words = tuple(text for _, text in toks)
    line.norm = tuple(norm)
    line.shape = hash(tuple(shape))
    line.weight = weight
    line.substantive = weight >= MIN_LINE_WEIGHT and bool(norm) and norm[0] not in SIMP_LIKE


def line_shape(words: list[str]) -> int | None:
    """The shape hash of a logical line's raw token strings, identical to `normalize(line, ...)`
    since local names and non-keyword identifiers both map to `?`. Returns `None` if nothing
    remains after dropping leading `·` and `by`."""
    i, n = 0, len(words)
    while i < n and words[i] in ("·", "by"):
        i += 1
    if i == n:
        return None
    shape = []
    for word in words[i:]:
        c = word[0]
        if c.isascii():
            if ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_":
                shape.append(word if word in KEYWORDS else "?")
            elif "0" <= c <= "9":
                shape.append("#")
            else:
                shape.append(word)
        elif (c == "«" and len(word) > 1) or _IDENT_START(c):
            shape.append(word if word in KEYWORDS else "?")
        elif _NUM_START(c):
            shape.append("#")
        else:
            shape.append(word)
    return hash(tuple(shape))


def scan_shapes(text: str, min_lines: int) -> list[list[int]]:
    """Shape-hash sequences for the proofs of a Lean source file with at least `min_lines`
    normalized logical lines, without computing local-name sets or normalized tokens."""
    if "theorem" not in text and "lemma" not in text:
        return []
    try:
        _, syntax = masks(text)
    except ValueError:
        return []
    matches = list(DECL.finditer(syntax))
    if not matches:
        return []
    boundaries = command_starts(syntax) + [len(syntax)]
    out: list[list[int]] = []
    for match in matches:
        start = match.start()
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            _, body = signature_end(syntax[start:end])
        except ValueError:
            continue
        shapes: list[int] = []
        current: list[str] = []
        depth = 0
        for raw in syntax[start + body:end].split("\n"):
            if not raw.strip():
                continue
            words = TOKEN_WORDS.findall(raw)
            if not words:
                continue
            if current and (depth > 0 or words[0] == "<;>"):
                current.extend(words)
            else:
                if current:
                    s = line_shape(current)
                    if s is not None:
                        shapes.append(s)
                current = words
            for word in words:
                if len(word) == 1:
                    if word in _OPEN_SET:
                        depth += 1
                    elif word in _CLOSE_SET and depth > 0:
                        depth -= 1
        if current:
            s = line_shape(current)
            if s is not None:
                shapes.append(s)
        if len(shapes) >= min_lines:
            out.append(shapes)
    return out


def _norm_rel(path: str | Path) -> str:
    """Normalize a repository-relative path to POSIX `/` separators."""
    return path.as_posix() if isinstance(path, Path) else path.replace("\\", "/")


def scan_file(text: str, path: str) -> list[Proof]:
    """The theorem and lemma proofs of a Lean source file. Proofs whose statement cannot be
    delimited are skipped."""
    path = _norm_rel(path)
    try:
        _, syntax = masks(text)
    except ValueError:
        return []
    starts = [0] + [m.end() for m in re.finditer("\n", syntax)]
    boundaries = command_starts(syntax) + [len(syntax)]
    proofs = []
    for match in DECL.finditer(syntax):
        start = match.start()
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            statement_end, body = signature_end(syntax[start:end])
        except ValueError:
            continue
        lines = logical_lines(syntax[start + body:end], bisect.bisect_right(starts, start + body))
        local = signature_names(syntax[match.end():start + statement_end])
        for line in lines:
            local |= bound_names(line.toks)
        for line in lines:
            normalize(line, local)
        proofs.append(Proof(path, match[2], bisect.bisect_right(starts, start),
                            [line for line in lines if line.norm]))
    return proofs


# --- Matching -----------------------------------------------------------------------------------

@dataclass
class Copy:
    """Lines `i`..`i + n - 1` of proof `a` and `j`..`j + n - 1` of proof `b` are alike, except
    `gaps` lines; `renamed` lists the pairs of differing names or numerals of the alike lines,
    other than local names. `others` are further blocks of the same two proofs."""
    a: Proof
    b: Proof
    i: int
    j: int
    n: int
    gaps: int = 0
    renamed: tuple[tuple[str, str], ...] = ()
    weight: int = 0
    substantive: int = 0
    distinct: int = 0
    others: list[Copy] = field(default_factory=list)

    def span(self, side: str = "a") -> tuple[int, int]:
        proof, k = (self.a, self.i) if side == "a" else (self.b, self.j)
        return proof.lines[k].start, proof.lines[k + self.n - 1].end

    def swapped(self) -> Copy:
        return Copy(self.b, self.a, self.j, self.i, self.n, self.gaps,
                    tuple((t, s) for s, t in self.renamed), self.weight, self.substantive,
                    self.distinct, [other.swapped() for other in self.others])

    def text(self) -> str:
        (s, e), (t, f) = self.span("a"), self.span("b")
        where = "" if self.a.path == self.b.path else f"{self.b.path}, "
        renamed = [f"`{x}` in place of `{y}`" for x, y in self.renamed]
        notes = (f", with {', '.join(renamed)}" if renamed else "") + \
            (f"; {self.gaps} line(s) differ" if self.gaps else "") + \
            (f"; {len(self.others)} more block(s) of these proofs are alike"
             if self.others else "")
        return (f"`{self.a.name}` (lines {s}–{e}) and `{self.b.name}` ({where}lines {t}–{f}) "
                f"share {self.n} tactic lines, alike up to local names{notes}.")


def _is_constant_window(w: tuple[int, ...]) -> bool:
    """Whether every line in `w` has the exact same shape hash."""
    first = w[0]
    for s in w[1:]:
        if s != first:
            return False
    return True


def diagonals(proofs: list[Proof], window: int, max_copies: int,
              allowed: set[tuple[int, ...]] | frozenset[tuple[int, ...]] | None = None
              ) -> dict[tuple[int, int, int], list[int]]:
    """Windows of `window` alike lines in two places, grouped by `(proof a, proof b, j - i)`, as
    the lists of their starts `i` in proof `a`. Windows occurring in more than `max_copies`
    distinct proofs are skipped (as are constant single-shape windows when `window >= 2` and
    overlapping windows of one proof); per-proof occurrences are capped at `MAX_SPOTS_PER_PROOF`
    (first and last halves) so periodic proofs stay linear-time. When `allowed` is given, only
    windows in `allowed` are indexed (preserving global `max_copies` filtering on a subset of
    proofs)."""
    index: dict[tuple[int, ...], list[tuple[int, int]]] = defaultdict(list)
    proof_counts: dict[tuple[int, ...], int] = defaultdict(int)
    half = MAX_SPOTS_PER_PROOF // 2
    for p, proof in enumerate(proofs):
        shapes = [line.shape for line in proof.lines]
        per_proof: dict[tuple[int, ...], list[int]] = defaultdict(list)
        for i in range(len(shapes) - window + 1):
            w = tuple(shapes[i:i + window])
            if window >= 2 and _is_constant_window(w):
                continue
            if allowed is None or w in allowed:
                per_proof[w].append(i)
        for w, pos_list in per_proof.items():
            proof_counts[w] += 1
            if proof_counts[w] > max_copies:
                index.pop(w, None)
                continue
            if len(pos_list) > MAX_SPOTS_PER_PROOF:
                pos_list = pos_list[:half] + pos_list[-half:]
            index[w].extend((p, i) for i in pos_list)
    found: dict[tuple[int, int, int], list[int]] = defaultdict(list)
    for w, spots in index.items():
        if len(spots) < 2 or proof_counts[w] > max_copies:
            continue
        for x, (p, i) in enumerate(spots):
            for q, j in spots[x + 1:]:
                if p != q or j - i >= window:
                    found[(p, q, j - i)].append(i)
    return found


def is_local(token: str) -> bool:
    """A local name or a projection of one, after `normalize`, or a hole `_`."""
    return token == "_" or token.startswith("?") and token != "?_"


def score(copy: Copy) -> Copy:
    """Compute the renamed pairs, the substantive lines, the weight and the distinct shapes of a
    copy's alike lines. `substantive` and `weight` are symmetric across sides `a` and `b`
    (`min` of the two sides). Two local names, or projections of them (`hp.pos`, `hq.pos`), are
    not a renaming, nor is the same name, local in one proof and not in the other (a section
    `variable` is not seen as local)."""
    renamed: set[tuple[str, str]] = set()
    shapes = set()
    sub_a = weight_a = sub_b = weight_b = 0
    for k in range(copy.n):
        x, y = copy.a.lines[copy.i + k], copy.b.lines[copy.j + k]
        if x.shape != y.shape:
            continue
        renamed |= {(u, v) for s, t, u, v in zip(x.norm, y.norm, x.words, y.words)
                    if s != t and u != v and not (is_local(s) and is_local(t))}
        shapes.add(x.shape)
        if x.substantive:
            sub_a += 1
            weight_a += x.weight
        if y.substantive:
            sub_b += 1
            weight_b += y.weight
    copy.substantive = min(sub_a, sub_b)
    copy.weight = min(weight_a, weight_b)
    copy.renamed = tuple(sorted(renamed))
    copy.distinct = len(shapes)
    return copy


def copies(proofs: list[Proof], window: int, max_copies: int,
           allowed: set[tuple[int, ...]] | frozenset[tuple[int, ...]] | None = None
           ) -> list[Copy]:
    """The maximal runs of alike windows, extended across contiguous matching-shape lines and
    joined across `MAX_GAP` differing lines."""
    found = []
    for (p, q, d), starts in diagonals(proofs, window, max_copies, allowed=allowed).items():
        lines_a, lines_b = proofs[p].lines, proofs[q].lines
        limit_a = min(len(lines_a), len(lines_b) - d)
        intervals: list[tuple[int, int]] = []
        for i in sorted(starts):
            if intervals and i + window <= intervals[-1][1]:
                continue
            lo, hi = i, i + window
            while lo > 0 and lo + d > 0 and lines_a[lo - 1].shape == lines_b[lo - 1 + d].shape:
                lo -= 1
            while hi < limit_a and lines_a[hi].shape == lines_b[hi + d].shape:
                hi += 1
            if p == q:
                hi = min(hi, lo + d)
            if intervals and lo <= intervals[-1][1]:
                intervals[-1] = (intervals[-1][0], max(intervals[-1][1], hi))
            else:
                intervals.append((lo, hi))
        runs: list[list[int]] = []  # [first, end, gaps]
        for lo, hi in intervals:
            if runs and lo <= runs[-1][1] + MAX_GAP:
                runs[-1][2] += max(0, lo - runs[-1][1])
                runs[-1][1] = max(runs[-1][1], hi)
            else:
                runs.append([lo, hi, 0])
        for i, end, gaps in runs:
            n = min(end - i, d) if p == q else end - i
            if p == q and end - i > d:
                gaps = sum(lines_a[i + k].shape != lines_b[i + d + k].shape for k in range(n))
            found.append(score(Copy(proofs[p], proofs[q], i, i + d, n, gaps)))
    return found


def reportable(copy: Copy, min_lines: int, min_weight: int, max_renamed: int) -> bool:
    return (copy.n >= min_lines and copy.substantive >= MIN_SUBSTANTIVE
            and copy.weight >= min_weight and len(copy.renamed) <= max_renamed
            and copy.distinct >= MIN_DISTINCT)


def meets(x: tuple[int, int], y: tuple[int, int]) -> bool:
    return x[0] <= y[1] and y[0] <= x[1]


def overlaps(span: tuple[int, int], ranges: list[tuple[int, int]] | None) -> bool:
    """Whether `span` meets one of `ranges`; `None` stands for a whole added file."""
    return ranges is None or any(a <= span[1] and span[0] <= b for a, b in ranges)


_WORKER_STATE: dict[str, object] = {}


def default_jobs() -> int:
    return min(8, max(1, os.cpu_count() or 1))


def _scan_file_worker(rel: str) -> list[Proof]:
    root: Path = _WORKER_STATE["root"]  # type: ignore[assignment]
    return scan_file((root / rel).read_text(encoding="utf-8"), rel)


def _lean_rel_paths(root: Path, subdir: str) -> list[str]:
    """Sorted repository-relative POSIX paths of `.lean` files under `root / subdir`."""
    base = root / subdir
    if not base.is_dir():
        return []
    out: list[str] = []
    for dirpath, _dirnames, filenames in os.walk(base):
        rel_dir = os.path.relpath(dirpath, root).replace("\\", "/")
        for name in filenames:
            if name.endswith(".lean"):
                out.append(f"{rel_dir}/{name}")
    out.sort()
    return out


def _line_fingerprint(words: tuple[str, ...]) -> tuple[int, int, int, int, int, int]:
    """Cheap punctuation-count invariant of a normalized line (exact whenever `«` is absent).

    Counts only tokens preserved verbatim by `line_shape` (ignoring guillemet identifiers such as
    `«x:y»` or `«x=y»`, which `line_shape` abstracts to `?`), so equal shapes always share equal
    fingerprints."""
    c_lp = c_lb = c_cm = c_eq = c_co = c_an = 0
    for t in words:
        if len(t) == 1:
            if t == "(":
                c_lp += 1
            elif t == "[":
                c_lb += 1
            elif t == ",":
                c_cm += 1
            elif t == "=":
                c_eq += 1
            elif t == ":":
                c_co += 1
            elif t == "⟨":
                c_an += 1
        elif t == ":=":
            c_co += 1
            c_eq += 1
        elif t == "=>":
            c_eq += 1
        elif t == "::":
            c_co += 2
    return (c_lp, c_lb, c_cm, c_eq, c_co, c_an)


def _fast_strip_comments_strings(text: str) -> str | None:
    """Linear-time token-stream equivalent of `masks(text)[1]` without allocating `list(text)`.

    Returns `None` on unterminated comments/strings so callers fall back to `scan_shapes`.
    """
    out: list[str] = []
    size = len(text)
    pos = i = 0
    while i < size:
        m = NORMAL_SPECIAL.search(text, i)
        if not m:
            break
        j = m.start()
        tok = m[0]
        if tok == "--":
            out.append(text[pos:j])
            end = text.find("\n", j)
            if end < 0:
                pos = size
                break
            pos = i = end
        elif tok == "/-":
            out.append(text[pos:j])
            depth = 1
            cur = j + 2
            while depth:
                cm = COMMENT_SPECIAL.search(text, cur)
                if not cm:
                    return None
                depth += 1 if cm[0] == "/-" else -1
                cur = cm.end()
            nl = text.count("\n", j, cur)
            out.append("\n" * nl if nl else " ")
            pos = i = cur
        elif tok == "'":
            lit = CHAR_LITERAL.match(text, j)
            if lit:
                out.append(text[pos:j])
                out.append("\n" if "\n" in lit[0] else " ")
                pos = i = lit.end()
            else:
                i = j + 1
        elif tok == '"':
            out.append(text[pos:j])
            cur = j + 1
            while True:
                sm = STRING_SPECIAL.search(text, cur)
                if not sm:
                    return None
                k = sm.start()
                if text[k] == "\\":
                    if k + 1 >= size:
                        return None
                    cur = k + 2
                else:
                    cur = k + 1
                    break
            nl = text.count("\n", j, cur)
            out.append("\n" * nl if nl else " ")
            pos = i = cur
        else:
            close = '"' + tok[1:-1]
            end = text.find(close, m.end())
            if end < 0:
                return None
            out.append(text[pos:j])
            cur = end + len(close)
            nl = text.count("\n", j, cur)
            out.append("\n" * nl if nl else " ")
            pos = i = cur
    out.append(text[pos:])
    return "".join(out)


def _is_only_bullet_or_by(line: str) -> bool:
    """Whether `line` starts with `·` or standalone `by` and reduces to empty under `line_shape`."""
    c0 = line[0]
    if c0 != "·" and not (
        line.startswith("by")
        and (len(line) == 2 or not (line[2].isalnum() or line[2] in "_'!?"))
    ):
        return False
    return line_shape(TOKEN_WORDS.findall(line)) is None


def _may_contain_wanted_tail(
    text: str,
    tail_len: int,
    wanted_tails: frozenset[tuple[int, ...]],
    wanted_tail_fps: frozenset[tuple[tuple[int, int, int, int, int, int], ...]],
    wanted_fp_set: frozenset[tuple[int, int, int, int, int, int]],
) -> bool:
    """Sound prefilter: returns `False` only when `text` provably cannot match any `wanted`
    window (of length `tail_len + 1`). Any syntax anomaly or `«` falls back to `True`."""
    if tail_len < 2 or "«" in text:
        return True
    stripped = _fast_strip_comments_strings(text)
    if stripped is None:
        return True
    ring_fps: list[tuple[int, int, int, int, int, int]] = []
    ring_lines: list[str] = []
    cur_chunks: list[str] = []
    depth = 0

    def check_line(line: str) -> bool:
        c0 = line[0]
        if (c0 == "·" or (c0 == "b" and line.startswith("by"))) and _is_only_bullet_or_by(line):
            return False
        fp = (
            line.count("("), line.count("["), line.count(","),
            line.count("="), line.count(":"), line.count("⟨"),
        )
        if fp not in wanted_fp_set:
            if ring_fps:
                ring_fps.clear()
                ring_lines.clear()
            return False
        ring_fps.append(fp)
        ring_lines.append(line)
        if len(ring_fps) > tail_len:
            del ring_fps[0]
            del ring_lines[0]
        if len(ring_fps) == tail_len and tuple(ring_fps) in wanted_tail_fps:
            tail_shapes: list[int] = []
            for ln in ring_lines:
                sh = line_shape(TOKEN_WORDS.findall(ln))
                if sh is None:
                    return False
                tail_shapes.append(sh)
            if tuple(tail_shapes) in wanted_tails:
                return True
        return False

    for raw in stripped.split("\n"):
        s = raw.strip()
        if not s:
            continue
        if depth > 0 and (
            raw[0] not in " \t"
            or s.startswith(("theorem ", "lemma ", "private ", "public ", "protected "))
        ):
            return True
        if cur_chunks and (depth > 0 or s.startswith("<;>")):
            cur_chunks.append(s)
        else:
            if cur_chunks:
                line = cur_chunks[0] if len(cur_chunks) == 1 else " ".join(cur_chunks)
                if check_line(line):
                    return True
            cur_chunks = [s]
        n_op = s.count("(") + s.count("[") + s.count("{") + s.count("⟨") + s.count("⦃")
        n_cl = s.count(")") + s.count("]") + s.count("}") + s.count("⟩") + s.count("⦄")
        if n_op or n_cl:
            if n_cl > depth and n_op > 0:
                for ch in s:
                    if ch in _OPEN_SET:
                        depth += 1
                    elif ch in _CLOSE_SET and depth > 0:
                        depth -= 1
            else:
                depth = max(0, depth + n_op - n_cl)
    if depth != 0:
        return True
    if cur_chunks:
        line = cur_chunks[0] if len(cur_chunks) == 1 else " ".join(cur_chunks)
        if check_line(line):
            return True
    return False


def _scan_wanted_worker(rel: str) -> tuple[str, dict[tuple[int, ...], int]]:
    root: Path = _WORKER_STATE["root"]  # type: ignore[assignment]
    min_lines: int = _WORKER_STATE["min_lines"]  # type: ignore[assignment]
    wanted: frozenset[tuple[int, ...]] = _WORKER_STATE["wanted"]  # type: ignore[assignment]
    max_copies: int = _WORKER_STATE["max_copies"]  # type: ignore[assignment]
    text = (root / rel).read_text(encoding="utf-8")
    if "theorem" not in text and "lemma" not in text:
        return rel, {}
    wanted_tail_fps = _WORKER_STATE.get("wanted_tail_fps")
    if wanted_tail_fps is not None:
        if not _may_contain_wanted_tail(
            text,
            min_lines - 1,
            _WORKER_STATE["wanted_tails"],  # type: ignore[arg-type]
            wanted_tail_fps,  # type: ignore[arg-type]
            _WORKER_STATE["wanted_fp_set"],  # type: ignore[arg-type]
        ):
            return rel, {}
    hits: dict[tuple[int, ...], int] = {}
    for shapes in scan_shapes(text, min_lines):
        seen_in_proof: set[tuple[int, ...]] = set()
        for i in range(len(shapes) - min_lines + 1):
            w = tuple(shapes[i:i + min_lines])
            if w in wanted:
                seen_in_proof.add(w)
        for w in seen_in_proof:
            c = hits.get(w, 0)
            if c <= max_copies:
                hits[w] = c + 1
    return rel, hits


def _scan_files(root: Path, rels: list[str], jobs: int | None = None) -> list[Proof]:
    """Scan `rels` (relative to `root`), using forked workers on Linux for large batches so
    `hash` seeds stay consistent across processes."""
    if not rels:
        return []
    workers = default_jobs() if jobs is None else max(1, jobs)
    if workers > 1 and len(rels) >= 256 and sys.platform.startswith("linux"):
        import multiprocessing
        _WORKER_STATE["root"] = root
        try:
            ctx = multiprocessing.get_context("fork")
            proofs: list[Proof] = []
            with ProcessPoolExecutor(max_workers=min(workers, len(rels)), mp_context=ctx) as pool:
                for chunk in pool.map(_scan_file_worker, rels, chunksize=64):
                    proofs.extend(chunk)
            return proofs
        except (OSError, PermissionError, RuntimeError):
            pass
        finally:
            _WORKER_STATE.clear()
    proofs = []
    for rel in rels:
        proofs += scan_file((root / rel).read_text(encoding="utf-8"), rel)
    return proofs


def _scan_wanted_shapes(
    root: Path,
    rels: list[str],
    wanted: frozenset[tuple[int, ...]],
    min_lines: int,
    max_copies: int,
    jobs: int | None = None,
    wanted_tail_fps: frozenset[tuple[tuple[int, int, int, int, int, int], ...]] | None = None,
) -> list[tuple[str, dict[tuple[int, ...], int]]]:
    """Count occurrences of `wanted` shape windows in `rels` without full local-name scanning."""
    if not rels or not wanted:
        return []
    workers = default_jobs() if jobs is None else max(1, jobs)
    _WORKER_STATE["root"] = root
    _WORKER_STATE["min_lines"] = min_lines
    _WORKER_STATE["wanted"] = wanted
    _WORKER_STATE["max_copies"] = max_copies
    if wanted_tail_fps is not None and min_lines >= 3:
        _WORKER_STATE["wanted_tails"] = frozenset(w[1:] for w in wanted)
        _WORKER_STATE["wanted_tail_fps"] = wanted_tail_fps
        _WORKER_STATE["wanted_fp_set"] = frozenset(fp for t in wanted_tail_fps for fp in t)
    try:
        if workers > 1 and len(rels) >= 256 and sys.platform.startswith("linux"):
            import multiprocessing
            try:
                ctx = multiprocessing.get_context("fork")
                with ProcessPoolExecutor(
                        max_workers=min(workers, len(rels)), mp_context=ctx) as pool:
                    return list(pool.map(_scan_wanted_worker, rels, chunksize=64))
            except (OSError, PermissionError, RuntimeError):
                pass
        return [_scan_wanted_worker(rel) for rel in rels]
    finally:
        _WORKER_STATE.clear()


def directory_proofs(root: Path, directory: str) -> list[Proof]:
    """The proofs of the Lean files directly in `directory` (relative to `root`)."""
    proofs = []
    for path in sorted((root / directory).glob("*.lean")):
        proofs += scan_file(path.read_text(encoding="utf-8"), _norm_rel(path.relative_to(root)))
    return proofs


def _dir_of(path: str) -> str:
    norm = _norm_rel(path)
    return norm.rsplit("/", 1)[0] if "/" in norm else ""


def _same_dir(a: Proof, b: Proof) -> bool:
    return _norm_rel(a.path) == _norm_rel(b.path) or _dir_of(a.path) == _dir_of(b.path)


def select(proofs: list[Proof], examined: set[str],
           changed: dict[str, list[tuple[int, int]] | None] | None, min_lines: int = 4,
           min_weight: int = 15, max_renamed: int = 2, max_copies: int = 12,
           allowed: set[tuple[int, ...]] | frozenset[tuple[int, ...]] | None = None,
           local_max_renamed: int = DEFAULT_LOCAL_MAX_RENAMED) -> list[Copy]:
    """The reportable copies among `proofs` with a block in an `examined` file; with `changed`,
    that block must contain a changed line. That block comes first. Each pair of proofs appears
    once, with its largest copy; the others are in its `others`. When `local_max_renamed` is
    positive and exceeds `max_renamed`, pairs in the same file or same directory are allowed up to
    `local_max_renamed` renamed pairs (`0` disables this local pass)."""
    examined = {_norm_rel(p) for p in examined}
    if changed is not None:
        changed = {_norm_rel(k): v for k, v in changed.items()}
    local_limit = max(max_renamed, local_max_renamed) if local_max_renamed > 0 else max_renamed
    pairs: dict[tuple[int, int], list[Copy]] = defaultdict(list)
    for copy in copies(proofs, min_lines, max_copies, allowed=allowed):
        limit = (local_limit if local_limit > max_renamed and _same_dir(copy.a, copy.b)
                 else max_renamed)
        if reportable(copy, min_lines, min_weight, limit):
            pairs[(id(copy.a), id(copy.b))].append(copy)
    found = []
    for blocks in pairs.values():
        kept: list[Copy] = []
        for copy in sorted(blocks, key=lambda c: (-c.weight, -c.n)):
            # A block meeting a larger one shows the same lines at another alignment.
            if not any(meets(copy.span("a"), k.span("a")) or meets(copy.span("b"), k.span("b"))
                       or copy.a is copy.b and (meets(copy.span("a"), k.span("b"))
                                                or meets(copy.span("b"), k.span("a")))
                       for k in kept):
                kept.append(copy)
        if changed is None:
            first = kept[0] if _norm_rel(kept[0].a.path) in examined else kept[0].swapped()
            shown = [first] + [k if k.a is first.a else k.swapped() for k in kept[1:]]
            if _norm_rel(first.a.path) not in examined:
                continue
        else:
            shown = [
                k if overlaps(k.span("a"), changed.get(_norm_rel(k.a.path), [])) else k.swapped()
                for k in kept
            ]
            shown = [k for k in shown if overlaps(k.span("a"), changed.get(_norm_rel(k.a.path), []))]
            if not shown:
                continue
            first = shown[0]
            shown = [first] + [k if k.a is first.a else k.swapped() for k in shown[1:]]
        first.others = shown[1:]
        found.append(first)
    return found


def find(root: Path, paths: list[str], changed: dict[str, list[tuple[int, int]] | None] | None,
         *, scope: str = "repo", **thresholds: int) -> tuple[list[Copy], int]:
    """The copies with a block in one of `paths` (on a changed line, with `changed`), largest
    first, and the number of proofs in `paths`. With `scope="repo"` (default), each file is
    compared against every `CslibFrontier/**/*.lean` file; with `scope="dir"`, only against
    files in the same directory. Same-file and same-directory pairs allow up to
    `local_max_renamed` (default `6`, disabled with `0`) renamed pairs."""
    if scope not in ("repo", "dir"):
        raise ValueError(f"invalid scope {scope!r}")
    paths = [_norm_rel(p) for p in paths]
    if changed is not None:
        changed = {_norm_rel(k): v for k, v in changed.items()}
    found: list[Copy] = []
    examined = 0
    if scope == "dir":
        directories: dict[str, set[str]] = defaultdict(set)
        for rel in paths:
            directories[_dir_of(rel)].add(rel)
        dir_files = {d: sorted(_norm_rel(p.relative_to(root)) for p in (root / d).glob("*.lean"))
                     for d in sorted(directories)}
        all_files = [rel for rels in dir_files.values() for rel in rels]
        if len(all_files) >= 256:
            by_dir: dict[str, list[Proof]] = defaultdict(list)
            for proof in _scan_files(root, all_files):
                by_dir[_dir_of(proof.path)].append(proof)
            for directory, files in sorted(directories.items()):
                proofs = by_dir.get(directory, [])
                examined += sum(p.path in files for p in proofs)
                found += select(proofs, files, changed, **thresholds)
        else:
            for directory, files in sorted(directories.items()):
                proofs = directory_proofs(root, directory)
                examined += sum(p.path in files for p in proofs)
                found += select(proofs, files, changed, **thresholds)
    else:
        lib_files = _lean_rel_paths(root, "CslibFrontier")
        pool = sorted({*lib_files, *paths})
        exam_set = set(paths)
        if exam_set >= set(pool):
            proofs = _scan_files(root, pool)
            examined = sum(p.path in exam_set for p in proofs)
            found = select(proofs, exam_set, changed, **thresholds)
        else:
            min_lines = thresholds.get("min_lines", 4)
            max_copies = thresholds.get("max_copies", 12)
            exam_proofs = _scan_files(root, sorted(exam_set))
            examined = len(exam_proofs)
            spot_counts: dict[tuple[int, ...], int] = defaultdict(int)
            proof_counts: dict[tuple[int, ...], int] = defaultdict(int)
            wanted: set[tuple[int, ...]] = set()
            wanted_tail_fps: set[tuple[tuple[int, int, int, int, int, int], ...]] = set()
            for proof in exam_proofs:
                if min_lines <= 0 or len(proof.lines) < min_lines:
                    continue
                touched = changed is None or overlaps(
                    (proof.lines[0].start, proof.lines[-1].end), changed.get(proof.path, []))
                shapes = [line.shape for line in proof.lines]
                fps = [_line_fingerprint(line.words) for line in proof.lines] if (
                    touched and min_lines >= 3
                ) else None
                seen_in_proof: set[tuple[int, ...]] = set()
                for i in range(len(shapes) - min_lines + 1):
                    w = tuple(shapes[i:i + min_lines])
                    if min_lines >= 2 and _is_constant_window(w):
                        continue
                    spot_counts[w] += 1
                    seen_in_proof.add(w)
                    if touched:
                        wanted.add(w)
                        if fps is not None:
                            wanted_tail_fps.add(tuple(fps[i + 1:i + min_lines]))
                for w in seen_in_proof:
                    proof_counts[w] += 1
            if wanted and max_copies >= 1:
                bg_files = [rel for rel in pool if rel not in exam_set]
                win_files: dict[tuple[int, ...], list[str]] = defaultdict(list)
                for rel, hits in _scan_wanted_shapes(
                        root, bg_files, frozenset(wanted), min_lines, max_copies,
                        wanted_tail_fps=frozenset(wanted_tail_fps) if min_lines >= 3 else None):
                    for w, c in hits.items():
                        spot_counts[w] += c
                        proof_counts[w] += c
                        if proof_counts[w] <= max_copies:
                            win_files[w].append(rel)
                allowed = {w for w in wanted
                           if spot_counts[w] >= 2 and proof_counts[w] <= max_copies}
                if allowed:
                    needed_bg = sorted({rel for w in allowed for rel in win_files.get(w, ())})
                    bg_proofs = _scan_files(root, needed_bg)
                    found = select(sorted(exam_proofs + bg_proofs, key=lambda p: p.path),
                                   exam_set, changed, allowed=allowed, **thresholds)
    found.sort(key=lambda c: (-c.weight, c.a.path, c.span()))
    return found, examined


# --- Reports ------------------------------------------------------------------------------------

def markdown(found: list[Copy], examined: int, limit: int) -> str:
    head = f"### {TITLE} (advisory)\n\n"
    if not found:
        return head + f"No repeated proof block in the {examined} proofs examined.\n"
    more = f" The first {limit} are listed." if len(found) > limit else ""
    lines = [head + f"{len(found)} candidate pair(s) of repeated proof blocks in the "
             f"{examined} proofs examined.{more} {ADVICE}\n"]
    lines += [f"- {c.a.path}:{c.span()[0]}: {c.text()}" for c in found[:limit]]
    return "\n".join(lines) + "\n"


def annotations(found: list[Copy], limit: int) -> list[str]:
    return [f"::notice file={escape(c.a.path, True)},line={c.span()[0]},endLine={c.span()[1]},"
            f"title={escape('Possible repeated proof block', True)}::"
            f"{escape(c.text() + ' Advisory only; see the job summary.')}"
            for c in found[:limit]]


def note(message: str, github: bool) -> int:
    print(message)
    if github and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(f"### {TITLE} (advisory)\n\n{message}\n")
    return 0


def run(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    if args.all:
        changed = None
        paths = _lean_rel_paths(root, "CslibFrontier")
    else:
        raw_changed = changed_ranges(root, args.base)
        changed = {_norm_rel(k): v for k, v in raw_changed.items()}
        paths = sorted(changed)
    if not paths:
        print(f"{TITLE}: no `CslibFrontier/` file added or modified.")
        return 0
    found, examined = find(root, paths, changed, scope=args.scope, min_lines=args.min_lines,
                           min_weight=args.min_weight, max_renamed=args.max_renamed,
                           local_max_renamed=args.local_max_renamed, max_copies=args.max_copies)
    report = markdown(found, examined, args.limit)
    print(report, end="")
    if args.github:
        for line in annotations(found, args.limit):
            print(line)
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
                summary.write(report)
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main",
                        help="comparison ref; changes are taken from its merge base with HEAD")
    parser.add_argument("--all", action="store_true",
                        help="examine every proof of the library (an audit)")
    parser.add_argument("--scope", choices=("repo", "dir"), default="repo",
                        help="compare proofs across all of `CslibFrontier/` (`repo`, default) "
                        "or only within the same directory (`dir`)")
    parser.add_argument("--min-lines", type=int, default=4,
                        help="the fewest alike logical lines in a block (default 4)")
    parser.add_argument("--min-weight", type=int, default=15,
                        help="the fewest non-local, non-keyword names or numerals in the "
                        "substantive lines of a block (default 15)")
    parser.add_argument("--max-renamed", type=int, default=2,
                        help="the most pairs of differing names or numerals repo-wide (default 2)")
    parser.add_argument("--local-max-renamed", type=int, default=DEFAULT_LOCAL_MAX_RENAMED,
                        help="the most pairs of differing names or numerals for proofs in the same "
                        f"file or directory (0 disables; default {DEFAULT_LOCAL_MAX_RENAMED})")
    parser.add_argument("--max-copies", type=int, default=12,
                        help="ignore seed windows found in more distinct proofs of the comparison "
                        "scope (default 12)")
    parser.add_argument("--limit", type=int, default=10, help="report at most this many")
    parser.add_argument("--github", action="store_true",
                        help="write the job summary and notice annotations")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="the checkout to examine (default: this one)")
    args = parser.parse_args(argv)
    try:
        return run(args)
    except (Exception, SystemExit) as error:  # advisory: never fail the caller
        return note(f"{TITLE} skipped: the tool failed ({error}).", args.github)


if __name__ == "__main__":
    sys.exit(main())
